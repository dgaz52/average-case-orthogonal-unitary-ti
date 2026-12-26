/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0775

@[expose] public section
set_option linter.all false

-- Module 933/1686: Mathproof.Meta.Problem18IMPPolynomialShift20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPolynomialShift20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldAddition20261001 Problem18IMPFieldMultiplication20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001

/-- Literal presentation-independent shifted coefficient update. The caller
passes the destination already offset by the monomial shift. -/
def body (q : RNames) (D S : Expr) : Com :=
  .seq (mcall canonical q (mulCore canonical canonical.mem) (.lit 2) (plus S (.var q.j)) (.lit 3))
    (.seq (mcall canonical q (pointRoutine canonical .sub) (plus D (.var q.j)) (.lit 3) (.lit 4))
      (.seq (mcall canonical q (pointRoutine canonical .copy) (.lit 4) (.lit 4) (plus D (.var q.j)))
        (.assign q.j (plus (.var q.j) (.lit 1)))))

def program (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (body q D S))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem program_eq (q : RNames) (D S : Expr) :
    program q D S = axpyLoop (fieldMacros F) q D S := rfl

def budget (D S : Expr) (n : Nat) : Nat :=
  (78+2*(D.size+S.size)+10000*(F.e+1)^2+2000*(F.e+1))*(n+1)

theorem cost_le (D S : Expr) (n : Nat) :
    axpyCost (fieldMacros F) D S n ≤ budget F D S n := by
  change 2+(4+(70+2*(D.size+S.size)+10000*(F.e+1)^2+2*(1000*(F.e+1))))*n+4 ≤ _
  unfold budget
  ring_nf
  omega

/-- A genuine long-division coefficient step, including the unchanged prefix
and suffix. All hypotheses describe stored input, allocation or word bounds;
no field implementation, evaluator or execution premise is supplied. -/
theorem shifted_subtract_run (q : RNames) (hq : q.Valid canonical) (D S : Expr)
    (hDp : VarsIn q.fixed D) (hSp : VarsIn q.fixed S)
    {B Sn dp sp np nq shift : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hD : D.evalB B σ = some (dp+shift)) (hSrc : S.evalB B σ = some sp)
    (hN : σ.vars q.N = nq) (hfit : dp+np ≤ Sn) (hsfit : sp+nq ≤ Sn)
    (hd5 : 5 ≤ dp) (hs5 : 5 ≤ sp) (hshift : shift+nq ≤ np)
    (hsep : dp+np ≤ sp ∨ sp+nq ≤ dp)
    (p r : Nat → K) (a : K)
    (hp : ∀ i < np, val F canonical q.WS σ (dp+i) = p i)
    (hr : ∀ i < nq, val F canonical q.WS σ (sp+i) = r i)
    (ha : val F canonical q.WS σ 2 = a) :
    ∃ τ, Run B (program q D S) σ τ (budget F D S nq) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ i < np, val F canonical q.WS τ (dp+i) =
        p i - (if shift ≤ i ∧ i-shift < nq then a*r (i-shift) else 0)) ∧
      (∀ i < nq, val F canonical q.WS τ (sp+i) = r i) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ,ht,hs,hv,hframe,hvars,_,_,hi,ho⟩ :=
    axpy_run (fieldMacros F) q hq D S hDp hSp hS hD hSrc hN
      (by omega) hsfit (by omega) hs5 (by rcases hsep with h|h <;> omega)
  refine ⟨τ,?_,hs,?_,?_,hvars,hi,ho⟩
  · rw [program_eq F]
    exact ht.mono (cost_le F D S nq)
  · intro i hip
    by_cases hh : shift ≤ i ∧ i-shift < nq
    · have he : dp+shift+(i-shift) = dp+i := by omega
      have h := hv (i-shift) hh.2
      rw [he,hp i hip,ha,hr (i-shift) hh.2] at h
      simpa only [if_pos hh] using h
    · have h := hframe (dp+i) (by omega) (by omega) (by omega) (by omega)
      rw [h,hp i hip,if_neg hh,sub_zero]
  · intro i hir
    have h := hframe (sp+i) (by omega)
      (by rcases hsep with h|h <;> omega) (by omega) (by omega)
    exact h.trans (hr i hir)

/-- The native first-nonzero scan, now on descending polynomial coefficients. -/
def leadingBody (q : RNames) : Com :=
  .seq (mcall canonical q (eqRoutine canonical)
    (plus (rowBase q (.var q.u)) (.var q.i)) (.lit 0) (.lit 1))
    (.ite (.eq (.var canonical.flag) (.lit 1))
      (.assign q.i (plus (.var q.i) (.lit 1)))
      (.seq (.assign q.pv (.var q.i)) (.seq (.assign q.f (.lit 1)) (.assign q.i (.var q.n)))))

def leadingProgram (q : RNames) : Com :=
  .seq (.assign q.i (.lit 0))
    (.seq (.assign q.f (.lit 0)) (.while (.lt (.var q.i) (.var q.n)) (leadingBody q)))

theorem leadingProgram_eq (q : RNames) :
    leadingProgram q = pivotLoop (fieldMacros F) q := rfl

/-- Decoding the descending scan produces an actual degree and leading
coefficient, with a separate exact zero result. -/
theorem scan_polynomial (p : Polynomial K) (g : Nat → K) (rs n fv pv : Nat)
    (htail : ∀ i, n ≤ i → p.coeff i = 0)
    (hcoeff : ∀ i < n, g (rs+i) = p.coeff (n-1-i))
    (h : ScanResult g rs n fv pv) :
    (fv = 0 ∧ p = 0) ∨
      (fv = 1 ∧ pv < n ∧ p ≠ 0 ∧ p.natDegree = n-1-pv ∧
        g (rs+pv) = p.leadingCoeff) := by
  rcases h with ⟨hf,hp,hne,hz⟩ | ⟨hf,hz⟩
  · have hc : p.coeff (n-1-pv) ≠ 0 := by rw [← hcoeff pv hp];exact hne
    have hdeg : p.natDegree = n-1-pv := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ hc
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      by_cases hin : i < n
      · have hk : n-1-i < pv := by omega
        have hh := hz (n-1-i) hk
        rw [hcoeff (n-1-i) (by omega)] at hh
        have he : n-1-(n-1-i) = i := by omega
        simpa only [he] using hh
      · exact htail i (by omega)
    refine Or.inr ⟨hf,hp,?_,hdeg,?_⟩
    · intro hpz
      exact hc (by rw [hpz,Polynomial.coeff_zero])
    · rw [hcoeff pv hp,Polynomial.leadingCoeff,hdeg]
  · refine Or.inl ⟨hf,?_⟩
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    by_cases hin : i < n
    · have hh := hz (n-1-i) (by omega)
      rw [hcoeff (n-1-i) (by omega)] at hh
      have he : n-1-(n-1-i) = i := by omega
      simpa only [he] using hh
    · exact htail i (by omega)

theorem leading_run [DecidableEq K] (q : RNames) (hq : q.Valid canonical)
    {B Sn n u : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N = n) (hn : σ.vars q.n = n) (hu : σ.vars q.u = u)
    (hfit : rowStart n u+n ≤ Sn) (hz : val F canonical q.WS σ 0 = 0) (huB : u < B)
    (p : Polynomial K) (htail : ∀ i, n ≤ i → p.coeff i = 0)
    (hcoeff : ∀ i < n, val F canonical q.WS σ (rowStart n u+i) = p.coeff (n-1-i)) :
    ∃ τ, Run B (leadingProgram q) σ τ ((52+1000*(F.e+1))*(n+1)) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ s, val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      ((τ.vars q.f = 0 ∧ p = 0) ∨
        (τ.vars q.f = 1 ∧ τ.vars q.pv < n ∧ p ≠ 0 ∧
          p.natDegree = n-1-τ.vars q.pv ∧
          val F canonical q.WS τ (rowStart n u+τ.vars q.pv) = p.leadingCoeff)) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.i → x ≠ q.f → x ≠ q.pv → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ,ht,hs,hmem,hvars,hscan,_,hi,ho⟩ :=
    pivot_run (fieldMacros F) q hq hS hu hN hn (le_refl n) hfit hz huB
  refine ⟨τ,?_,hs,hmem,?_,hvars,hi,ho⟩
  · rw [leadingProgram_eq F]
    apply ht.mono
    change 8+(44+1000*(F.e+1))*n ≤ _
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  · have hh := scan_polynomial p (val F canonical q.WS σ) (rowStart n u) n
      (τ.vars q.f) (τ.vars q.pv) htail hcoeff hscan
    simpa only [hmem] using hh

end Mathproof.Problem18IMPPolynomialShift20261001
end

-- Module 934/1686: Mathproof.Meta.Problem18IMPBoundaryHorner20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryHorner20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldAddition20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCopy20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPBoundaryProductLayout20261001

/-- Literal row copy, independent of the field presentation. -/
def copy (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N))
    (.seq (mcall canonical q (pointRoutine canonical .copy)
      (plus S (.var q.j)) (plus S (.var q.j)) (plus D (.var q.j)))
      (.assign q.j (plus (.var q.j) (.lit 1)))))

/-- The affine half of a Horner step: negate the stored coefficient, add its
multiple of the original vector to the matrix product, and copy into the accumulator. -/
def finish (q : RNames) (C D S A : Expr) : Com :=
  .seq (mcall canonical q (pointRoutine canonical .sub) (.lit 0) C (.lit 2))
    (.seq (Problem18IMPPolynomialShift20261001.program q D S) (copy q A D))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def finishCost (C D S A : Expr) (n : Nat) : Nat :=
  17+C.size+1000*(F.e+1)+
    (6+(74+2*(D.size+S.size)+10000*(F.e+1)^2+2000*(F.e+1))*n)+
    (6+(34+A.size+2*D.size+1000*(F.e+1))*n)

theorem copy_eq (q : RNames) (D S : Expr) : copy q D S=copyLoop (fieldMacros F) q D S := rfl

/-- All inputs are concrete cell/layout facts. The actual instruction stream
returns the vector y+c*z, with a frame suitable for the outer Horner loop. -/
theorem finish_run (q : RNames) (hq : q.Valid canonical) (C D S A : Expr)
    (hC : VarsIn q.fixed C) (hD : VarsIn q.fixed D)
    (hSrc : VarsIn q.fixed S) (hA : VarsIn q.fixed A)
    {B Sn cv dv sv av n : Nat} {σ : Env}
    (hslots : Slots F canonical q.WS Sn B σ)
    (hc : C.evalB B σ=some cv) (hd : D.evalB B σ=some dv)
    (hs : S.evalB B σ=some sv) (ha : A.evalB B σ=some av)
    (hn : σ.vars q.N=n) (hcv : cv<Sn) (hc5 : 5 ≤ cv)
    (hdf : dv+n ≤ Sn) (hsf : sv+n ≤ Sn) (haf : av+n ≤ Sn)
    (hd5 : 5 ≤ dv) (hs5 : 5 ≤ sv) (ha5 : 5 ≤ av)
    (hds : dv+n ≤ sv ∨ sv+n ≤ dv) (had : av+n ≤ dv ∨ dv+n ≤ av)
    (hz : val F canonical q.WS σ 0=0) :
    ∃τ,Run B (finish q C D S A) σ τ (finishCost F C D S A n) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i<n,val F canonical q.WS τ (av+i)=
        val F canonical q.WS σ (dv+i)+val F canonical q.WS σ cv*val F canonical q.WS σ (sv+i)) ∧
      (∀s<Sn,(s<av ∨ av+n ≤ s) → (s<dv ∨ dv+n ≤ s) →
        s≠2 → s≠3 → s≠4 → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=hslots.slots_word
  have hnoA : NoVar canonical.aBase C :=
    noVar_of_varsIn (fun h=>hq.not_aBase (q.fixed_sub _ h)) C hC
  obtain ⟨τ1,hr1,hv1,hf1⟩:=slot_call F canonical (fieldMacros F).sub_spec hslots
    (.lit 0) C (.lit 2) (evalB_lit (by omega)) hc (evalB_lit (by omega))
    hnoA trivial trivial (by omega) hcv (by omega) (by omega) (by omega)
  have hf1fix : ∀x∈q.fixed,τ1.vars x=σ.vars x :=
    fun x hx=>call_regs hq hf1 x (q.fixed_sub x hx)
  have hd1 : D.evalB B τ1=some dv := by rw [evalB_congr_varsIn hf1fix D hD];exact hd
  have hs1 : S.evalB B τ1=some sv := by rw [evalB_congr_varsIn hf1fix S hSrc];exact hs
  have hn1 : τ1.vars q.N=n := by rw [call_regs hq hf1 _ q.N_mem];exact hn
  obtain ⟨τ2,hr2,hslots2,hv2,hmem2,hvars2,_,_,hi2,ho2⟩:=
    axpy_run (fieldMacros F) q hq D S hD hSrc hf1.slots hd1 hs1 hn1 hdf hsf hd5 hs5 hds
  have hfixed : ∀x∈q.fixed,x∉regNames canonical ∧ x≠q.j := by
    intro x hx
    exact ⟨hq.avoid x (q.fixed_sub x hx),fun h=>hq.j_not_fixed (h ▸ hx)⟩
  have hfix2 : ∀x∈q.fixed,τ2.vars x=σ.vars x := by
    intro x hx
    exact (hvars2 x (hfixed x hx).1 (hfixed x hx).2).trans (hf1fix x hx)
  have ha2 : A.evalB B τ2=some av := by rw [evalB_congr_varsIn hfix2 A hA];exact ha
  have hd2 : D.evalB B τ2=some dv := by rw [evalB_congr_varsIn hfix2 D hD];exact hd
  have hn2 : τ2.vars q.N=n := by rw [hfix2 _ (by simp [RNames.fixed])];exact hn
  obtain ⟨τ3,hr3,hslots3,hv3,hmem3,hvars3,_,_,hi3,ho3⟩:=
    copy_run (fieldMacros F) q hq q.fixed hfixed A D hA hD hslots2 ha2 hd2 hn2 haf hdf had
  refine ⟨τ3,?_,hslots3,?_,?_,?_,hi3.trans (hi2.trans hf1.inp),ho3.trans (ho2.trans hf1.out)⟩
  · change Run B (Com.seq _ (Com.seq _ _)) σ τ3 _
    rw [Problem18IMPPolynomialShift20261001.program_eq F,copy_eq F]
    apply (hr1.seq (hr2.seq hr3)).mono
    change 15+1+C.size+1+1000*(F.e+1)+
      ((2+(4+(70+2*(D.size+S.size)+10000*(F.e+1)^2+2*(1000*(F.e+1))))*n+4)+
      (2+(4+(30+A.size+2*D.size+1000*(F.e+1)))*n+4)) ≤ _
    unfold finishCost
    ring_nf
    omega
  · intro i hi
    rw [hv3 i hi,hv2 i hi,hv1,hz]
    rw [call_val hf1 (by omega) (by omega : dv+i≠2),
      call_val hf1 (by omega) (by omega : sv+i≠2)]
    ring
  · intro s hss hsa hsd h2 h3 h4
    rw [hmem3 s hss hsa,hmem2 s hss hsd h3 h4,call_val hf1 hss h2]
  · intro x hx hxj
    exact (hvars3 x hx hxj).trans ((hvars2 x hx hxj).trans (call_regs_all hf1 x hx))

/-- The concrete matvec returns the slot invariant used by the affine stage. -/
theorem packed_mulVec_slots_run {B Sn n : Nat} {WS : String} {σ : Env}
    (h : Packed F B n σ) (hS : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B σ)
    (hWS : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (Problem18IMPMatrixProductLoop20261001.cost F.e n n 1) ∧
      Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ ∧
      (∀i:Fin n,Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) n 1 i 0=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) n n).mulVec
          (fun j=>Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n 1 j 0) i) ∧
      (∀s<Sn,σ.vars WS+(s+1)*F.e≤σ.vars canonical.outBase →
        Problem18ClaudeIMPSlots20261001.val F canonical WS τ s=
          Problem18ClaudeIMPSlots20261001.val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hv,hprod,hmem,hregs⟩:=packed_mulVec_run F h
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
  refine ⟨τ,hr,hs,hprod,?_,hregs⟩
  intro s hs' hbefore
  unfold Problem18ClaudeIMPSlots20261001.val
  congr 1
  funext i
  change (τ.arrs canonical.mem).getD (τ.vars WS+s*F.e+i.val) 0=
    (σ.arrs canonical.mem).getD (σ.vars WS+s*F.e+i.val) 0
  rw [hws]
  apply hmem
  · have hi:=i.isLt
    have hf:=hS.fit
    have hh:=Nat.mul_le_mul_right F.e (show s+1≤Sn by omega)
    nlinarith
  · have hi:=i.isLt; nlinarith

end Mathproof.Problem18IMPBoundaryHorner20261002
end

-- Module 935/1686: Mathproof.Meta.Problem18IMPBoundaryBanks20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryBanks20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPReduce20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPBoundaryDependence20261001 Problem18VectorAnnihilator20261001
noncomputable section
def anchor_m0934 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def index := "P18.boundary.banks.index"
def limit := "P18.boundary.banks.limit"
def table := "P18.boundary.banks.table"
def queryBase := "P18.boundary.banks.query"
def loader : LNames := ⟨bankReg,queryBase,table,gauss.n,index,
  "P18.boundary.banks.N","P18.boundary.banks.L","P18.boundary.banks.k",
  "P18.boundary.banks.i","P18.boundary.banks.ra","P18.boundary.banks.sa","P18.boundary.banks.ci"⟩
theorem loader_valid : loader.Valid canonical gauss := by constructor <;> decide

def loadProgram : Com := loadCom (fieldMacros anchor_m0934) gauss loader

def body : Com := .seq (.assign bankReg (.mul (.add (.var index) (.lit 1)) (.var strideReg)))
  (.seq (.assign queryBase (.add (.var table) (.mul (.var index) (.var gauss.n))))
    (.seq loadProgram (.assign index (.add (.var index) (.lit 1)))))
def routine : Com := .seq (.assign index (.lit 0))
  (.seq (.assign limit (.add (.var gauss.n) (.lit 1)))
    (.while (.lt (.var index) (.var limit)) body))
def decideProgram : Com := .seq routine Problem18IMPBoundaryDependence20261001.routine

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem loadProgram_eq : loadProgram=loadCom (fieldMacros F) gauss loader := rfl

def bodyCost (n : Nat) := loadCost (1000*(F.e+1)) F.e n n+30
def routineCost (n : Nat) := (bodyCost F n+4)*(n+1)+10

/-- The only algebraic input is the concrete decoded orbit table produced by
our native Krylov routine. Every augmented bank is constructed by this program. -/
structure Input {n : Nat} (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (Sn B : Nat) (σ : Env) : Prop where
  slots : Slots F canonical gauss.WS Sn B σ
  dimension : σ.vars gauss.n=n
  stride : σ.vars strideReg=maxLength n
  table_after : (n+2)*maxLength n ≤ σ.vars table
  table_fit : σ.vars table+(n+1)*n ≤ Sn
  orbits : ∀d ≤ n,∀i:Fin n,val F canonical gauss.WS σ (σ.vars table+d*n+i.val)=orbit S z d i

theorem word_bounds {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) : n+2<B ∧ maxLength n<B ∧ σ.vars table<B := by
  have hl:=length_pos n
  have hs:=h.slots.slots_word
  have ht:=h.table_after
  have hf:=h.table_fit
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem bank_bounds {n Sn B d : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) (hd : d ≤ n) :
    bankStart n d+rowStart (n+d) d ≤ σ.vars table := by
  have hl:=length_le hd
  have hh:=Nat.mul_le_mul_right (maxLength n) (show d+2 ≤ n+2 by omega)
  have ht:=h.table_after
  unfold bankStart
  nlinarith

theorem loadCost_mono {n d : Nat} (hd : d ≤ n) :
    loadCost (1000*(F.e+1)) F.e n d ≤ loadCost (1000*(F.e+1)) F.e n n := by
  unfold loadCost fillCost fillStep rowCost rowStep rowStart
  gcongr

theorem input_setVar {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) (x : String) (v : Nat)
    (hx : x∉regNames canonical) (hw : x≠gauss.WS) (hn : x≠gauss.n)
    (hl : x≠strideReg) (ht : x≠table) : Input F S z Sn B (σ.setVar x v) := by
  refine ⟨Slots.setVar F canonical h.slots hx hw v,?_,?_,?_,?_,?_⟩
  · simpa only [vars_setVar,if_neg hn.symm] using h.dimension
  · simpa only [vars_setVar,if_neg hl.symm] using h.stride
  · simpa only [vars_setVar,if_neg ht.symm] using h.table_after
  · simpa only [vars_setVar,if_neg ht.symm] using h.table_fit
  · intro d hd i
    simpa only [vars_setVar,if_neg ht.symm,val_setVar F canonical hw] using h.orbits d hd i

def prepared (σ : Env) (n d : Nat) :=
  (σ.setVar bankReg (bankStart n d)).setVar queryBase (σ.vars table+d*n)

theorem prepared_input {n Sn B d : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) : Input F S z Sn B (prepared σ n d) := by
  apply input_setVar F
  · exact input_setVar F h bankReg _ (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals decide

/-- The generic bank loader is actually executed for the current prefix;
no prepared bank is an input to this theorem. -/
theorem body_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) (hd : σ.vars index ≤ n) :
    ∃τ,Run B body σ τ (bodyCost F n) ∧ Input F S z Sn B τ ∧
      τ.vars index=σ.vars index+1 ∧ Bank F S z τ (σ.vars index) ∧
      (∀s<Sn,(s<bankStart n (σ.vars index) ∨
        bankStart n (σ.vars index)+rowStart (n+σ.vars index) (σ.vars index) ≤ s) →
        val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let d:=σ.vars index
  have hw:=word_bounds F h
  have hbnd:=bank_bounds F h hd
  have hfit:=h.table_fit
  have hslot:=h.slots.slots_word
  have hl:=length_le hd
  have hb : bankStart n d<B := by
    have hh:0< rowStart (n+d) d:=by unfold rowStart;omega
    dsimp [d] at *
    omega
  have hqfit : σ.vars table+d*n+n ≤ Sn := by
    have hm:=Nat.mul_le_mul_right n (show d+1 ≤ n+1 by omega)
    nlinarith
  have hvfit : σ.vars table+d*n ≤ Sn := by omega
  have eb : (Expr.mul (.add (.var index) (.lit 1)) (.var strideReg)).evalB B σ=some (bankStart n d) := by
    apply evalB_bin
    · apply evalB_bin (evalB_var (by dsimp [d] at *;omega)) (evalB_lit (by omega))
      change σ.vars index+1<B;omega
    · rw [←h.stride];exact evalB_var (by rw [h.stride];omega)
    · exact hb
  have eqry : (Expr.add (.var table) (.mul (.var index) (.var gauss.n))).evalB B
      (σ.setVar bankReg (bankStart n d))=some (σ.vars table+d*n) := by
    have et : (Expr.var table).evalB B (σ.setVar bankReg (bankStart n d))=some (σ.vars table) := by
      simpa [table,bankReg] using (evalB_var (σ:=σ) (x:=table) hw.2.2)
    have ei : (Expr.var index).evalB B (σ.setVar bankReg (bankStart n d))=some d := by
      simpa [d,index,bankReg] using (evalB_var (σ:=σ) (x:=index) (by omega : σ.vars index<B))
    have en : (Expr.var gauss.n).evalB B (σ.setVar bankReg (bankStart n d))=some n := by
      simpa [gauss,bankReg] using (show (Expr.var gauss.n).evalB B σ=some n by rw [←h.dimension];exact evalB_var (by rw [h.dimension];omega))
    exact evalB_bin et (evalB_bin ei en (by change d*n<B;omega)) (by change σ.vars table+d*n<B;omega)
  have prepRun:=(Run.assign (x:=bankReg) eb).seq (Run.assign (x:=queryBase) eqry)
  have hp:=prepared_input F (d:=d) h
  obtain ⟨ρ,hr,hs,hzero,hrows,hquery,_,_,hmem,hregs,_,hin,hout⟩:=
    load_bank_trial (fieldMacros F) gauss gauss_valid loader loader_valid hp.slots
      (bb:=bankStart n d) (xb:=σ.vars table+d*n) (vb:=σ.vars table) (n:=n) (m:=d)
      (by simp [prepared,loader,bankReg,queryBase])
      (by simp [prepared,loader,queryBase])
      (by simp [prepared,loader,table,queryBase,bankReg]) hp.dimension
      (by simp [prepared,loader,index,queryBase,bankReg,d])
      (by dsimp [d] at *;omega) hqfit hvfit (Or.inr (by dsimp [d] at *;omega))
      (Or.inr hbnd) (orbit S z d) (fun j:Fin d=>orbit S z j.val)
      (fun i=>by simpa [prepared,val_setVar,gauss,queryBase,bankReg] using h.orbits d hd i)
      (fun j i=>by simpa [prepared,val_setVar,gauss,queryBase,bankReg] using h.orbits j.val (by omega) i)
  have hidx : ρ.vars index=d := by
    rw [hregs _ (by decide) (by decide) (by decide) (by decide)]
    simp [prepared,index,queryBase,bankReg,d]
  have einc : (Expr.add (.var index) (.lit 1)).evalB B ρ=some (d+1) := by
    exact evalB_bin (by rw [←hidx];exact evalB_var (by rw [hidx];omega)) (evalB_lit (by omega))
      (by change d+1<B;omega)
  have hrall : Run B body σ (ρ.setVar index (d+1)) (bodyCost F n) := by
    unfold body
    rw [loadProgram_eq F]
    apply ((Run.assign (x:=bankReg) eb).seq ((Run.assign (x:=queryBase) eqry).seq (hr.seq (Run.assign (x:=index) einc)))).mono
    have hc : loadCost (1000*(F.e+1)) F.e n d ≤ loadCost (1000*(F.e+1)) F.e n n := loadCost_mono F hd
    change _ ≤ loadCost (1000*(F.e+1)) F.e n n+30
    simp only [Expr.size]
    change 6+(6+(loadCost (1000*(F.e+1)) F.e n d+4)) ≤ _
    omega
  have hs' := Slots.setVar F canonical hs (x:=index) (by decide) (by decide) (d+1)
  have hv : ∀s<Sn,(s<bankStart n d ∨ bankStart n d+rowStart (n+d) d ≤ s) →
      val F canonical gauss.WS (ρ.setVar index (d+1)) s=val F canonical gauss.WS σ s := by
    intro s hss hsep
    rw [val_setVar F canonical (by decide),hmem s hss hsep]
    simp [prepared,val_setVar,gauss,queryBase,bankReg]
  have hdim : (ρ.setVar index (d+1)).vars gauss.n=n := by
    rw [(run_frame hrall).1 gauss.n (by decide)];exact h.dimension
  have hstride : (ρ.setVar index (d+1)).vars strideReg=maxLength n := by
    rw [(run_frame hrall).1 strideReg (by decide)];exact h.stride
  have htable : (ρ.setVar index (d+1)).vars table=σ.vars table := (run_frame hrall).1 table (by decide)
  refine ⟨ρ.setVar index (d+1),hrall,⟨hs',hdim,hstride,?_,?_,?_⟩,by simp [d],?_,hv,hin,hout⟩
  · rw [htable];exact h.table_after
  · rw [htable];exact h.table_fit
  · intro j hj i
    rw [htable,hv _ (by have hh:=Nat.mul_le_mul_right n (show j+1 ≤ n+1 by omega);have hii:=i.isLt;nlinarith)
      (Or.inr ((show bankStart n d+rowStart (n+d) d ≤ σ.vars table from hbnd).trans (by omega)))]
    exact h.orbits j hj i
  · change Bank F S z (ρ.setVar index (d+1)) d
    simpa only [Bank,val_setVar F canonical (show index≠gauss.WS by decide)] using
      (show Bank F S z ρ d from ⟨hzero,hrows,hquery⟩)

theorem bank_local_congr {n d : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ τ : Env}
    (hv : ∀s< rowStart (n+d) d,val F canonical gauss.WS τ (bankStart n d+s)=
      val F canonical gauss.WS σ (bankStart n d+s))
    (h : Bank F S z σ d) : Bank F S z τ d := by
  refine ⟨?_,?_,?_⟩
  · simpa using (hv 0 (by unfold rowStart;omega)).trans h.1
  · rw [←h.2.1]
    unfold restRows
    apply List.map_congr_left
    intro t ht
    simp only [List.mem_range,Nat.sub_zero] at ht
    funext i
    apply hv
    have hi:=i.isLt
    have hm:=Nat.mul_le_mul_right (n+d) (show t+1 ≤ d by omega)
    unfold rowStart
    nlinarith
  · rw [←h.2.2]
    funext i
    apply hv
    have hi:=i.isLt
    unfold rowStart
    omega

structure Invariant {n : Nat} (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (Sn B : Nat) (σ τ : Env) : Prop where
  input : Input F S z Sn B τ
  index_le : τ.vars index ≤ n+1
  limit_eq : τ.vars limit=n+1
  banks : ∀j<τ.vars index,Bank F S z τ j
  memory : ∀s<Sn,(s< maxLength n ∨ (n+2)*maxLength n ≤ s) →
    val F canonical gauss.WS τ s=val F canonical gauss.WS σ s
  input_tape : τ.inp=σ.inp
  output_tape : τ.out=σ.out

theorem iteration_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ τ : Env} (hI : Invariant F S z Sn B σ τ) (hi : τ.vars index<n+1) :
    ∃ρ,Run B body τ ρ (bodyCost F n) ∧ Invariant F S z Sn B σ ρ ∧
      ρ.vars index=τ.vars index+1 := by
  obtain ⟨ρ,hr,hρ,hidx,hbank,hmem,hin,hout⟩:=body_run F hI.input (by omega)
  have hd : τ.vars index ≤ n := by omega
  have hlen:=length_le hd
  have hbfit:=bank_bounds F hI.input hd
  have hfull : bankStart n (τ.vars index)+rowStart (n+τ.vars index) (τ.vars index) ≤
      (n+2)*maxLength n := by
    have hh:=Nat.mul_le_mul_right (maxLength n) (show τ.vars index+2 ≤ n+2 by omega)
    unfold bankStart
    nlinarith
  have hstart : maxLength n ≤ bankStart n (τ.vars index) := by unfold bankStart;nlinarith
  refine ⟨ρ,hr,⟨hρ,by rw [hidx];omega,?_,?_,?_,hin.trans hI.input_tape,hout.trans hI.output_tape⟩,hidx⟩
  · rw [(run_frame hr).1 limit (by decide)];exact hI.limit_eq
  · intro j hj
    rw [hidx] at hj
    by_cases he:j=τ.vars index
    · subst j;exact hbank
    · have hjold : j<τ.vars index := by omega
      apply bank_local_congr F ?_ (hI.banks j hjold)
      intro s hs
      have hl:=length_le (show j ≤ n by omega)
      have hb:=bank_bounds F hI.input (show j ≤ n by omega)
      have hend : bankStart n j+rowStart (n+j) j ≤ bankStart n (τ.vars index) := by
        have hh:=Nat.mul_le_mul_right (maxLength n) (show j+2 ≤ τ.vars index+1 by omega)
        unfold bankStart
        nlinarith
      apply hmem _ (by have ht:=hI.input.table_fit;omega) (Or.inl (by omega))
  · intro s hs hsep
    apply (hmem s hs ?_).trans (hI.memory s hs hsep)
    rcases hsep with hh|hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

def initialized (σ : Env) (n : Nat) := (σ.setVar index 0).setVar limit (n+1)

/-- Actual construction of every augmented prefix bank, with a polynomial
instruction bound and a frame protecting the original orbit/matrix data. -/
theorem routine_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) :
    ∃τ,Run B routine σ τ (routineCost F n) ∧
      Problem18IMPBoundaryDependence20261001.Input F S z Sn B τ ∧
      (∀s<Sn,(s< maxLength n ∨ (n+2)*maxLength n ≤ s) →
        val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hw:=word_bounds F h
  have hinit : Input F S z Sn B (initialized σ n) := by
    apply input_setVar F
    · exact input_setVar F h index 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    all_goals decide
  have h0 : Invariant F S z Sn B σ (initialized σ n) := by
    refine ⟨hinit,by simp [initialized,index,limit],by simp [initialized],?_,?_,rfl,rfl⟩
    · intro j hj;simp [initialized,index,limit] at hj
    · intro s _ _
      simp only [initialized,val_setVar F canonical (show limit≠gauss.WS by decide),
        val_setVar F canonical (show index≠gauss.WS by decide)]
  have hdef : ∀τ,Invariant F S z Sn B σ τ →
      ∃b,(Cond.lt (.var index) (.var limit)).evalB B τ=some b := by
    intro τ ht
    have hi:=ht.index_le
    have hl:=ht.limit_eq
    exact evalB_condLt_vars (by omega) (by omega)
  have hstep : ∀τ,Invariant F S z Sn B σ τ →
      (Cond.lt (.var index) (.var limit)).evalB B τ=some true →
      ∃ρ,Run B body τ ρ (bodyCost F n) ∧ Invariant F S z Sn B σ ρ ∧
        n+1-ρ.vars index<n+1-τ.vars index := by
    intro τ ht hcond
    have hi:=ht.index_le
    have hl:=ht.limit_eq
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by omega))] at hcond
    simp only [Option.some.injEq,decide_eq_true_eq] at hcond
    obtain ⟨ρ,hr,hρ,hidx⟩:=iteration_run F ht (by omega)
    exact ⟨ρ,hr,hρ,by rw [hidx];omega⟩
  obtain ⟨τ,hr,hτ,hstop⟩:=Run.while_count (Invariant F S z Sn B σ)
    (fun τ=>n+1-τ.vars index) (bodyCost F n) hdef hstep h0
  have hi:=hτ.index_le
  have hl:=hτ.limit_eq
  have he : τ.vars index=n+1 := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by omega))] at hstop
    simp only [Option.some.injEq,decide_eq_false_iff_not] at hstop
    omega
  have en : (Expr.add (.var gauss.n) (.lit 1)).evalB B (σ.setVar index 0)=some (n+1) := by
    apply evalB_bin
    · simpa [gauss,index] using (show (Expr.var gauss.n).evalB B σ=some n by rw [←h.dimension];exact evalB_var (by rw [h.dimension];omega))
    · exact evalB_lit (by omega)
    · change n+1<B;omega
  refine ⟨τ,?_,⟨hτ.input.slots,hτ.input.dimension,hτ.input.stride,?_,?_⟩,
    hτ.memory,hτ.input_tape,hτ.output_tape⟩
  · apply ((Run.assign (x:=index) (evalB_lit (by omega : 0<B))).seq
      ((Run.assign (x:=limit) en).seq hr)).mono
    simp [routineCost,initialized,index,limit,Expr.size,Cond.size]
    ring_nf
    omega
  · have ht:=hτ.input.table_after;have hf:=hτ.input.table_fit;omega
  · intro d hd
    exact hτ.banks d (by rw [he];omega)

/-- The actual constructor and actual Gaussian scan compose without an assumed
bank, solver or search oracle. The result is the precise least relation and its
negative coordinate suffix, ready for the monic polynomial output marshal. -/
theorem decide_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) :
    ∃τ,Run B decideProgram σ τ (routineCost F n+scanBudget F n) ∧
      Slots F canonical gauss.WS Sn B τ ∧ τ.vars answerReg=(firstDegree S z).val ∧
      (∀j:Fin (firstDegree S z).val,val F canonical gauss.WS τ (5+(n+j.val))=
        -coefficients S z (firstDegree S z).val j) ∧
      (∀s<Sn,(n+2)*maxLength n ≤ s → val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hr,hρ,hmem,hin,hout⟩:=routine_run F h
  obtain ⟨τ,ht,hslots,hdegree,hcoeff,hframe,hit,hot⟩:=
    Problem18IMPBoundaryDependence20261001.routine_run F hρ
  refine ⟨τ,hr.seq ht,hslots,hdegree,hcoeff,?_,hit.trans hin,hot.trans hout⟩
  intro s hs hge
  rw [hframe s hs (by nlinarith),hmem s hs (Or.inr hge)]

end
end Mathproof.Problem18IMPBoundaryBanks20261002
end

-- Module 936/1686: Mathproof.Meta.Problem18IMPBoundaryOrbitSlots20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryOrbitSlots20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryKrylov20261001
open Problem18IMPBoundaryDependence20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The native orbit computation also returns the slot ABI required by the
actual prefix-bank constructor. The global memory and slot invariants are
reconstructed from the executed program, with no supplied execution oracle. -/
theorem orbit_slots_run {Sn B : Nat} {σ : Env}
    (h : Problem18IMPBoundaryKrylov20261001.Input F B σ)
    (hS : Slots F canonical gauss.WS Sn B σ) :
    ∃τ,Run B Problem18IMPBoundaryKrylov20261001.routine σ τ
        (loopCost F.e (σ.vars sizeReg) (σ.vars limitReg)) ∧
      Slots F canonical gauss.WS Sn B τ ∧
      Problem18IMPBoundaryKrylov20261001.Invariant F B σ τ ∧
      τ.vars Problem18IMPBoundaryKrylov20261001.indexReg=σ.vars limitReg ∧
      (∀x,x∉scalarWrites Problem18IMPBoundaryKrylov20261001.routine →
        τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hI,hend⟩:=Problem18IMPBoundaryKrylov20261001.routine_run F h
  have hframe:=run_frame hr
  have hws:=hframe.1 gauss.WS (by decide)
  have hmod:=hI.controls canonical.modBase (by simp)
  have hex:=hI.controls canonical.exp (by simp)
  have hb : Base F canonical B τ := by
    refine ⟨hS.base.names,hI.valid.degree,hI.valid.prime,hI.valid.arithmetic_word,
      hI.valid.inverse_word,hI.valid.memory_word,hI.valid.scratch_word,?_,?_,?_,?_,hS.base.priv⟩
    · rw [hI.lengths];exact hS.base.scratch_fit
    · rw [hmod,hI.lengths];exact hS.base.modulus_fit
    · exact hI.valid.modulus_value
    · rw [hex];exact hS.base.exp_word
  have hs : Slots F canonical gauss.WS Sn B τ := by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hI.valid hb hS.ws_reg
    · rw [hws,hI.lengths];exact hS.fit
    · rw [hmod,hws];exact hS.modulus_apart
    · exact hS.slots_word
  exact ⟨τ,hr,hs,hI,hend,hframe.1⟩

noncomputable def program : Com := .seq Problem18IMPBoundaryKrylov20261001.routine
  Problem18IMPBoundaryBanks20261002.decideProgram

noncomputable def inputMatrix (σ : Env) :=
  Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars matrixReg)
    (σ.vars sizeReg) (σ.vars sizeReg)
noncomputable def inputVector (σ : Env) (i : Fin (σ.vars sizeReg)) :=
  value F σ (σ.vars tableReg) (σ.vars sizeReg) i.val 0

/-- A complete native vector-relation producer. The only semantic input is the
actual matrix and initial vector in memory. All later orbit rows and augmented
Gaussian banks are constructed by the literal program. -/
theorem program_run [DecidableEq K] {Sn B : Nat} {σ : Env}
    (h : Problem18IMPBoundaryKrylov20261001.Input F B σ)
    (hS : Slots F canonical gauss.WS Sn B σ)
    (hsteps : σ.vars limitReg=σ.vars sizeReg)
    (hdim : σ.vars gauss.n=σ.vars sizeReg)
    (hstride : σ.vars strideReg=maxLength (σ.vars sizeReg))
    (htable : σ.vars tableReg=σ.vars gauss.WS+σ.vars Problem18IMPBoundaryBanks20261002.table*F.e)
    (hafter : (σ.vars sizeReg+2)*maxLength (σ.vars sizeReg) ≤
      σ.vars Problem18IMPBoundaryBanks20261002.table)
    (hfit : σ.vars Problem18IMPBoundaryBanks20261002.table+
      (σ.vars sizeReg+1)*σ.vars sizeReg ≤ Sn) :
    ∃τ,Run B program σ τ
      (loopCost F.e (σ.vars sizeReg) (σ.vars sizeReg)+
        Problem18IMPBoundaryBanks20261002.routineCost F (σ.vars sizeReg)+
        scanBudget F (σ.vars sizeReg)) ∧
      Slots F canonical gauss.WS Sn B τ ∧
      τ.vars answerReg=(Problem18VectorAnnihilator20261001.firstDegree
        (inputMatrix F σ).toLin' (inputVector F σ)).val ∧
      (∀j:Fin (Problem18VectorAnnihilator20261001.firstDegree
          (inputMatrix F σ).toLin' (inputVector F σ)).val,
        val F canonical gauss.WS τ (5+(σ.vars sizeReg+j.val))=
          -Problem18VectorAnnihilator20261001.coefficients
            (inputMatrix F σ).toLin' (inputVector F σ)
            (Problem18VectorAnnihilator20261001.firstDegree
              (inputMatrix F σ).toLin' (inputVector F σ)).val j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hr,hρ,hI,hend,hregs⟩:=orbit_slots_run F h hS
  have hws:=hregs gauss.WS (by decide)
  have htab:=hregs Problem18IMPBoundaryBanks20261002.table (by decide)
  have hg:=hregs gauss.n (by decide)
  have hs:=hregs strideReg (by decide)
  have hin : Problem18IMPBoundaryBanks20261002.Input F
      (inputMatrix F σ).toLin' (inputVector F σ) Sn B ρ := by
    refine ⟨hρ,hg.trans hdim,hs.trans hstride,?_,?_,?_⟩
    · rw [htab];exact hafter
    · rw [htab];exact hfit
    · intro d hd i
      have hv : val F canonical gauss.WS ρ
          (ρ.vars Problem18IMPBoundaryBanks20261002.table+d*σ.vars sizeReg+i.val)=
          value F ρ (σ.vars tableReg) (σ.vars sizeReg) i.val d := by
        unfold val value
        congr 1
        congr 1
        rw [hws,htab,htable]
        ring
      rw [hv]
      have ho:=hI.orbits d (by rw [hend,hsteps];exact hd) i
      unfold Problem18VectorAnnihilator20261001.orbit
      rw [←Matrix.toLin'_pow,Matrix.toLin'_apply]
      exact ho
  obtain ⟨τ,ht,hslots,hdegree,hcoeff,hframe,hit,hot⟩:=
    Problem18IMPBoundaryBanks20261002.decide_run F hin
  refine ⟨τ,?_,hslots,hdegree,hcoeff,hit.trans hI.input_tape,hot.trans hI.output_tape⟩
  have hh:=hr.seq ht
  rw [hsteps] at hh
  simpa only [program,Nat.add_assoc] using hh

end Mathproof.Problem18IMPBoundaryOrbitSlots20261002
end

-- Module 937/1686: Mathproof.Meta.Problem18IMPBoundaryOrbitFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryOrbitFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryKrylov20261001
open Problem18IMPBoundaryDependence20261001 Problem18IMPBoundaryOrbitSlots20261002
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The same concrete native relation producer preserves the entire interval
between its banks and its later orbit rows. Callers can place their matrix,
first vector and other persistent buffers in that interval. The Run premise
is for the fixed program already supplied by `program_run`, not an oracle. -/
theorem program_memory_frame [DecidableEq K] {Sn B : Nat} {σ : Env}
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
    {τ : Env} {t : Nat} (hrun : Run B Problem18IMPBoundaryOrbitSlots20261002.program σ τ t)
    (s : Nat) (hs : s<Sn)
    (hlo : (σ.vars sizeReg+2)*maxLength (σ.vars sizeReg) ≤ s)
    (hhi : s<σ.vars Problem18IMPBoundaryBanks20261002.table+σ.vars sizeReg) :
    val F canonical gauss.WS τ s=val F canonical gauss.WS σ s := by
  obtain ⟨ρ,hr,hρ,hI,hend,hregs⟩:=orbit_slots_run F h hS
  have hws:=hregs gauss.WS (by decide)
  have htab:=hregs Problem18IMPBoundaryBanks20261002.table (by decide)
  have hg:=hregs gauss.n (by decide)
  have hstrideSaved:=hregs strideReg (by decide)
  have hin : Problem18IMPBoundaryBanks20261002.Input F
      (inputMatrix F σ).toLin' (inputVector F σ) Sn B ρ := by
    refine ⟨hρ,hg.trans hdim,hstrideSaved.trans hstride,?_,?_,?_⟩
    · rw [htab];exact hafter
    · rw [htab];exact hfit
    · intro d hd i
      have hv : val F canonical gauss.WS ρ
          (ρ.vars Problem18IMPBoundaryBanks20261002.table+d*σ.vars sizeReg+i.val)=
          value F ρ (σ.vars tableReg) (σ.vars sizeReg) i.val d := by
        unfold val value
        congr 1
        congr 1
        rw [hws,htab,htable]
        ring
      rw [hv]
      have ho:=hI.orbits d (by rw [hend,hsteps];exact hd) i
      unfold Problem18VectorAnnihilator20261001.orbit
      rw [←Matrix.toLin'_pow,Matrix.toLin'_apply]
      exact ho
  obtain ⟨ξ,ht,hslots,hdegree,hcoeff,hframe,hit,hot⟩:=
    Problem18IMPBoundaryBanks20261002.decide_run F hin
  have hsame : τ=ξ := by
    obtain ⟨k,hk,hkb⟩:=hrun.bigStep
    obtain ⟨l,hl,hlb⟩:=(hr.seq ht).bigStep
    exact (hkb.unique hlb).1
  rw [hsame,hframe s hs hlo]
  unfold val
  congr 1
  funext i
  change (ρ.arrs canonical.mem).getD (ρ.vars gauss.WS+s*F.e+i.val) 0=
    (σ.arrs canonical.mem).getD (σ.vars gauss.WS+s*F.e+i.val) 0
  rw [hws]
  apply hI.memory_prefix
  rw [htable]
  have hh:=Nat.mul_le_mul_right F.e (show s+1 ≤
    σ.vars Problem18IMPBoundaryBanks20261002.table+σ.vars sizeReg by omega)
  have hi:=i.isLt
  nlinarith

end Mathproof.Problem18IMPBoundaryOrbitFrame20261002
end

-- Module 939/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPRevCopy20261002
section
/-!
# Reversed row copies on the slot workspace

`rcopyLoop D S`: for `j < N`, `dst[j] := src[N-1-j]` with the copy macro (`copyLoop` with the
source read backwards).  Lead module (Claude), 2026-10-02.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPRevCopy20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def rcopyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (mcall r q M.copy (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)))
          (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))) (plus D (.var q.j)))
    (.assign q.j (plus (.var q.j) (.lit 1)))

def rcopyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (rcopyBody M q D S))

/-- Exact: `15 + (S.size+6) + (S.size+6) + (D.size+2) + costPoint` for the call, `4` for `j += 1`. -/
def rcopyStep (M : FieldMacros F r) (D S : Expr) : ℕ := 33 + D.size + 2 * S.size + M.costPoint

def rcopyCost (M : FieldMacros F r) (D S : Expr) (N : ℕ) : ℕ :=
  2 + (4 + rcopyStep M D S) * N + 4

/-- **The reversed row copy.** -/
theorem rcopy_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j) (D S : Expr) (hDp : VarsIn l D)
    (hSp : VarsIn l S) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    {dv sv Nv : ℕ} (hDv : D.evalB B σ = some dv) (hSv : S.evalB B σ = some sv)
    (hN : σ.vars q.N = Nv) (hdfit : dv + Nv ≤ Sn) (hsfit : sv + Nv ≤ Sn)
    (hds : dv + Nv ≤ sv ∨ sv + Nv ≤ dv) :
    ∃ τ, Run B (rcopyLoop M q D S) σ τ (rcopyCost M D S Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < Nv, val F r q.WS τ (dv + k) = val F r q.WS σ (sv + (Nv - 1 - k))) ∧
      (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧ τ.vars q.j = Nv ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hjS : q.j ∉ regNames r := hq.2 _ q.j_mem
  have hjW : q.j ≠ q.WS := fun h => hq.WS_ne_j h.symm
  have hjA : q.j ≠ r.aBase := (hq.reg_ok q.j_mem).2.1
  have hjB : q.j ≠ r.bBase := (hq.reg_ok q.j_mem).2.2.1
  have hNA : q.N ≠ r.aBase := (hq.reg_ok q.N_mem).2.1
  have hNB : Nv < B := by omega
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have toL : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) →
      ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx => h x (hl x hx).1 (hl x hx).2
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.j ≤ Nv ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧
    (∀ k < Nv, val F r q.WS τ (dv + k) =
      if k < τ.vars q.j then val F r q.WS σ (sv + (Nv - 1 - k)) else val F r q.WS σ (dv + k)) ∧
    (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar q.j 0) := by
    refine ⟨Slots.setVar F r hS hjS hjW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hxj; simp only [vars_setVar, if_neg hxj]
    · intro k _
      simp only [vars_setVar, if_true, Nat.not_lt_zero, if_false]
      exact val_setVar F r hjW σ 0 _
    · intro s _ _; exact val_setVar F r hjW σ 0 s
  have hNτ : ∀ τ, I τ → τ.vars q.N = Nv := fun τ hτ => by rw [hτ.2.2.1 q.N hNS hNj, hN]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hNτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (rcopyBody M q D S) τ τ' (rcopyStep M D S) ∧ I τ' ∧
        Nv - τ'.vars q.j < Nv - τ.vars q.j := by
    intro τ hτ hc
    have hN' := hNτ τ hτ
    obtain ⟨hSτ, hjle, hfix, hdst, hfr, harr, hinp, hout⟩ := hτ
    have hkN : τ.vars q.j < Nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hN']; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hN'] at hc; exact hc
    set j := τ.vars q.j with hjdef
    have hDτ : D.evalB B τ = some dv := by
      rw [evalB_congr_varsIn (toL τ hfix) D hDp]; exact hDv
    have hSτv : S.evalB B τ = some sv := by
      rw [evalB_congr_varsIn (toL τ hfix) S hSp]; exact hSv
    have eidx : (Expr.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)).evalB B τ =
        some (Nv - 1 - j) := by
      have e1 : (Expr.bin .sub (.var q.N) (.lit 1)).evalB B τ = some (Nv - 1) :=
        evalB_bin (by rw [← hN']; exact evalB_var (by rw [hN']; omega)) (evalB_lit (by omega))
          (by change Nv - 1 < B; omega)
      exact evalB_bin e1 (evalB_var (by omega)) (by change Nv - 1 - j < B; omega)
    have esrc : (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))).evalB B τ =
        some (sv + (Nv - 1 - j)) := by
      unfold plus; exact evalB_bin hSτv eidx (by change sv + (Nv - 1 - j) < B; omega)
    have hsrc : sv + (Nv - 1 - j) < dv ∨ dv + Nv ≤ sv + (Nv - 1 - j) := by
      rcases hds with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hne : dv + j ≠ sv + (Nv - 1 - j) := by rcases hsrc with h | h <;> omega
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.copy_spec hSτ
      (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)))
      (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))) (plus D (.var q.j))
      esrc esrc (evalB_plus_var hDτ rfl (by omega))
      ⟨hlA S hSp, ⟨hNA, trivial⟩, hjA⟩ ⟨hlA D hDp, hjA⟩ ⟨hlB D hDp, hjB⟩ (by omega) (by omega)
      (by omega) hne hne
    have hj1 : τ1.vars q.j = j := call_regs_all hc1 q.j hjS
    have hinc : (plus (.var q.j) (.lit 1)).evalB B τ1 = some (j + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hj1]; exact evalB_var (by rw [hj1]; omega)) (evalB_lit (by omega))
        (by change j + 1 < B; omega)
    refine ⟨τ1.setVar q.j (j + 1), ?_, ⟨Slots.setVar F r hc1.slots hjS hjW _, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono (le_of_eq ?_)
      have e1 : (plus S (Expr.bin .sub (Expr.bin .sub (Expr.var q.N) (Expr.lit 1))
          (Expr.var q.j))).size = S.size + 6 := rfl
      have e2 : (plus D (Expr.var q.j)).size = D.size + 2 := rfl
      have e3 : (plus (Expr.var q.j) (Expr.lit 1)).size = 3 := rfl
      rw [e1, e2, e3]; unfold rcopyStep; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxj
      simp only [vars_setVar, if_neg hxj]
      rw [call_regs_all hc1 x hx]; exact hfix x hx hxj
    · intro m hm
      rw [val_setVar F r hjW]
      simp only [vars_setVar, if_true]
      by_cases hmk : m = j
      · rw [hmk, if_pos (Nat.lt_succ_self _), hv1, hfr _ (by omega) hsrc]
      · rw [call_val hc1 (by omega) (by omega : dv + m ≠ dv + j), hdst m hm]
        by_cases hlt : m < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro s hs hout'
      have hsne : s ≠ dv + j := by rcases hout' with h | h <;> omega
      rw [val_setVar F r hjW, call_val hc1 hs hsne]
      exact hfr s hs hout'
    · intro a h1 h2
      simp only [arrs_setVar]; rw [hc1.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars q.j) (rcopyStep M D S)
    hdef hstep hI0
  have hNf := hNτ τf hIf
  obtain ⟨hSf, hjf, hfixf, hdstf, hfrf, harrf, hinpf, houtf⟩ := hIf
  have hjeq : τf.vars q.j = Nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hNf] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, hfrf, hfixf, hjeq, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := q.j) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.j) (Expr.var q.N)).size = 3 := rfl
    rw [e1, e2]; unfold rcopyCost; ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]

end Mathproof.Problem18ClaudeIMPRevCopy20261002
end

-- Module 940/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPAnnihilatorMarshal20261002
section
/-!
# The descending annihilator marshal

`annCom M q a` writes the `N` descending coefficients of the monic polynomial
`X^d + Σ_{j<d} c_j X^j` (source `c_j` at `src + j`) into the slots `out, …, out + N - 1`:
it zeroes the block, copies `c_j` to `out + (N - 1 - j)` for `j < d`, and stores the field one
(the canonical `[1, 0, …]`) at `out + (N - 1 - d)`.  `d`, `N` are run-time registers.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPAnnihilatorMarshal20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPBankLoad20261001
open Mathproof.Problem18ClaudeIMPRevCopy20261002
open Mathproof.Problem18IMPConcreteEliminationBounds20261001 (macroBudget concrete_costBound)

/-- Inputs `d N src out`; work registers `k ci`. -/
structure AMNames where
  d : String
  N : String
  src : String
  out : String
  k : String
  ci : String

def AMNames.list (a : AMNames) : List String := [a.d, a.N, a.src, a.out, a.k, a.ci]

structure AMNames.Valid (r : FieldNames) (q : RNames) (a : AMNames) : Prop where
  nodup : a.list.Nodup
  reg : ∀ x ∈ a.list, x ∉ regNames r
  notq : ∀ x ∈ a.list, x ∉ q.list

theorem AMNames.Valid.ne_of {r : FieldNames} {q : RNames} {a : AMNames} (h : a.Valid r q)
    {x y : String} (hxy : x = y → ¬ a.list.Nodup) : x ≠ y := fun e => hxy e h.1

/-- The zero-fill view (`bank := out`, `Lr := N`). -/
def aL (a : AMNames) : LNames := ⟨a.out, a.out, a.out, a.out, a.out, a.out, a.N, a.k, a.out,
  a.out, a.out, a.ci⟩

def dstE (a : AMNames) : Expr := plus (.var a.out) (.bin .sub (.var a.N) (.var a.d))
def oneSlotE (a : AMNames) : Expr :=
  plus (.var a.out) (.bin .sub (.bin .sub (.var a.N) (.lit 1)) (.var a.d))

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- **The marshal.** -/
def annCom (M : FieldMacros F r) (q : RNames) (a : AMNames) : Com :=
  .seq (fillCom r q (aL a))
  (.seq (.assign q.N (.var a.d))
  (.seq (rcopyLoop M q (dstE a) (.var a.src))
    (constLoadE r q a.ci (oneSlotE a) (.lit 1))))

def annCost (M : FieldMacros F r) (a : AMNames) (N d : ℕ) : ℕ :=
  fillCost F.e N + (2 + (rcopyCost M (dstE a) (.var a.src) d + constCostE (oneSlotE a) (.lit 1) F.e))

/-- **The descending monic marshal.** -/
theorem ann_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (a : AMNames)
    (ha : a.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {dv Nv sv ov : ℕ}
    (hd : σ.vars a.d = dv) (hN : σ.vars a.N = Nv) (hs : σ.vars a.src = sv)
    (ho : σ.vars a.out = ov) (hdN : dv < Nv) (hsS : sv + dv ≤ Sn) (hoS : ov + Nv ≤ Sn)
    (hdisj : sv + dv ≤ ov ∨ ov + Nv ≤ sv) :
    ∃ τ, Run B (annCom M q a) σ τ (annCost M a Nv dv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ i < Nv, val F r q.WS τ (ov + i) =
        if i = Nv - 1 - dv then (1 : K)
        else if Nv - 1 - i < dv then val F r q.WS σ (sv + (Nv - 1 - i)) else 0) ∧
      (∀ s < Sn, (s < ov ∨ ov + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ≠ a.k → x ≠ a.ci →
        τ.vars x = σ.vars x) ∧
      τ.vars q.N = dv ∧ τ.vars q.j = dv ∧
      τ.vars a.d = dv ∧ τ.vars a.N = Nv ∧ τ.vars a.src = sv ∧ τ.vars a.out = ov ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hp2 := F.prime.two_le
  have mem : ∀ x ∈ a.list, x ∉ regNames r ∧ x ∉ q.list := fun x hx => ⟨ha.reg x hx, ha.notq x hx⟩
  have hl6 : ∀ x ∈ a.list, x ≠ q.WS ∧ x ≠ q.j ∧ x ≠ q.N := fun x hx =>
    ⟨fun e => (mem x hx).2 (e ▸ q.WS_mem), fun e => (mem x hx).2 (e ▸ q.j_mem),
      fun e => (mem x hx).2 (e ▸ q.N_mem)⟩
  have kS : a.k ∉ regNames r := (mem _ (by simp [AMNames.list])).1
  have cS : a.ci ∉ regNames r := (mem _ (by simp [AMNames.list])).1
  have kq := hl6 a.k (by simp [AMNames.list])
  have cq := hl6 a.ci (by simp [AMNames.list])
  have dq := hl6 a.d (by simp [AMNames.list])
  have Nq := hl6 a.N (by simp [AMNames.list])
  have sq := hl6 a.src (by simp [AMNames.list])
  have oq := hl6 a.out (by simp [AMNames.list])
  have dS : a.d ∉ regNames r := (mem _ (by simp [AMNames.list])).1
  have NS : a.N ∉ regNames r := (mem _ (by simp [AMNames.list])).1
  have sS : a.src ∉ regNames r := (mem _ (by simp [AMNames.list])).1
  have oS : a.out ∉ regNames r := (mem _ (by simp [AMNames.list])).1
  have kc : a.k ≠ a.ci := ha.ne_of (by intro h; simp [AMNames.list, h])
  have ok : a.out ≠ a.k := ha.ne_of (by intro h; simp [AMNames.list, h])
  have oc : a.out ≠ a.ci := ha.ne_of (by intro h; simp [AMNames.list, h])
  have Nk : a.N ≠ a.k := ha.ne_of (by intro h; simp [AMNames.list, h])
  have Nc : a.N ≠ a.ci := ha.ne_of (by intro h; simp [AMNames.list, h])
  have dk : a.d ≠ a.k := ha.ne_of (by intro h; simp [AMNames.list, h])
  have dc : a.d ≠ a.ci := ha.ne_of (by intro h; simp [AMNames.list, h])
  have sk : a.src ≠ a.k := ha.ne_of (by intro h; simp [AMNames.list, h])
  have sc : a.src ≠ a.ci := ha.ne_of (by intro h; simp [AMNames.list, h])
  have NjS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have NW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have Nqj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have ciW : a.ci ≠ q.WS := cq.1
  -- 1: zero the block
  obtain ⟨τ1, hr1, hS1, hz1, hf1, hv1, ha1, hi1, ho1⟩ :=
    fill_run (F := F) q (aL a) kS kq.1 cS cq.1 kc ok oc Nk Nc hS (bb := ov) (Lv := Nv) ho hN hoS
  have v1 : ∀ y, y ≠ a.k → y ≠ a.ci → τ1.vars y = σ.vars y := hv1
  -- 2: q.N := d
  have ed : (Expr.var a.d).evalB B τ1 = some dv := by
    rw [← hd, ← v1 a.d dk dc]; exact evalB_var (by rw [v1 a.d dk dc, hd]; omega)
  set τ2 := τ1.setVar q.N dv with hτ2
  have hS2 : Slots F r q.WS Sn B τ2 := Slots.setVar F r hS1 NjS NW dv
  have v2 : ∀ y, y ≠ q.N → y ≠ a.k → y ≠ a.ci → τ2.vars y = σ.vars y := fun y h1 h2 h3 => by
    simp only [hτ2, vars_setVar, if_neg h1]; exact v1 y h2 h3
  have val2 : ∀ s, val F r q.WS τ2 s = val F r q.WS τ1 s := fun s => val_setVar F r NW τ1 dv s
  -- 3: the reversed copy
  have eo2 : (Expr.var a.out).evalB B τ2 = some ov := by
    rw [← ho, ← v2 a.out oq.2.2 ok oc]; exact evalB_var (by rw [v2 a.out oq.2.2 ok oc, ho]; omega)
  have eN2 : (Expr.var a.N).evalB B τ2 = some Nv := by
    rw [← hN, ← v2 a.N Nq.2.2 Nk Nc]; exact evalB_var (by rw [v2 a.N Nq.2.2 Nk Nc, hN]; omega)
  have ed2 : (Expr.var a.d).evalB B τ2 = some dv := by
    rw [← hd, ← v2 a.d dq.2.2 dk dc]; exact evalB_var (by rw [v2 a.d dq.2.2 dk dc, hd]; omega)
  have es2 : (Expr.var a.src).evalB B τ2 = some sv := by
    rw [← hs, ← v2 a.src sq.2.2 sk sc]; exact evalB_var (by rw [v2 a.src sq.2.2 sk sc, hs]; omega)
  have eD : (dstE a).evalB B τ2 = some (ov + (Nv - dv)) := by
    unfold dstE plus
    exact evalB_bin eo2 (evalB_bin eN2 ed2 (by change Nv - dv < B; omega))
      (by change ov + (Nv - dv) < B; omega)
  have hl : ∀ x ∈ [a.out, a.N, a.d, a.src], x ∉ regNames r ∧ x ≠ q.j := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨oS, oq.2.1⟩
    · exact ⟨NS, Nq.2.1⟩
    · exact ⟨dS, dq.2.1⟩
    · exact ⟨sS, sq.2.1⟩
  obtain ⟨τ3, hr3, hS3, hv3, hf3, hx3, hj3, ha3, hi3, ho3⟩ :=
    rcopy_run M q hq [a.out, a.N, a.d, a.src] hl (dstE a) (.var a.src)
      (by simp [VarsIn, dstE, plus]) (by simp [VarsIn]) hS2 eD es2 (Nv := dv) (by simp [hτ2, vars_setVar])
      (by omega) (by omega) (by rcases hdisj with h | h <;> [right; left] <;> omega)
  -- 4: the one
  have v3 : ∀ y, y ∉ regNames r → y ≠ q.j → y ≠ q.N → y ≠ a.k → y ≠ a.ci →
      τ3.vars y = σ.vars y := fun y h0 h1 h2 h3 h4 => by rw [hx3 y h0 h1]; exact v2 y h2 h3 h4
  have eo3 : (Expr.var a.out).evalB B τ3 = some ov := by
    rw [← ho, ← v3 a.out oS oq.2.1 oq.2.2 ok oc]
    exact evalB_var (by rw [v3 a.out oS oq.2.1 oq.2.2 ok oc, ho]; omega)
  have eN3 : (Expr.var a.N).evalB B τ3 = some Nv := by
    rw [← hN, ← v3 a.N NS Nq.2.1 Nq.2.2 Nk Nc]
    exact evalB_var (by rw [v3 a.N NS Nq.2.1 Nq.2.2 Nk Nc, hN]; omega)
  have ed3 : (Expr.var a.d).evalB B τ3 = some dv := by
    rw [← hd, ← v3 a.d dS dq.2.1 dq.2.2 dk dc]
    exact evalB_var (by rw [v3 a.d dS dq.2.1 dq.2.2 dk dc, hd]; omega)
  have eO : (oneSlotE a).evalB B τ3 = some (ov + (Nv - 1 - dv)) := by
    unfold oneSlotE plus
    exact evalB_bin eo3 (evalB_bin (evalB_bin eN3 (evalB_lit (by omega))
      (by change Nv - 1 < B; omega)) ed3 (by change Nv - 1 - dv < B; omega))
      (by change ov + (Nv - 1 - dv) < B; omega)
  have hl' : ∀ x ∈ [a.out, a.N, a.d], x ≠ a.ci := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact oc
    · exact Nc
    · exact dc
  obtain ⟨τ4, hr4, hS4, hv4, hf4, hx4, ha4, hi4, ho4⟩ :=
    constE_run (F := F) q a.ci cS ciW [a.out, a.N, a.d] hl' (oneSlotE a)
      (by simp [VarsIn, oneSlotE, plus]) hS3 eO (by omega) (.lit 1) [] (by simp) trivial
      (evalB_lit (by omega)) (by omega)
  refine ⟨τ4, ?_, hS4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : Run B (.assign q.N (.var a.d)) τ1 τ2 2 := Run.assign ed
    exact (hr1.seq (h2.seq (hr3.seq hr4))).mono (le_of_eq (by unfold annCost; omega))
  · intro i hi
    by_cases h1 : i = Nv - 1 - dv
    · rw [if_pos h1, h1, hv4, Nat.cast_one]
    · rw [if_neg h1, hf4 _ (by omega) (by omega)]
      by_cases h2 : Nv - 1 - i < dv
      · rw [if_pos h2]
        have := hv3 (i - (Nv - dv)) (by omega)
        rw [show ov + (Nv - dv) + (i - (Nv - dv)) = ov + i by omega,
          show dv - 1 - (i - (Nv - dv)) = Nv - 1 - i by omega] at this
        rw [this, val2, hf1 _ (by omega) (by rcases hdisj with h | h <;> [left; right] <;> omega)]
      · rw [if_neg h2, hf3 _ (by omega) (Or.inl (by omega)), val2]
        exact hz1 i hi
  · intro s hs h
    rw [hf4 s hs (by omega), hf3 s hs (by omega), val2, hf1 s hs h]
  · intro x h0 h1 h2 h3 h4
    rw [hx4 x h4]; exact v3 x h0 h1 h2 h3 h4
  · rw [hx4 q.N (fun e => cq.2.2 e.symm), hx3 q.N NjS Nqj]; simp [hτ2, vars_setVar]
  · rw [hx4 q.j (fun e => cq.2.1 e.symm), hj3]
  · rw [hx4 _ dc, v3 a.d dS dq.2.1 dq.2.2 dk dc, hd]
  · rw [hx4 _ Nc, v3 a.N NS Nq.2.1 Nq.2.2 Nk Nc, hN]
  · rw [hx4 _ sc, v3 a.src sS sq.2.1 sq.2.2 sk sc, hs]
  · rw [hx4 _ oc, v3 a.out oS oq.2.1 oq.2.2 ok oc, ho]
  · intro arr h1 h2
    rw [ha4 arr h1, ha3 arr h1 h2, hτ2, arrs_setVar, ha1 arr h1]
  · rw [hi4, hi3, hτ2, inp_setVar, hi1]
  · rw [ho4, ho3, hτ2, out_setVar, ho1]

/-! ### Cost bound on the concrete package -/

section Concrete
variable (F : FieldPresentation K)

/-- **The marshal is linear in `N`.** -/
theorem annCost_le (a : AMNames) (N d : ℕ) (hdN : d < N) :
    annCost (fieldMacros F) a N d ≤ 300 * macroBudget F * (N + 1) := by
  have hb := concrete_costBound F
  have hW := hb.one
  have hcp := hb.point
  have he : F.e + 1 ≤ macroBudget F := by unfold macroBudget; omega
  unfold annCost fillCost fillStep rcopyCost rcopyStep constCostE
  simp only [dstE, oneSlotE, plus, Expr.size]
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨cp, hcpd⟩ : ∃ cp, (fieldMacros F).costPoint = cp := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e, F.e = e := ⟨_, rfl⟩
  rw [hWd] at hW; rw [hWd, hcpd] at hcp; rw [hWd, hed] at he
  rw [hWd, hcpd, hed]
  have h1 : (4 + (19 * e + 19)) * N ≤ (23 * W) * N := Nat.mul_le_mul_right _ (by omega)
  have h2 : (4 + (33 + (1 + (1 + 1 + 1) + 1) + 2 * 1 + cp)) * d ≤ (46 * W) * N :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (4 + (1 + (1 + 1 + 1 + 1 + 1) + 1 + 12)) * e ≤ 23 * W := by omega
  have r1 : (23 * W) * N = 23 * (W * N) := by ring
  have r2 : (46 * W) * N = 46 * (W * N) := by ring
  have r3 : 300 * W * (N + 1) = 300 * (W * N) + 300 * W := by ring
  rw [r3]
  omega

/-! ### Canonical instance -/

/-- The frozen register names. -/
def aw : AMNames :=
  ⟨"P18.annih.d", "P18.annih.N", "P18.annih.src", "P18.annih.out", "P18.annih.k", "P18.annih.ci"⟩

theorem aw_nodup : aw.list.Nodup := by decide

theorem aw_reg : ∀ x ∈ aw.list, x ∉ regNames canonical := by decide

theorem aw_valid (q : RNames) (hnot : ∀ x ∈ aw.list, x ∉ q.list) : aw.Valid canonical q :=
  ⟨aw_nodup, aw_reg, hnot⟩

/-- **The marshal on the concrete macros, with the frozen names.** -/
theorem ann_run_canonical (q : RNames) (hq : q.Valid canonical)
    (hnot : ∀ x ∈ aw.list, x ∉ q.list) {B Sn : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) {dv Nv sv ov : ℕ}
    (hd : σ.vars aw.d = dv) (hN : σ.vars aw.N = Nv) (hs : σ.vars aw.src = sv)
    (ho : σ.vars aw.out = ov) (hdN : dv < Nv) (hsS : sv + dv ≤ Sn) (hoS : ov + Nv ≤ Sn)
    (hdisj : sv + dv ≤ ov ∨ ov + Nv ≤ sv) :
    ∃ τ, Run B (annCom (fieldMacros F) q aw) σ τ (300 * macroBudget F * (Nv + 1)) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ i < Nv, val F canonical q.WS τ (ov + i) =
        if i = Nv - 1 - dv then (1 : K)
        else if Nv - 1 - i < dv then val F canonical q.WS σ (sv + (Nv - 1 - i)) else 0) ∧
      (∀ s < Sn, (s < ov ∨ ov + Nv ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → x ≠ q.N → x ≠ aw.k → x ≠ aw.ci →
        τ.vars x = σ.vars x) ∧
      τ.vars q.N = dv ∧ τ.vars q.j = dv ∧
      τ.vars aw.d = dv ∧ τ.vars aw.N = Nv ∧ τ.vars aw.src = sv ∧ τ.vars aw.out = ov ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, rest⟩ := ann_run (fieldMacros F) q hq aw (aw_valid q hnot) hS hd hN hs ho hdN
    hsS hoS hdisj
  exact ⟨τ, hr.mono (annCost_le F aw Nv dv hdN), rest⟩

end Concrete

end Mathproof.Problem18ClaudeIMPAnnihilatorMarshal20261002
end

-- Module 943/1686: Mathproof.Meta.Problem18IMPPolynomialCancel20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialCancel20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldPower20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001

/-- Compute the leading inverse and cancellation factor, then update the
aligned coefficient suffix. The program has no field or semantic parameters. -/
def program (q : RNames) (D S : Expr) : Com :=
  .seq (mcall canonical q (invRoutine canonical) S S (.lit 1))
    (.seq (mcall canonical q (mulCore canonical canonical.mem) D (.lit 1) (.lit 2))
      (Problem18IMPPolynomialShift20261001.program q D S))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def budget (D S : Expr) (n : Nat) : Nat :=
  40+D.size+2*S.size+
    1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)+10000*(F.e+1)^2+
    Problem18IMPPolynomialShift20261001.budget F D S n

/-- An actual Euclidean cancellation step: the multiplier is computed from
the two stored leading coefficients, rather than supplied to the algorithm. -/
theorem cancel_run (q : RNames) (hq : q.Valid canonical) (D S : Expr)
    (hDp : VarsIn q.fixed D) (hSp : VarsIn q.fixed S)
    {B Sn dp sp np nq shift : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hD : D.evalB B σ = some (dp+shift)) (hSrc : S.evalB B σ = some sp)
    (hN : σ.vars q.N = nq) (hfit : dp+np ≤ Sn) (hsfit : sp+nq ≤ Sn)
    (hd5 : 5 ≤ dp) (hs5 : 5 ≤ sp) (hshift : shift+nq ≤ np) (hnq : 0 < nq)
    (hsep : dp+np ≤ sp ∨ sp+nq ≤ dp)
    (p r : Nat → K)
    (hp : ∀ i < np, val F canonical q.WS σ (dp+i) = p i)
    (hr : ∀ i < nq, val F canonical q.WS σ (sp+i) = r i) :
    ∃ τ, Run B (program q D S) σ τ (budget F D S nq) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ i < np, val F canonical q.WS τ (dp+i) =
        p i - (if shift ≤ i ∧ i-shift < nq then (p shift / r 0)*r (i-shift) else 0)) ∧
      (∀ i < nq, val F canonical q.WS τ (sp+i) = r i) ∧
      (r 0 ≠ 0 → val F canonical q.WS τ (dp+shift) = 0) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have h1 : 1 < Sn := by omega
  have h2 : 2 < Sn := by omega
  have hb := hS.slots_word
  have hSA : NoVar canonical.aBase S := noVar_of_varsIn
    (fun hx => hq.not_aBase (q.fixed_sub _ hx)) S hSp
  obtain ⟨σ1,hi,hinv,hc1⟩ := slot_call F canonical ((fieldMacros F).inv_spec) hS S S (.lit 1)
    hSrc hSrc (evalB_lit (by omega)) hSA trivial trivial
    (by omega) (by omega) h1 (by omega) (by omega)
  have regs1 := call_regs hq hc1
  have fixed1 : ∀ x ∈ q.fixed, σ1.vars x = σ.vars x :=
    fun x hx => regs1 x (q.fixed_sub x hx)
  have hD1 : D.evalB B σ1 = some (dp+shift) := by
    rw [evalB_congr_varsIn fixed1 D hDp]; exact hD
  obtain ⟨σ2,hm,hmul,hc2⟩ := slot_call F canonical ((fieldMacros F).mul_spec) hc1.slots D (.lit 1) (.lit 2)
    hD1 (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    (by omega) h1 h2 (by omega) (by decide)
  have regs2 := call_regs hq hc2
  have fixed2 : ∀ x ∈ q.fixed, σ2.vars x = σ.vars x :=
    fun x hx => (regs2 x (q.fixed_sub x hx)).trans (fixed1 x hx)
  have hD2 : D.evalB B σ2 = some (dp+shift) := by
    rw [evalB_congr_varsIn fixed2 D hDp]; exact hD
  have hSrc2 : S.evalB B σ2 = some sp := by
    rw [evalB_congr_varsIn fixed2 S hSp]; exact hSrc
  have hN2 : σ2.vars q.N = nq := by
    rw [fixed2 q.N (by simp [RNames.fixed]),hN]
  have mem2 (t : Nat) (ht : t < Sn) (ht5 : 5 ≤ t) :
      val F canonical q.WS σ2 t = val F canonical q.WS σ t :=
    (call_val hc2 ht (by omega)).trans (call_val hc1 ht (by omega))
  have hp2 : ∀ i < np, val F canonical q.WS σ2 (dp+i) = p i := by
    intro i hi; rw [mem2 _ (by omega) (by omega),hp i hi]
  have hr2 : ∀ i < nq, val F canonical q.WS σ2 (sp+i) = r i := by
    intro i hi; rw [mem2 _ (by omega) (by omega),hr i hi]
  have hv : val F canonical q.WS σ2 2 = p shift / r 0 := by
    rw [hmul,hinv,call_val hc1 (by omega) (by omega),hp shift (by omega)]
    have h := hr 0 hnq
    simp only [Nat.add_zero] at h
    rw [h,div_eq_mul_inv]
  obtain ⟨τ,hs,ht,hpout,hrout,hvars,hin,hout⟩ :=
    Problem18IMPPolynomialShift20261001.shifted_subtract_run F q hq D S hDp hSp
      hc2.slots hD2 hSrc2 hN2 hfit hsfit hd5 hs5 hshift hsep p r (p shift/r 0) hp2 hr2 hv
  refine ⟨τ,?_,ht,hpout,hrout,?_,?_,hin.trans (hc2.inp.trans hc1.inp),hout.trans (hc2.out.trans hc1.out)⟩
  · exact (hi.seq (hm.seq hs)).mono (by
      change (15+S.size+S.size+1+1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)) +
        (15+D.size+1+1+10000*(F.e+1)^2+Problem18IMPPolynomialShift20261001.budget F D S nq) ≤ _
      unfold budget
      omega)
  · intro hne
    rw [hpout shift (by omega),if_pos (by omega),Nat.sub_self]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (p shift) hne).symm
  · intro x hx hxj
    exact (hvars x hx hxj).trans ((call_regs_all hc2 x hx).trans (call_regs_all hc1 x hx))

end Mathproof.Problem18IMPPolynomialCancel20261001
end

-- Module 944/1686: Mathproof.Meta.Problem18IMPPolynomialCancelFrame20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialCancelFrame20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18IMPPolynomialCancel20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Any run of the literal cancellation program preserves every slot outside
the updated interval and the four declared scalar temporaries. In particular,
slot zero and the divisor's padded zero prefix are preserved. -/
theorem program_frame (q : RNames) (hq : q.Valid canonical) (D S : Expr)
    (hDp : VarsIn q.fixed D) (hSp : VarsIn q.fixed S)
    {B Sn dp sp n cost : Nat} {σ τ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hD : D.evalB B σ = some dp) (hSrc : S.evalB B σ = some sp)
    (hN : σ.vars q.N = n) (hfit : dp+n ≤ Sn) (hsfit : sp+n ≤ Sn)
    (hd5 : 5 ≤ dp) (hs5 : 5 ≤ sp) (hn : 0 < n)
    (hsep : dp+n ≤ sp ∨ sp+n ≤ dp)
    (hrun : Run B (program q D S) σ τ cost) :
    ∀ t < Sn, (t < dp ∨ dp+n ≤ t) → t ≠ 1 → t ≠ 2 → t ≠ 3 → t ≠ 4 →
      val F canonical q.WS τ t = val F canonical q.WS σ t := by
  have hb := hS.slots_word
  have hSA : NoVar canonical.aBase S := noVar_of_varsIn
    (fun hx => hq.not_aBase (q.fixed_sub _ hx)) S hSp
  obtain ⟨σ1,hi,_,hc1⟩ := slot_call F canonical ((fieldMacros F).inv_spec) hS S S (.lit 1)
    hSrc hSrc (evalB_lit (by omega)) hSA trivial trivial
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have regs1 := call_regs hq hc1
  have fixed1 : ∀ x ∈ q.fixed, σ1.vars x = σ.vars x :=
    fun x hx => regs1 x (q.fixed_sub x hx)
  have hD1 : D.evalB B σ1 = some dp := by
    rw [evalB_congr_varsIn fixed1 D hDp]; exact hD
  obtain ⟨σ2,hm,_,hc2⟩ := slot_call F canonical ((fieldMacros F).mul_spec) hc1.slots D (.lit 1) (.lit 2)
    hD1 (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have regs2 := call_regs hq hc2
  have fixed2 : ∀ x ∈ q.fixed, σ2.vars x = σ.vars x :=
    fun x hx => (regs2 x (q.fixed_sub x hx)).trans (fixed1 x hx)
  have hD2 : D.evalB B σ2 = some dp := by
    rw [evalB_congr_varsIn fixed2 D hDp]; exact hD
  have hSrc2 : S.evalB B σ2 = some sp := by
    rw [evalB_congr_varsIn fixed2 S hSp]; exact hSrc
  have hN2 : σ2.vars q.N = n := by
    rw [fixed2 q.N (by simp [RNames.fixed]),hN]
  obtain ⟨ξ,hs,_,_,hframe,_,_,_,_,_⟩ :=
    axpy_run (fieldMacros F) q hq D S hDp hSp hc2.slots hD2 hSrc2 hN2 hfit hsfit hd5 hs5 hsep
  have hex : Run B (program q D S) σ ξ
      ((15+S.size+S.size+1+(fieldMacros F).costInv)+
        ((15+D.size+1+1+(fieldMacros F).costMul)+axpyCost (fieldMacros F) D S n)) := by
    have inv_code : (fieldMacros F).inv = Problem18IMPFieldPower20261001.invRoutine canonical := rfl
    have mul_code : (fieldMacros F).mul = Problem18IMPFieldMultiplication20261001.mulCore canonical canonical.mem := rfl
    simpa only [program,Problem18IMPPolynomialShift20261001.program_eq F,Expr.size,mcall,inv_code,mul_code] using hi.seq (hm.seq hs)
  obtain ⟨k1,_,h1⟩ := hrun.bigStep
  obtain ⟨k2,_,h2⟩ := hex.bigStep
  have he : τ = ξ := (BigStep.unique h1 h2).1
  subst τ
  intro t ht hout ht1 ht2 ht3 ht4
  exact (hframe t ht hout ht3 ht4).trans ((call_val hc2 ht ht2).trans (call_val hc1 ht ht1))

end Mathproof.Problem18IMPPolynomialCancelFrame20261001
end

-- Module 945/1686: Mathproof.Meta.Problem18PolynomialDivisionState20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PolynomialDivisionState20261001
open Polynomial
variable {K : Type*} [Field K]
noncomputable section

/-- The exact coefficient-ratio cancellation used by the slot program. -/
def cancel (p q : K[X]) : K[X] :=
  p - C (p.leadingCoeff/q.leadingCoeff)*q*X^(p.natDegree-q.natDegree)

theorem cancel_normalized (p q : K[X]) :
    cancel p q = p - (q*C q.leadingCoeff⁻¹)*
      (C p.leadingCoeff*X^(p.natDegree-q.natDegree)) := by
  unfold cancel
  rw [div_eq_mul_inv,map_mul]
  ring

theorem cancel_degree_lt (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : q.natDegree ≤ p.natDegree) : (cancel p q).degree < p.degree := by
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hqn : (q*C q.leadingCoeff⁻¹).natDegree = q.natDegree :=
    natDegree_mul_C (inv_ne_zero hlc)
  have hqd : (q*C q.leadingCoeff⁻¹).degree ≤ p.degree := by
    rw [degree_mul_C (inv_ne_zero hlc),degree_eq_natDegree hp,degree_eq_natDegree hq]
    exact_mod_cast hd
  have hh := div_wf_lemma ⟨hqd,hp⟩ (monic_mul_leadingCoeff_inv hq)
  rw [hqn] at hh
  simpa only [cancel_normalized] using hh

theorem cancel_mod (p q : K[X]) : cancel p q % q = p % q := by
  apply Polynomial.mod_eq_of_dvd_sub
  refine ⟨-(C (p.leadingCoeff/q.leadingCoeff)*X^(p.natDegree-q.natDegree)),?_⟩
  unfold cancel
  ring

/-- Exact descending coefficient update implemented by the shifted slot
subtraction. The prefix and low-degree tail are unchanged. -/
theorem cancel_descending_coeff (p q : K[X]) (n i : Nat)
    (hp : p.natDegree < n) (hd : q.natDegree ≤ p.natDegree) (hi : i < n) :
    (cancel p q).coeff (n-1-i) = p.coeff (n-1-i) -
      (if n-1-p.natDegree ≤ i ∧ i-(n-1-p.natDegree) < q.natDegree+1 then
        (p.leadingCoeff/q.leadingCoeff)*q.coeff (q.natDegree-(i-(n-1-p.natDegree)))
      else 0) := by
  rw [cancel,coeff_sub,coeff_mul_X_pow']
  by_cases hh : n-1-p.natDegree ≤ i ∧ i-(n-1-p.natDegree) < q.natDegree+1
  · have ht : p.natDegree-q.natDegree ≤ n-1-i := by omega
    rw [if_pos hh,if_pos ht,coeff_C_mul]
    have he : n-1-i-(p.natDegree-q.natDegree) = q.natDegree-(i-(n-1-p.natDegree)) := by omega
    rw [he]
  · rw [if_neg hh]
    by_cases ht : p.natDegree-q.natDegree ≤ n-1-i
    · rw [if_pos ht,coeff_C_mul]
      have hz : q.natDegree < n-1-i-(p.natDegree-q.natDegree) := by omega
      rw [coeff_eq_zero_of_natDegree_lt hz,mul_zero]
    · rw [if_neg ht]

/-- Bounded Euclidean remainder state, with the same stop/cancellation cases
as the forthcoming IMP controller. This definition is semantic, not a machine oracle. -/
def remainder : Nat → K[X] → K[X] → K[X]
  | 0,p,_ => p
  | fuel+1,p,q => by
      classical
      exact if p = 0 ∨ q = 0 ∨ p.natDegree < q.natDegree then p
      else remainder fuel (cancel p q) q

end
end Mathproof.Problem18PolynomialDivisionState20261001
end

-- Module 946/1686: Mathproof.Meta.Problem18IMPPolynomialCancelBridge20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPolynomialCancelBridge20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialCancel20261001 Problem18PolynomialDivisionState20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The actual coefficient-buffer program performs one Euclidean polynomial
cancellation, decreases degree and preserves the exact mathematical remainder. -/
theorem descending_run (q : RNames) (hq : q.Valid canonical) (D S : Expr)
    (hDp : VarsIn q.fixed D) (hSp : VarsIn q.fixed S)
    {B Sn dp sp N : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (P Q : K[X]) (hp0 : P ≠ 0) (hq0 : Q ≠ 0)
    (hpN : P.natDegree < N) (hdeg : Q.natDegree ≤ P.natDegree)
    (hD : D.evalB B σ = some (dp+(N-1-P.natDegree)))
    (hSrc : S.evalB B σ = some sp) (hN : σ.vars q.N = Q.natDegree+1)
    (hfit : dp+N ≤ Sn) (hsfit : sp+(Q.natDegree+1) ≤ Sn)
    (hd5 : 5 ≤ dp) (hs5 : 5 ≤ sp)
    (hsep : dp+N ≤ sp ∨ sp+(Q.natDegree+1) ≤ dp)
    (hp : ∀ i < N, val F canonical q.WS σ (dp+i) = P.coeff (N-1-i))
    (hr : ∀ i < Q.natDegree+1, val F canonical q.WS σ (sp+i) = Q.coeff (Q.natDegree-i)) :
    ∃ τ, Run B (program q D S) σ τ (budget F D S (Q.natDegree+1)) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ i < N, val F canonical q.WS τ (dp+i) = (cancel P Q).coeff (N-1-i)) ∧
      (∀ i < Q.natDegree+1, val F canonical q.WS τ (sp+i) = Q.coeff (Q.natDegree-i)) ∧
      (cancel P Q).degree < P.degree ∧ cancel P Q % Q = P % Q ∧
      (∀ t < Sn, (t < dp ∨ dp+N ≤ t) → t ≠ 1 → t ≠ 2 → t ≠ 3 → t ≠ 4 →
        val F canonical q.WS τ t = val F canonical q.WS σ t) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hshift : (N-1-P.natDegree)+(Q.natDegree+1) ≤ N := by omega
  obtain ⟨τ,ht,hs,hpout,hrout,_,hvars,hi,ho⟩ := cancel_run F q hq D S hDp hSp hS
    hD hSrc hN hfit hsfit hd5 hs5 hshift (by omega) hsep
    (fun i => P.coeff (N-1-i)) (fun i => Q.coeff (Q.natDegree-i)) hp hr
  refine ⟨τ,ht,hs,?_,hrout,cancel_degree_lt P Q hp0 hq0 hdeg,cancel_mod P Q,?_,hvars,hi,ho⟩
  · intro i hiN
    rw [cancel_descending_coeff P Q N i hpN hdeg hiN]
    have he : N-1-(N-1-P.natDegree) = P.natDegree := by omega
    simpa only [he,Nat.sub_zero,leadingCoeff] using hpout i hiN
  · intro t htt hside ht1 ht2 ht3 ht4
    exact Problem18IMPPolynomialCancelFrame20261001.program_frame F q hq D S hDp hSp hS
      hD hSrc hN (by omega) hsfit (by omega) hs5 (by omega)
      (by rcases hsep with h|h <;> omega) ht t htt (by omega) ht1 ht2 ht3 ht4

end Mathproof.Problem18IMPPolynomialCancelBridge20261001
end

-- Module 947/1686: Mathproof.Meta.Problem18IMPPolynomialRemainder20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialRemainder20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialShift20261001

/-- P occupies slots5+N ..5+2N, Q slots5+2N ..5+3N,
in descending order. q.n is the immutable capacity. -/
def dst (q : RNames) : Expr := plus (plus (.lit 5) (.var q.n)) (.var q.pv)
def src (q : RNames) : Expr := plus (plus (plus (.lit 5) (.var q.n)) (.var q.n)) (.var q.w)

def cancelBranch (q : RNames) : Com :=
  .seq (.assign q.N (.sub (.var q.n) (.var q.w)))
    (.seq (Problem18IMPPolynomialCancel20261001.program q (dst q) (src q))
      (.assign q.N (.var q.n)))

/-- Every iteration scans P, conditionally cancels its leading term, and
increments the bounded iteration counter. Terminal remainders are retained. -/
def body (q : RNames) : Com :=
  .seq (leadingProgram q)
    (.seq (.ite (.eq (.var q.f) (.lit 1))
      (.ite (.lt (.var q.pv) (plus (.var q.w) (.lit 1))) (cancelBranch q) .skip) .skip)
      (.assign q.c (plus (.var q.c) (.lit 1))))

def setup (q : RNames) : Com :=
  .seq (.assign q.N (.var q.n))
    (.seq (.assign q.u (.lit 1))
      (.seq (leadingProgram q)
        (.seq (.assign q.w (.var q.pv))
          (.seq (.assign q.u (.lit 0)) (.assign q.c (.lit 0))))))

/-- Literal total bounded-loop structure. If Q is zero the unchanged P is
already its remainder; otherwise exactly N bounded iterations suffice. -/
def program (q : RNames) : Com :=
  .seq (setup q)
    (.ite (.eq (.var q.f) (.lit 1))
      (.while (.lt (.var q.c) (.var q.n)) (body q)) .skip)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The polynomial/state invariant carried by the concrete loop. -/
structure Stored (q : RNames) (Sn B N : Nat) (P Q : K[X]) (σ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B σ
  capacity : σ.vars q.n = N
  width : σ.vars q.N = N
  row : σ.vars q.u = 0
  divisorIndex : σ.vars q.w = N-1-Q.natDegree
  zero : val F canonical q.WS σ 0 = 0
  first : ∀ i < N, val F canonical q.WS σ (5+N+i) = P.coeff (N-1-i)
  second : ∀ i < N, val F canonical q.WS σ (5+N+N+i) = Q.coeff (N-1-i)
  fit : 5+N+N+N ≤ Sn
  firstCapacity : P = 0 ∨ P.natDegree < N
  secondCapacity : Q.natDegree < N
  divisorNonzero : Q ≠ 0

/-- Exact source and destination arithmetic is smaller than its allocated
coefficient workspace. -/
theorem address_eval (q : RNames) {B Sn N ip iq : Nat} {σ : Env}
    (hN : σ.vars q.n = N) (hip : σ.vars q.pv = ip) (hiq : σ.vars q.w = iq)
    (hp : ip < N) (hq : iq < N) (hfit : 5+N+N+N ≤ Sn) (hw : Sn < B) :
    (dst q).evalB B σ = some (5+N+ip) ∧ (src q).evalB B σ = some (5+N+N+iq) := by
  have en : (Expr.var q.n).evalB B σ = some N := by
    simpa only [hN] using (evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [hN];omega))
  have ep : (Expr.var q.pv).evalB B σ = some ip := by
    simpa only [hip] using (evalB_var (B:=B) (σ:=σ) (x:=q.pv) (by rw [hip];omega))
  have eq : (Expr.var q.w).evalB B σ = some iq := by
    simpa only [hiq] using (evalB_var (B:=B) (σ:=σ) (x:=q.w) (by rw [hiq];omega))
  have e5 : (Expr.lit 5).evalB B σ = some 5 := evalB_lit (by omega)
  have e1 := evalB_bin (op:=Bop.add) e5 en (by change 5+N < B;omega)
  have e2 := evalB_bin (op:=Bop.add) e1 en (by change 5+N+N < B;omega)
  exact ⟨evalB_bin (op:=Bop.add) e1 ep (by change 5+N+ip < B;omega),
    evalB_bin (op:=Bop.add) e2 eq (by change 5+N+N+iq < B;omega)⟩

/-- The literal width adjustment/cancellation/restoration block realizes a
polynomial cancellation while restoring the full-capacity loop invariant. -/
theorem cancelBranch_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hp0 : P ≠ 0) (hd : Q.natDegree ≤ P.natDegree)
    (hpv : σ.vars q.pv = N-1-P.natDegree) :
    ∃ τ, Run B (cancelBranch q) σ τ
        (Problem18IMPPolynomialCancel20261001.budget F (dst q) (src q) (Q.natDegree+1)+6) ∧
      Stored F q Sn B N (Problem18PolynomialDivisionState20261001.cancel P Q) Q τ ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hPN : P.natDegree < N := h.firstCapacity.resolve_left hp0
  have hQN := h.secondCapacity
  have hSB := h.slots.slots_word
  have hNB : N < B := by have := h.fit;omega
  have nq : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nW : q.N ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have nn : q.n ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have np : q.pv ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have nw : q.w ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have nu : q.u ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have nJ : q.N ≠ q.j := hq.ne_of (by intro he;simp [RNames.list,he])
  have width : N-(N-1-Q.natDegree) = Q.natDegree+1 := by omega
  let σ1 := σ.setVar q.N (Q.natDegree+1)
  have hS1 : Slots F canonical q.WS Sn B σ1 := Slots.setVar F canonical h.slots nq nW _
  have hv1 (t : Nat) : val F canonical q.WS σ1 t = val F canonical q.WS σ t :=
    val_setVar F canonical nW σ _ t
  have hn1 : σ1.vars q.n = N := by simp only [σ1,vars_setVar,if_neg nn,h.capacity]
  have hp1 : σ1.vars q.pv = N-1-P.natDegree := by simp only [σ1,vars_setVar,if_neg np,hpv]
  have hw1 : σ1.vars q.w = N-1-Q.natDegree := by simp only [σ1,vars_setVar,if_neg nw,h.divisorIndex]
  have hu1 : σ1.vars q.u = 0 := by simp only [σ1,vars_setVar,if_neg nu,h.row]
  have hN1 : σ1.vars q.N = Q.natDegree+1 := by simp [σ1]
  have hprep : Run B (.assign q.N (.sub (.var q.n) (.var q.w))) σ σ1 4 := by
    apply Run.assign
    have en : (Expr.var q.n).evalB B σ = some N := by
      simpa only [h.capacity] using (evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [h.capacity];exact hNB))
    have ew : (Expr.var q.w).evalB B σ = some (N-1-Q.natDegree) := by
      simpa only [h.divisorIndex] using (evalB_var (B:=B) (σ:=σ) (x:=q.w) (by rw [h.divisorIndex];omega))
    simpa only [Bop.apply,width] using (evalB_bin (op:=Bop.sub) en ew (by change N-(N-1-Q.natDegree) < B;omega))
  have haddr := address_eval q hn1 hp1 hw1 (by omega) (by omega) h.fit hSB
  have hdv : VarsIn q.fixed (dst q) := by simp [dst,plus,VarsIn,RNames.fixed]
  have hsv : VarsIn q.fixed (src q) := by simp [src,plus,VarsIn,RNames.fixed]
  have hfirst : ∀ i < N, val F canonical q.WS σ1 (5+N+i) = P.coeff (N-1-i) := by
    intro i hi;rw [hv1];exact h.first i hi
  have hsecond : ∀ i < Q.natDegree+1,
      val F canonical q.WS σ1 (5+N+N+(N-1-Q.natDegree)+i) = Q.coeff (Q.natDegree-i) := by
    intro i hi
    rw [hv1]
    have he : 5+N+N+(N-1-Q.natDegree)+i = 5+N+N+((N-1-Q.natDegree)+i) := by omega
    rw [he,h.second _ (by omega)]
    congr 1
    omega
  obtain ⟨ξ,hrun,hs,hP,hQ,hdrop,hmod,hmem,hvars,hin,hout⟩ :=
    Problem18IMPPolynomialCancelBridge20261001.descending_run F q hq (dst q) (src q) hdv hsv hS1
      P Q hp0 h.divisorNonzero hPN hd haddr.1 haddr.2 hN1 (by have := h.fit;omega)
      (by have := h.fit;omega) (by omega) (by omega) (Or.inl (by omega)) hfirst hsecond
  have reg (x : String) (hx : x ∈ q.list) (hxj : x ≠ q.j) : ξ.vars x = σ1.vars x :=
    hvars x (hq.2 x hx) hxj
  have hξn : ξ.vars q.n = N := (reg _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hn1
  have hrst : Run B (.assign q.N (.var q.n)) ξ (ξ.setVar q.N N) 2 := by
    apply Run.assign
    simpa only [hξn] using (evalB_var (B:=B) (σ:=ξ) (x:=q.n) (by rw [hξn];exact hNB))
  let τ := ξ.setVar q.N N
  have hτval (t : Nat) : val F canonical q.WS τ t = val F canonical q.WS ξ t :=
    val_setVar F canonical nW ξ _ t
  have hreg (x : String) (hx : x ∉ regNames canonical) (hxj : x ≠ q.j) : τ.vars x = σ.vars x := by
    by_cases hxN : x = q.N
    · subst x;simp [τ,h.width]
    · simp only [τ,vars_setVar,if_neg hxN]
      rw [hvars x hx hxj]
      simp only [σ1,vars_setVar,if_neg hxN]
  refine ⟨τ,?_,?_,hreg,hin,hout⟩
  · exact (hprep.seq (hrun.seq hrst)).mono (by omega)
  · constructor
    · exact Slots.setVar F canonical hs nq nW _
    · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.capacity
    · simp [τ]
    · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.row
    · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.divisorIndex
    · rw [hτval,hmem 0 (by have := h.fit;omega) (Or.inl (by omega)) (by decide) (by decide) (by decide) (by decide),hv1]
      exact h.zero
    · intro i hi;rw [hτval];exact hP i hi
    · intro i hi
      rw [hτval,hmem _ (by have := h.fit;omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega),hv1]
      exact h.second i hi
    · exact h.fit
    · by_cases hz : Problem18PolynomialDivisionState20261001.cancel P Q = 0
      · exact Or.inl hz
      · right
        rw [degree_eq_natDegree hp0] at hdrop
        exact ((natDegree_lt_iff_degree_lt hz).mpr hdrop).trans hPN
    · exact hQN
    · exact h.divisorNonzero

end Mathproof.Problem18IMPPolynomialRemainder20261001
end

-- Module 948/1686: Mathproof.Meta.Problem18IMPPolynomialRemainderControl20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialRemainderControl20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPPolynomialShift20261001 Problem18IMPPolynomialRemainder20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The literal scan preserves the whole polynomial-loop state and exposes
exactly the zero/nonzero and leading-index alternatives needed by its branch. -/
theorem scan_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ) :
    ∃ τ, Run B (leadingProgram q) σ τ ((52+1000*(F.e+1))*(N+1)) ∧
      Stored F q Sn B N P Q τ ∧
      ((τ.vars q.f = 0 ∧ P = 0) ∨
        (τ.vars q.f = 1 ∧ P ≠ 0 ∧ τ.vars q.pv = N-1-P.natDegree)) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.i → x ≠ q.f → x ≠ q.pv → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have htail : ∀ i, N ≤ i → P.coeff i = 0 := by
    intro i hi
    rcases h.firstCapacity with hz | hn
    · simp [hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : ∀ i < N, val F canonical q.WS σ (rowStart N 0+i) = P.coeff (N-1-i) := by
    simpa only [rowStart,zero_mul,Nat.add_zero] using h.first
  obtain ⟨τ,hr,hs,hmem,hscan,hvars,hin,hout⟩ := leading_run F q hq h.slots
    h.width h.capacity h.row (by have := h.fit;unfold rowStart;omega) h.zero
    (by have := h.slots.slots_word;have := h.fit;omega) P htail hcoeff
  have keep (x : String) (hx : x ∈ q.list)
      (hi : x ≠ q.i) (hf : x ≠ q.f) (hp : x ≠ q.pv) : τ.vars x = σ.vars x :=
    hvars x (hq.2 x hx) hi hf hp
  have hN : τ.vars q.N = σ.vars q.N := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have hn : τ.vars q.n = σ.vars q.n := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have hu : τ.vars q.u = σ.vars q.u := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have hw : τ.vars q.w = σ.vars q.w := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  refine ⟨τ,hr,?_,?_,hvars,hin,hout⟩
  · exact ⟨hs,hn.trans h.capacity,hN.trans h.width,hu.trans h.row,hw.trans h.divisorIndex,
      (hmem 0).trans h.zero,fun i hi => (hmem _).trans (h.first i hi),
      fun i hi => (hmem _).trans (h.second i hi),h.fit,h.firstCapacity,h.secondCapacity,h.divisorNonzero⟩
  · rcases hscan with hh | ⟨hf,hpv,hp,hdeg,_⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hf,hp,by omega⟩

/-- Advancing the private iteration counter leaves every stored coefficient
and all capacity/leading-index metadata unchanged. -/
theorem Stored.setCounter (q : RNames) (hq : q.Valid canonical)
    {Sn B N v : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ) :
    Stored F q Sn B N P Q (σ.setVar q.c v) := by
  have hc : q.c ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hw : q.c ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hn : q.n ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hN : q.N ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hu : q.u ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hww : q.w ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  refine ⟨Slots.setVar F canonical h.slots hc hw v,?_,?_,?_,?_,?_,?_,?_,h.fit,
    h.firstCapacity,h.secondCapacity,h.divisorNonzero⟩
  · simpa only [vars_setVar,if_neg hn] using h.capacity
  · simpa only [vars_setVar,if_neg hN] using h.width
  · simpa only [vars_setVar,if_neg hu] using h.row
  · simpa only [vars_setVar,if_neg hww] using h.divisorIndex
  · rw [val_setVar F canonical hw];exact h.zero
  · intro i hi;rw [val_setVar F canonical hw];exact h.first i hi
  · intro i hi;rw [val_setVar F canonical hw];exact h.second i hi

def choice (q : RNames) : Com :=
  .ite (.eq (.var q.f) (.lit 1))
    (.ite (.lt (.var q.pv) (plus (.var q.w) (.lit 1))) (cancelBranch q) .skip) .skip

def branchBudget (q : RNames) (N : Nat) : Nat :=
  Problem18IMPPolynomialCancel20261001.budget F (dst q) (src q) N+30

def Transition (P Q R : K[X]) : Prop :=
  (R = P ∧ (P = 0 ∨ P.natDegree < Q.natDegree)) ∨
  (R = Problem18PolynomialDivisionState20261001.cancel P Q ∧ P ≠ 0 ∧ Q.natDegree ≤ P.natDegree)

theorem cancelBudget_mono (D S : Expr) {n m : Nat} (h : n ≤ m) :
    Problem18IMPPolynomialCancel20261001.budget F D S n ≤
      Problem18IMPPolynomialCancel20261001.budget F D S m := by
  unfold Problem18IMPPolynomialCancel20261001.budget Problem18IMPPolynomialShift20261001.budget
  gcongr

/-- Actual branch selection from the observed leading-index scan; no supplied
branch decision or arithmetic execution is assumed. -/
theorem choice_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hscan : (σ.vars q.f = 0 ∧ P = 0) ∨
      (σ.vars q.f = 1 ∧ P ≠ 0 ∧ σ.vars q.pv = N-1-P.natDegree)) :
    ∃ τ R, Run B (choice q) σ τ (branchBudget F q N) ∧ Stored F q Sn B N R Q τ ∧
      Transition P Q R ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hb := h.slots.slots_word
  have hn := h.secondCapacity
  have hNB : N < B := by have := h.fit;omega
  have e1 : (Expr.lit 1).evalB B σ = some 1 := evalB_lit (by omega)
  rcases hscan with ⟨hf,hz⟩ | ⟨hf,hp,hpv⟩
  · have ef : (Expr.var q.f).evalB B σ = some 0 := by
      simpa only [hf] using (evalB_var (B:=B) (σ:=σ) (x:=q.f) (by rw [hf];omega))
    have ec : (Cond.eq (.var q.f) (.lit 1)).evalB B σ = some false := by
      simpa using evalB_condEq ef e1
    refine ⟨σ,P,?_,h,Or.inl ⟨rfl,Or.inl hz⟩,fun _ _ _ => rfl,rfl,rfl⟩
    exact (Run.ite_false ec Run.skip).mono (by simp [branchBudget,Cond.size,Expr.size])
  · have hpN : P.natDegree < N := h.firstCapacity.resolve_left hp
    have ef : (Expr.var q.f).evalB B σ = some 1 := by
      simpa only [hf] using (evalB_var (B:=B) (σ:=σ) (x:=q.f) (by rw [hf];omega))
    have ec : (Cond.eq (.var q.f) (.lit 1)).evalB B σ = some true := by
      simpa using evalB_condEq ef e1
    have ep : (Expr.var q.pv).evalB B σ = some (N-1-P.natDegree) := by
      simpa only [hpv] using (evalB_var (B:=B) (σ:=σ) (x:=q.pv) (by rw [hpv];omega))
    have ew : (Expr.var q.w).evalB B σ = some (N-1-Q.natDegree) := by
      simpa only [h.divisorIndex] using (evalB_var (B:=B) (σ:=σ) (x:=q.w) (by rw [h.divisorIndex];omega))
    have ew1 := evalB_bin (op:=Bop.add) ew e1 (by change N-1-Q.natDegree+1 < B;omega)
    by_cases hd : Q.natDegree ≤ P.natDegree
    · have elt : (Cond.lt (.var q.pv) (plus (.var q.w) (.lit 1))).evalB B σ = some true := by
        have hh : N-1-P.natDegree < N-1-Q.natDegree+1 := by omega
        simpa only [plus,Bop.apply,decide_eq_true hh] using evalB_condLt ep ew1
      obtain ⟨τ,hr,hs,hvars,hi,ho⟩ := cancelBranch_run F q hq h hp hd hpv
      refine ⟨τ,_,?_,hs,Or.inr ⟨rfl,hp,hd⟩,hvars,hi,ho⟩
      have hc := cancelBudget_mono F (dst q) (src q) (show Q.natDegree+1 ≤ N by omega)
      exact (Run.ite_true ec (Run.ite_true elt hr)).mono
        (by simp only [Cond.size,Expr.size,plus];unfold branchBudget;omega)
    · have elt : (Cond.lt (.var q.pv) (plus (.var q.w) (.lit 1))).evalB B σ = some false := by
        have hh : ¬N-1-P.natDegree < N-1-Q.natDegree+1 := by omega
        simpa only [plus,Bop.apply,decide_eq_false hh] using evalB_condLt ep ew1
      refine ⟨σ,P,?_,h,Or.inl ⟨rfl,Or.inr (by omega)⟩,fun _ _ _ => rfl,rfl,rfl⟩
      exact (Run.ite_true ec (Run.ite_false elt Run.skip)).mono
        (by simp only [Cond.size,Expr.size,plus];unfold branchBudget;omega)

def bodyBudget (q : RNames) (N : Nat) : Nat :=
  (52+1000*(F.e+1))*(N+1)+branchBudget F q N+4

/-- One complete literal loop iteration, including the scan, genuine branch,
all field arithmetic, metadata restoration, and actual counter increment. -/
theorem body_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hc : σ.vars q.c < N) :
    ∃ τ R, Run B (Problem18IMPPolynomialRemainder20261001.body q) σ τ (bodyBudget F q N) ∧
      Stored F q Sn B N R Q τ ∧ Transition P Q R ∧
      τ.vars q.c = σ.vars q.c+1 ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.moving → x ≠ q.c → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨σ1,hr1,hs1,hscan,hv1,hi1,ho1⟩ := scan_run F q hq h
  obtain ⟨σ2,R,hr2,hs2,htrans,hv2,hi2,ho2⟩ := choice_run F q hq hs1 hscan
  have hcs : q.c ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hci : q.c ≠ q.i := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcf : q.c ≠ q.f := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcp : q.c ≠ q.pv := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcj : q.c ≠ q.j := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcounter : σ2.vars q.c = σ.vars q.c :=
    (hv2 _ hcs hcj).trans (hv1 _ hcs hci hcf hcp)
  have hNB : N < B := by have := h.slots.slots_word;have := h.fit;omega
  have einc : (plus (.var q.c) (.lit 1)).evalB B σ2 = some (σ.vars q.c+1) := by
    have ec : (Expr.var q.c).evalB B σ2 = some (σ.vars q.c) := by
      simpa only [hcounter] using (evalB_var (B:=B) (σ:=σ2) (x:=q.c) (by rw [hcounter];omega))
    exact evalB_bin (op:=Bop.add) ec (evalB_lit (by omega)) (by change σ.vars q.c+1 < B;omega)
  have hr3 : Run B (.assign q.c (plus (.var q.c) (.lit 1))) σ2
      (σ2.setVar q.c (σ.vars q.c+1)) 4 := Run.assign einc
  refine ⟨σ2.setVar q.c (σ.vars q.c+1),R,?_,Stored.setCounter F q hq hs2,htrans,?_,?_,hi2.trans hi1,ho2.trans ho1⟩
  · exact (hr1.seq (hr2.seq hr3)).mono (by unfold bodyBudget;omega)
  · simp
  · intro x hx hm hxc
    have hxi : x ≠ q.i := fun he => hm (he ▸ by simp [RNames.moving])
    have hxf : x ≠ q.f := fun he => hm (he ▸ by simp [RNames.moving])
    have hxp : x ≠ q.pv := fun he => hm (he ▸ by simp [RNames.moving])
    have hxj : x ≠ q.j := fun he => hm (he ▸ by simp [RNames.moving])
    simp only [vars_setVar,if_neg hxc]
    exact (hv2 x hx hxj).trans (hv1 x hx hxi hxf hxp)

/-- The literal N-iteration while loop computes the exact polynomial
remainder, with all branch decisions and field operations included in its Run. -/
theorem loop_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hc0 : σ.vars q.c = 0) :
    ∃ τ, Run B (.while (.lt (.var q.c) (.var q.n))
        (Problem18IMPPolynomialRemainder20261001.body q)) σ τ ((4+bodyBudget F q N)*N+4) ∧
      Stored F q Sn B N (P % Q) Q τ ∧ τ.vars q.c = N ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.moving → x ≠ q.c → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let I : Env → Prop := fun ξ => ∃ R : K[X], Stored F q Sn B N R Q ξ ∧ R % Q = P % Q ∧
    ξ.vars q.c ≤ N ∧ (R = 0 ∨ R.natDegree < Q.natDegree ∨ R.natDegree+ξ.vars q.c < N) ∧
    (∀ x, x ∉ regNames canonical → x ∉ q.moving → x ≠ q.c → ξ.vars x = σ.vars x) ∧
    ξ.inp = σ.inp ∧ ξ.out = σ.out
  have hNB : N < B := by have := h.slots.slots_word;have := h.fit;omega
  have hI : I σ := by
    refine ⟨P,h,rfl,by omega,?_,fun _ _ _ _ => rfl,rfl,rfl⟩
    rcases h.firstCapacity with hz | hn
    · exact Or.inl hz
    · exact Or.inr (Or.inr (by omega))
  have hdef : ∀ ξ, I ξ → ∃ v, (Cond.lt (.var q.c) (.var q.n)).evalB B ξ = some v := by
    rintro ξ ⟨R,hs,_,hc,_,_,_,_⟩
    exact evalB_condLt_vars (by omega) (by rw [hs.capacity];exact hNB)
  have hstep : ∀ ξ, I ξ → (Cond.lt (.var q.c) (.var q.n)).evalB B ξ = some true →
      ∃ ζ, Run B (Problem18IMPPolynomialRemainder20261001.body q) ξ ζ (bodyBudget F q N) ∧
        I ζ ∧ N-ζ.vars q.c < N-ξ.vars q.c := by
    rintro ξ ⟨R,hs,hmod,hc,hpot,hvars,hin,hout⟩ he
    have hct : ξ.vars q.c < N := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at he
      simpa only [Option.some.injEq,decide_eq_true_eq,hs.capacity] using he
    obtain ⟨ζ,R',hr,hs',htrans,hc',hv,hi,ho⟩ := body_run F q hq hs hct
    have hrmod : R' % Q = P % Q := by
      rcases htrans with ⟨hR,_⟩ | ⟨hR,_,_⟩
      · rw [hR];exact hmod
      · rw [hR,Problem18PolynomialDivisionState20261001.cancel_mod];exact hmod
    have hpot' : R' = 0 ∨ R'.natDegree < Q.natDegree ∨ R'.natDegree+ζ.vars q.c < N := by
      rcases htrans with ⟨hR,ht⟩ | ⟨hR,hR0,hd⟩
      · rw [hR]
        rcases ht with hz | ht
        · exact Or.inl hz
        · exact Or.inr (Or.inl ht)
      · by_cases hz : R' = 0
        · exact Or.inl hz
        · right
          right
          have hpold : R.natDegree+ξ.vars q.c < N := by
            rcases hpot with hz | ht | ht
            · exact (hR0 hz).elim
            · omega
            · exact ht
          have hdrop := Problem18PolynomialDivisionState20261001.cancel_degree_lt R Q hR0 hs.divisorNonzero hd
          rw [← hR,degree_eq_natDegree hR0] at hdrop
          have hnat := (natDegree_lt_iff_degree_lt hz).mpr hdrop
          omega
    refine ⟨ζ,hr,⟨R',hs',hrmod,by omega,hpot',?_,hi.trans hin,ho.trans hout⟩,by omega⟩
    intro x hx hm hxc
    exact (hv x hx hm hxc).trans (hvars x hx hm hxc)
  obtain ⟨τ,hr,hIτ,hfalse⟩ :=
    Run.while_count I (fun ξ => N-ξ.vars q.c) (bodyBudget F q N) hdef hstep hI
  obtain ⟨R,hs,hmod,hc,hpot,hvars,hin,hout⟩ := hIτ
  have hct : τ.vars q.c = N := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at hfalse
    have hh : ¬τ.vars q.c < N := by
      simpa only [Option.some.injEq,decide_eq_false_iff_not,hs.capacity] using hfalse
    omega
  have hself : R % Q = R := by
    rcases hpot with hz | hlt | hbad
    · simp [hz]
    · apply (Polynomial.mod_eq_self_iff hs.divisorNonzero).mpr
      by_cases hz : R = 0
      · simp [hz,degree_eq_natDegree hs.divisorNonzero]
      · rw [degree_eq_natDegree hz,degree_eq_natDegree hs.divisorNonzero]
        exact_mod_cast hlt
    · omega
  have hR : R = P % Q := hself.symm.trans hmod
  refine ⟨τ,?_,hR ▸ hs,hct,hvars,hin,hout⟩
  simpa only [Cond.size,Expr.size,hc0,Nat.sub_zero] using hr

end Mathproof.Problem18IMPPolynomialRemainderControl20261001
end

-- Module 949/1686: Mathproof.Meta.Problem18IMPPolynomialRemainderSetup20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialRemainderSetup20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialShift20261001 Problem18IMPPolynomialRemainder20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Actual padded inputs, allowing both zero polynomials and zero capacity. -/
structure Buffers (q : RNames) (Sn B N : Nat) (P Q : K[X]) (σ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B σ
  capacity : σ.vars q.n = N
  zero : val F canonical q.WS σ 0 = 0
  first : ∀ i < N, val F canonical q.WS σ (5+N+i) = P.coeff (N-1-i)
  second : ∀ i < N, val F canonical q.WS σ (5+N+N+i) = Q.coeff (N-1-i)
  fit : 5+N+N+N ≤ Sn
  firstCapacity : P = 0 ∨ P.natDegree < N
  secondCapacity : Q = 0 ∨ Q.natDegree < N

theorem Buffers.setVar (q : RNames) {Sn B N v : Nat} {P Q : K[X]} {σ : Env}
    (h : Buffers F q Sn B N P Q σ) {x : String}
    (hx : x ∉ regNames canonical) (hW : x ≠ q.WS) (hn : q.n ≠ x) :
    Buffers F q Sn B N P Q (σ.setVar x v) := by
  refine ⟨Slots.setVar F canonical h.slots hx hW v,?_,?_,?_,?_,h.fit,h.firstCapacity,h.secondCapacity⟩
  · simpa only [vars_setVar,if_neg hn] using h.capacity
  · rw [val_setVar F canonical hW];exact h.zero
  · intro i hi;rw [val_setVar F canonical hW];exact h.first i hi
  · intro i hi;rw [val_setVar F canonical hW];exact h.second i hi

/-- Literal width/row assignments followed by the real divisor scan. -/
def scanDivisor (q : RNames) : Com :=
  .seq (.assign q.N (.var q.n)) (.seq (.assign q.u (.lit 1)) (leadingProgram q))

theorem scanDivisor_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ) :
    ∃ τ, Run B (scanDivisor q) σ τ ((52+1000*(F.e+1))*(N+1)+4) ∧
      Buffers F q Sn B N P Q τ ∧ τ.vars q.N = N ∧
      ((τ.vars q.f = 0 ∧ Q = 0) ∨
        (τ.vars q.f = 1 ∧ Q ≠ 0 ∧ τ.vars q.pv = N-1-Q.natDegree)) ∧
      (∀ x, x ∉ regNames canonical → x ∉ [q.N,q.u,q.i,q.f,q.pv] → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hNB : N < B := by have := h.fit;have := h.slots.slots_word;omega
  have h1B : 1 < B := by have := h.fit;have := h.slots.slots_word;omega
  have nN : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nu : q.u ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have huW : q.u ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnN : q.n ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnu : q.n ≠ q.u := hq.ne_of (by intro he;simp [RNames.list,he])
  have hNu : q.N ≠ q.u := hq.ne_of (by intro he;simp [RNames.list,he])
  let σ1 := σ.setVar q.N N
  let σ2 := σ1.setVar q.u 1
  have hs1 : Buffers F q Sn B N P Q σ1 := Buffers.setVar F q h nN hNW hnN
  have hs2 : Buffers F q Sn B N P Q σ2 := Buffers.setVar F q hs1 nu huW hnu
  have hN2 : σ2.vars q.N = N := by simp [σ2,σ1,vars_setVar,hNu]
  have hu2 : σ2.vars q.u = 1 := by simp [σ2]
  have htail : ∀ i, N ≤ i → Q.coeff i = 0 := by
    intro i hi
    rcases h.secondCapacity with hz|hd
    · simp [hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : ∀ i < N, val F canonical q.WS σ2 (Problem18ClaudeIMPPivot20261001.rowStart N 1+i) = Q.coeff (N-1-i) := by
    simpa only [Problem18ClaudeIMPPivot20261001.rowStart,one_mul] using hs2.second
  obtain ⟨τ,hr,hs,hm,hscan,hv,hin,hout⟩ := leading_run F q hq hs2.slots
    hN2 hs2.capacity hu2 (by simpa only [Problem18ClaudeIMPPivot20261001.rowStart,one_mul] using h.fit)
    hs2.zero h1B Q htail hcoeff
  have hn : τ.vars q.n = N := (hv _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hs2.capacity
  have hwidth : τ.vars q.N = N := (hv _ nN
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hN2
  have ha : Run B (.assign q.N (.var q.n)) σ σ1 2 :=
    Run.assign (by simpa only [h.capacity] using evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [h.capacity];exact hNB))
  have hb : Run B (.assign q.u (.lit 1)) σ1 σ2 2 := Run.assign (evalB_lit h1B)
  refine ⟨τ,?_,⟨hs,hn,(hm 0).trans hs2.zero,fun i hi => (hm _).trans (hs2.first i hi),
    fun i hi => (hm _).trans (hs2.second i hi),h.fit,h.firstCapacity,h.secondCapacity⟩,
    hwidth,?_,?_,hin,hout⟩
  · exact (ha.seq (hb.seq hr)).mono (by omega)
  · rcases hscan with hz|⟨hf,hpv,hq0,hd,_⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hf,hq0,by omega⟩
  · intro x hx hxs
    have hh : x ≠ q.N ∧ x ≠ q.u ∧ x ≠ q.i ∧ x ≠ q.f ∧ x ≠ q.pv := by simpa using hxs
    rw [hv x hx hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2]
    simp only [σ2,σ1,vars_setVar,if_neg hh.1,if_neg hh.2.1]

/-- Actual metadata assignments after the divisor scan. -/
def finishSetup (q : RNames) : Com :=
  .seq (.assign q.w (.var q.pv))
    (.seq (.assign q.u (.lit 0)) (.assign q.c (.lit 0)))

theorem finishSetup_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hw : σ.vars q.N = N) (hpv : σ.vars q.pv < B) :
    ∃ τ, Run B (finishSetup q) σ τ 6 ∧ Buffers F q Sn B N P Q τ ∧
      τ.vars q.N = N ∧ τ.vars q.u = 0 ∧ τ.vars q.c = 0 ∧
      τ.vars q.w = σ.vars q.pv ∧ τ.vars q.f = σ.vars q.f ∧
      (∀ x, x ∉ [q.w,q.u,q.c] → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hzB : 0 < B := by have := h.slots.slots_word;omega
  have nw : q.w ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nu : q.u ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nc : q.c ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  let σ1 := σ.setVar q.w (σ.vars q.pv)
  let σ2 := σ1.setVar q.u 0
  let τ := σ2.setVar q.c 0
  have h1 : Buffers F q Sn B N P Q σ1 := Buffers.setVar F q h nw
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have h2 : Buffers F q Sn B N P Q σ2 := Buffers.setVar F q h1 nu
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have ht : Buffers F q Sn B N P Q τ := Buffers.setVar F q h2 nc
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have huc : q.u ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hwc : q.w ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hwu : q.w ≠ q.u := hq.ne_of (by intro he;simp [RNames.list,he])
  have hframe (x : String) (hx : x ∉ [q.w,q.u,q.c]) : τ.vars x = σ.vars x := by
    have hx' : x ≠ q.w ∧ x ≠ q.u ∧ x ≠ q.c := by simpa using hx
    simp only [τ,σ2,σ1,vars_setVar,if_neg hx'.1,if_neg hx'.2.1,if_neg hx'.2.2]
  have hNframe : τ.vars q.N = σ.vars q.N := hframe _ (by
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    exact ⟨hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he])⟩)
  have hfFrame : τ.vars q.f = σ.vars q.f := hframe _ (by
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    exact ⟨hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he])⟩)
  have ha : Run B (.assign q.w (.var q.pv)) σ σ1 2 := Run.assign (evalB_var hpv)
  have hb : Run B (.assign q.u (.lit 0)) σ1 σ2 2 := Run.assign (evalB_lit hzB)
  have hc : Run B (.assign q.c (.lit 0)) σ2 τ 2 := Run.assign (evalB_lit hzB)
  refine ⟨τ,ha.seq (hb.seq hc),ht,hNframe.trans hw,?_,?_,?_,hfFrame,hframe,rfl,rfl⟩
  · simp only [τ,σ2,vars_setVar,if_neg huc,ite_true]
  · simp [τ]
  · simp only [τ,σ2,σ1,vars_setVar,if_neg hwc,if_neg hwu,ite_true]

/-- Zero divisors branch before reading a potentially unused leading index. -/
def routine (q : RNames) : Com :=
  .seq (scanDivisor q) (.ite (.eq (.var q.f) (.lit 1))
    (.seq (finishSetup q) (.while (.lt (.var q.c) (.var q.n)) (body q))) .skip)

def routineBudget (q : RNames) (N : Nat) : Nat :=
  (52+1000*(F.e+1))*(N+1)+20+
    (4+Problem18IMPPolynomialRemainderControl20261001.bodyBudget F q N)*N+4

/-- The complete native bounded remainder routine, including Q=0 and N=0.
No division execution or mathematical oracle is supplied. -/
theorem routine_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ) :
    ∃ τ, Run B (routine q) σ τ (routineBudget F q N) ∧
      Buffers F q Sn B N (P % Q) Q τ ∧
      (∀ x, x ∉ regNames canonical → x ∉ [q.N,q.u,q.i,q.f,q.pv,q.w,q.c,q.j] →
        τ.vars x = σ.vars x) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have h1B : 1 < B := by have := h.fit;have := h.slots.slots_word;omega
  obtain ⟨ξ,hs,hbuf,hw,hflag,hvars,hin,hout⟩ := scanDivisor_run F q hq h
  rcases hflag with ⟨hf,hQ⟩|⟨hf,hQ,hpv⟩
  · have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some false := by
      have hv : (Expr.var q.f).evalB B ξ = some 0 := by
        simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];omega)
      exact evalB_condEq hv (evalB_lit h1B)
    have hr := hs.seq (Run.ite_false (c:=.seq (finishSetup q) (.while (.lt (.var q.c) (.var q.n)) (body q))) hc (Run.skip (B:=B) (σ:=ξ)))
    refine ⟨ξ,hr.mono ?_,?_,?_,hin,hout⟩
    · simp only [routineBudget,Cond.size,Expr.size]
      omega
    · simpa only [hQ,EuclideanDomain.mod_zero] using hbuf
    · intro x hx hxs
      apply hvars x hx
      simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hxs ⊢
      tauto
  · have hQN : Q.natDegree < N := h.secondCapacity.resolve_left hQ
    have hpvB : ξ.vars q.pv < B := by rw [hpv];have := h.slots.slots_word;have := h.fit;omega
    obtain ⟨ζ,hfin,hb,hwz,huz,hcz,hwv,hfz,hfr,hinz,houtz⟩ := finishSetup_run F q hq hbuf hw hpvB
    have hstored : Stored F q Sn B N P Q ζ :=
      ⟨hb.slots,hb.capacity,hwz,huz,hwv.trans hpv,hb.zero,hb.first,hb.second,
        hb.fit,hb.firstCapacity,hQN,hQ⟩
    obtain ⟨τ,hl,ht,hcount,hlframe,hinl,houtl⟩ :=
      Problem18IMPPolynomialRemainderControl20261001.loop_run F q hq hstored hcz
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some true := by
      have hv : (Expr.var q.f).evalB B ξ = some 1 := by
        simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];exact h1B)
      exact evalB_condEq hv (evalB_lit h1B)
    refine ⟨τ,(hs.seq (Run.ite_true hc (hfin.seq hl))).mono ?_,
      ⟨ht.slots,ht.capacity,ht.zero,ht.first,ht.second,ht.fit,ht.firstCapacity,Or.inr ht.secondCapacity⟩,
      ?_,hinl.trans (hinz.trans hin),houtl.trans (houtz.trans hout)⟩
    · simp only [routineBudget,Cond.size,Expr.size]
      omega
    · intro x hx hxs
      simp only [List.mem_cons,List.mem_singleton,not_or] at hxs
      rw [hlframe x hx (by simp only [RNames.moving,List.mem_cons,List.mem_singleton,not_or];tauto)
        (by tauto)]
      rw [hfr x (by simp only [List.mem_cons,List.mem_singleton,not_or];tauto)]
      exact hvars x hx (by simp only [List.mem_cons,List.mem_singleton,not_or];tauto)

end Mathproof.Problem18IMPPolynomialRemainderSetup20261001
end

-- Module 950/1686: Mathproof.Meta.Problem18IMPPolynomialSwap20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialSwap20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPPolynomialRemainderSetup20261001
open Problem18ClaudeFieldMacrosInstancePow20261001

def first (q : RNames) : Expr := plus (.lit 5) (.var q.n)
def second (q : RNames) : Expr := plus (first q) (.var q.n)
def temporary (q : RNames) : Expr := plus (second q) (.var q.n)

def copyBody (q : RNames) (D S : Expr) : Com :=
  .seq (mcall canonical q (Problem18IMPFieldAddition20261001.copyRoutine canonical)
    (plus S (.var q.j)) (plus S (.var q.j)) (plus D (.var q.j)))
    (.assign q.j (plus (.var q.j) (.lit 1)))
def copy (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (copyBody q D S))
def routine (q : RNames) : Com :=
  .seq (copy q (temporary q) (first q))
    (.seq (copy q (first q) (second q)) (copy q (second q) (temporary q)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem copy_eq (q : RNames) (D S : Expr) :
    copy q D S = copyLoop (fieldMacros F) q D S := rfl

theorem addresses (q : RNames) {σ : Env} {N Sn B : Nat}
    (hn : σ.vars q.n = N) (hfit : 5+N+N+N+N ≤ Sn) (hSB : Sn < B) :
    (first q).evalB B σ = some (5+N) ∧
    (second q).evalB B σ = some (5+N+N) ∧
    (temporary q).evalB B σ = some (5+N+N+N) := by
  have en : (Expr.var q.n).evalB B σ = some N := by
    simpa only [hn] using evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [hn];omega)
  have e5 : (Expr.lit 5).evalB B σ = some 5 := evalB_lit (by omega)
  have h1 := evalB_bin (op:=Bop.add) e5 en (by change 5+N<B;omega)
  have h2 := evalB_bin (op:=Bop.add) h1 en (by change 5+N+N<B;omega)
  have h3 := evalB_bin (op:=Bop.add) h2 en (by change 5+N+N+N<B;omega)
  exact ⟨h1,h2,h3⟩

noncomputable def budget (q : RNames) (N : Nat) : Nat :=
  copyCost (fieldMacros F) (temporary q) (first q) N+
    (copyCost (fieldMacros F) (first q) (second q) N+
      copyCost (fieldMacros F) (second q) (temporary q) N)

/-- Concrete workspace rotation after the actual remainder computation. -/
theorem routine_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hw : σ.vars q.N = N) (hfit : 5+N+N+N+N ≤ Sn) :
    ∃ τ, Run B (routine q) σ τ (budget F q N) ∧
      Buffers F q Sn B N Q P τ ∧ τ.vars q.N = N ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hl : ∀ x ∈ q.fixed, x ∉ regNames canonical ∧ x ≠ q.j := by
    intro x hx
    refine ⟨hq.2 x (q.fixed_sub x hx),?_⟩
    simp only [RNames.fixed,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact hq.ne_of (by intro he;simp [RNames.list,he])
  have e1 : VarsIn q.fixed (first q) := by simp [first,plus,VarsIn,RNames.fixed]
  have e2 : VarsIn q.fixed (second q) := by simp [second,first,plus,VarsIn,RNames.fixed]
  have e3 : VarsIn q.fixed (temporary q) := by simp [temporary,second,first,plus,VarsIn,RNames.fixed]
  have had := addresses q h.capacity hfit h.slots.slots_word
  obtain ⟨σ1,hr1,hs1,hv1,hf1,hreg1,_,_,hi1,ho1⟩ :=
    copy_run (fieldMacros F) q hq q.fixed hl (temporary q) (first q) e3 e1
      h.slots had.2.2 had.1 hw hfit (by omega) (Or.inr (by omega))
  have hn1 : σ1.vars q.n = N := (hreg1 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.capacity
  have hw1 : σ1.vars q.N = N := (hreg1 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw
  have had1 := addresses q hn1 hfit hs1.slots_word
  obtain ⟨σ2,hr2,hs2,hv2,hf2,hreg2,_,_,hi2,ho2⟩ :=
    copy_run (fieldMacros F) q hq q.fixed hl (first q) (second q) e1 e2
      hs1 had1.1 had1.2.1 hw1 (by omega) (by omega) (Or.inl (by omega))
  have hn2 : σ2.vars q.n = N := (hreg2 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hn1
  have hw2 : σ2.vars q.N = N := (hreg2 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw1
  have had2 := addresses q hn2 hfit hs2.slots_word
  obtain ⟨τ,hr3,hs3,hv3,hf3,hreg3,_,_,hi3,ho3⟩ :=
    copy_run (fieldMacros F) q hq q.fixed hl (second q) (temporary q) e2 e3
      hs2 had2.2.1 had2.2.2 hw2 (by omega) (by omega) (Or.inl (by omega))
  have hreg (x : String) (hx : x ∉ regNames canonical) (hj : x ≠ q.j) :
      τ.vars x = σ.vars x := (hreg3 x hx hj).trans ((hreg2 x hx hj).trans (hreg1 x hx hj))
  have hzero : val F canonical q.WS τ 0 = 0 := by
    rw [hf3 0 (by omega) (Or.inl (by omega)),hf2 0 (by omega) (Or.inl (by omega)),
      hf1 0 (by omega) (Or.inl (by omega))]
    exact h.zero
  refine ⟨τ,?_,⟨hs3,?_,hzero,?_,?_,h.fit,h.secondCapacity,h.firstCapacity⟩,
    ?_,hreg,hi3.trans (hi2.trans hi1),ho3.trans (ho2.trans ho1)⟩
  · simpa only [routine,budget,copy_eq F] using hr1.seq (hr2.seq hr3)
  · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.capacity
  · intro i hi
    rw [hf3 _ (by omega) (Or.inl (by omega)),hv2 i hi,
      hf1 _ (by omega) (Or.inl (by omega))]
    exact h.second i hi
  · intro i hi
    rw [hv3 i hi,hf2 _ (by omega) (Or.inr (by omega)),hv1 i hi]
    exact h.first i hi
  · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw

end Mathproof.Problem18IMPPolynomialSwap20261001
end

-- Module 951/1686: Mathproof.Meta.Problem18PolynomialGCDState20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PolynomialGCDState20261001
open Polynomial
variable {K : Type} [Field K] [DecidableEq K]

/-- Euclid preserves the actual normalized polynomial gcd. -/
theorem gcd_step (P Q : K[X]) : gcd Q (P % Q) = gcd P Q := by
  apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
  · apply dvd_gcd
    · exact (EuclideanDomain.dvd_mod_iff (gcd_dvd_left Q (P % Q))).mp (gcd_dvd_right Q (P % Q))
    · exact gcd_dvd_left Q (P % Q)
  · apply dvd_gcd
    · exact gcd_dvd_right P Q
    · exact (EuclideanDomain.dvd_mod_iff (gcd_dvd_right P Q)).mpr (gcd_dvd_left P Q)

/-- Semantic state of the bounded Euclid loop. Its native Run is proved by
actual remainder and workspace rotation calls, separately. -/
noncomputable def state : Nat → K[X] → K[X] → K[X] × K[X]
  | 0,P,Q => (P,Q)
  | fuel+1,P,Q => by
      classical
      exact if Q=0 then (P,Q) else state fuel Q (P % Q)

end Mathproof.Problem18PolynomialGCDState20261001
end

-- Module 952/1686: Mathproof.Meta.Problem18IMPPolynomialEuclidStep20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialEuclidStep20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialRemainderSetup20261001

/-- Native Euclid transition, with an explicit zero-divisor guard. -/
def active (q : RNames) : Com :=
  .seq (Problem18IMPPolynomialRemainderSetup20261001.routine q)
    (.seq (.assign q.N (.var q.n)) (Problem18IMPPolynomialSwap20261001.routine q))
def routine (q : RNames) : Com :=
  .seq (scanDivisor q) (.ite (.eq (.var q.f) (.lit 1)) (active q) .skip)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

noncomputable def budget (q : RNames) (N : Nat) : Nat :=
  (52+1000*(F.e+1))*(N+1)+10+
    Problem18IMPPolynomialRemainderSetup20261001.routineBudget F q N+2+
    Problem18IMPPolynomialSwap20261001.budget F q N

def Transition (P Q P' Q' : K[X]) : Prop :=
  (Q=0 ∧ P'=P ∧ Q'=Q) ∨ (Q≠0 ∧ P'=Q ∧ Q'=P%Q)

/-- The actual nonterminal Euclid body: native remainder, width assignment,
and native buffer rotation, with no supplied execution premise. -/
theorem active_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) :
    ∃ τ, Run B (active q) σ τ
        (Problem18IMPPolynomialRemainderSetup20261001.routineBudget F q N+2+
          Problem18IMPPolynomialSwap20261001.budget F q N) ∧
      Buffers F q Sn B N Q (P%Q) τ ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ,hr,hb,hv,hin,hout⟩ := Problem18IMPPolynomialRemainderSetup20261001.routine_run F q hq h
  have hnq : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnN : q.n ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  let ζ := ξ.setVar q.N N
  have hbz : Buffers F q Sn B N (P%Q) Q ζ := Buffers.setVar F q hb hnq hNW hnN
  have hwz : ζ.vars q.N = N := by simp [ζ]
  have ha : Run B (.assign q.N (.var q.n)) ξ ζ 2 := by
    apply Run.assign
    simpa only [hb.capacity] using evalB_var (B:=B) (σ:=ξ) (x:=q.n)
      (by rw [hb.capacity];have := hb.slots.slots_word;omega)
  obtain ⟨τ,hs,ht,_,hvs,hins,houts⟩ := Problem18IMPPolynomialSwap20261001.routine_run F q hq hbz hwz hfit
  refine ⟨τ,(hr.seq (ha.seq hs)).mono (by omega),ht,?_,hins.trans hin,houts.trans hout⟩
  intro x hx hlist
  have hj : x ≠ q.j := by intro he;subst x;exact hlist (by simp [RNames.list])
  have hN : x ≠ q.N := by intro he;subst x;exact hlist (by simp [RNames.list])
  rw [hvs x hx hj]
  simp only [ζ,vars_setVar,if_neg hN]
  apply hv x hx
  simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hlist
  simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
  tauto

theorem routine_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) :
    ∃ τ P' Q', Run B (routine q) σ τ (budget F q N) ∧
      Buffers F q Sn B N P' Q' τ ∧ Transition P Q P' Q' ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have h1B : 1 < B := by have := h.slots.slots_word;omega
  obtain ⟨ξ,hr,hb,_,hscan,hv,hi,ho⟩ := scanDivisor_run F q hq h
  have hkeep (x : String) (hx : x ∉ regNames canonical) (hl : x ∉ q.list) :
      ξ.vars x = σ.vars x := by
    apply hv x hx
    simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hl
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    tauto
  rcases hscan with ⟨hf,hQ⟩|⟨hf,hQ,_⟩
  · have hf0 : (Expr.var q.f).evalB B ξ = some 0 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];omega)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some false :=
      evalB_condEq hf0 (evalB_lit h1B)
    refine ⟨ξ,P,Q,?_,hb,Or.inl ⟨hQ,rfl,rfl⟩,hkeep,hi,ho⟩
    exact (hr.seq (Run.ite_false hc Run.skip)).mono (by simp only [budget,Cond.size,Expr.size];omega)
  · have hf1 : (Expr.var q.f).evalB B ξ = some 1 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];exact h1B)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some true :=
      evalB_condEq hf1 (evalB_lit h1B)
    obtain ⟨τ,ha,ht,hva,hia,hoa⟩ := active_run F q hq hb hfit
    refine ⟨τ,Q,P%Q,?_,ht,Or.inr ⟨hQ,rfl,rfl⟩,?_,hia.trans hi,hoa.trans ho⟩
    · exact (hr.seq (Run.ite_true hc ha)).mono (by simp only [budget,Cond.size,Expr.size];omega)
    · intro x hx hl;exact (hva x hx hl).trans (hkeep x hx hl)

end Mathproof.Problem18IMPPolynomialEuclidStep20261001
end

-- Module 953/1686: Mathproof.Meta.Problem18IMPPolynomialGCDLoop20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialGCDLoop20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialRemainderSetup20261001

/-- The outer Euclid counter is independent of every polynomial/field register. -/
def Fresh (q : RNames) (counter : String) : Prop :=
  counter ∉ regNames canonical ∧ counter ∉ q.list

def body (q : RNames) (counter : String) : Com :=
  .seq (Problem18IMPPolynomialEuclidStep20261001.routine q)
    (.assign counter (plus (.var counter) (.lit 1)))
def loop (q : RNames) (counter : String) : Com :=
  .while (.lt (.var counter) (.var q.n)) (body q counter)
def routine (q : RNames) (counter : String) : Com :=
  .seq (.assign counter (.lit 0)) (loop q counter)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem Buffers.setFresh (q : RNames) (counter : String) (hc : Fresh q counter)
    {Sn B N v : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ) :
    Buffers F q Sn B N P Q (σ.setVar counter v) := by
  exact Problem18IMPPolynomialRemainderSetup20261001.Buffers.setVar F q h hc.1
    (by intro he;subst counter;exact hc.2 (by simp [RNames.list]))
    (by intro he;subst counter;exact hc.2 (by simp [RNames.list]))

theorem body_run (q : RNames) (hq : q.Valid canonical) (counter : String) (hc : Fresh q counter)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) (hi : σ.vars counter < N) :
    ∃ τ P' Q', Run B (body q counter) σ τ (Problem18IMPPolynomialEuclidStep20261001.budget F q N+4) ∧
      Buffers F q Sn B N P' Q' τ ∧ Problem18IMPPolynomialEuclidStep20261001.Transition P Q P' Q' ∧
      τ.vars counter = σ.vars counter+1 ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → x ≠ counter → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ,P',Q',hr,hb,ht,hv,hin,hout⟩ := Problem18IMPPolynomialEuclidStep20261001.routine_run F q hq h hfit
  have hcounter : ξ.vars counter = σ.vars counter := hv counter hc.1 hc.2
  have hIB : ξ.vars counter+1 < B := by have := h.slots.slots_word;omega
  let τ := ξ.setVar counter (σ.vars counter+1)
  have hstep : Run B (.assign counter (plus (.var counter) (.lit 1))) ξ τ 4 := by
    apply Run.assign
    simpa only [plus,Bop.apply,hcounter] using evalB_bin (op:=Bop.add)
      (evalB_var (B:=B) (σ:=ξ) (x:=counter) (by omega)) (evalB_lit (by omega))
      (by change ξ.vars counter+1<B;exact hIB)
  refine ⟨τ,P',Q',hr.seq hstep,Buffers.setFresh F q counter hc hb,ht,?_,?_,hin,hout⟩
  · simp [τ]
  · intro x hx hl hxc
    simp only [τ,vars_setVar,if_neg hxc]
    exact hv x hx hl

/-- A native bounded Euclid loop finishes with a zero second buffer and an
actual first buffer whose monic normalization is exactly the original gcd. -/
theorem loop_run (q : RNames) (hq : q.Valid canonical) (counter : String) (hc : Fresh q counter)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) (hi : σ.vars counter = 0) :
    ∃ τ R, Run B (loop q counter) σ τ
        ((8+Problem18IMPPolynomialEuclidStep20261001.budget F q N)*N+4) ∧
      Buffers F q Sn B N R 0 τ ∧ normalize R = gcd P Q ∧ τ.vars counter=N ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → x ≠ counter → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let I : Env → Prop := fun ξ => ∃ R S : K[X], Buffers F q Sn B N R S ξ ∧
    gcd R S = gcd P Q ∧ ξ.vars counter≤N ∧ (S=0 ∨ S.natDegree+ξ.vars counter<N) ∧
    (∀ x, x ∉ regNames canonical → x ∉ q.list → x ≠ counter → ξ.vars x=σ.vars x) ∧
    ξ.inp=σ.inp ∧ ξ.out=σ.out
  have hNB : N<B := by have := h.slots.slots_word;omega
  have hI : I σ := by
    refine ⟨P,Q,h,rfl,by omega,?_,fun _ _ _ _ => rfl,rfl,rfl⟩
    simpa only [hi,Nat.add_zero] using h.secondCapacity
  have hdef : ∀ ξ, I ξ → ∃ v, (Cond.lt (.var counter) (.var q.n)).evalB B ξ=some v := by
    rintro ξ ⟨R,S,hs,_,hic,_,_,_,_⟩
    exact evalB_condLt_vars (by omega) (by rw [hs.capacity];exact hNB)
  have hstep : ∀ ξ, I ξ → (Cond.lt (.var counter) (.var q.n)).evalB B ξ=some true →
      ∃ ζ, Run B (body q counter) ξ ζ (Problem18IMPPolynomialEuclidStep20261001.budget F q N+4) ∧
        I ζ ∧ (N-ζ.vars counter)+1≤N-ξ.vars counter := by
    rintro ξ ⟨R,S,hs,hg,hic,hpot,hv,hin,hout⟩ htest
    have hiclt : ξ.vars counter<N := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at htest
      simpa only [Option.some.injEq,decide_eq_true_eq,hs.capacity] using htest
    obtain ⟨ζ,R',S',hr,hs',ht,hc',hv',hin',hout'⟩ := body_run F q hq counter hc hs hfit hiclt
    have hg' : gcd R' S'=gcd P Q := by
      rcases ht with ⟨_,hR,hS⟩|⟨_,hR,hS⟩
      · rw [hR,hS];exact hg
      · rw [hR,hS];exact (Problem18PolynomialGCDState20261001.gcd_step R S).trans hg
    have hpot' : S'=0 ∨ S'.natDegree+ζ.vars counter<N := by
      rcases ht with ⟨hz,_,hS'⟩|⟨hS,_,hS'⟩
      · exact Or.inl (hS'.trans hz)
      · by_cases hz : S'=0
        · exact Or.inl hz
        · right
          have hold : S.natDegree+ξ.vars counter<N := hpot.resolve_left hS
          have hd := degree_mod_lt R hS
          rw [← hS',degree_eq_natDegree hS] at hd
          have hn := (natDegree_lt_iff_degree_lt hz).mpr hd
          omega
    refine ⟨ζ,hr,⟨R',S',hs',hg',by omega,hpot',?_,hin'.trans hin,hout'.trans hout⟩,by omega⟩
    intro x hx hl hn
    exact (hv' x hx hl hn).trans (hv x hx hl hn)
  obtain ⟨τ,hr,hIt,hfalse⟩ := Run.while_count I (fun ξ => N-ξ.vars counter)
    (Problem18IMPPolynomialEuclidStep20261001.budget F q N+4) hdef hstep hI
  obtain ⟨R,S,hs,hg,hic,hpot,hv,hin,hout⟩ := hIt
  have hicN : τ.vars counter=N := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at hfalse
    have hn : ¬τ.vars counter<N := by
      simpa only [Option.some.injEq,decide_eq_false_iff_not,hs.capacity] using hfalse
    omega
  have hS : S=0 := hpot.resolve_right (by omega)
  subst S
  refine ⟨τ,R,?_,hs,?_,hicN,hv,hin,hout⟩
  · exact hr.mono (by simp only [Cond.size,Expr.size,hi,Nat.sub_zero,Nat.add_mul,Nat.mul_add];omega)
  · simpa only [gcd_zero_right] using hg

end Mathproof.Problem18IMPPolynomialGCDLoop20261001
end

-- Module 954/1686: Mathproof.Meta.Problem18IMPPolynomialMonic20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialMonic20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001

/-- Compute 1-lc(P)⁻¹ with native calls, then subtract that multiple of the
saved polynomial copy. All source code is independent of the field. -/
def core (q : RNames) (D S L : Expr) : Com :=
  .seq (mcall canonical q (Problem18IMPFieldPower20261001.invRoutine canonical) L L (.lit 1))
    (.seq (mcall canonical q (Problem18IMPFieldMultiplication20261001.mulCore canonical canonical.mem) L (.lit 1) (.lit 3))
      (.seq (mcall canonical q (Problem18IMPFieldAddition20261001.subRoutine canonical) (.lit 3) (.lit 1) (.lit 2))
        (Problem18IMPPolynomialShift20261001.program q D S)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def budget (D S L : Expr) (N : Nat) : Nat :=
  100+3*L.size+1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)+10000*(F.e+1)^2+
    1000*(F.e+1)+Problem18IMPPolynomialShift20261001.budget F D S N

/-- Native monic normalization from a genuinely stored copy of P.
The caller constructs that copy by the audited copy loop. -/
theorem core_run (q : RNames) (hq : q.Valid canonical) (D S L : Expr)
    (hDvars : VarsIn q.fixed D) (hSvars : VarsIn q.fixed S) (hLvars : VarsIn q.fixed L)
    {B Sn dp sp lp N : Nat} {σ : Env} (h : Slots F canonical q.WS Sn B σ)
    (P : K[X]) (hP : P≠0)
    (hD : D.evalB B σ=some dp) (hS : S.evalB B σ=some sp) (hL : L.evalB B σ=some lp)
    (hN : σ.vars q.N=N) (hdfit : dp+N ≤ Sn) (hsfit : sp+N ≤ Sn) (hlfit : lp<Sn)
    (hd5 : 5 ≤ dp) (hs5 : 5 ≤ sp) (hl5 : 5 ≤ lp)
    (hsep : dp+N ≤ sp ∨ sp+N ≤ dp)
    (hpc : ∀ i<N, val F canonical q.WS σ (dp+i)=P.coeff (N-1-i))
    (hqc : ∀ i<N, val F canonical q.WS σ (sp+i)=P.coeff (N-1-i))
    (hlc : val F canonical q.WS σ lp=P.leadingCoeff) :
    ∃ τ, Run B (core q D S L) σ τ (budget F D S L N) ∧ Slots F canonical q.WS Sn B τ ∧
      (∀ i<N, val F canonical q.WS τ (dp+i)=(normalize P).coeff (N-1-i)) ∧
      (∀ i<N, val F canonical q.WS τ (sp+i)=P.coeff (N-1-i)) ∧
      (∀ x, x ∉ regNames canonical → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hb := h.slots_word
  have hLA : NoVar canonical.aBase L := noVar_of_varsIn
    (fun hx => hq.not_aBase (q.fixed_sub _ hx)) L hLvars
  obtain ⟨σ1,hr1,hv1,hc1⟩ := slot_call F canonical (fieldMacros F).inv_spec h L L (.lit 1)
    hL hL (evalB_lit (by omega)) hLA trivial trivial hlfit hlfit (by omega) (by omega) (by omega)
  have regs1 := call_regs hq hc1
  have fix1 : ∀ x∈q.fixed, σ1.vars x=σ.vars x := fun x hx => regs1 x (q.fixed_sub x hx)
  have hL1 : L.evalB B σ1=some lp := by rw [evalB_congr_varsIn fix1 L hLvars];exact hL
  obtain ⟨σ2,hr2,hv2,hc2⟩ := slot_call F canonical (fieldMacros F).mul_spec hc1.slots L (.lit 1) (.lit 3)
    hL1 (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    hlfit (by omega) (by omega) (by omega) (by decide)
  obtain ⟨σ3,hr3,hv3,hc3⟩ := slot_call F canonical (fieldMacros F).sub_spec hc2.slots (.lit 3) (.lit 1) (.lit 2)
    (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    (by omega) (by omega) (by omega) (by decide) (by decide)
  have mem3 (t : Nat) (ht : t<Sn) (ht5 : 5 ≤ t) : val F canonical q.WS σ3 t=val F canonical q.WS σ t :=
    (call_val hc3 ht (by omega)).trans ((call_val hc2 ht (by omega)).trans (call_val hc1 ht (by omega)))
  have factor : val F canonical q.WS σ3 2=1-P.leadingCoeff⁻¹ := by
    rw [hv3,hv2,call_val hc2 (by omega) (by decide),hv1,
      call_val hc1 hlfit (by omega),hlc]
    rw [mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hP)]
  have fix3 : ∀ x∈q.fixed, σ3.vars x=σ.vars x := by
    intro x hx
    exact (call_regs hq hc3 x (q.fixed_sub x hx)).trans
      ((call_regs hq hc2 x (q.fixed_sub x hx)).trans (fix1 x hx))
  have hD3 : D.evalB B σ3=some (dp+0) := by
    rw [evalB_congr_varsIn fix3 D hDvars,Nat.add_zero];exact hD
  have hS3 : S.evalB B σ3=some sp := by rw [evalB_congr_varsIn fix3 S hSvars];exact hS
  have hN3 : σ3.vars q.N=N := (fix3 _ (by simp [RNames.fixed])).trans hN
  obtain ⟨τ,hr,ht,hpo,hqo,hvars,hin,hout⟩ :=
    Problem18IMPPolynomialShift20261001.shifted_subtract_run F q hq D S hDvars hSvars hc3.slots
      hD3 hS3 hN3 hdfit hsfit hd5 hs5 (by omega) hsep
      (fun i => P.coeff (N-1-i)) (fun i => P.coeff (N-1-i)) (1-P.leadingCoeff⁻¹)
      (fun i hi => (mem3 _ (by omega) (by omega)).trans (hpc i hi))
      (fun i hi => (mem3 _ (by omega) (by omega)).trans (hqc i hi)) factor
  refine ⟨τ,?_,ht,?_,hqo,?_,hin.trans (hc3.inp.trans (hc2.inp.trans hc1.inp)),
    hout.trans (hc3.out.trans (hc2.out.trans hc1.out))⟩
  · exact (hr1.seq (hr2.seq (hr3.seq hr))).mono (by
      change (15+L.size+L.size+1+1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1))+
        ((15+L.size+1+1+10000*(F.e+1)^2)+
          ((15+1+1+1+1000*(F.e+1))+Problem18IMPPolynomialShift20261001.budget F D S N)) ≤ _
      unfold budget
      omega)
  · intro i hi
    rw [hpo i hi,if_pos (by omega),Nat.sub_zero,normalize_apply,Polynomial.coe_normUnit_of_ne_zero hP,
      coeff_mul_C]
    ring
  · intro x hx hj
    exact (hvars x hx hj).trans ((call_regs_all hc3 x hx).trans
      ((call_regs_all hc2 x hx).trans (call_regs_all hc1 x hx)))

end Mathproof.Problem18IMPPolynomialMonic20261001
end

-- Module 955/1686: Mathproof.Meta.Problem18IMPPolynomialMonicSetup20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialMonicSetup20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPPolynomialRemainderSetup20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPPolynomialSwap20261001

def prepare (q : RNames) : Com :=
  .seq (.assign q.N (.var q.n)) (copy q (second q) (first q))
def leading (q : RNames) : Expr := plus (second q) (.var q.pv)
def resetZero (q : RNames) : Com :=
  mcall canonical q (Problem18IMPFieldAddition20261001.subRoutine canonical) (.lit 1) (.lit 1) (.lit 0)
def active (q : RNames) : Com :=
  .seq (Problem18IMPPolynomialMonic20261001.core q (first q) (second q) (leading q)) (resetZero q)
def routine (q : RNames) : Com :=
  .seq (prepare q) (.seq (scanDivisor q) (.ite (.eq (.var q.f) (.lit 1)) (active q) .skip))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

noncomputable def prepareBudget (q : RNames) (N : Nat) : Nat :=
  2+copyCost (fieldMacros F) (second q) (first q) N

/-- The duplicate used by normalization is built by the literal copy program. -/
theorem prepare_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N≤Sn) :
    ∃ τ, Run B (prepare q) σ τ (prepareBudget F q N) ∧ Buffers F q Sn B N P P τ ∧
      τ.vars q.N=N ∧
      (∀ x, x ∉ regNames canonical → x≠q.N → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hnq : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hNW : q.N≠q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnN : q.n≠q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  let ξ := σ.setVar q.N N
  have hb : Buffers F q Sn B N P Q ξ := Buffers.setVar F q h hnq hNW hnN
  have hw : ξ.vars q.N=N := by simp [ξ]
  have ha : Run B (.assign q.N (.var q.n)) σ ξ 2 := by
    apply Run.assign
    simpa only [h.capacity] using evalB_var (B:=B) (σ:=σ) (x:=q.n)
      (by rw [h.capacity];have := h.slots.slots_word;omega)
  have hl : ∀ x∈q.fixed, x∉regNames canonical ∧ x≠q.j := by
    intro x hx
    refine ⟨hq.2 x (q.fixed_sub x hx),?_⟩
    simp only [RNames.fixed,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact hq.ne_of (by intro he;simp [RNames.list,he])
  have e1 : VarsIn q.fixed (first q) := by simp [first,plus,VarsIn,RNames.fixed]
  have e2 : VarsIn q.fixed (second q) := by simp [second,first,plus,VarsIn,RNames.fixed]
  have had := addresses q hb.capacity hfit hb.slots.slots_word
  obtain ⟨τ,hr,hs,hv,hframe,hvars,_,_,hin,hout⟩ := copy_run (fieldMacros F) q hq q.fixed hl
    (second q) (first q) e2 e1 hb.slots had.2.1 had.1 hw (by omega) (by omega) (Or.inr (by omega))
  refine ⟨τ,?_,⟨hs,?_,?_,?_,?_,h.fit,h.firstCapacity,h.firstCapacity⟩,?_,?_,hin,hout⟩
  · simpa only [prepare,prepareBudget,copy_eq F] using ha.seq hr
  · exact (hvars _ (hq.2 _ (by simp [RNames.list]))
      (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hb.capacity
  · rw [hframe 0 (by omega) (Or.inl (by omega))];exact hb.zero
  · intro i hi
    rw [hframe _ (by omega) (Or.inl (by omega))];exact hb.first i hi
  · intro i hi;rw [hv i hi];exact hb.first i hi
  · exact (hvars _ hnq (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw
  · intro x hx hxN hxj
    rw [hvars x hx hxj]
    simp only [ξ,vars_setVar,if_neg hxN]

/-- An explicit native reset reestablishes the reserved zero slot while
preserving every polynomial coefficient. -/
theorem resetZero_run (q : RNames) (hq : q.Valid canonical)
    {B Sn : Nat} {σ : Env} (h : Slots F canonical q.WS Sn B σ) (hSn : 2≤Sn) :
    ∃ τ, Run B (resetZero q) σ τ (18+1000*(F.e+1)) ∧ Slots F canonical q.WS Sn B τ ∧
      val F canonical q.WS τ 0=0 ∧
      (∀ t<Sn, t≠0 → val F canonical q.WS τ t=val F canonical q.WS σ t) ∧
      (∀ x, x∉regNames canonical → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hb := h.slots_word
  obtain ⟨τ,hr,hv,hc⟩ := slot_call F canonical (fieldMacros F).sub_spec h (.lit 1) (.lit 1) (.lit 0)
    (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    (by omega) (by omega) (by omega) (by decide) (by decide)
  refine ⟨τ,hr,hc.slots,?_,fun t ht hn => call_val hc ht hn,fun x hx => call_regs_all hc x hx,hc.inp,hc.out⟩
  simpa only [sub_self] using hv

noncomputable def activeBudget (q : RNames) (N : Nat) : Nat :=
  Problem18IMPPolynomialMonic20261001.budget F (first q) (second q) (leading q) N+18+1000*(F.e+1)

/-- Concrete normalization of the prepared nonzero polynomial. -/
theorem active_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P : K[X]} {σ : Env} (h : Buffers F q Sn B N P P σ)
    (hfit : 5+N+N+N+N≤Sn) (hw : σ.vars q.N=N) (hp0 : P≠0)
    (hpv : σ.vars q.pv=N-1-P.natDegree) :
    ∃ τ, Run B (active q) σ τ (activeBudget F q N) ∧
      Buffers F q Sn B N (normalize P) P τ ∧
      (∀ x, x∉regNames canonical → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hn : P.natDegree<N := h.firstCapacity.resolve_left hp0
  have had := addresses q h.capacity hfit h.slots.slots_word
  have he : (Expr.var q.pv).evalB B σ=some (N-1-P.natDegree) := by
    simpa only [hpv] using evalB_var (B:=B) (σ:=σ) (x:=q.pv)
      (by rw [hpv];have := h.slots.slots_word;omega)
  have hl : (leading q).evalB B σ=some (5+N+N+(N-1-P.natDegree)) :=
    evalB_bin (op:=Bop.add) had.2.1 he (by change 5+N+N+(N-1-P.natDegree)<B;have := h.slots.slots_word;omega)
  have hlc : val F canonical q.WS σ (5+N+N+(N-1-P.natDegree))=P.leadingCoeff := by
    rw [h.second _ (by omega)]
    have hi : N-1-(N-1-P.natDegree)=P.natDegree := by omega
    rw [hi,coeff_natDegree]
  obtain ⟨ξ,hr,hs,hp,hqcopy,hv,hin,hout⟩ := Problem18IMPPolynomialMonic20261001.core_run F q hq
    (first q) (second q) (leading q)
    (by simp [first,plus,VarsIn,RNames.fixed])
    (by simp [second,first,plus,VarsIn,RNames.fixed])
    (by simp [leading,second,first,plus,VarsIn,RNames.fixed])
    h.slots P hp0 had.1 had.2.1 hl hw (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) h.first h.second hlc
  obtain ⟨τ,hz,hst,hzero,hmem,hvars,hiz,hoz⟩ := resetZero_run F q hq hs (by omega)
  refine ⟨τ,(hr.seq hz).mono (by unfold activeBudget;omega),⟨hst,?_,hzero,?_,?_,h.fit,?_,h.firstCapacity⟩,
    ?_,hiz.trans hin,hoz.trans hout⟩
  · exact ((hvars _ (hq.2 _ (by simp [RNames.list]))).trans
      (hv _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he])))).trans h.capacity
  · intro i hi;rw [hmem _ (by omega) (by omega)];exact hp i hi
  · intro i hi;rw [hmem _ (by omega) (by omega)];exact hqcopy i hi
  · right
    rw [natDegree_eq_of_degree_eq (degree_normalize (p:=P))]
    exact hn
  · intro x hx hj;exact (hvars x hx).trans (hv x hx hj)

noncomputable def routineBudget (q : RNames) (N : Nat) : Nat :=
  prepareBudget F q N+(52+1000*(F.e+1))*(N+1)+10+activeBudget F q N

/-- The full static monic-normalization routine constructs its saved copy,
recognizes zero, and executes the real coefficient updates. -/
theorem routine_run (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N≤Sn) :
    ∃ τ, Run B (routine q) σ τ (routineBudget F q N) ∧
      Buffers F q Sn B N (normalize P) P τ ∧
      (∀ x, x∉regNames canonical → x∉q.list → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have h1B : 1<B := by have := h.slots.slots_word;omega
  obtain ⟨ξ,hp,hb,_,hpvars,hip,hop⟩ := prepare_run F q hq h hfit
  obtain ⟨ζ,hs,hbz,hwz,hflag,hsvars,his,hos⟩ := scanDivisor_run F q hq hb
  have hkeep (x : String) (hx : x∉regNames canonical) (hl : x∉q.list) : ζ.vars x=σ.vars x := by
    have hne : x≠q.N ∧ x≠q.j := by
      simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hl
      tauto
    refine (hsvars x hx ?_).trans (hpvars x hx hne.1 hne.2)
    simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hl
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    tauto
  rcases hflag with ⟨hf,hP⟩|⟨hf,hP,hpv⟩
  · have he : (Expr.var q.f).evalB B ζ=some 0 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ζ) (x:=q.f) (by rw [hf];omega)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ζ=some false := evalB_condEq he (evalB_lit h1B)
    refine ⟨ζ,?_,?_,hkeep,his.trans hip,hos.trans hop⟩
    · exact (hp.seq (hs.seq (Run.ite_false hc Run.skip))).mono
        (by simp only [routineBudget,Cond.size,Expr.size];omega)
    · simpa only [hP,normalize_zero] using hbz
  · obtain ⟨τ,ha,ht,havars,hia,hoa⟩ := active_run F q hq hbz hfit hwz hP hpv
    have he : (Expr.var q.f).evalB B ζ=some 1 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ζ) (x:=q.f) (by rw [hf];exact h1B)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ζ=some true := evalB_condEq he (evalB_lit h1B)
    refine ⟨τ,?_,ht,?_,hia.trans (his.trans hip),hoa.trans (hos.trans hop)⟩
    · exact (hp.seq (hs.seq (Run.ite_true hc ha))).mono
        (by simp only [routineBudget,Cond.size,Expr.size];omega)
    · intro x hx hl
      exact (havars x hx (by intro he;subst x;exact hl (by simp [RNames.list]))).trans (hkeep x hx hl)

end Mathproof.Problem18IMPPolynomialMonicSetup20261001
end

-- Module 956/1686: Mathproof.Meta.Problem18IMPPolynomialGCD20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPolynomialGCD20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialRemainderSetup20261001
open Problem18IMPPolynomialGCDLoop20261001

/-- One field-independent static program for the normalized polynomial gcd. -/
def routine (q : RNames) (counter : String) : Com :=
  .seq (.assign counter (.lit 0))
    (.seq (Problem18IMPPolynomialGCDLoop20261001.loop q counter)
      (Problem18IMPPolynomialMonicSetup20261001.routine q))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def budget (q : RNames) (N : Nat) : Nat :=
  2+((8+Problem18IMPPolynomialEuclidStep20261001.budget F q N)*N+4)+
    Problem18IMPPolynomialMonicSetup20261001.routineBudget F q N

/-- Actual bounded native gcd, all fields and all padded input polynomials,
including both zeros and zero capacity. The scalar routines and controller are
literal programs; no execution premise or arithmetic oracle is supplied. -/
theorem routine_run (q : RNames) (hq : q.Valid canonical) (counter : String) (hc : Fresh q counter)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N≤Sn) :
    ∃ τ R, Run B (routine q counter) σ τ (budget F q N) ∧
      Buffers F q Sn B N (gcd P Q) R τ ∧
      (∀ x, x∉regNames canonical → x∉q.list → x≠counter → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ := σ.setVar counter 0
  have hb : Buffers F q Sn B N P Q ξ := Buffers.setFresh F q counter hc h
  have hz : ξ.vars counter=0 := by simp [ξ]
  have hi : Run B (.assign counter (.lit 0)) σ ξ 2 :=
    Run.assign (evalB_lit (by have := h.slots.slots_word;omega))
  obtain ⟨ζ,R,hl,hs,hg,_,hv,hin,hout⟩ := Problem18IMPPolynomialGCDLoop20261001.loop_run F q hq counter hc hb hfit hz
  obtain ⟨τ,hm,ht,hvm,hinm,houtm⟩ := Problem18IMPPolynomialMonicSetup20261001.routine_run F q hq hs hfit
  refine ⟨τ,R,(hi.seq (hl.seq hm)).mono (by unfold budget;omega),?_,?_,hinm.trans hin,houtm.trans hout⟩
  · simpa only [hg] using ht
  · intro x hx hlist hxc
    rw [hvm x hx hlist,hv x hx hlist hxc]
    simp only [ξ,vars_setVar,if_neg hxc]

end Mathproof.Problem18IMPPolynomialGCD20261001
end

-- Module 957/1686: Mathproof.Meta.Problem18IMPPolynomialRemainderFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialRemainderFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPPolynomialShift20261001 Problem18IMPPolynomialRemainder20261001
open Problem18IMPPolynomialRemainderControl20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem cancelBranch_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hp0 : P ≠ 0) (hd : Q.natDegree ≤ P.natDegree)
    (hpv : σ.vars q.pv = N-1-P.natDegree) :
    ∃ τ, Run B (cancelBranch q) σ τ
        (Problem18IMPPolynomialCancel20261001.budget F (dst q) (src q) (Q.natDegree+1)+6) ∧
      Stored F q Sn B N (Problem18PolynomialDivisionState20261001.cancel P Q) Q τ ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ t<Sn,5+N+N+N≤t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hPN : P.natDegree < N := h.firstCapacity.resolve_left hp0
  have hQN := h.secondCapacity
  have hSB := h.slots.slots_word
  have hNB : N < B := by have := h.fit;omega
  have nq : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nW : q.N ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have nn : q.n ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have np : q.pv ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have nw : q.w ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have nu : q.u ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have nJ : q.N ≠ q.j := hq.ne_of (by intro he;simp [RNames.list,he])
  have width : N-(N-1-Q.natDegree) = Q.natDegree+1 := by omega
  let σ1 := σ.setVar q.N (Q.natDegree+1)
  have hS1 : Slots F canonical q.WS Sn B σ1 := Slots.setVar F canonical h.slots nq nW _
  have hv1 (t : Nat) : val F canonical q.WS σ1 t = val F canonical q.WS σ t :=
    val_setVar F canonical nW σ _ t
  have hn1 : σ1.vars q.n = N := by simp only [σ1,vars_setVar,if_neg nn,h.capacity]
  have hp1 : σ1.vars q.pv = N-1-P.natDegree := by simp only [σ1,vars_setVar,if_neg np,hpv]
  have hw1 : σ1.vars q.w = N-1-Q.natDegree := by simp only [σ1,vars_setVar,if_neg nw,h.divisorIndex]
  have hu1 : σ1.vars q.u = 0 := by simp only [σ1,vars_setVar,if_neg nu,h.row]
  have hN1 : σ1.vars q.N = Q.natDegree+1 := by simp [σ1]
  have hprep : Run B (.assign q.N (.sub (.var q.n) (.var q.w))) σ σ1 4 := by
    apply Run.assign
    have en : (Expr.var q.n).evalB B σ = some N := by
      simpa only [h.capacity] using (evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [h.capacity];exact hNB))
    have ew : (Expr.var q.w).evalB B σ = some (N-1-Q.natDegree) := by
      simpa only [h.divisorIndex] using (evalB_var (B:=B) (σ:=σ) (x:=q.w) (by rw [h.divisorIndex];omega))
    simpa only [Bop.apply,width] using (evalB_bin (op:=Bop.sub) en ew (by change N-(N-1-Q.natDegree) < B;omega))
  have haddr := address_eval q hn1 hp1 hw1 (by omega) (by omega) h.fit hSB
  have hdv : VarsIn q.fixed (dst q) := by simp [dst,plus,VarsIn,RNames.fixed]
  have hsv : VarsIn q.fixed (src q) := by simp [src,plus,VarsIn,RNames.fixed]
  have hfirst : ∀ i < N, val F canonical q.WS σ1 (5+N+i) = P.coeff (N-1-i) := by
    intro i hi;rw [hv1];exact h.first i hi
  have hsecond : ∀ i < Q.natDegree+1,
      val F canonical q.WS σ1 (5+N+N+(N-1-Q.natDegree)+i) = Q.coeff (Q.natDegree-i) := by
    intro i hi
    rw [hv1]
    have he : 5+N+N+(N-1-Q.natDegree)+i = 5+N+N+((N-1-Q.natDegree)+i) := by omega
    rw [he,h.second _ (by omega)]
    congr 1
    omega
  obtain ⟨ξ,hrun,hs,hP,hQ,hdrop,hmod,hmem,hvars,hin,hout⟩ :=
    Problem18IMPPolynomialCancelBridge20261001.descending_run F q hq (dst q) (src q) hdv hsv hS1
      P Q hp0 h.divisorNonzero hPN hd haddr.1 haddr.2 hN1 (by have := h.fit;omega)
      (by have := h.fit;omega) (by omega) (by omega) (Or.inl (by omega)) hfirst hsecond
  have reg (x : String) (hx : x ∈ q.list) (hxj : x ≠ q.j) : ξ.vars x = σ1.vars x :=
    hvars x (hq.2 x hx) hxj
  have hξn : ξ.vars q.n = N := (reg _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hn1
  have hrst : Run B (.assign q.N (.var q.n)) ξ (ξ.setVar q.N N) 2 := by
    apply Run.assign
    simpa only [hξn] using (evalB_var (B:=B) (σ:=ξ) (x:=q.n) (by rw [hξn];exact hNB))
  let τ := ξ.setVar q.N N
  have hτval (t : Nat) : val F canonical q.WS τ t = val F canonical q.WS ξ t :=
    val_setVar F canonical nW ξ _ t
  have hreg (x : String) (hx : x ∉ regNames canonical) (hxj : x ≠ q.j) : τ.vars x = σ.vars x := by
    by_cases hxN : x = q.N
    · subst x;simp [τ,h.width]
    · simp only [τ,vars_setVar,if_neg hxN]
      rw [hvars x hx hxj]
      simp only [σ1,vars_setVar,if_neg hxN]
  refine ⟨τ,?_,?_,hreg,hin,hout,?_⟩
  · exact (hprep.seq (hrun.seq hrst)).mono (by omega)
  · constructor
    · exact Slots.setVar F canonical hs nq nW _
    · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.capacity
    · simp [τ]
    · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.row
    · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.divisorIndex
    · rw [hτval,hmem 0 (by have := h.fit;omega) (Or.inl (by omega)) (by decide) (by decide) (by decide) (by decide),hv1]
      exact h.zero
    · intro i hi;rw [hτval];exact hP i hi
    · intro i hi
      rw [hτval,hmem _ (by have := h.fit;omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega),hv1]
      exact h.second i hi
    · exact h.fit
    · by_cases hz : Problem18PolynomialDivisionState20261001.cancel P Q = 0
      · exact Or.inl hz
      · right
        rw [degree_eq_natDegree hp0] at hdrop
        exact ((natDegree_lt_iff_degree_lt hz).mpr hdrop).trans hPN
    · exact hQN
    · exact h.divisorNonzero

  · intro t ht hafter
    rw [hτval,hmem t ht (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega),hv1]

theorem scan_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ) :
    ∃ τ, Run B (leadingProgram q) σ τ ((52+1000*(F.e+1))*(N+1)) ∧
      Stored F q Sn B N P Q τ ∧
      ((τ.vars q.f = 0 ∧ P = 0) ∨
        (τ.vars q.f = 1 ∧ P ≠ 0 ∧ τ.vars q.pv = N-1-P.natDegree)) ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.i → x ≠ q.f → x ≠ q.pv → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ t, val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have htail : ∀ i, N ≤ i → P.coeff i = 0 := by
    intro i hi
    rcases h.firstCapacity with hz | hn
    · simp [hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : ∀ i < N, val F canonical q.WS σ (rowStart N 0+i) = P.coeff (N-1-i) := by
    simpa only [rowStart,zero_mul,Nat.add_zero] using h.first
  obtain ⟨τ,hr,hs,hmem,hscan,hvars,hin,hout⟩ := leading_run F q hq h.slots
    h.width h.capacity h.row (by have := h.fit;unfold rowStart;omega) h.zero
    (by have := h.slots.slots_word;have := h.fit;omega) P htail hcoeff
  have keep (x : String) (hx : x ∈ q.list)
      (hi : x ≠ q.i) (hf : x ≠ q.f) (hp : x ≠ q.pv) : τ.vars x = σ.vars x :=
    hvars x (hq.2 x hx) hi hf hp
  have hN : τ.vars q.N = σ.vars q.N := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have hn : τ.vars q.n = σ.vars q.n := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have hu : τ.vars q.u = σ.vars q.u := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have hw : τ.vars q.w = σ.vars q.w := keep _ (by simp [RNames.list])
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  refine ⟨τ,hr,?_,?_,hvars,hin,hout,hmem⟩
  · exact ⟨hs,hn.trans h.capacity,hN.trans h.width,hu.trans h.row,hw.trans h.divisorIndex,
      (hmem 0).trans h.zero,fun i hi => (hmem _).trans (h.first i hi),
      fun i hi => (hmem _).trans (h.second i hi),h.fit,h.firstCapacity,h.secondCapacity,h.divisorNonzero⟩
  · rcases hscan with hh | ⟨hf,hpv,hp,hdeg,_⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hf,hp,by omega⟩

end Mathproof.Problem18IMPPolynomialRemainderFrame20261002
end

-- Module 958/1686: Mathproof.Meta.Problem18IMPPolynomialRemainderControlFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialRemainderControlFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPPolynomialShift20261001 Problem18IMPPolynomialRemainder20261001
open Problem18IMPPolynomialRemainderControl20261001 Problem18IMPPolynomialRemainderFrame20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

private theorem choiceCancelCost (q : RNames) {k K : Nat} (h : k ≤ K) :
    1 + (Cond.eq (.var q.f) (.lit 1)).size +
      (1 + (Cond.lt (.var q.pv) (plus (.var q.w) (.lit 1))).size + (k + 6)) ≤ K + 30 := by
  simp only [Cond.size, Expr.size, plus]
  omega

private theorem choiceFirstSkipCost (q : RNames) (k : Nat) :
    1 + (Cond.eq (.var q.f) (.lit 1)).size + 1 ≤ k + 30 := by
  simp only [Cond.size, Expr.size]
  omega

private theorem choiceSecondSkipCost (q : RNames) (k : Nat) :
    1 + (Cond.eq (.var q.f) (.lit 1)).size +
      (1 + (Cond.lt (.var q.pv) (plus (.var q.w) (.lit 1))).size + 1) ≤ k + 30 := by
  simp only [Cond.size, Expr.size, plus]
  omega

theorem choice_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hscan : (σ.vars q.f = 0 ∧ P = 0) ∨
      (σ.vars q.f = 1 ∧ P ≠ 0 ∧ σ.vars q.pv = N-1-P.natDegree)) :
    ∃ τ R, Run B (choice q) σ τ (branchBudget F q N) ∧ Stored F q Sn B N R Q τ ∧
      Transition P Q R ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ t<Sn,5+N+N+N≤t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hb := h.slots.slots_word
  have hn := h.secondCapacity
  have hNB : N < B := by have := h.fit;omega
  have e1 : (Expr.lit 1).evalB B σ = some 1 := evalB_lit (by omega)
  rcases hscan with ⟨hf,hz⟩ | ⟨hf,hp,hpv⟩
  · have ef : (Expr.var q.f).evalB B σ = some 0 := by
      simpa only [hf] using (evalB_var (B:=B) (σ:=σ) (x:=q.f) (by rw [hf];omega))
    have ec : (Cond.eq (.var q.f) (.lit 1)).evalB B σ = some false := by
      simpa using evalB_condEq ef e1
    refine ⟨σ,P,?_,h,Or.inl ⟨rfl,Or.inl hz⟩,fun _ _ _ => rfl,rfl,rfl,fun _ _ _ => rfl⟩
    exact (Run.ite_false ec Run.skip).mono (choiceFirstSkipCost q _)
  · have hpN : P.natDegree < N := h.firstCapacity.resolve_left hp
    have ef : (Expr.var q.f).evalB B σ = some 1 := by
      simpa only [hf] using (evalB_var (B:=B) (σ:=σ) (x:=q.f) (by rw [hf];omega))
    have ec : (Cond.eq (.var q.f) (.lit 1)).evalB B σ = some true := by
      simpa using evalB_condEq ef e1
    have ep : (Expr.var q.pv).evalB B σ = some (N-1-P.natDegree) := by
      simpa only [hpv] using (evalB_var (B:=B) (σ:=σ) (x:=q.pv) (by rw [hpv];omega))
    have ew : (Expr.var q.w).evalB B σ = some (N-1-Q.natDegree) := by
      simpa only [h.divisorIndex] using (evalB_var (B:=B) (σ:=σ) (x:=q.w) (by rw [h.divisorIndex];omega))
    have ew1 := evalB_bin (op:=Bop.add) ew e1 (by change N-1-Q.natDegree+1 < B;omega)
    by_cases hd : Q.natDegree ≤ P.natDegree
    · have elt : (Cond.lt (.var q.pv) (plus (.var q.w) (.lit 1))).evalB B σ = some true := by
        have hh : N-1-P.natDegree < N-1-Q.natDegree+1 := by omega
        simpa only [plus,Bop.apply,decide_eq_true hh] using evalB_condLt ep ew1
      obtain ⟨τ,hr,hs,hvars,hi,ho,hmem⟩ := cancelBranch_run_framed F q hq h hp hd hpv
      refine ⟨τ,_,?_,hs,Or.inr ⟨rfl,hp,hd⟩,hvars,hi,ho,hmem⟩
      have hc := cancelBudget_mono F (dst q) (src q) (show Q.natDegree+1 ≤ N by omega)
      exact (Run.ite_true ec (Run.ite_true elt hr)).mono
        (choiceCancelCost q hc)
    · have elt : (Cond.lt (.var q.pv) (plus (.var q.w) (.lit 1))).evalB B σ = some false := by
        have hh : ¬N-1-P.natDegree < N-1-Q.natDegree+1 := by omega
        simpa only [plus,Bop.apply,decide_eq_false hh] using evalB_condLt ep ew1
      refine ⟨σ,P,?_,h,Or.inl ⟨rfl,Or.inr (by omega)⟩,fun _ _ _ => rfl,rfl,rfl,fun _ _ _ => rfl⟩
      exact (Run.ite_true ec (Run.ite_false elt Run.skip)).mono
        (choiceSecondSkipCost q _)

theorem body_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hc : σ.vars q.c < N) :
    ∃ τ R, Run B (Problem18IMPPolynomialRemainder20261001.body q) σ τ (bodyBudget F q N) ∧
      Stored F q Sn B N R Q τ ∧ Transition P Q R ∧
      τ.vars q.c = σ.vars q.c+1 ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.moving → x ≠ q.c → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ t<Sn,5+N+N+N≤t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  obtain ⟨σ1,hr1,hs1,hscan,hv1,hi1,ho1,hmem1⟩ := scan_run_framed F q hq h
  obtain ⟨σ2,R,hr2,hs2,htrans,hv2,hi2,ho2,hmem2⟩ := choice_run_framed F q hq hs1 hscan
  have hcs : q.c ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hci : q.c ≠ q.i := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcf : q.c ≠ q.f := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcp : q.c ≠ q.pv := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcj : q.c ≠ q.j := hq.ne_of (by intro he;simp [RNames.list,he])
  have hcounter : σ2.vars q.c = σ.vars q.c :=
    (hv2 _ hcs hcj).trans (hv1 _ hcs hci hcf hcp)
  have hNB : N < B := by have := h.slots.slots_word;have := h.fit;omega
  have einc : (plus (.var q.c) (.lit 1)).evalB B σ2 = some (σ.vars q.c+1) := by
    have ec : (Expr.var q.c).evalB B σ2 = some (σ.vars q.c) := by
      simpa only [hcounter] using (evalB_var (B:=B) (σ:=σ2) (x:=q.c) (by rw [hcounter];omega))
    exact evalB_bin (op:=Bop.add) ec (evalB_lit (by omega)) (by change σ.vars q.c+1 < B;omega)
  have hr3 : Run B (.assign q.c (plus (.var q.c) (.lit 1))) σ2
      (σ2.setVar q.c (σ.vars q.c+1)) 4 := Run.assign einc
  refine ⟨σ2.setVar q.c (σ.vars q.c+1),R,?_,Stored.setCounter F q hq hs2,htrans,?_,?_,hi2.trans hi1,ho2.trans ho1,?_⟩
  · exact (hr1.seq (hr2.seq hr3)).mono (by unfold bodyBudget;omega)
  · simp
  · intro x hx hm hxc
    have hxi : x ≠ q.i := fun he => hm (he ▸ by simp [RNames.moving])
    have hxf : x ≠ q.f := fun he => hm (he ▸ by simp [RNames.moving])
    have hxp : x ≠ q.pv := fun he => hm (he ▸ by simp [RNames.moving])
    have hxj : x ≠ q.j := fun he => hm (he ▸ by simp [RNames.moving])
    simp only [vars_setVar,if_neg hxc]
    exact (hv2 x hx hxj).trans (hv1 x hx hxi hxf hxp)

  · intro t ht hafter
    rw [val_setVar F canonical (hq.ne_of (by intro he;simp [RNames.list,he]))]
    exact (hmem2 t ht hafter).trans (hmem1 t)

theorem loop_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Stored F q Sn B N P Q σ)
    (hc0 : σ.vars q.c = 0) :
    ∃ τ, Run B (.while (.lt (.var q.c) (.var q.n))
        (Problem18IMPPolynomialRemainder20261001.body q)) σ τ ((4+bodyBudget F q N)*N+4) ∧
      Stored F q Sn B N (P % Q) Q τ ∧ τ.vars q.c = N ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.moving → x ≠ q.c → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ t<Sn,5+N+N+N≤t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  let I : Env → Prop := fun ξ => ∃ R : K[X], Stored F q Sn B N R Q ξ ∧ R % Q = P % Q ∧
    ξ.vars q.c ≤ N ∧ (R = 0 ∨ R.natDegree < Q.natDegree ∨ R.natDegree+ξ.vars q.c < N) ∧
    (∀ x, x ∉ regNames canonical → x ∉ q.moving → x ≠ q.c → ξ.vars x = σ.vars x) ∧
    ξ.inp = σ.inp ∧ ξ.out = σ.out ∧
    (∀ t<Sn,5+N+N+N≤t → val F canonical q.WS ξ t=val F canonical q.WS σ t)
  have hNB : N < B := by have := h.slots.slots_word;have := h.fit;omega
  have hI : I σ := by
    refine ⟨P,h,rfl,by omega,?_,fun _ _ _ _ => rfl,rfl,rfl,fun _ _ _ => rfl⟩
    rcases h.firstCapacity with hz | hn
    · exact Or.inl hz
    · exact Or.inr (Or.inr (by omega))
  have hdef : ∀ ξ, I ξ → ∃ v, (Cond.lt (.var q.c) (.var q.n)).evalB B ξ = some v := by
    rintro ξ ⟨R,hs,_,hc,_,_,_,_,_⟩
    exact evalB_condLt_vars (by omega) (by rw [hs.capacity];exact hNB)
  have hstep : ∀ ξ, I ξ → (Cond.lt (.var q.c) (.var q.n)).evalB B ξ = some true →
      ∃ ζ, Run B (Problem18IMPPolynomialRemainder20261001.body q) ξ ζ (bodyBudget F q N) ∧
        I ζ ∧ N-ζ.vars q.c < N-ξ.vars q.c := by
    rintro ξ ⟨R,hs,hmod,hc,hpot,hvars,hin,hout,hframe⟩ he
    have hct : ξ.vars q.c < N := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at he
      simpa only [Option.some.injEq,decide_eq_true_eq,hs.capacity] using he
    obtain ⟨ζ,R',hr,hs',htrans,hc',hv,hi,ho,hmem⟩ := body_run_framed F q hq hs hct
    have hrmod : R' % Q = P % Q := by
      rcases htrans with ⟨hR,_⟩ | ⟨hR,_,_⟩
      · rw [hR];exact hmod
      · rw [hR,Problem18PolynomialDivisionState20261001.cancel_mod];exact hmod
    have hpot' : R' = 0 ∨ R'.natDegree < Q.natDegree ∨ R'.natDegree+ζ.vars q.c < N := by
      rcases htrans with ⟨hR,ht⟩ | ⟨hR,hR0,hd⟩
      · rw [hR]
        rcases ht with hz | ht
        · exact Or.inl hz
        · exact Or.inr (Or.inl ht)
      · by_cases hz : R' = 0
        · exact Or.inl hz
        · right
          right
          have hpold : R.natDegree+ξ.vars q.c < N := by
            rcases hpot with hz | ht | ht
            · exact (hR0 hz).elim
            · omega
            · exact ht
          have hdrop := Problem18PolynomialDivisionState20261001.cancel_degree_lt R Q hR0 hs.divisorNonzero hd
          rw [← hR,degree_eq_natDegree hR0] at hdrop
          have hnat := (natDegree_lt_iff_degree_lt hz).mpr hdrop
          omega
    refine ⟨ζ,hr,⟨R',hs',hrmod,by omega,hpot',?_,hi.trans hin,ho.trans hout,?_⟩,by omega⟩
    · intro x hx hm hxc
      exact (hv x hx hm hxc).trans (hvars x hx hm hxc)
    · intro t ht hafter;exact (hmem t ht hafter).trans (hframe t ht hafter)
  obtain ⟨τ,hr,hIτ,hfalse⟩ :=
    Run.while_count I (fun ξ => N-ξ.vars q.c) (bodyBudget F q N) hdef hstep hI
  obtain ⟨R,hs,hmod,hc,hpot,hvars,hin,hout,hframe⟩ := hIτ
  have hct : τ.vars q.c = N := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at hfalse
    have hh : ¬τ.vars q.c < N := by
      simpa only [Option.some.injEq,decide_eq_false_iff_not,hs.capacity] using hfalse
    omega
  have hself : R % Q = R := by
    rcases hpot with hz | hlt | hbad
    · simp [hz]
    · apply (Polynomial.mod_eq_self_iff hs.divisorNonzero).mpr
      by_cases hz : R = 0
      · simp [hz,degree_eq_natDegree hs.divisorNonzero]
      · rw [degree_eq_natDegree hz,degree_eq_natDegree hs.divisorNonzero]
        exact_mod_cast hlt
    · omega
  have hR : R = P % Q := hself.symm.trans hmod
  refine ⟨τ,?_,hR ▸ hs,hct,hvars,hin,hout,hframe⟩
  simpa only [Cond.size,Expr.size,hc0,Nat.sub_zero] using hr

end Mathproof.Problem18IMPPolynomialRemainderControlFrame20261002
end

-- Module 959/1686: Mathproof.Meta.Problem18IMPPolynomialRemainderSetupFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialRemainderSetupFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialShift20261001 Problem18IMPPolynomialRemainder20261001
open Problem18IMPPolynomialRemainderSetup20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem scanDivisor_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ) :
    ∃ τ, Run B (scanDivisor q) σ τ ((52+1000*(F.e+1))*(N+1)+4) ∧
      Buffers F q Sn B N P Q τ ∧ τ.vars q.N = N ∧
      ((τ.vars q.f = 0 ∧ Q = 0) ∨
        (τ.vars q.f = 1 ∧ Q ≠ 0 ∧ τ.vars q.pv = N-1-Q.natDegree)) ∧
      (∀ x, x ∉ regNames canonical → x ∉ [q.N,q.u,q.i,q.f,q.pv] → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t,val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hNB : N < B := by have := h.fit;have := h.slots.slots_word;omega
  have h1B : 1 < B := by have := h.fit;have := h.slots.slots_word;omega
  have nN : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nu : q.u ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have huW : q.u ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnN : q.n ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnu : q.n ≠ q.u := hq.ne_of (by intro he;simp [RNames.list,he])
  have hNu : q.N ≠ q.u := hq.ne_of (by intro he;simp [RNames.list,he])
  let σ1 := σ.setVar q.N N
  let σ2 := σ1.setVar q.u 1
  have hs1 : Buffers F q Sn B N P Q σ1 := Buffers.setVar F q h nN hNW hnN
  have hs2 : Buffers F q Sn B N P Q σ2 := Buffers.setVar F q hs1 nu huW hnu
  have hN2 : σ2.vars q.N = N := by simp [σ2,σ1,vars_setVar,hNu]
  have hu2 : σ2.vars q.u = 1 := by simp [σ2]
  have htail : ∀ i, N ≤ i → Q.coeff i = 0 := by
    intro i hi
    rcases h.secondCapacity with hz|hd
    · simp [hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : ∀ i < N, val F canonical q.WS σ2 (Problem18ClaudeIMPPivot20261001.rowStart N 1+i) = Q.coeff (N-1-i) := by
    simpa only [Problem18ClaudeIMPPivot20261001.rowStart,one_mul] using hs2.second
  obtain ⟨τ,hr,hs,hm,hscan,hv,hin,hout⟩ := leading_run F q hq hs2.slots
    hN2 hs2.capacity hu2 (by simpa only [Problem18ClaudeIMPPivot20261001.rowStart,one_mul] using h.fit)
    hs2.zero h1B Q htail hcoeff
  have hn : τ.vars q.n = N := (hv _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hs2.capacity
  have hwidth : τ.vars q.N = N := (hv _ nN
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hN2
  have ha : Run B (.assign q.N (.var q.n)) σ σ1 2 :=
    Run.assign (by simpa only [h.capacity] using evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [h.capacity];exact hNB))
  have hb : Run B (.assign q.u (.lit 1)) σ1 σ2 2 := Run.assign (evalB_lit h1B)
  refine ⟨τ,?_,⟨hs,hn,(hm 0).trans hs2.zero,fun i hi => (hm _).trans (hs2.first i hi),
    fun i hi => (hm _).trans (hs2.second i hi),h.fit,h.firstCapacity,h.secondCapacity⟩,
    hwidth,?_,?_,hin,hout,?_⟩
  · exact (ha.seq (hb.seq hr)).mono (by omega)
  · rcases hscan with hz|⟨hf,hpv,hq0,hd,_⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hf,hq0,by omega⟩
  · intro x hx hxs
    have hh : x ≠ q.N ∧ x ≠ q.u ∧ x ≠ q.i ∧ x ≠ q.f ∧ x ≠ q.pv := by simpa using hxs
    rw [hv x hx hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2]
    simp only [σ2,σ1,vars_setVar,if_neg hh.1,if_neg hh.2.1]

  · intro t
    rw [hm]
    simp only [σ2,σ1,val_setVar F canonical huW,val_setVar F canonical hNW]

theorem finishSetup_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hw : σ.vars q.N = N) (hpv : σ.vars q.pv < B) :
    ∃ τ, Run B (finishSetup q) σ τ 6 ∧ Buffers F q Sn B N P Q τ ∧
      τ.vars q.N = N ∧ τ.vars q.u = 0 ∧ τ.vars q.c = 0 ∧
      τ.vars q.w = σ.vars q.pv ∧ τ.vars q.f = σ.vars q.f ∧
      (∀ x, x ∉ [q.w,q.u,q.c] → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t,val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hzB : 0 < B := by have := h.slots.slots_word;omega
  have nw : q.w ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nu : q.u ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have nc : q.c ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  let σ1 := σ.setVar q.w (σ.vars q.pv)
  let σ2 := σ1.setVar q.u 0
  let τ := σ2.setVar q.c 0
  have h1 : Buffers F q Sn B N P Q σ1 := Buffers.setVar F q h nw
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have h2 : Buffers F q Sn B N P Q σ2 := Buffers.setVar F q h1 nu
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have ht : Buffers F q Sn B N P Q τ := Buffers.setVar F q h2 nc
    (hq.ne_of (by intro he;simp [RNames.list,he]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))
  have huc : q.u ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hwc : q.w ≠ q.c := hq.ne_of (by intro he;simp [RNames.list,he])
  have hwu : q.w ≠ q.u := hq.ne_of (by intro he;simp [RNames.list,he])
  have hframe (x : String) (hx : x ∉ [q.w,q.u,q.c]) : τ.vars x = σ.vars x := by
    have hx' : x ≠ q.w ∧ x ≠ q.u ∧ x ≠ q.c := by simpa using hx
    simp only [τ,σ2,σ1,vars_setVar,if_neg hx'.1,if_neg hx'.2.1,if_neg hx'.2.2]
  have hNframe : τ.vars q.N = σ.vars q.N := hframe _ (by
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    exact ⟨hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he])⟩)
  have hfFrame : τ.vars q.f = σ.vars q.f := hframe _ (by
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    exact ⟨hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he]),
      hq.ne_of (by intro he;simp [RNames.list,he])⟩)
  have ha : Run B (.assign q.w (.var q.pv)) σ σ1 2 := Run.assign (evalB_var hpv)
  have hb : Run B (.assign q.u (.lit 0)) σ1 σ2 2 := Run.assign (evalB_lit hzB)
  have hc : Run B (.assign q.c (.lit 0)) σ2 τ 2 := Run.assign (evalB_lit hzB)
  refine ⟨τ,ha.seq (hb.seq hc),ht,hNframe.trans hw,?_,?_,?_,hfFrame,hframe,rfl,rfl,?_⟩
  · simp only [τ,σ2,vars_setVar,if_neg huc,ite_true]
  · simp [τ]
  · simp only [τ,σ2,σ1,vars_setVar,if_neg hwc,if_neg hwu,ite_true]

  · intro t
    have hw : q.w≠q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
    have hu : q.u≠q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
    have hc : q.c≠q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
    simp only [τ,σ2,σ1,val_setVar F canonical hc,val_setVar F canonical hu,val_setVar F canonical hw]

theorem routine_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ) :
    ∃ τ, Run B (routine q) σ τ (routineBudget F q N) ∧
      Buffers F q Sn B N (P % Q) Q τ ∧
      (∀ x, x ∉ regNames canonical → x ∉ [q.N,q.u,q.i,q.f,q.pv,q.w,q.c,q.j] →
        τ.vars x = σ.vars x) ∧ τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t<Sn,5+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have h1B : 1 < B := by have := h.fit;have := h.slots.slots_word;omega
  obtain ⟨ξ,hs,hbuf,hw,hflag,hvars,hin,hout,hmems⟩ := scanDivisor_run_framed F q hq h
  rcases hflag with ⟨hf,hQ⟩|⟨hf,hQ,hpv⟩
  · have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some false := by
      have hv : (Expr.var q.f).evalB B ξ = some 0 := by
        simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];omega)
      exact evalB_condEq hv (evalB_lit h1B)
    have hr := hs.seq (Run.ite_false (c:=.seq (finishSetup q) (.while (.lt (.var q.c) (.var q.n)) (body q))) hc (Run.skip (B:=B) (σ:=ξ)))
    refine ⟨ξ,hr.mono ?_,?_,?_,hin,hout,fun t _ _ => hmems t⟩
    · simp only [routineBudget,Cond.size,Expr.size]
      omega
    · simpa only [hQ,EuclideanDomain.mod_zero] using hbuf
    · intro x hx hxs
      apply hvars x hx
      simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hxs ⊢
      tauto
  · have hQN : Q.natDegree < N := h.secondCapacity.resolve_left hQ
    have hpvB : ξ.vars q.pv < B := by rw [hpv];have := h.slots.slots_word;have := h.fit;omega
    obtain ⟨ζ,hfin,hb,hwz,huz,hcz,hwv,hfz,hfr,hinz,houtz,hmemz⟩ := finishSetup_run_framed F q hq hbuf hw hpvB
    have hstored : Stored F q Sn B N P Q ζ :=
      ⟨hb.slots,hb.capacity,hwz,huz,hwv.trans hpv,hb.zero,hb.first,hb.second,
        hb.fit,hb.firstCapacity,hQN,hQ⟩
    obtain ⟨τ,hl,ht,hcount,hlframe,hinl,houtl,hmeml⟩ :=
      Problem18IMPPolynomialRemainderControlFrame20261002.loop_run_framed F q hq hstored hcz
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some true := by
      have hv : (Expr.var q.f).evalB B ξ = some 1 := by
        simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];exact h1B)
      exact evalB_condEq hv (evalB_lit h1B)
    refine ⟨τ,(hs.seq (Run.ite_true hc (hfin.seq hl))).mono ?_,
      ⟨ht.slots,ht.capacity,ht.zero,ht.first,ht.second,ht.fit,ht.firstCapacity,Or.inr ht.secondCapacity⟩,
      ?_,hinl.trans (hinz.trans hin),houtl.trans (houtz.trans hout),?_⟩
    · simp only [routineBudget,Cond.size,Expr.size]
      omega
    · intro x hx hxs
      simp only [List.mem_cons,List.mem_singleton,not_or] at hxs
      rw [hlframe x hx (by simp only [RNames.moving,List.mem_cons,List.mem_singleton,not_or];tauto)
        (by tauto)]
      rw [hfr x (by simp only [List.mem_cons,List.mem_singleton,not_or];tauto)]
      exact hvars x hx (by simp only [List.mem_cons,List.mem_singleton,not_or];tauto)

    · intro t ht hafter
      exact (hmeml t ht hafter).trans ((hmemz t).trans (hmems t))

end Mathproof.Problem18IMPPolynomialRemainderSetupFrame20261002
end

-- Module 960/1686: Mathproof.Meta.Problem18IMPPolynomialSwapFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialSwapFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPPolynomialRemainderSetup20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18IMPPolynomialSwap20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem routine_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hw : σ.vars q.N = N) (hfit : 5+N+N+N+N ≤ Sn) :
    ∃ τ, Run B (Problem18IMPPolynomialSwap20261001.routine q) σ τ (budget F q N) ∧
      Buffers F q Sn B N Q P τ ∧ τ.vars q.N = N ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hl : ∀ x ∈ q.fixed, x ∉ regNames canonical ∧ x ≠ q.j := by
    intro x hx
    refine ⟨hq.2 x (q.fixed_sub x hx),?_⟩
    simp only [RNames.fixed,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact hq.ne_of (by intro he;simp [RNames.list,he])
  have e1 : VarsIn q.fixed (first q) := by simp [first,plus,VarsIn,RNames.fixed]
  have e2 : VarsIn q.fixed (second q) := by simp [second,first,plus,VarsIn,RNames.fixed]
  have e3 : VarsIn q.fixed (temporary q) := by simp [temporary,second,first,plus,VarsIn,RNames.fixed]
  have had := addresses q h.capacity hfit h.slots.slots_word
  obtain ⟨σ1,hr1,hs1,hv1,hf1,hreg1,_,_,hi1,ho1⟩ :=
    copy_run (fieldMacros F) q hq q.fixed hl (temporary q) (first q) e3 e1
      h.slots had.2.2 had.1 hw hfit (by omega) (Or.inr (by omega))
  have hn1 : σ1.vars q.n = N := (hreg1 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.capacity
  have hw1 : σ1.vars q.N = N := (hreg1 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw
  have had1 := addresses q hn1 hfit hs1.slots_word
  obtain ⟨σ2,hr2,hs2,hv2,hf2,hreg2,_,_,hi2,ho2⟩ :=
    copy_run (fieldMacros F) q hq q.fixed hl (first q) (second q) e1 e2
      hs1 had1.1 had1.2.1 hw1 (by omega) (by omega) (Or.inl (by omega))
  have hn2 : σ2.vars q.n = N := (hreg2 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hn1
  have hw2 : σ2.vars q.N = N := (hreg2 _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw1
  have had2 := addresses q hn2 hfit hs2.slots_word
  obtain ⟨τ,hr3,hs3,hv3,hf3,hreg3,_,_,hi3,ho3⟩ :=
    copy_run (fieldMacros F) q hq q.fixed hl (second q) (temporary q) e2 e3
      hs2 had2.2.1 had2.2.2 hw2 (by omega) (by omega) (Or.inl (by omega))
  have hreg (x : String) (hx : x ∉ regNames canonical) (hj : x ≠ q.j) :
      τ.vars x = σ.vars x := (hreg3 x hx hj).trans ((hreg2 x hx hj).trans (hreg1 x hx hj))
  have hzero : val F canonical q.WS τ 0 = 0 := by
    rw [hf3 0 (by omega) (Or.inl (by omega)),hf2 0 (by omega) (Or.inl (by omega)),
      hf1 0 (by omega) (Or.inl (by omega))]
    exact h.zero
  refine ⟨τ,?_,⟨hs3,?_,hzero,?_,?_,h.fit,h.secondCapacity,h.firstCapacity⟩,
    ?_,hreg,hi3.trans (hi2.trans hi1),ho3.trans (ho2.trans ho1),?_⟩
  · simpa only [Problem18IMPPolynomialSwap20261001.routine,budget,copy_eq F] using hr1.seq (hr2.seq hr3)
  · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans h.capacity
  · intro i hi
    rw [hf3 _ (by omega) (Or.inl (by omega)),hv2 i hi,
      hf1 _ (by omega) (Or.inl (by omega))]
    exact h.second i hi
  · intro i hi
    rw [hv3 i hi,hf2 _ (by omega) (Or.inr (by omega)),hv1 i hi]
    exact h.first i hi
  · exact (hreg _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw

  · intro t ht hafter
    exact (hf3 t ht (Or.inr (by omega))).trans
      ((hf2 t ht (Or.inr (by omega))).trans (hf1 t ht (Or.inr (by omega))))

end Mathproof.Problem18IMPPolynomialSwapFrame20261002
end

-- Module 961/1686: Mathproof.Meta.Problem18IMPPolynomialGCDFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialGCDFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialRemainderSetup20261001
open Problem18IMPPolynomialEuclidStep20261001 Problem18IMPPolynomialGCDLoop20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem active_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) :
    ∃ τ, Run B (Problem18IMPPolynomialEuclidStep20261001.active q) σ τ
        (Problem18IMPPolynomialRemainderSetup20261001.routineBudget F q N+2+
          Problem18IMPPolynomialSwap20261001.budget F q N) ∧
      Buffers F q Sn B N Q (P%Q) τ ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  obtain ⟨ξ,hr,hb,hv,hin,hout,hmem⟩ := Problem18IMPPolynomialRemainderSetupFrame20261002.routine_run_framed F q hq h
  have hnq : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnN : q.n ≠ q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  let ζ := ξ.setVar q.N N
  have hbz : Buffers F q Sn B N (P%Q) Q ζ := Buffers.setVar F q hb hnq hNW hnN
  have hwz : ζ.vars q.N = N := by simp [ζ]
  have ha : Run B (.assign q.N (.var q.n)) ξ ζ 2 := by
    apply Run.assign
    simpa only [hb.capacity] using evalB_var (B:=B) (σ:=ξ) (x:=q.n)
      (by rw [hb.capacity];have := hb.slots.slots_word;omega)
  obtain ⟨τ,hs,ht,_,hvs,hins,houts,hmems⟩ := Problem18IMPPolynomialSwapFrame20261002.routine_run_framed F q hq hbz hwz hfit
  refine ⟨τ,(hr.seq (ha.seq hs)).mono (by omega),ht,?_,hins.trans hin,houts.trans hout,?_⟩
  · intro x hx hlist
    have hj : x ≠ q.j := by intro he;subst x;exact hlist (by simp [RNames.list])
    have hN : x ≠ q.N := by intro he;subst x;exact hlist (by simp [RNames.list])
    rw [hvs x hx hj]
    simp only [ζ,vars_setVar,if_neg hN]
    apply hv x hx
    simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hlist
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    tauto
  · intro t ht hafter
    exact (hmems t ht hafter).trans ((val_setVar F canonical hNW ξ N t).trans (hmem t ht (by omega)))

theorem step_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) :
    ∃ τ P' Q', Run B (Problem18IMPPolynomialEuclidStep20261001.routine q) σ τ (Problem18IMPPolynomialEuclidStep20261001.budget F q N) ∧
      Buffers F q Sn B N P' Q' τ ∧ Transition P Q P' Q' ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have h1B : 1 < B := by have := h.slots.slots_word;omega
  obtain ⟨ξ,hr,hb,_,hscan,hv,hi,ho,hmem⟩ := Problem18IMPPolynomialRemainderSetupFrame20261002.scanDivisor_run_framed F q hq h
  have hkeep (x : String) (hx : x ∉ regNames canonical) (hl : x ∉ q.list) :
      ξ.vars x = σ.vars x := by
    apply hv x hx
    simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hl
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    tauto
  rcases hscan with ⟨hf,hQ⟩|⟨hf,hQ,_⟩
  · have hf0 : (Expr.var q.f).evalB B ξ = some 0 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];omega)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some false :=
      evalB_condEq hf0 (evalB_lit h1B)
    refine ⟨ξ,P,Q,?_,hb,Or.inl ⟨hQ,rfl,rfl⟩,hkeep,hi,ho,fun t _ _ => hmem t⟩
    exact (hr.seq (Run.ite_false hc Run.skip)).mono (by simp only [Problem18IMPPolynomialEuclidStep20261001.budget,Cond.size,Expr.size];omega)
  · have hf1 : (Expr.var q.f).evalB B ξ = some 1 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ξ) (x:=q.f) (by rw [hf];exact h1B)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ξ = some true :=
      evalB_condEq hf1 (evalB_lit h1B)
    obtain ⟨τ,ha,ht,hva,hia,hoa,hma⟩ := active_run_framed F q hq hb hfit
    refine ⟨τ,Q,P%Q,?_,ht,Or.inr ⟨hQ,rfl,rfl⟩,?_,hia.trans hi,hoa.trans ho,fun t ht ha => (hma t ht ha).trans (hmem t)⟩
    · exact (hr.seq (Run.ite_true hc ha)).mono (by simp only [Problem18IMPPolynomialEuclidStep20261001.budget,Cond.size,Expr.size];omega)
    · intro x hx hl;exact (hva x hx hl).trans (hkeep x hx hl)

theorem body_run_framed (q : RNames) (hq : q.Valid canonical) (counter : String) (hc : Fresh q counter)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) (hi : σ.vars counter < N) :
    ∃ τ P' Q', Run B (Problem18IMPPolynomialGCDLoop20261001.body q counter) σ τ (Problem18IMPPolynomialEuclidStep20261001.budget F q N+4) ∧
      Buffers F q Sn B N P' Q' τ ∧ Problem18IMPPolynomialEuclidStep20261001.Transition P Q P' Q' ∧
      τ.vars counter = σ.vars counter+1 ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → x ≠ counter → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  obtain ⟨ξ,P',Q',hr,hb,ht,hv,hin,hout,hmem⟩ := step_run_framed F q hq h hfit
  have hcounter : ξ.vars counter = σ.vars counter := hv counter hc.1 hc.2
  have hIB : ξ.vars counter+1 < B := by have := h.slots.slots_word;omega
  let τ := ξ.setVar counter (σ.vars counter+1)
  have hstep : Run B (.assign counter (plus (.var counter) (.lit 1))) ξ τ 4 := by
    apply Run.assign
    simpa only [plus,Bop.apply,hcounter] using evalB_bin (op:=Bop.add)
      (evalB_var (B:=B) (σ:=ξ) (x:=counter) (by omega)) (evalB_lit (by omega))
      (by change ξ.vars counter+1<B;exact hIB)
  refine ⟨τ,P',Q',hr.seq hstep,Buffers.setFresh F q counter hc hb,ht,?_,?_,hin,hout,?_⟩
  · simp [τ]
  · intro x hx hl hxc
    simp only [τ,vars_setVar,if_neg hxc]
    exact hv x hx hl

  · intro t ht hafter
    have hcw : counter≠q.WS := by intro he;subst counter;exact hc.2 (by simp [RNames.list])
    exact (val_setVar F canonical hcw ξ (σ.vars counter+1) t).trans (hmem t ht hafter)

theorem loop_run_framed (q : RNames) (hq : q.Valid canonical) (counter : String) (hc : Fresh q counter)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N ≤ Sn) (hi : σ.vars counter = 0) :
    ∃ τ R, Run B (Problem18IMPPolynomialGCDLoop20261001.loop q counter) σ τ
        ((8+Problem18IMPPolynomialEuclidStep20261001.budget F q N)*N+4) ∧
      Buffers F q Sn B N R 0 τ ∧ normalize R = gcd P Q ∧ τ.vars counter=N ∧
      (∀ x, x ∉ regNames canonical → x ∉ q.list → x ≠ counter → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  let I : Env → Prop := fun ξ => ∃ R S : K[X], Buffers F q Sn B N R S ξ ∧
    gcd R S = gcd P Q ∧ ξ.vars counter≤N ∧ (S=0 ∨ S.natDegree+ξ.vars counter<N) ∧
    (∀ x, x ∉ regNames canonical → x ∉ q.list → x ≠ counter → ξ.vars x=σ.vars x) ∧
    ξ.inp=σ.inp ∧ ξ.out=σ.out ∧
    (∀t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS ξ t=val F canonical q.WS σ t)
  have hNB : N<B := by have := h.slots.slots_word;omega
  have hI : I σ := by
    refine ⟨P,Q,h,rfl,by omega,?_,fun _ _ _ _ => rfl,rfl,rfl,fun _ _ _ => rfl⟩
    simpa only [hi,Nat.add_zero] using h.secondCapacity
  have hdef : ∀ ξ, I ξ → ∃ v, (Cond.lt (.var counter) (.var q.n)).evalB B ξ=some v := by
    rintro ξ ⟨R,S,hs,_,hic,_,_,_,_,_⟩
    exact evalB_condLt_vars (by omega) (by rw [hs.capacity];exact hNB)
  have hstep : ∀ ξ, I ξ → (Cond.lt (.var counter) (.var q.n)).evalB B ξ=some true →
      ∃ ζ, Run B (Problem18IMPPolynomialGCDLoop20261001.body q counter) ξ ζ (Problem18IMPPolynomialEuclidStep20261001.budget F q N+4) ∧
        I ζ ∧ (N-ζ.vars counter)+1≤N-ξ.vars counter := by
    rintro ξ ⟨R,S,hs,hg,hic,hpot,hv,hin,hout,hmem0⟩ htest
    have hiclt : ξ.vars counter<N := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at htest
      simpa only [Option.some.injEq,decide_eq_true_eq,hs.capacity] using htest
    obtain ⟨ζ,R',S',hr,hs',ht,hc',hv',hin',hout',hmem'⟩ := body_run_framed F q hq counter hc hs hfit hiclt
    have hg' : gcd R' S'=gcd P Q := by
      rcases ht with ⟨_,hR,hS⟩|⟨_,hR,hS⟩
      · rw [hR,hS];exact hg
      · rw [hR,hS];exact (Problem18PolynomialGCDState20261001.gcd_step R S).trans hg
    have hpot' : S'=0 ∨ S'.natDegree+ζ.vars counter<N := by
      rcases ht with ⟨hz,_,hS'⟩|⟨hS,_,hS'⟩
      · exact Or.inl (hS'.trans hz)
      · by_cases hz : S'=0
        · exact Or.inl hz
        · right
          have hold : S.natDegree+ξ.vars counter<N := hpot.resolve_left hS
          have hd := degree_mod_lt R hS
          rw [← hS',degree_eq_natDegree hS] at hd
          have hn := (natDegree_lt_iff_degree_lt hz).mpr hd
          omega
    refine ⟨ζ,hr,⟨R',S',hs',hg',by omega,hpot',?_,hin'.trans hin,hout'.trans hout,?_⟩,by omega⟩
    · intro x hx hl hn
      exact (hv' x hx hl hn).trans (hv x hx hl hn)
    · intro t ht hafter;exact (hmem' t ht hafter).trans (hmem0 t ht hafter)
  obtain ⟨τ,hr,hIt,hfalse⟩ := Run.while_count I (fun ξ => N-ξ.vars counter)
    (Problem18IMPPolynomialEuclidStep20261001.budget F q N+4) hdef hstep hI
  obtain ⟨R,S,hs,hg,hic,hpot,hv,hin,hout,hmem0⟩ := hIt
  have hicN : τ.vars counter=N := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hs.capacity];exact hNB))] at hfalse
    have hn : ¬τ.vars counter<N := by
      simpa only [Option.some.injEq,decide_eq_false_iff_not,hs.capacity] using hfalse
    omega
  have hS : S=0 := hpot.resolve_right (by omega)
  subst S
  refine ⟨τ,R,?_,hs,?_,hicN,hv,hin,hout,hmem0⟩
  · exact hr.mono (by simp only [Cond.size,Expr.size,hi,Nat.sub_zero,Nat.add_mul,Nat.mul_add];omega)
  · simpa only [gcd_zero_right] using hg

end Mathproof.Problem18IMPPolynomialGCDFrame20261002
end

-- Module 962/1686: Mathproof.Meta.Problem18IMPPolynomialMonicFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialMonicFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18IMPPolynomialMonic20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Every execution of the existing monic core preserves unrelated field slots. -/
theorem core_frame (q : RNames) (hq : q.Valid canonical) (D S L : Expr)
    (hDp : VarsIn q.fixed D) (hSp : VarsIn q.fixed S) (hLp : VarsIn q.fixed L)
    {B Sn dp sp lp n cost : Nat} {σ τ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hD : D.evalB B σ = some dp) (hSrc : S.evalB B σ = some sp)
    (hL : L.evalB B σ = some lp) (hN : σ.vars q.N = n)
    (hfit : dp+n ≤ Sn) (hsfit : sp+n ≤ Sn) (hlfit : lp<Sn)
    (hd5 : 5 ≤ dp) (hs5 : 5 ≤ sp) (hl5 : 5 ≤ lp)
    (hsep : dp+n ≤ sp ∨ sp+n ≤ dp)
    (hrun : Run B (core q D S L) σ τ cost) :
    ∀ t < Sn, (t < dp ∨ dp+n ≤ t) → 5 ≤ t →
      val F canonical q.WS τ t = val F canonical q.WS σ t := by
  have hb := hS.slots_word
  have hLA : NoVar canonical.aBase L := noVar_of_varsIn
    (fun hx => hq.not_aBase (q.fixed_sub _ hx)) L hLp
  obtain ⟨σ1,hi,_,hc1⟩ := slot_call F canonical (fieldMacros F).inv_spec hS L L (.lit 1)
    hL hL (evalB_lit (by omega)) hLA trivial trivial hlfit hlfit (by omega) (by omega) (by omega)
  have fix1 : ∀ x∈q.fixed, σ1.vars x=σ.vars x :=
    fun x hx => call_regs hq hc1 x (q.fixed_sub x hx)
  have hL1 : L.evalB B σ1=some lp := by rw [evalB_congr_varsIn fix1 L hLp];exact hL
  obtain ⟨σ2,hm,_,hc2⟩ := slot_call F canonical (fieldMacros F).mul_spec hc1.slots L (.lit 1) (.lit 3)
    hL1 (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    hlfit (by omega) (by omega) (by omega) (by decide)
  obtain ⟨σ3,ha,_,hc3⟩ := slot_call F canonical (fieldMacros F).sub_spec hc2.slots (.lit 3) (.lit 1) (.lit 2)
    (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
    (by omega) (by omega) (by omega) (by decide) (by decide)
  have fix3 : ∀ x∈q.fixed, σ3.vars x=σ.vars x := by
    intro x hx
    exact (call_regs hq hc3 x (q.fixed_sub x hx)).trans
      ((call_regs hq hc2 x (q.fixed_sub x hx)).trans (fix1 x hx))
  have hD3 : D.evalB B σ3=some dp := by rw [evalB_congr_varsIn fix3 D hDp];exact hD
  have hS3 : S.evalB B σ3=some sp := by rw [evalB_congr_varsIn fix3 S hSp];exact hSrc
  have hN3 : σ3.vars q.N=n := (fix3 _ (by simp [RNames.fixed])).trans hN
  obtain ⟨ξ,hs,_,_,hframe,_,_,_,_,_⟩ :=
    axpy_run (fieldMacros F) q hq D S hDp hSp hc3.slots hD3 hS3 hN3 hfit hsfit hd5 hs5 hsep
  have hex : Run B (core q D S L) σ ξ
      ((15+L.size+L.size+1+(fieldMacros F).costInv)+
        ((15+L.size+1+1+(fieldMacros F).costMul)+
          ((15+1+1+1+(fieldMacros F).costPoint)+axpyCost (fieldMacros F) D S n))) := by
    have inv_code : (fieldMacros F).inv = Problem18IMPFieldPower20261001.invRoutine canonical := rfl
    have mul_code : (fieldMacros F).mul = Problem18IMPFieldMultiplication20261001.mulCore canonical canonical.mem := rfl
    have sub_code : (fieldMacros F).sub = Problem18IMPFieldAddition20261001.subRoutine canonical := rfl
    simpa only [core,Problem18IMPPolynomialShift20261001.program_eq F,Expr.size,mcall,
      inv_code,mul_code,sub_code] using hi.seq (hm.seq (ha.seq hs))
  obtain ⟨k1,_,h1⟩ := hrun.bigStep
  obtain ⟨k2,_,h2⟩ := hex.bigStep
  have he : τ=ξ := (BigStep.unique h1 h2).1
  subst τ
  intro t ht hout ht5
  exact (hframe t ht hout (by omega) (by omega)).trans
    ((call_val hc3 ht (by omega)).trans ((call_val hc2 ht (by omega)).trans (call_val hc1 ht (by omega))))

end Mathproof.Problem18IMPPolynomialMonicFrame20261002
end

-- Module 963/1686: Mathproof.Meta.Problem18IMPPolynomialMonicSetupFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialMonicSetupFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPPolynomialRemainderSetup20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPPolynomialSwap20261001 Problem18IMPPolynomialMonicSetup20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem prepare_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N≤Sn) :
    ∃ τ, Run B (prepare q) σ τ (prepareBudget F q N) ∧ Buffers F q Sn B N P P τ ∧
      τ.vars q.N=N ∧
      (∀ x, x ∉ regNames canonical → x≠q.N → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      (∀ t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hnq : q.N ∉ regNames canonical := hq.2 _ (by simp [RNames.list])
  have hNW : q.N≠q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  have hnN : q.n≠q.N := hq.ne_of (by intro he;simp [RNames.list,he])
  let ξ := σ.setVar q.N N
  have hb : Buffers F q Sn B N P Q ξ := Buffers.setVar F q h hnq hNW hnN
  have hw : ξ.vars q.N=N := by simp [ξ]
  have ha : Run B (.assign q.N (.var q.n)) σ ξ 2 := by
    apply Run.assign
    simpa only [h.capacity] using evalB_var (B:=B) (σ:=σ) (x:=q.n)
      (by rw [h.capacity];have := h.slots.slots_word;omega)
  have hl : ∀ x∈q.fixed, x∉regNames canonical ∧ x≠q.j := by
    intro x hx
    refine ⟨hq.2 x (q.fixed_sub x hx),?_⟩
    simp only [RNames.fixed,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact hq.ne_of (by intro he;simp [RNames.list,he])
  have e1 : VarsIn q.fixed (first q) := by simp [first,plus,VarsIn,RNames.fixed]
  have e2 : VarsIn q.fixed (second q) := by simp [second,first,plus,VarsIn,RNames.fixed]
  have had := addresses q hb.capacity hfit hb.slots.slots_word
  obtain ⟨τ,hr,hs,hv,hframe,hvars,_,_,hin,hout⟩ := copy_run (fieldMacros F) q hq q.fixed hl
    (second q) (first q) e2 e1 hb.slots had.2.1 had.1 hw (by omega) (by omega) (Or.inr (by omega))
  refine ⟨τ,?_,⟨hs,?_,?_,?_,?_,h.fit,h.firstCapacity,h.firstCapacity⟩,?_,?_,hin,hout,?_⟩
  · simpa only [prepare,prepareBudget,copy_eq F] using ha.seq hr
  · exact (hvars _ (hq.2 _ (by simp [RNames.list]))
      (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hb.capacity
  · rw [hframe 0 (by omega) (Or.inl (by omega))];exact hb.zero
  · intro i hi
    rw [hframe _ (by omega) (Or.inl (by omega))];exact hb.first i hi
  · intro i hi;rw [hv i hi];exact hb.first i hi
  · exact (hvars _ hnq (hq.ne_of (by intro he;simp [RNames.list,he]))).trans hw
  · intro x hx hxN hxj
    rw [hvars x hx hxj]
    simp only [ξ,vars_setVar,if_neg hxN]

  · intro t ht htail
    rw [hframe t ht (Or.inr (by omega)), val_setVar F canonical hNW]

theorem active_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P : K[X]} {σ : Env} (h : Buffers F q Sn B N P P σ)
    (hfit : 5+N+N+N+N≤Sn) (hw : σ.vars q.N=N) (hp0 : P≠0)
    (hpv : σ.vars q.pv=N-1-P.natDegree) :
    ∃ τ, Run B (active q) σ τ (activeBudget F q N) ∧
      Buffers F q Sn B N (normalize P) P τ ∧
      (∀ x, x∉regNames canonical → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      (∀ t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have hn : P.natDegree<N := h.firstCapacity.resolve_left hp0
  have had := addresses q h.capacity hfit h.slots.slots_word
  have he : (Expr.var q.pv).evalB B σ=some (N-1-P.natDegree) := by
    simpa only [hpv] using evalB_var (B:=B) (σ:=σ) (x:=q.pv)
      (by rw [hpv];have := h.slots.slots_word;omega)
  have hl : (leading q).evalB B σ=some (5+N+N+(N-1-P.natDegree)) :=
    evalB_bin (op:=Bop.add) had.2.1 he (by change 5+N+N+(N-1-P.natDegree)<B;have := h.slots.slots_word;omega)
  have hlc : val F canonical q.WS σ (5+N+N+(N-1-P.natDegree))=P.leadingCoeff := by
    rw [h.second _ (by omega)]
    have hi : N-1-(N-1-P.natDegree)=P.natDegree := by omega
    rw [hi,coeff_natDegree]
  obtain ⟨ξ,hr,hs,hp,hqcopy,hv,hin,hout⟩ := Problem18IMPPolynomialMonic20261001.core_run F q hq
    (first q) (second q) (leading q)
    (by simp [first,plus,VarsIn,RNames.fixed])
    (by simp [second,first,plus,VarsIn,RNames.fixed])
    (by simp [leading,second,first,plus,VarsIn,RNames.fixed])
    h.slots P hp0 had.1 had.2.1 hl hw (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) h.first h.second hlc
  have hcoremem := Problem18IMPPolynomialMonicFrame20261002.core_frame F q hq
    (first q) (second q) (leading q)
    (by simp [first,plus,VarsIn,RNames.fixed])
    (by simp [second,first,plus,VarsIn,RNames.fixed])
    (by simp [leading,second,first,plus,VarsIn,RNames.fixed])
    h.slots had.1 had.2.1 hl hw (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) hr
  obtain ⟨τ,hz,hst,hzero,hmem,hvars,hiz,hoz⟩ := resetZero_run F q hq hs (by omega)
  refine ⟨τ,(hr.seq hz).mono (by unfold activeBudget;omega),⟨hst,?_,hzero,?_,?_,h.fit,?_,h.firstCapacity⟩,
    ?_,hiz.trans hin,hoz.trans hout,?_⟩
  · exact ((hvars _ (hq.2 _ (by simp [RNames.list]))).trans
      (hv _ (hq.2 _ (by simp [RNames.list])) (hq.ne_of (by intro he;simp [RNames.list,he])))).trans h.capacity
  · intro i hi;rw [hmem _ (by omega) (by omega)];exact hp i hi
  · intro i hi;rw [hmem _ (by omega) (by omega)];exact hqcopy i hi
  · right
    rw [natDegree_eq_of_degree_eq (degree_normalize (p:=P))]
    exact hn
  · intro x hx hj;exact (hvars x hx).trans (hv x hx hj)

  · intro t ht htail
    rw [hmem t ht (by omega), hcoremem t ht (Or.inr (by omega)) (by omega)]

theorem routine_run_framed (q : RNames) (hq : q.Valid canonical)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N≤Sn) :
    ∃ τ, Run B (Problem18IMPPolynomialMonicSetup20261001.routine q) σ τ (Problem18IMPPolynomialMonicSetup20261001.routineBudget F q N) ∧
      Buffers F q Sn B N (normalize P) P τ ∧
      (∀ x, x∉regNames canonical → x∉q.list → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      (∀ t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  have h1B : 1<B := by have := h.slots.slots_word;omega
  obtain ⟨ξ,hp,hb,_,hpvars,hip,hop,hpmem⟩ := prepare_run_framed F q hq h hfit
  obtain ⟨ζ,hs,hbz,hwz,hflag,hsvars,his,hos,hsmem⟩ := Problem18IMPPolynomialRemainderSetupFrame20261002.scanDivisor_run_framed F q hq hb
  have hkeep (x : String) (hx : x∉regNames canonical) (hl : x∉q.list) : ζ.vars x=σ.vars x := by
    have hne : x≠q.N ∧ x≠q.j := by
      simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hl
      tauto
    refine (hsvars x hx ?_).trans (hpvars x hx hne.1 hne.2)
    simp only [RNames.list,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true] at hl
    simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,and_true]
    tauto
  rcases hflag with ⟨hf,hP⟩|⟨hf,hP,hpv⟩
  · have he : (Expr.var q.f).evalB B ζ=some 0 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ζ) (x:=q.f) (by rw [hf];omega)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ζ=some false := evalB_condEq he (evalB_lit h1B)
    refine ⟨ζ,?_,?_,hkeep,his.trans hip,hos.trans hop,?_⟩
    · exact (hp.seq (hs.seq (Run.ite_false hc Run.skip))).mono
        (by simp only [Problem18IMPPolynomialMonicSetup20261001.routineBudget,Cond.size,Expr.size];omega)
    · simpa only [hP,normalize_zero] using hbz
    · intro t ht htail; exact (hsmem t).trans (hpmem t ht htail)
  · obtain ⟨τ,ha,ht,havars,hia,hoa,hamem⟩ := active_run_framed F q hq hbz hfit hwz hP hpv
    have he : (Expr.var q.f).evalB B ζ=some 1 := by
      simpa only [hf] using evalB_var (B:=B) (σ:=ζ) (x:=q.f) (by rw [hf];exact h1B)
    have hc : (Cond.eq (.var q.f) (.lit 1)).evalB B ζ=some true := evalB_condEq he (evalB_lit h1B)
    refine ⟨τ,?_,ht,?_,hia.trans (his.trans hip),hoa.trans (hos.trans hop),?_⟩
    · exact (hp.seq (hs.seq (Run.ite_true hc ha))).mono
        (by simp only [Problem18IMPPolynomialMonicSetup20261001.routineBudget,Cond.size,Expr.size];omega)
    · intro x hx hl
      exact (havars x hx (by intro he;subst x;exact hl (by simp [RNames.list]))).trans (hkeep x hx hl)
    · intro t ht htail
      exact (hamem t ht htail).trans ((hsmem t).trans (hpmem t ht htail))

end Mathproof.Problem18IMPPolynomialMonicSetupFrame20261002
end

-- Module 964/1686: Mathproof.Meta.Problem18IMPPolynomialGCDFullFrame20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPolynomialGCDFullFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialRemainderSetup20261001
open Problem18IMPPolynomialGCDLoop20261001 Problem18IMPPolynomialGCD20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem routine_run_framed (q : RNames) (hq : q.Valid canonical) (counter : String) (hc : Fresh q counter)
    {Sn B N : Nat} {P Q : K[X]} {σ : Env} (h : Buffers F q Sn B N P Q σ)
    (hfit : 5+N+N+N+N≤Sn) :
    ∃ τ R, Run B (Problem18IMPPolynomialGCD20261001.routine q counter) σ τ (budget F q N) ∧
      Buffers F q Sn B N (gcd P Q) R τ ∧
      (∀ x, x∉regNames canonical → x∉q.list → x≠counter → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      (∀ t<Sn,5+N+N+N+N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) := by
  let ξ := σ.setVar counter 0
  have hb : Buffers F q Sn B N P Q ξ := Buffers.setFresh F q counter hc h
  have hz : ξ.vars counter=0 := by simp [ξ]
  have hi : Run B (.assign counter (.lit 0)) σ ξ 2 :=
    Run.assign (evalB_lit (by have := h.slots.slots_word;omega))
  obtain ⟨ζ,R,hl,hs,hg,_,hv,hin,hout,hlmem⟩ := Problem18IMPPolynomialGCDFrame20261002.loop_run_framed F q hq counter hc hb hfit hz
  obtain ⟨τ,hm,ht,hvm,hinm,houtm,hmmem⟩ := Problem18IMPPolynomialMonicSetupFrame20261002.routine_run_framed F q hq hs hfit
  refine ⟨τ,R,(hi.seq (hl.seq hm)).mono (by unfold budget;omega),?_,?_,hinm.trans hin,houtm.trans hout,?_⟩
  · simpa only [hg] using ht
  · intro x hx hlist hxc
    rw [hvm x hx hlist,hv x hx hlist hxc]
    simp only [ξ,vars_setVar,if_neg hxc]
  · intro t ht htail
    have hcw : counter≠q.WS := by intro he;subst counter;exact hc.2 (by simp [RNames.list])
    exact (hmmem t ht htail).trans ((hlmem t ht htail).trans (val_setVar F canonical hcw σ 0 t))

end Mathproof.Problem18IMPPolynomialGCDFullFrame20261002
end

-- Module 965/1686: Mathproof.Meta.Problem18IMPBoundaryGCDCall20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryGCDCall20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudePolyExprCom20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPBoundaryHorner20261002 Problem18IMPPolynomialRemainderSetup20261001

def q : RNames := ⟨"P18.boundary.poly.WS","P18.boundary.poly.N",
 "P18.boundary.poly.c","P18.boundary.poly.n","P18.boundary.poly.u",
 "P18.boundary.poly.w","P18.boundary.poly.j","P18.boundary.poly.i",
 "P18.boundary.poly.pv","P18.boundary.poly.f"⟩
def pReg := "P18.boundary.poly.first"
def gReg := "P18.boundary.poly.second"
def outReg := "P18.boundary.poly.output"
def ci := "P18.boundary.poly.digit"
def counter := "P18.boundary.poly.euclid"
def stable := [q.n,pReg,gReg,outReg]
def firstExpr : Expr := plus (.lit 5) (.var q.n)
def secondExpr : Expr := plus firstExpr (.var q.n)

theorem names_valid : q.Valid canonical := by constructor <;> decide

theorem evalB_plus {B : Nat} {σ : Env} {e f : Expr} {a b : Nat}
    (he : e.evalB B σ=some a) (hf : f.evalB B σ=some b) (h : a+b<B) :
    (plus e f).evalB B σ=some (a+b) := by
  have hh:=evalB_bin (op:=.add) he hf h
  simpa [plus,Bop.apply] using hh

def load : Com := .seq (.assign q.N (.var q.n))
  (.seq (copy q firstExpr (.var pReg))
    (.seq (copy q secondExpr (.var gReg))
      (constLoadE canonical q ci (.lit 0) (.lit 0))))
def program : Com := .seq load
  (.seq (Problem18IMPPolynomialGCD20261001.routine q counter)
    (.seq (.assign q.N (.var q.n)) (copy q (.var outReg) firstExpr)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def loadCost (N : Nat) := 2+copyCost (fieldMacros F) firstExpr (.var pReg) N+
  copyCost (fieldMacros F) secondExpr (.var gReg) N+constCostE (.lit 0) (.lit 0) F.e

noncomputable def cost (N : Nat) := loadCost F N+Problem18IMPPolynomialGCD20261001.budget F q N+
  2+copyCost (fieldMacros F) (.var outReg) firstExpr N

/-- The actual loader copies padded polynomials from persistent caller slots,
then constructs the zero cell. No preassembled polynomial buffers are assumed. -/
theorem load_run {Sn B N ps gs : Nat} {P Q : K[X]} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hn : σ.vars q.n=N)
    (hp : σ.vars pReg=ps) (hg : σ.vars gReg=gs)
    (hfit : 5+N+N+N+N ≤ Sn) (hps : 5+N+N+N+N ≤ ps) (hgs : 5+N+N+N+N ≤ gs)
    (hpf : ps+N ≤ Sn) (hgf : gs+N ≤ Sn)
    (hP : ∀i<N,val F canonical q.WS σ (ps+i)=P.coeff (N-1-i))
    (hQ : ∀i<N,val F canonical q.WS σ (gs+i)=Q.coeff (N-1-i))
    (hPd : P=0 ∨ P.natDegree<N) (hQd : Q=0 ∨ Q.natDegree<N) :
    ∃τ,Run B load σ τ (loadCost F N) ∧ Buffers F q Sn B N P Q τ ∧
      (∀s<Sn,5+N+N+N+N ≤ s → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x≠q.N → x≠q.j → x≠ci → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=hS.slots_word
  let σ₁:=σ.setVar q.N N
  have h₁ : Slots F canonical q.WS Sn B σ₁ :=
    Slots.setVar F canonical hS (by decide) (by decide) N
  have hN₁ : σ₁.vars q.N=N := by simp [σ₁]
  have hn₁ : σ₁.vars q.n=N := by simpa only [σ₁,vars_setVar,if_neg (by decide : q.n≠q.N)] using hn
  have hp₁ : σ₁.vars pReg=ps := by simpa only [σ₁,vars_setVar,if_neg (by decide : pReg≠q.N)] using hp
  have hg₁ : σ₁.vars gReg=gs := by simpa only [σ₁,vars_setVar,if_neg (by decide : gReg≠q.N)] using hg
  have hinit : Run B (.assign q.N (.var q.n)) σ σ₁ 2 :=
    Run.assign (by simpa only [hn] using evalB_var (B:=B) (σ:=σ) (x:=q.n) (by rw [hn];omega))
  have hl : ∀x∈stable,x∉regNames canonical ∧ x≠q.j := by decide
  have he₁ : firstExpr.evalB B σ₁=some (5+N) := by
    unfold firstExpr
    exact evalB_plus (evalB_lit (by omega)) (by simpa only [hn₁] using evalB_var (B:=B) (σ:=σ₁) (x:=q.n) (by rw [hn₁];omega)) (by omega)
  obtain ⟨σ₂,hr₂,h₂,hv₂,hm₂,hreg₂,_,_,hin₂,hout₂⟩ :=
    copy_run (fieldMacros F) q names_valid stable hl firstExpr (.var pReg) (by simp [VarsIn,stable,firstExpr,plus]) (by simp [VarsIn,stable])
      h₁ he₁ (by simpa only [hp₁] using evalB_var (B:=B) (σ:=σ₁) (x:=pReg) (by rw [hp₁];omega))
      hN₁ (by omega) hpf (Or.inl (by omega))
  have hn₂ : σ₂.vars q.n=N := (hreg₂ q.n (by decide) (by decide)).trans hn₁
  have hg₂ : σ₂.vars gReg=gs := (hreg₂ gReg (by decide) (by decide)).trans hg₁
  have hN₂ : σ₂.vars q.N=N := (hreg₂ q.N (by decide) (by decide)).trans hN₁
  have he₂ : secondExpr.evalB B σ₂=some (5+N+N) := by
    unfold secondExpr firstExpr
    have hnE : (Expr.var q.n).evalB B σ₂=some N := by
      simpa only [hn₂] using evalB_var (B:=B) (σ:=σ₂) (x:=q.n) (by rw [hn₂];omega)
    exact evalB_plus (evalB_plus (evalB_lit (by omega)) hnE (by omega)) hnE (by omega)
  obtain ⟨σ₃,hr₃,h₃,hv₃,hm₃,hreg₃,_,_,hin₃,hout₃⟩ :=
    copy_run (fieldMacros F) q names_valid stable hl secondExpr (.var gReg) (by simp [VarsIn,stable,secondExpr,firstExpr,plus]) (by simp [VarsIn,stable])
      h₂ he₂ (by simpa only [hg₂] using evalB_var (B:=B) (σ:=σ₂) (x:=gReg) (by rw [hg₂];omega))
      hN₂ (by omega) hgf (Or.inl (by omega))
  obtain ⟨τ,hr₄,h₄,hzero,hm₄,hreg₄,_,hin₄,hout₄⟩ :=
    constE_run (F:=F) (r:=canonical) q ci (by decide) (by decide) [] (by simp)
      (.lit 0) trivial h₃ (evalB_lit (by omega)) (by omega)
      (.lit 0) [] (by simp) trivial (evalB_lit (by omega)) (by have := F.prime.two_le;omega)
  refine ⟨τ,?_,⟨h₄,?_,?_,?_,?_,by omega,hPd,hQd⟩,?_,?_,hin₄.trans (hin₃.trans hin₂),hout₄.trans (hout₃.trans hout₂)⟩
  · have hh:=hinit.seq (hr₂.seq (hr₃.seq hr₄))
    simpa only [load,copy_eq F,loadCost,Nat.add_assoc] using hh
  · exact (hreg₄ q.n (by decide)).trans ((hreg₃ q.n (by decide) (by decide)).trans hn₂)
  · simpa using hzero
  · intro i hi
    rw [hm₄ (5+N+i) (by omega) (by omega),hm₃ (5+N+i) (by omega) (Or.inl (by omega)),hv₂ i hi]
    rw [val_setVar F canonical (by decide : q.N≠q.WS)]
    exact hP i hi
  · intro i hi
    rw [hm₄ (5+N+N+i) (by omega) (by omega),hv₃ i hi,hm₂ (gs+i) (by omega) (Or.inr (by omega))]
    rw [val_setVar F canonical (by decide : q.N≠q.WS)]
    exact hQ i hi
  · intro s hs ht
    rw [hm₄ s hs (by omega),hm₃ s hs (Or.inr (by omega)),hm₂ s hs (Or.inr (by omega))]
    exact val_setVar F canonical (by decide) σ N s
  · intro x hx hxN hxj hxci
    rw [hreg₄ x hxci,hreg₃ x hx hxj,hreg₂ x hx hxj]
    simp only [σ₁,vars_setVar,if_neg hxN]

/-- One literal caller computes gcd on persistent coefficient arrays, preserving
all caller slots outside its output and the fixed polynomial scratch prefix. -/
theorem program_run {Sn B N ps gs os : Nat} {P Q : K[X]} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hn : σ.vars q.n=N)
    (hp : σ.vars pReg=ps) (hg : σ.vars gReg=gs) (ho : σ.vars outReg=os)
    (hfit : 5+N+N+N+N ≤ Sn)
    (hps : 5+N+N+N+N ≤ ps) (hgs : 5+N+N+N+N ≤ gs) (hos : 5+N+N+N+N ≤ os)
    (hpf : ps+N ≤ Sn) (hgf : gs+N ≤ Sn) (hof : os+N ≤ Sn)
    (hP : ∀i<N,val F canonical q.WS σ (ps+i)=P.coeff (N-1-i))
    (hQ : ∀i<N,val F canonical q.WS σ (gs+i)=Q.coeff (N-1-i))
    (hPd : P=0 ∨ P.natDegree<N) (hQd : Q=0 ∨ Q.natDegree<N) :
    ∃τ,Run B program σ τ (cost F N) ∧ Slots F canonical q.WS Sn B τ ∧
      (∀i<N,val F canonical q.WS τ (os+i)=(gcd P Q).coeff (N-1-i)) ∧
      (∀s<Sn,5+N+N+N+N ≤ s → (s<os ∨ os+N ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x∉q.list → x≠ci → x≠counter → τ.vars x=σ.vars x) ∧
      τ.vars q.n=N ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=hS.slots_word
  obtain ⟨ξ,hl,hb,hm,hv,hi,hu⟩:=load_run F hS hn hp hg hfit hps hgs hpf hgf hP hQ hPd hQd
  obtain ⟨ζ,R,hr,hz,hvr,hir,hur,hmr⟩:=
    Problem18IMPPolynomialGCDFullFrame20261002.routine_run_framed F q names_valid counter
      (by constructor <;> decide) hb hfit
  have hoξ : ξ.vars outReg=os := (hv outReg (by decide) (by decide) (by decide) (by decide)).trans ho
  have hoζ : ζ.vars outReg=os := (hvr outReg (by decide) (by decide) (by decide)).trans hoξ
  let ζ₁:=ζ.setVar q.N N
  have hs₁ : Slots F canonical q.WS Sn B ζ₁ :=
    Slots.setVar F canonical hz.slots (by decide) (by decide) N
  have hn₁ : ζ₁.vars q.n=N := by simpa only [ζ₁,vars_setVar,if_neg (by decide : q.n≠q.N)] using hz.capacity
  have hN₁ : ζ₁.vars q.N=N := by simp [ζ₁]
  have ho₁ : ζ₁.vars outReg=os := by simpa only [ζ₁,vars_setVar,if_neg (by decide : outReg≠q.N)] using hoζ
  have hassign : Run B (.assign q.N (.var q.n)) ζ ζ₁ 2 :=
    Run.assign (by simpa only [hz.capacity] using evalB_var (B:=B) (σ:=ζ) (x:=q.n) (by rw [hz.capacity];omega))
  have hfirst : firstExpr.evalB B ζ₁=some (5+N) := by
    unfold firstExpr
    exact evalB_plus (evalB_lit (by omega)) (by simpa only [hn₁] using evalB_var (B:=B) (σ:=ζ₁) (x:=q.n) (by rw [hn₁];omega)) (by omega)
  obtain ⟨τ,hcopy,hτ,hvalue,hmem,hvars,_,_,hin,hout⟩ :=
    copy_run (fieldMacros F) q names_valid stable (by decide) (.var outReg) firstExpr (by simp [VarsIn,stable]) (by simp [VarsIn,stable,firstExpr,plus])
      hs₁ (by simpa only [ho₁] using evalB_var (B:=B) (σ:=ζ₁) (x:=outReg) (by rw [ho₁];omega))
      hfirst hN₁ hof (by omega) (Or.inr (by omega))
  refine ⟨τ,?_,hτ,?_,?_,?_,?_,hin.trans (hir.trans hi),hout.trans (hur.trans hu)⟩
  · have hh:=hl.seq (hr.seq (hassign.seq hcopy))
    simpa only [program,copy_eq F,cost,Nat.add_assoc] using hh
  · intro i hi
    rw [hvalue i hi,val_setVar F canonical (by decide : q.N≠q.WS)]
    exact hz.first i hi
  · intro s hs ht ho
    rw [hmem s hs ho,val_setVar F canonical (by decide : q.N≠q.WS),hmr s hs ht,hm s hs ht]
  · intro x hx hxq hxci hxc
    have hxN : x≠q.N := by intro he;apply hxq;rw [he];decide
    have hxj : x≠q.j := by intro he;apply hxq;rw [he];decide
    rw [hvars x hx hxj]
    simp only [ζ₁,vars_setVar,if_neg hxN]
    rw [hvr x hx hxq hxc,hv x hx hxN hxj hxci]
  · exact (hvars q.n (by decide) (by decide)).trans hn₁

end Mathproof.Problem18IMPBoundaryGCDCall20261002
end

-- Module 966/1686: Mathproof.Meta.Problem18PolynomialExactQuotient20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18PolynomialExactQuotient20261002
open Polynomial
open Problem18EliminationCoordinates20260929 Problem18ArrayElimination20260929
variable {K : Type} [Field K] [DecidableEq K]

/-- All coefficients are ascending here; native buffers reverse this order. -/
noncomputable def polyOf {N : Nat} (a : Fin N → K) : K[X] :=
  ((Polynomial.degreeLTEquiv K N).symm a).1

theorem polyOf_degree {N : Nat} (a : Fin N → K) : (polyOf a).degree < N :=
  Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv K N).symm a).2

theorem polyOf_coeff {N : Nat} (a : Fin N → K) (i : Fin N) :
    (polyOf a).coeff i = a i := by
  change (Polynomial.degreeLTEquiv K N ((Polynomial.degreeLTEquiv K N).symm a)) i = a i
  rw [LinearEquiv.apply_symm_apply]

theorem polyOf_coefficients {N : Nat} (P : K[X]) (hP : P.degree < N) :
    polyOf (fun i : Fin N => P.coeff i) = P := by
  have h := (Polynomial.degreeLTEquiv K N).symm_apply_apply
    (⟨P, Polynomial.mem_degreeLT.mpr hP⟩ : Polynomial.degreeLT K N)
  exact congrArg Subtype.val h

noncomputable def generators (N : Nat) (Q : K[X]) : Fin N → Fin (2*N) → K :=
  fun j i => (Q * X^(j:Nat)).coeff i

def target (N : Nat) (P : K[X]) : Fin (2*N) → K := fun i => P.coeff i

theorem synthesis_product {N : Nat} (Q : K[X]) (a : Fin N → K) :
    ∑ j, a j • generators N Q j = target N (Q * polyOf a) := by
  have he : polyOf a = ∑ j : Fin N, monomial (j:Nat) (a j) := rfl
  ext i
  simp only [generators,target,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    he,Finset.mul_sum,finsetSum_coeff,← C_mul_X_pow_eq_monomial]
  simp only [← mul_assoc, mul_comm Q, mul_assoc, coeff_C_mul]

theorem target_injective {N : Nat} {P Q : K[X]}
    (hP : P.degree < (2*N : Nat)) (hQ : Q.degree < (2*N : Nat))
    (h : target N P = target N Q) : P=Q := by
  ext i
  by_cases hi : i < 2*N
  · exact congrFun h ⟨i,hi⟩
  · have hi' : ((2*N : Nat) : WithBot Nat) ≤ i := by exact_mod_cast (Nat.le_of_not_gt hi)
    rw [coeff_eq_zero_of_degree_lt (hP.trans_le hi'),
      coeff_eq_zero_of_degree_lt (hQ.trans_le hi')]

theorem product_degree {N : Nat} {P Q : K[X]}
    (hP : P.degree < N) (hQ : Q.degree < N) : (P*Q).degree < (2*N : Nat) := by
  by_cases hp : P=0
  · subst P
    simpa only [zero_mul] using
      (Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT K (2*N)).zero_mem))
  by_cases hq : Q=0
  · subst Q
    simpa only [mul_zero] using
      (Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT K (2*N)).zero_mem))
  have hp' : P.natDegree<N := (natDegree_lt_iff_degree_lt hp).mpr hP
  have hq' : Q.natDegree<N := (natDegree_lt_iff_degree_lt hq).mpr hQ
  exact (natDegree_lt_iff_degree_lt (mul_ne_zero hp hq)).mp
    (lt_of_le_of_lt natDegree_mul_le (by omega))

/-- The rectangular multiplication system is actually solvable whenever Q divides P. -/
theorem target_mem_span {N : Nat} {P Q : K[X]} (hQ : Q≠0)
    (hdiv : Q∣P) (hP : P.degree<N) :
    target N P ∈ Submodule.span K (Set.range (generators N Q)) := by
  have hd : (P/Q).degree<N := (degree_div_le P Q).trans_lt hP
  have he := synthesis_product Q (fun j : Fin N => (P/Q).coeff j)
  rw [polyOf_coefficients _ hd, EuclideanDomain.mul_div_cancel' hQ hdiv] at he
  rw [← he]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

/-- Actual Gaussian coordinates recover exact division. The full 2N coefficient
system is essential, including when Q has zero constant coefficient. -/
theorem coordinates_exact_quotient {N : Nat} {P Q : K[X]} (hQ : Q≠0)
    (hdiv : Q∣P) (hP : P.degree<N) (hqd : Q.degree<N) :
    ∀ j : Fin N, read (coordinates (generators N Q) (target N P)) j = (P/Q).coeff j := by
  let a := read (coordinates (generators N Q) (target N P))
  have hs := coordinates_solution (generators N Q) (target N P)
    (target_mem_span hQ hdiv hP)
  have he : target N (Q*polyOf a) = target N P :=
    (synthesis_product Q a).symm.trans hs
  have hn : (N : WithBot Nat) ≤ ((2*N : Nat) : WithBot Nat) := by exact_mod_cast (show N≤2*N by omega)
  have hm : Q*polyOf a=P := target_injective
    (product_degree hqd (polyOf_degree a)) (hP.trans_le hn) he
  have ha : polyOf a=P/Q := (mul_left_cancel₀ hQ)
    (hm.trans (EuclideanDomain.mul_div_cancel' hQ hdiv).symm)
  intro j
  change a j=(P/Q).coeff j
  rw [← polyOf_coeff a j,ha]

end Mathproof.Problem18PolynomialExactQuotient20261002
end

-- Module 967/1686: Mathproof.Meta.Problem18IMPPolynomialReverseNegate20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialReverseNegate20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def reverseNegateBody (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (mcall r q M.neg (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)))
          (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))) (plus D (.var q.j)))
    (.assign q.j (plus (.var q.j) (.lit 1)))

def reverseNegateLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (reverseNegateBody M q D S))

/-- Exact: `15 + (S.size+6) + (S.size+6) + (D.size+2) + costPoint` for the call, `4` for `j += 1`. -/
def reverseNegateStep (M : FieldMacros F r) (D S : Expr) : ℕ := 33 + D.size + 2 * S.size + M.costPoint

def reverseNegateCost (M : FieldMacros F r) (D S : Expr) (N : ℕ) : ℕ :=
  2 + (4 + reverseNegateStep M D S) * N + 4

/-- **The reversed row copy.** -/
theorem reverseNegate_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j) (D S : Expr) (hDp : VarsIn l D)
    (hSp : VarsIn l S) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    {dv sv Nv : ℕ} (hDv : D.evalB B σ = some dv) (hSv : S.evalB B σ = some sv)
    (hN : σ.vars q.N = Nv) (hdfit : dv + Nv ≤ Sn) (hsfit : sv + Nv ≤ Sn)
    (hds : dv + Nv ≤ sv ∨ sv + Nv ≤ dv) :
    ∃ τ, Run B (reverseNegateLoop M q D S) σ τ (reverseNegateCost M D S Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < Nv, val F r q.WS τ (dv + k) = -val F r q.WS σ (sv + (Nv - 1 - k))) ∧
      (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧ τ.vars q.j = Nv ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hjS : q.j ∉ regNames r := hq.2 _ q.j_mem
  have hjW : q.j ≠ q.WS := fun h => hq.WS_ne_j h.symm
  have hjA : q.j ≠ r.aBase := (hq.reg_ok q.j_mem).2.1
  have hjB : q.j ≠ r.bBase := (hq.reg_ok q.j_mem).2.2.1
  have hNA : q.N ≠ r.aBase := (hq.reg_ok q.N_mem).2.1
  have hNB : Nv < B := by omega
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have toL : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) →
      ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx => h x (hl x hx).1 (hl x hx).2
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.j ≤ Nv ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧
    (∀ k < Nv, val F r q.WS τ (dv + k) =
      if k < τ.vars q.j then -val F r q.WS σ (sv + (Nv - 1 - k)) else val F r q.WS σ (dv + k)) ∧
    (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar q.j 0) := by
    refine ⟨Slots.setVar F r hS hjS hjW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hxj; simp only [vars_setVar, if_neg hxj]
    · intro k _
      simp only [vars_setVar, if_true, Nat.not_lt_zero, if_false]
      exact val_setVar F r hjW σ 0 _
    · intro s _ _; exact val_setVar F r hjW σ 0 s
  have hNτ : ∀ τ, I τ → τ.vars q.N = Nv := fun τ hτ => by rw [hτ.2.2.1 q.N hNS hNj, hN]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hNτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (reverseNegateBody M q D S) τ τ' (reverseNegateStep M D S) ∧ I τ' ∧
        Nv - τ'.vars q.j < Nv - τ.vars q.j := by
    intro τ hτ hc
    have hN' := hNτ τ hτ
    obtain ⟨hSτ, hjle, hfix, hdst, hfr, harr, hinp, hout⟩ := hτ
    have hkN : τ.vars q.j < Nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hN']; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hN'] at hc; exact hc
    set j := τ.vars q.j with hjdef
    have hDτ : D.evalB B τ = some dv := by
      rw [evalB_congr_varsIn (toL τ hfix) D hDp]; exact hDv
    have hSτv : S.evalB B τ = some sv := by
      rw [evalB_congr_varsIn (toL τ hfix) S hSp]; exact hSv
    have eidx : (Expr.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)).evalB B τ =
        some (Nv - 1 - j) := by
      have e1 : (Expr.bin .sub (.var q.N) (.lit 1)).evalB B τ = some (Nv - 1) :=
        evalB_bin (by rw [← hN']; exact evalB_var (by rw [hN']; omega)) (evalB_lit (by omega))
          (by change Nv - 1 < B; omega)
      exact evalB_bin e1 (evalB_var (by omega)) (by change Nv - 1 - j < B; omega)
    have esrc : (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))).evalB B τ =
        some (sv + (Nv - 1 - j)) := by
      unfold plus; exact evalB_bin hSτv eidx (by change sv + (Nv - 1 - j) < B; omega)
    have hsrc : sv + (Nv - 1 - j) < dv ∨ dv + Nv ≤ sv + (Nv - 1 - j) := by
      rcases hds with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hne : dv + j ≠ sv + (Nv - 1 - j) := by rcases hsrc with h | h <;> omega
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.neg_spec hSτ
      (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)))
      (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))) (plus D (.var q.j))
      esrc esrc (evalB_plus_var hDτ rfl (by omega))
      ⟨hlA S hSp, ⟨hNA, trivial⟩, hjA⟩ ⟨hlA D hDp, hjA⟩ ⟨hlB D hDp, hjB⟩ (by omega) (by omega)
      (by omega) hne hne
    have hj1 : τ1.vars q.j = j := call_regs_all hc1 q.j hjS
    have hinc : (plus (.var q.j) (.lit 1)).evalB B τ1 = some (j + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hj1]; exact evalB_var (by rw [hj1]; omega)) (evalB_lit (by omega))
        (by change j + 1 < B; omega)
    refine ⟨τ1.setVar q.j (j + 1), ?_, ⟨Slots.setVar F r hc1.slots hjS hjW _, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono (le_of_eq ?_)
      have e1 : (plus S (Expr.bin .sub (Expr.bin .sub (Expr.var q.N) (Expr.lit 1))
          (Expr.var q.j))).size = S.size + 6 := rfl
      have e2 : (plus D (Expr.var q.j)).size = D.size + 2 := rfl
      have e3 : (plus (Expr.var q.j) (Expr.lit 1)).size = 3 := rfl
      rw [e1, e2, e3]; unfold reverseNegateStep; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxj
      simp only [vars_setVar, if_neg hxj]
      rw [call_regs_all hc1 x hx]; exact hfix x hx hxj
    · intro m hm
      rw [val_setVar F r hjW]
      simp only [vars_setVar, if_true]
      by_cases hmk : m = j
      · rw [hmk, if_pos (Nat.lt_succ_self _), hv1, hfr _ (by omega) hsrc]
      · rw [call_val hc1 (by omega) (by omega : dv + m ≠ dv + j), hdst m hm]
        by_cases hlt : m < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro s hs hout'
      have hsne : s ≠ dv + j := by rcases hout' with h | h <;> omega
      rw [val_setVar F r hjW, call_val hc1 hs hsne]
      exact hfr s hs hout'
    · intro a h1 h2
      simp only [arrs_setVar]; rw [hc1.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars q.j) (reverseNegateStep M D S)
    hdef hstep hI0
  have hNf := hNτ τf hIf
  obtain ⟨hSf, hjf, hfixf, hdstf, hfrf, harrf, hinpf, houtf⟩ := hIf
  have hjeq : τf.vars q.j = Nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hNf] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, hfrf, hfixf, hjeq, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := q.j) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.j) (Expr.var q.N)).size = 3 := rfl
    rw [e1, e2]; unfold reverseNegateCost; ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]

/-- The native sign/reversal correction used after augmented Gaussian reduction. -/
def nativeBody (q : RNames) (D S : Expr) : Com :=
  .seq (mcall canonical q (Problem18IMPFieldAddition20261001.negRoutine canonical)
    (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j)))
    (plus S (.bin .sub (.bin .sub (.var q.N) (.lit 1)) (.var q.j))) (plus D (.var q.j)))
    (.assign q.j (plus (.var q.j) (.lit 1)))
def native (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (nativeBody q D S))

open Problem18ClaudeFieldMacrosInstancePow20261001
variable [DecidableEq K] (F)

theorem native_eq (q : RNames) (D S : Expr) :
    native q D S = reverseNegateLoop (fieldMacros F) q D S := rfl

end Mathproof.Problem18IMPPolynomialReverseNegate20261002
end

-- Module 968/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPToeplitzBank20261002
section
/-!
# The Toeplitz (polynomial division) Gaussian bank loader

For polynomial coefficient vectors `p q : Fin N → K` stored in descending layout (`p i` at slot
`ps + (N-1-i)`, `q i` at slot `qs + (N-1-i)`, both slices above the bank), `toeplitzCom` writes at
slot `0` the augmented elimination bank with `m = N` generators of width `n = 2N`:
* slots `0 … 4` are zero;
* slots `5 + i` hold the target `x = p ‖ 0` (`i < 2N`), slots `5 + 2N + k` (`k < N`) are zero;
* row `j < N` starts at `rowStart (2N+N) j`, with prefix the shifted generator
  `v j i = q (i - j)` for `j ≤ i < j + N` (zero elsewhere) and suffix the unit vector `e_j`.
One literal `Com` for every `N`, `K`, `F`: counted loops, literal stores of `0`/`1` and reversed
slot copies only.  Lead module (Claude), 2026-10-02, answering ASTRA-POLYNOMIAL-TOEPLITZ-BANK.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Mathproof.Problem18ClaudeIMPToeplitzBank20261002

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
open Mathproof.Problem18ClaudeIMPBankLoad20261001
open Mathproof.Problem18ClaudeIMPRevCopy20261002

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-! ## Registers -/

/-- Inputs `Nr pS qS`; work registers `n2 n3 L zr s j ra ci`. -/
structure TNames where
  Nr : String
  pS : String
  qS : String
  n2 : String
  n3 : String
  L : String
  zr : String
  s : String
  j : String
  ra : String
  ci : String

def TNames.list (w : TNames) : List String :=
  [w.Nr, w.pS, w.qS, w.n2, w.n3, w.L, w.zr, w.s, w.j, w.ra, w.ci]

/-- The registers the loader overwrites (besides `q.j`, `q.N`, `q.n`, `q.c`). -/
def TNames.work (w : TNames) : List String := [w.n2, w.n3, w.L, w.zr, w.s, w.j, w.ra, w.ci]

structure TNames.Valid (r : FieldNames) (q : RNames) (w : TNames) : Prop where
  nodup : w.list.Nodup
  reg : ∀ x ∈ w.list, x ∉ regNames r
  notq : ∀ x ∈ w.list, x ∉ q.list

theorem TNames.Valid.ne {q : RNames} {w : TNames} (hw : w.Valid r q) (a b : ℕ) (ha : a < 11)
    (hb : b < 11) (hab : a ≠ b) :
    w.list[a]'(by simp [TNames.list]; omega) ≠ w.list[b]'(by simp [TNames.list]; omega) :=
  fun e => hab ((hw.nodup.getElem_inj_iff).mp e)

theorem TNames.Valid.ws {q : RNames} {w : TNames} (hw : w.Valid r q) {y : String}
    (hy : y ∈ w.list) : y ≠ q.WS := fun e => hw.notq y hy (by rw [e]; exact q.WS_mem)

theorem TNames.Valid.j {q : RNames} {w : TNames} (hw : w.Valid r q) {y : String}
    (hy : y ∈ w.list) : y ≠ q.j := fun e => hw.notq y hy (by rw [e]; exact q.j_mem)

theorem TNames.Valid.N {q : RNames} {w : TNames} (hw : w.Valid r q) {y : String}
    (hy : y ∈ w.list) : y ≠ q.N := fun e => hw.notq y hy (by rw [e]; exact q.N_mem)

theorem TNames.Valid.n {q : RNames} {w : TNames} (hw : w.Valid r q) {y : String}
    (hy : y ∈ w.list) : y ≠ q.n := fun e => hw.notq y hy (by rw [e]; simp [RNames.list])

theorem TNames.Valid.c {q : RNames} {w : TNames} (hw : w.Valid r q) {y : String}
    (hy : y ∈ w.list) : y ≠ q.c := fun e => hw.notq y hy (by rw [e]; simp [RNames.list])

/-- The `LNames` view used to reuse the zero-fill of the generic loader (`bank := zr = 0`,
`Lr := L`, `k := s`, `ci := ci`; the other fields are unused by `fill_run`). -/
def tL (w : TNames) : LNames :=
  ⟨w.zr, w.zr, w.zr, w.zr, w.zr, w.zr, w.L, w.s, w.zr, w.zr, w.zr, w.ci⟩

/-! ## The semantic objects (ASTRA's target and generators) -/

/-- The target `x = p ‖ 0 : Fin (2N) → K`. -/
def toepTarget {N : ℕ} (p : Fin N → K) : Fin (2 * N) → K := fun i =>
  if h : i.val < N then p ⟨i.val, h⟩ else 0

/-- The generators `v j = shift_j q : Fin (2N) → K`. -/
def toepGen {N : ℕ} (qv : Fin N → K) : Fin N → Fin (2 * N) → K := fun j i =>
  if h : j.val ≤ i.val ∧ i.val - j.val < N then qv ⟨i.val - j.val, h.2⟩ else 0

/-! ## The program -/

def raE (w : TNames) : Expr := plus (plus (.lit 5) (.var w.n3)) (.bin .mul (.var w.j) (.var w.n3))

def rowDst (w : TNames) : Expr := plus (.var w.ra) (.var w.j)

def oneE (w : TNames) : Expr := plus (plus (.var w.ra) (.var w.n2)) (.var w.j)

/-- One row: `ra := rowStart (3N) j`; reversed copy of `q` to `ra + j`; the one at `ra + 2N + j`. -/
def rowBody (M : FieldMacros F r) (q : RNames) (w : TNames) : Com :=
  .seq (.assign w.ra (raE w))
  (.seq (rcopyLoop M q (rowDst w) (.var w.qS))
  (.seq (constLoadE r q w.ci (oneE w) (.lit 1))
        (.assign w.j (plus (.var w.j) (.lit 1)))))

def rowLoop (M : FieldMacros F r) (q : RNames) (w : TNames) : Com :=
  .seq (.assign w.j (.lit 0)) (.while (.lt (.var w.j) (.var w.Nr)) (rowBody M q w))

def rowStepT (M : FieldMacros F r) (w : TNames) (N : ℕ) : ℕ :=
  8 + (rcopyCost M (rowDst w) (.var w.qS) N + (constCostE (oneE w) (.lit 1) F.e + 4))

def rowsCost (M : FieldMacros F r) (w : TNames) (N : ℕ) : ℕ :=
  2 + ((4 + rowStepT M w N) * N + 4)

/-- `zr := 0; n2 := 2N; n3 := 3N; L := rowStart (3N) N; q.N := N`. -/
def setupCom (q : RNames) (w : TNames) : Com :=
  .seq (.assign w.zr (.lit 0))
  (.seq (.assign w.n2 (plus (.var w.Nr) (.var w.Nr)))
  (.seq (.assign w.n3 (plus (.var w.n2) (.var w.Nr)))
  (.seq (.assign w.L (plus (plus (.lit 5) (.var w.n3)) (.bin .mul (.var w.Nr) (.var w.n3))))
        (.assign q.N (.var w.Nr)))))

/-- `q.n := 2N; q.N := 3N; q.c := N`. -/
def finishCom (q : RNames) (w : TNames) : Com :=
  .seq (.assign q.n (.var w.n2)) (.seq (.assign q.N (.var w.n3)) (.assign q.c (.var w.Nr)))

/-- **The Toeplitz bank loader**: one literal program for every `N`, `K`, `F`. -/
def toeplitzCom (M : FieldMacros F r) (q : RNames) (w : TNames) : Com :=
  .seq (setupCom q w)
  (.seq (fillCom r q (tL w))
  (.seq (rcopyLoop M q (.lit 5) (.var w.pS))
  (.seq (rowLoop M q w) (finishCom q w))))

def toeplitzCost (M : FieldMacros F r) (w : TNames) (N : ℕ) : ℕ :=
  20 + (fillCost F.e (rowStart (2 * N + N) N) +
    (rcopyCost M (.lit 5) (.var w.pS) N + (rowsCost M w N + 6)))

/-! ## The rows -/

theorem rows_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (w : TNames)
    (hw : w.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {N qs : ℕ}
    (hN : σ.vars w.Nr = N) (hqs : σ.vars w.qS = qs) (hn2 : σ.vars w.n2 = 2 * N)
    (hn3 : σ.vars w.n3 = 2 * N + N) (hqN : σ.vars q.N = N)
    (hfit : rowStart (2 * N + N) N ≤ Sn) (hqL : rowStart (2 * N + N) N ≤ qs)
    (hqfit : qs + N ≤ Sn)
    (hzero : ∀ s, rowStart (2 * N + N) 0 ≤ s → s < rowStart (2 * N + N) N →
      val F r q.WS σ s = 0)
    (qv : Fin N → K) (hqv : ∀ i : Fin N, val F r q.WS σ (qs + (N - 1 - i.val)) = qv i) :
    ∃ τ, Run B (rowLoop M q w) σ τ (rowsCost M w N) ∧ Slots F r q.WS Sn B τ ∧
      (∀ (a : Fin N) (i : Fin (2 * N)),
        val F r q.WS τ (rowStart (2 * N + N) a.val + i.val) = toepGen qv a i) ∧
      (∀ (a u : Fin N), val F r q.WS τ (rowStart (2 * N + N) a.val + 2 * N + u.val) =
        if u = a then 1 else 0) ∧
      (∀ s < Sn, (s < rowStart (2 * N + N) 0 ∨ rowStart (2 * N + N) N ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ w.j → y ≠ w.ra → y ≠ w.ci →
        τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hp1 : (1 : ℕ) < F.p := F.prime.one_lt
  -- names (indices: Nr 0, pS 1, qS 2, n2 3, n3 4, L 5, zr 6, s 7, j 8, ra 9, ci 10)
  have hjS : w.j ∉ regNames r := hw.reg _ (by simp [TNames.list])
  have hraS : w.ra ∉ regNames r := hw.reg _ (by simp [TNames.list])
  have hciS : w.ci ∉ regNames r := hw.reg _ (by simp [TNames.list])
  have hjW : w.j ≠ q.WS := hw.ws (by simp [TNames.list])
  have hraW : w.ra ≠ q.WS := hw.ws (by simp [TNames.list])
  have hciW : w.ci ≠ q.WS := hw.ws (by simp [TNames.list])
  have hjJ : w.j ≠ q.j := hw.j (by simp [TNames.list])
  have hraJ : w.ra ≠ q.j := hw.j (by simp [TNames.list])
  have hNS : q.N ∉ regNames r := hq.avoid _ q.N_mem
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hjra : w.j ≠ w.ra := hw.ne 8 9 (by omega) (by omega) (by omega)
  have hjci : w.j ≠ w.ci := hw.ne 8 10 (by omega) (by omega) (by omega)
  have hraci : w.ra ≠ w.ci := hw.ne 9 10 (by omega) (by omega) (by omega)
  have hn2ci : w.n2 ≠ w.ci := hw.ne 3 10 (by omega) (by omega) (by omega)
  -- the tracked registers are kept by the body
  have keepReg : ∀ y, y ∈ [w.Nr, w.qS, w.n2, w.n3, q.N] →
      y ∉ regNames r ∧ y ≠ q.j ∧ y ≠ w.j ∧ y ≠ w.ra ∧ y ≠ w.ci := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hw.reg _ (by simp [TNames.list]), hw.j (by simp [TNames.list]),
        hw.ne 0 8 (by omega) (by omega) (by omega), hw.ne 0 9 (by omega) (by omega) (by omega),
        hw.ne 0 10 (by omega) (by omega) (by omega)⟩
    · exact ⟨hw.reg _ (by simp [TNames.list]), hw.j (by simp [TNames.list]),
        hw.ne 2 8 (by omega) (by omega) (by omega), hw.ne 2 9 (by omega) (by omega) (by omega),
        hw.ne 2 10 (by omega) (by omega) (by omega)⟩
    · exact ⟨hw.reg _ (by simp [TNames.list]), hw.j (by simp [TNames.list]),
        hw.ne 3 8 (by omega) (by omega) (by omega), hw.ne 3 9 (by omega) (by omega) (by omega),
        hw.ne 3 10 (by omega) (by omega) (by omega)⟩
    · exact ⟨hw.reg _ (by simp [TNames.list]), hw.j (by simp [TNames.list]),
        hw.ne 4 8 (by omega) (by omega) (by omega), hw.ne 4 9 (by omega) (by omega) (by omega),
        hw.ne 4 10 (by omega) (by omega) (by omega)⟩
    · exact ⟨hNS, hNj, fun e => hw.N (y := w.j) (by simp [TNames.list]) e.symm,
        fun e => hw.N (y := w.ra) (by simp [TNames.list]) e.symm,
        fun e => hw.N (y := w.ci) (by simp [TNames.list]) e.symm⟩
  have hR0' : rowStart (2 * N + N) 0 = 5 + (2 * N + N) := by unfold rowStart; omega
  have hRN : rowStart (2 * N + N) N = 5 + (2 * N + N) + N * (2 * N + N) := rfl
  have hNB : N < B := by omega
  -- the invariant
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars w.j ≤ N ∧
    (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ w.j → y ≠ w.ra → y ≠ w.ci →
      τ.vars y = σ.vars y) ∧
    (∀ (a : Fin N), a.val < τ.vars w.j → ∀ i : Fin (2 * N),
      val F r q.WS τ (rowStart (2 * N + N) a.val + i.val) = toepGen qv a i) ∧
    (∀ (a : Fin N), a.val < τ.vars w.j → ∀ u : Fin N,
      val F r q.WS τ (rowStart (2 * N + N) a.val + 2 * N + u.val) = if u = a then 1 else 0) ∧
    (∀ s < Sn, (s < rowStart (2 * N + N) 0 ∨ rowStart (2 * N + N) (τ.vars w.j) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  set σ0 := σ.setVar w.j 0 with hσ0
  have hI0 : I σ0 := by
    refine ⟨Slots.setVar F r hS hjS hjW 0, by simp [hσ0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y _ _ hy _ _; simp [hσ0, hy]
    · intro a ha; simp [hσ0] at ha
    · intro a ha; simp [hσ0] at ha
    · intro s _ _; exact val_setVar F r hjW σ 0 s
    · intro a _ _; simp [hσ0]
    · simp [hσ0]
    · simp [hσ0]
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var w.j) (.var w.Nr)).evalB B τ = some b := by
    intro τ hτ
    have hNτ : τ.vars w.Nr = N := by
      obtain ⟨a1, a2, a3, a4, a5⟩ := keepReg w.Nr (by simp)
      rw [hτ.2.2.1 _ a1 a2 a3 a4 a5, hN]
    exact ⟨_, evalB_condLt (evalB_var (by have := hτ.2.1; omega))
      (evalB_var (by rw [hNτ]; omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var w.j) (.var w.Nr)).evalB B τ = some true →
      ∃ τ', Run B (rowBody M q w) τ τ' (rowStepT M w N) ∧ I τ' ∧
        N - τ'.vars w.j < N - τ.vars w.j := by
    intro τ hτ hc
    obtain ⟨hSτ, hjτ, hxτ, hpτ, hsτ, hfτ, haτ, hinτ, houτ⟩ := hτ
    have kr : ∀ y, y ∈ [w.Nr, w.qS, w.n2, w.n3, q.N] → τ.vars y = σ.vars y := by
      intro y hy
      obtain ⟨a1, a2, a3, a4, a5⟩ := keepReg y hy
      exact hxτ y a1 a2 a3 a4 a5
    have hNτ : τ.vars w.Nr = N := by rw [kr _ (by simp), hN]
    have hqτ : τ.vars w.qS = qs := by rw [kr _ (by simp), hqs]
    have hn2τ : τ.vars w.n2 = 2 * N := by rw [kr _ (by simp), hn2]
    have hn3τ : τ.vars w.n3 = 2 * N + N := by rw [kr _ (by simp), hn3]
    have hqNτ : τ.vars q.N = N := by rw [kr _ (by simp), hqN]
    set jv := τ.vars w.j with hjvdef
    have hlt : jv < N := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNτ]; omega)), hNτ] at hc
      simpa using hc
    have hRle : rowStart (2 * N + N) jv + (2 * N + N) ≤ rowStart (2 * N + N) N :=
      rs_le (by omega)
    have hR0 : rowStart (2 * N + N) 0 ≤ rowStart (2 * N + N) jv := rs_mono (by omega)
    have hRjv : rowStart (2 * N + N) jv = 5 + (2 * N + N) + jv * (2 * N + N) := rfl
    set R := rowStart (2 * N + N) jv with hRdef
    -- `ra`
    have eRa : (raE w).evalB B τ = some R := by
      have h1 : (plus (.lit 5) (.var w.n3)).evalB B τ = some (5 + (2 * N + N)) :=
        evalB_plus (evalB_lit (by omega)) (evalB_var_eqB hn3τ (by omega)) (by omega)
      have h2 : (Expr.bin .mul (.var w.j) (.var w.n3)).evalB B τ = some (jv * (2 * N + N)) :=
        evalB_mul (evalB_var (by omega)) (evalB_var_eqB hn3τ (by omega)) (by omega)
      have h3 := evalB_plus h1 h2 (by omega)
      rw [show 5 + (2 * N + N) + jv * (2 * N + N) = R by omega] at h3
      exact h3
    set τ1 := τ.setVar w.ra R with hτ1
    have v1 : ∀ y, y ≠ w.ra → τ1.vars y = τ.vars y := fun y hy => by simp [hτ1, hy]
    have hS1 : Slots F r q.WS Sn B τ1 := Slots.setVar F r hSτ hraS hraW R
    have val1 : ∀ s, val F r q.WS τ1 s = val F r q.WS τ s := fun s => by
      rw [hτ1, val_setVar F r hraW]
    -- the reversed copy of `q` to `R + jv`
    have eD : (rowDst w).evalB B τ1 = some (R + jv) := by
      have er : τ1.vars w.ra = R := by simp [hτ1]
      have ej : τ1.vars w.j = jv := v1 _ hjra
      exact evalB_plus (evalB_var_eqB er (by omega)) (evalB_var_eqB ej (by omega)) (by omega)
    have eS : (Expr.var w.qS).evalB B τ1 = some qs :=
      evalB_var_eqB (by rw [v1 _ (keepReg w.qS (by simp)).2.2.2.1, hqτ]) (by omega)
    have hN1 : τ1.vars q.N = N := by rw [v1 _ (keepReg q.N (by simp)).2.2.2.1, hqNτ]
    obtain ⟨τ2, hr2, hS2, hv2, hf2, hx2, -, ha2, hi2, ho2⟩ :=
      rcopy_run M q hq [w.ra, w.j, w.qS]
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨hraS, hraJ⟩
            · exact ⟨hjS, hjJ⟩
            · exact ⟨hw.reg _ (by simp [TNames.list]), hw.j (by simp [TNames.list])⟩)
        (rowDst w) (.var w.qS) (by simp [rowDst, plus, VarsIn]) (by simp [VarsIn]) hS1 eD eS hN1
        (by omega) hqfit (Or.inl (by omega))
    -- the one
    have eOne : (oneE w).evalB B τ2 = some (R + 2 * N + jv) := by
      have er : τ2.vars w.ra = R := by rw [hx2 _ hraS hraJ]; simp [hτ1]
      have en : τ2.vars w.n2 = 2 * N := by
        obtain ⟨a1, a2, _, a4, _⟩ := keepReg w.n2 (by simp)
        rw [hx2 _ a1 a2, v1 _ a4, hn2τ]
      have ej : τ2.vars w.j = jv := by rw [hx2 _ hjS hjJ, v1 _ hjra]
      exact evalB_plus (evalB_plus (evalB_var_eqB er (by omega)) (evalB_var_eqB en (by omega))
        (by omega)) (evalB_var_eqB ej (by omega)) (by omega)
    obtain ⟨τ3, hr3, hS3, hv3, hoth3, hvars3, harr3, hinp3, hout3⟩ :=
      constE_run q w.ci hciS hciW [w.ra, w.n2, w.j]
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact hraci
            · exact hn2ci
            · exact hjci)
        (oneE w) (by simp [oneE, plus, VarsIn]) hS2 eOne (by omega) (.lit 1) [] (by simp) trivial
        (evalB_lit (by omega)) hp1
    have ej3 : τ3.vars w.j = jv := by rw [hvars3 _ hjci, hx2 _ hjS hjJ, v1 _ hjra]
    have eJ : (plus (.var w.j) (.lit 1)).evalB B τ3 = some (jv + 1) :=
      evalB_plus (evalB_var_eqB ej3 (by omega)) (evalB_lit (by omega)) (by omega)
    set τ4 := τ3.setVar w.j (jv + 1) with hτ4
    -- what the step does to the slots
    have keep : ∀ s < Sn, s ≠ R + 2 * N + jv → (s < R + jv ∨ R + jv + N ≤ s) →
        val F r q.WS τ4 s = val F r q.WS τ s := by
      intro s hs h1 h2
      rw [hτ4, val_setVar F r hjW, hoth3 s hs h1, hf2 s hs h2, val1]
    have copied : ∀ t : Fin N, val F r q.WS τ4 (R + jv + t.val) = qv t := by
      intro t
      have ht := t.isLt
      rw [hτ4, val_setVar F r hjW, hoth3 (R + jv + t.val) (by omega) (by omega), hv2 t.val ht,
        val1, hfτ (qs + (N - 1 - t.val)) (by omega) (Or.inr (by omega))]
      exact hqv t
    have one : val F r q.WS τ4 (R + 2 * N + jv) = 1 := by
      rw [hτ4, val_setVar F r hjW, hv3]; simp
    refine ⟨τ4, ?_, ⟨Slots.setVar F r hS3 hjS hjW _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ((Run.assign eRa).seq (hr2.seq (hr3.seq (Run.assign eJ)))).mono (le_of_eq ?_)
      simp only [rowStepT, raE, plus, Expr.size]
      try ring
    · simp [hτ4]; omega
    · intro y y1 y2 y3 y4 y5
      rw [hτ4, vars_setVar, if_neg y3, hvars3 _ y5, hx2 _ y1 y2, v1 _ y4, hxτ y y1 y2 y3 y4 y5]
    · intro a ha i
      have hi := i.isLt
      simp only [hτ4, vars_setVar, if_true] at ha
      by_cases hai : a.val = jv
      · rw [hai]
        by_cases hin : jv ≤ i.val ∧ i.val - jv < N
        · have e : R + i.val = R + jv + (i.val - jv) := by omega
          rw [e, copied ⟨i.val - jv, hin.2⟩]
          unfold toepGen
          rw [dif_pos (by rw [hai]; exact hin)]
          congr 1; exact Fin.ext (by simp [hai])
        · have hne : R + i.val ≠ R + 2 * N + jv := by omega
          rw [keep _ (by omega) hne (by omega), hfτ _ (by omega) (Or.inr (by omega))]
          unfold toepGen
          rw [dif_neg (by rw [hai]; exact hin)]
          exact hzero (R + i.val) (by omega) (by omega)
      · have hle : rowStart (2 * N + N) a.val + (2 * N + N) ≤ R := rs_le (by omega)
        rw [keep _ (by omega) (by omega) (Or.inl (by omega))]
        exact hpτ a (by omega) i
    · intro a ha u
      have hu := u.isLt
      simp only [hτ4, vars_setVar, if_true] at ha
      by_cases hai : a.val = jv
      · by_cases hu' : u.val = jv
        · have hue : u = a := Fin.ext (hu'.trans hai.symm)
          rw [if_pos hue, hai, hu']
          exact one
        · rw [if_neg (fun e => hu' (by rw [e]; exact hai)), hai,
            keep _ (by omega) (by omega) (Or.inr (by omega)),
            hfτ _ (by omega) (Or.inr (by omega))]
          exact hzero (R + 2 * N + u.val) (by omega) (by omega)
      · have hle : rowStart (2 * N + N) a.val + (2 * N + N) ≤ R := rs_le (by omega)
        rw [keep _ (by omega) (by omega) (Or.inl (by omega))]
        exact hsτ a (by omega) u
    · intro s hs ho
      simp only [hτ4, vars_setVar, if_true, rs_succ] at ho
      rcases ho with ho | ho
      · rw [keep s hs (by omega) (Or.inl (by omega))]
        exact hfτ s hs (Or.inl ho)
      · rw [keep s hs (by omega) (Or.inr (by omega))]
        exact hfτ s hs (Or.inr (by omega))
    · intro a h1 h2
      rw [hτ4, arrs_setVar, harr3 a h1, ha2 a h1 h2, hτ1, arrs_setVar, haτ a h1 h2]
    · rw [hτ4, inp_setVar, hinp3, hi2, hτ1, inp_setVar, hinτ]
    · rw [hτ4, out_setVar, hout3, ho2, hτ1, out_setVar, houτ]
    · simp [hτ4]; omega
  obtain ⟨τ, hr, hI, hc⟩ := Run.while_count I (fun τ => N - τ.vars w.j) (rowStepT M w N)
    hdef hstep hI0
  obtain ⟨hSτ, hjτ, hxτ, hpτ, hsτ, hfτ, haτ, hinτ, houτ⟩ := hI
  have hNτ : τ.vars w.Nr = N := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := keepReg w.Nr (by simp)
    rw [hxτ _ a1 a2 a3 a4 a5, hN]
  have hjN : τ.vars w.j = N := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNτ]; omega)), hNτ] at hc
    simp at hc; omega
  refine ⟨τ, ?_, hSτ, fun a i => hpτ a (by omega) i, fun a u => hsτ a (by omega) u,
    fun s hs ho => hfτ s hs (by rw [hjN]; exact ho), hxτ, haτ, hinτ, houτ⟩
  refine ((Run.assign (x := w.j) (evalB_lit (σ := σ) (n := 0) (by omega))).seq hr).mono
    (le_of_eq ?_)
  simp only [rowsCost, Cond.size, Expr.size, hσ0, vars_setVar, if_true, Nat.sub_zero]
  try ring

/-! ## The loader -/

set_option maxHeartbeats 1600000 in
/-- **The Toeplitz bank loader.** -/
theorem toeplitz_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (w : TNames)
    (hw : w.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {N ps qs : ℕ}
    (hN : σ.vars w.Nr = N) (hps : σ.vars w.pS = ps) (hqs : σ.vars w.qS = qs)
    (hpL : rowStart (2 * N + N) N ≤ ps) (hpfit : ps + N ≤ Sn)
    (hqL : rowStart (2 * N + N) N ≤ qs) (hqfit : qs + N ≤ Sn)
    (p qv : Fin N → K)
    (hp : ∀ i : Fin N, val F r q.WS σ (ps + (N - 1 - i.val)) = p i)
    (hqv : ∀ i : Fin N, val F r q.WS σ (qs + (N - 1 - i.val)) = qv i) :
    ∃ τ, Run B (toeplitzCom M q w) σ τ (toeplitzCost M w N) ∧ Slots F r q.WS Sn B τ ∧
      (∀ s < 5, val F r q.WS τ s = 0) ∧
      (∀ i : Fin (2 * N), val F r q.WS τ (5 + i.val) = toepTarget p i) ∧
      (∀ u < N, val F r q.WS τ (5 + 2 * N + u) = 0) ∧
      (∀ (a : Fin N) (i : Fin (2 * N)),
        val F r q.WS τ (rowStart (2 * N + N) a.val + i.val) = toepGen qv a i) ∧
      (∀ (a u : Fin N), val F r q.WS τ (rowStart (2 * N + N) a.val + 2 * N + u.val) =
        if u = a then 1 else 0) ∧
      (∀ s < Sn, rowStart (2 * N + N) N ≤ s → val F r q.WS τ s = val F r q.WS σ s) ∧
      τ.vars q.n = 2 * N ∧ τ.vars q.N = 2 * N + N ∧ τ.vars q.c = N ∧
      τ.vars w.Nr = N ∧ τ.vars w.pS = ps ∧ τ.vars w.qS = qs ∧
      (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ q.N → y ≠ q.n → y ≠ q.c → y ∉ w.work →
        τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hLvE : rowStart (2 * N + N) N = 5 + (2 * N + N) + N * (2 * N + N) := rfl
  have hR0 : rowStart (2 * N + N) 0 = 5 + (2 * N + N) := by unfold rowStart; omega
  have hLS : rowStart (2 * N + N) N ≤ Sn := by omega
  have hNB : N < B := by omega
  -- names (indices: Nr 0, pS 1, qS 2, n2 3, n3 4, L 5, zr 6, s 7, j 8, ra 9, ci 10)
  have memL : ∀ y ∈ w.list, y ∉ regNames r ∧ y ≠ q.WS ∧ y ≠ q.j ∧ y ≠ q.N ∧ y ≠ q.n ∧ y ≠ q.c :=
    fun y hy => ⟨hw.reg _ hy, hw.ws hy, hw.j hy, hw.N hy, hw.n hy, hw.c hy⟩
  have mNr := memL w.Nr (by simp [TNames.list])
  have mpS := memL w.pS (by simp [TNames.list])
  have mqS := memL w.qS (by simp [TNames.list])
  have mn2 := memL w.n2 (by simp [TNames.list])
  have mn3 := memL w.n3 (by simp [TNames.list])
  have mL := memL w.L (by simp [TNames.list])
  have mzr := memL w.zr (by simp [TNames.list])
  have ms := memL w.s (by simp [TNames.list])
  have mj := memL w.j (by simp [TNames.list])
  have mra := memL w.ra (by simp [TNames.list])
  have mci := memL w.ci (by simp [TNames.list])
  have hNS : q.N ∉ regNames r := hq.avoid _ q.N_mem
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hnS : q.n ∉ regNames r := hq.avoid _ (by simp [RNames.list])
  have hnW : q.n ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hcS : q.c ∉ regNames r := hq.avoid _ (by simp [RNames.list])
  have hcW : q.c ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  -- distinctness by position
  have n_Nr_n2 : w.Nr ≠ w.n2 := hw.ne 0 3 (by omega) (by omega) (by omega)
  have n_Nr_n3 : w.Nr ≠ w.n3 := hw.ne 0 4 (by omega) (by omega) (by omega)
  have n_Nr_L : w.Nr ≠ w.L := hw.ne 0 5 (by omega) (by omega) (by omega)
  have n_Nr_zr : w.Nr ≠ w.zr := hw.ne 0 6 (by omega) (by omega) (by omega)
  have n_Nr_s : w.Nr ≠ w.s := hw.ne 0 7 (by omega) (by omega) (by omega)
  have n_Nr_j : w.Nr ≠ w.j := hw.ne 0 8 (by omega) (by omega) (by omega)
  have n_Nr_ra : w.Nr ≠ w.ra := hw.ne 0 9 (by omega) (by omega) (by omega)
  have n_Nr_ci : w.Nr ≠ w.ci := hw.ne 0 10 (by omega) (by omega) (by omega)
  have n_pS_n2 : w.pS ≠ w.n2 := hw.ne 1 3 (by omega) (by omega) (by omega)
  have n_pS_n3 : w.pS ≠ w.n3 := hw.ne 1 4 (by omega) (by omega) (by omega)
  have n_pS_L : w.pS ≠ w.L := hw.ne 1 5 (by omega) (by omega) (by omega)
  have n_pS_zr : w.pS ≠ w.zr := hw.ne 1 6 (by omega) (by omega) (by omega)
  have n_pS_s : w.pS ≠ w.s := hw.ne 1 7 (by omega) (by omega) (by omega)
  have n_pS_j : w.pS ≠ w.j := hw.ne 1 8 (by omega) (by omega) (by omega)
  have n_pS_ra : w.pS ≠ w.ra := hw.ne 1 9 (by omega) (by omega) (by omega)
  have n_pS_ci : w.pS ≠ w.ci := hw.ne 1 10 (by omega) (by omega) (by omega)
  have n_qS_n2 : w.qS ≠ w.n2 := hw.ne 2 3 (by omega) (by omega) (by omega)
  have n_qS_n3 : w.qS ≠ w.n3 := hw.ne 2 4 (by omega) (by omega) (by omega)
  have n_qS_L : w.qS ≠ w.L := hw.ne 2 5 (by omega) (by omega) (by omega)
  have n_qS_zr : w.qS ≠ w.zr := hw.ne 2 6 (by omega) (by omega) (by omega)
  have n_qS_s : w.qS ≠ w.s := hw.ne 2 7 (by omega) (by omega) (by omega)
  have n_qS_j : w.qS ≠ w.j := hw.ne 2 8 (by omega) (by omega) (by omega)
  have n_qS_ra : w.qS ≠ w.ra := hw.ne 2 9 (by omega) (by omega) (by omega)
  have n_qS_ci : w.qS ≠ w.ci := hw.ne 2 10 (by omega) (by omega) (by omega)
  have n_n2_n3 : w.n2 ≠ w.n3 := hw.ne 3 4 (by omega) (by omega) (by omega)
  have n_n2_L : w.n2 ≠ w.L := hw.ne 3 5 (by omega) (by omega) (by omega)
  have n_n2_zr : w.n2 ≠ w.zr := hw.ne 3 6 (by omega) (by omega) (by omega)
  have n_n2_s : w.n2 ≠ w.s := hw.ne 3 7 (by omega) (by omega) (by omega)
  have n_n2_j : w.n2 ≠ w.j := hw.ne 3 8 (by omega) (by omega) (by omega)
  have n_n2_ra : w.n2 ≠ w.ra := hw.ne 3 9 (by omega) (by omega) (by omega)
  have n_n2_ci : w.n2 ≠ w.ci := hw.ne 3 10 (by omega) (by omega) (by omega)
  have n_n3_L : w.n3 ≠ w.L := hw.ne 4 5 (by omega) (by omega) (by omega)
  have n_n3_zr : w.n3 ≠ w.zr := hw.ne 4 6 (by omega) (by omega) (by omega)
  have n_n3_s : w.n3 ≠ w.s := hw.ne 4 7 (by omega) (by omega) (by omega)
  have n_n3_j : w.n3 ≠ w.j := hw.ne 4 8 (by omega) (by omega) (by omega)
  have n_n3_ra : w.n3 ≠ w.ra := hw.ne 4 9 (by omega) (by omega) (by omega)
  have n_n3_ci : w.n3 ≠ w.ci := hw.ne 4 10 (by omega) (by omega) (by omega)
  have n_L_zr : w.L ≠ w.zr := hw.ne 5 6 (by omega) (by omega) (by omega)
  have n_L_s : w.L ≠ w.s := hw.ne 5 7 (by omega) (by omega) (by omega)
  have n_L_ci : w.L ≠ w.ci := hw.ne 5 10 (by omega) (by omega) (by omega)
  have n_zr_s : w.zr ≠ w.s := hw.ne 6 7 (by omega) (by omega) (by omega)
  have n_zr_ci : w.zr ≠ w.ci := hw.ne 6 10 (by omega) (by omega) (by omega)
  have n_s_ci : w.s ≠ w.ci := hw.ne 7 10 (by omega) (by omega) (by omega)
  -- setup: `zr := 0`
  set σ1 := σ.setVar w.zr 0 with hσ1
  have k1 : ∀ y, y ≠ w.zr → σ1.vars y = σ.vars y := fun y hy => by
    simp only [hσ1, vars_setVar, if_neg hy]
  -- `n2 := N + N`
  have e2 : (plus (.var w.Nr) (.var w.Nr)).evalB B σ1 = some (2 * N) := by
    have h : (plus (.var w.Nr) (.var w.Nr)).evalB B σ1 = some (N + N) :=
      evalB_plus (evalB_var_eqB (by rw [k1 _ n_Nr_zr, hN] : σ1.vars w.Nr = N) hNB)
        (evalB_var_eqB (by rw [k1 _ n_Nr_zr, hN] : σ1.vars w.Nr = N) hNB) (by omega)
    rw [show N + N = 2 * N by omega] at h; exact h
  set σ2 := σ1.setVar w.n2 (2 * N) with hσ2
  have k2 : ∀ y, y ≠ w.zr → y ≠ w.n2 → σ2.vars y = σ.vars y := fun y h1 h2 => by
    simp only [hσ2, vars_setVar, if_neg h2]; exact k1 y h1
  -- `n3 := 2N + N`
  have e3 : (plus (.var w.n2) (.var w.Nr)).evalB B σ2 = some (2 * N + N) :=
    evalB_plus (evalB_var_eqB (by simp [hσ2]) (by omega))
      (evalB_var_eqB (by rw [k2 _ n_Nr_zr n_Nr_n2, hN]) hNB) (by omega)
  set σ3 := σ2.setVar w.n3 (2 * N + N) with hσ3
  have k3 : ∀ y, y ≠ w.zr → y ≠ w.n2 → y ≠ w.n3 → σ3.vars y = σ.vars y := fun y h1 h2 h3 => by
    simp only [hσ3, vars_setVar, if_neg h3]; exact k2 y h1 h2
  -- `L := rowStart (3N) N`
  have e4 : (plus (plus (.lit 5) (.var w.n3)) (.bin .mul (.var w.Nr) (.var w.n3))).evalB B σ3 =
      some (rowStart (2 * N + N) N) := by
    have h1 : (plus (.lit 5) (.var w.n3)).evalB B σ3 = some (5 + (2 * N + N)) :=
      evalB_plus (evalB_lit (by omega))
        (evalB_var_eqB (by simp [hσ3] : σ3.vars w.n3 = 2 * N + N) (by omega)) (by omega)
    have h2 : (Expr.bin .mul (.var w.Nr) (.var w.n3)).evalB B σ3 = some (N * (2 * N + N)) :=
      evalB_mul (evalB_var_eqB (by rw [k3 _ n_Nr_zr n_Nr_n2 n_Nr_n3, hN]) hNB)
        (evalB_var_eqB (by simp [hσ3] : σ3.vars w.n3 = 2 * N + N) (by omega)) (by omega)
    have h3 := evalB_plus h1 h2 (by omega)
    rw [hLvE]; exact h3
  set σ4 := σ3.setVar w.L (rowStart (2 * N + N) N) with hσ4
  have k4 : ∀ y, y ≠ w.zr → y ≠ w.n2 → y ≠ w.n3 → y ≠ w.L → σ4.vars y = σ.vars y :=
    fun y h1 h2 h3 h4 => by simp only [hσ4, vars_setVar, if_neg h4]; exact k3 y h1 h2 h3
  -- `q.N := N`
  have e5 : (Expr.var w.Nr).evalB B σ4 = some N :=
    evalB_var_eqB (by rw [k4 _ n_Nr_zr n_Nr_n2 n_Nr_n3 n_Nr_L, hN]) hNB
  set σ5 := σ4.setVar q.N N with hσ5
  have k5 : ∀ y, y ≠ w.zr → y ≠ w.n2 → y ≠ w.n3 → y ≠ w.L → y ≠ q.N → σ5.vars y = σ.vars y :=
    fun y h1 h2 h3 h4 h5 => by simp only [hσ5, vars_setVar, if_neg h5]; exact k4 y h1 h2 h3 h4
  have hS5 : Slots F r q.WS Sn B σ5 :=
    Slots.setVar F r (Slots.setVar F r (Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS
      mzr.1 mzr.2.1 0) mn2.1 mn2.2.1 _) mn3.1 mn3.2.1 _) mL.1 mL.2.1 _) hNS hNW N
  have val5 : ∀ s, val F r q.WS σ5 s = val F r q.WS σ s := fun s => by
    rw [hσ5, val_setVar F r hNW, hσ4, val_setVar F r mL.2.1, hσ3, val_setVar F r mn3.2.1, hσ2,
      val_setVar F r mn2.2.1, hσ1, val_setVar F r mzr.2.1]
  -- zero fill of `[0, L)`
  obtain ⟨τ6, hr6, hS6, hz6, hf6, hx6, ha6, hi6, ho6⟩ :=
    fill_run (F := F) q (tL w) ms.1 ms.2.1 mci.1 mci.2.1 n_s_ci n_zr_s n_zr_ci n_L_s n_L_ci hS5
      (bb := 0) (Lv := rowStart (2 * N + N) N)
      (by show σ5.vars w.zr = 0
          rw [hσ5, vars_setVar, if_neg (fun e => mzr.2.2.2.1 e), hσ4, vars_setVar,
            if_neg n_L_zr.symm, hσ3, vars_setVar, if_neg n_n3_zr.symm, hσ2, vars_setVar,
            if_neg n_n2_zr.symm, hσ1, vars_setVar, if_pos rfl])
      (by show σ5.vars w.L = _
          rw [hσ5, vars_setVar, if_neg (fun e => mL.2.2.2.1 e), hσ4, vars_setVar, if_pos rfl])
      (by omega)
  have k6 : ∀ y, y ≠ w.zr → y ≠ w.n2 → y ≠ w.n3 → y ≠ w.L → y ≠ q.N → y ≠ w.s → y ≠ w.ci →
      τ6.vars y = σ.vars y := fun y h1 h2 h3 h4 h5 h6 h7 => by
    rw [hx6 y h6 h7, k5 y h1 h2 h3 h4 h5]
  have zero6 : ∀ s < rowStart (2 * N + N) N, val F r q.WS τ6 s = 0 := fun s hs => by
    have := hz6 s hs; rwa [Nat.zero_add] at this
  have out6 : ∀ s < Sn, rowStart (2 * N + N) N ≤ s → val F r q.WS τ6 s = val F r q.WS σ s :=
    fun s hs h => by rw [hf6 s hs (Or.inr (by omega)), val5]
  -- the query: reversed copy of `p` to slot 5
  have hpS6 : τ6.vars w.pS = ps := by
    rw [k6 _ n_pS_zr n_pS_n2 n_pS_n3 n_pS_L mpS.2.2.2.1 n_pS_s n_pS_ci, hps]
  have hN6 : τ6.vars q.N = N := by
    rw [hx6 _ (fun e => ms.2.2.2.1 e.symm) (fun e => mci.2.2.2.1 e.symm), hσ5, vars_setVar,
      if_pos rfl]
  obtain ⟨τ7, hr7, hS7, hv7, hf7, hx7, -, ha7, hi7, ho7⟩ :=
    rcopy_run M q hq [w.pS]
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact ⟨mpS.1, mpS.2.2.1⟩)
      (.lit 5) (.var w.pS) trivial (by simp [VarsIn]) hS6 (evalB_lit (by omega))
      (evalB_var_eqB hpS6 (by omega)) hN6 (by omega) hpfit (Or.inl (by omega))
  have k7 : ∀ y, y ∉ regNames r → y ≠ q.j → y ≠ w.zr → y ≠ w.n2 → y ≠ w.n3 → y ≠ w.L →
      y ≠ q.N → y ≠ w.s → y ≠ w.ci → τ7.vars y = σ.vars y :=
    fun y a1 a2 h1 h2 h3 h4 h5 h6 h7 => by rw [hx7 y a1 a2, k6 y h1 h2 h3 h4 h5 h6 h7]
  have val7 : ∀ s < Sn, (s < 5 ∨ 5 + N ≤ s) → val F r q.WS τ7 s = val F r q.WS τ6 s := hf7
  have hx7' : ∀ i : Fin N, val F r q.WS τ7 (5 + i.val) = p i := by
    intro i
    have hi := i.isLt
    rw [hv7 i.val hi, out6 _ (by omega) (by omega)]
    exact hp i
  -- the rows
  have hN7 : τ7.vars q.N = N := by rw [hx7 _ hNS hNj, hN6]
  have hNr7 : τ7.vars w.Nr = N := by
    rw [k7 _ mNr.1 mNr.2.2.1 n_Nr_zr n_Nr_n2 n_Nr_n3 n_Nr_L mNr.2.2.2.1 n_Nr_s n_Nr_ci, hN]
  have hqS7 : τ7.vars w.qS = qs := by
    rw [k7 _ mqS.1 mqS.2.2.1 n_qS_zr n_qS_n2 n_qS_n3 n_qS_L mqS.2.2.2.1 n_qS_s n_qS_ci, hqs]
  have hn27 : τ7.vars w.n2 = 2 * N := by
    rw [hx7 _ mn2.1 mn2.2.2.1, hx6 _ n_n2_s n_n2_ci, hσ5, vars_setVar,
      if_neg mn2.2.2.2.1, hσ4, vars_setVar, if_neg n_n2_L, hσ3, vars_setVar, if_neg n_n2_n3,
      hσ2, vars_setVar, if_pos rfl]
  have hn37 : τ7.vars w.n3 = 2 * N + N := by
    rw [hx7 _ mn3.1 mn3.2.2.1, hx6 _ n_n3_s n_n3_ci, hσ5, vars_setVar,
      if_neg mn3.2.2.2.1, hσ4, vars_setVar, if_neg n_n3_L, hσ3, vars_setVar, if_pos rfl]
  obtain ⟨τ8, hr8, hS8, hp8, hs8, hf8, hx8, ha8, hi8, ho8⟩ :=
    rows_run M q hq w hw hS7 hNr7 hqS7 hn27 hn37 hN7 hLS hqL hqfit
      (by
        intro s h1 h2
        rw [val7 s (by omega) (Or.inr (by omega))]
        exact zero6 s h2)
      qv (by
        intro i
        have hi := i.isLt
        rw [val7 _ (by omega) (Or.inr (by omega)), out6 _ (by omega) (by omega)]
        exact hqv i)
  -- finish
  have hn28 : τ8.vars w.n2 = 2 * N := by
    rw [hx8 _ mn2.1 mn2.2.2.1 n_n2_j n_n2_ra n_n2_ci, hn27]
  have hn38 : τ8.vars w.n3 = 2 * N + N := by
    rw [hx8 _ mn3.1 mn3.2.2.1 n_n3_j n_n3_ra n_n3_ci, hn37]
  have hNr8 : τ8.vars w.Nr = N := by
    rw [hx8 _ mNr.1 mNr.2.2.1 n_Nr_j n_Nr_ra n_Nr_ci, hNr7]
  have e9 : (Expr.var w.n2).evalB B τ8 = some (2 * N) := evalB_var_eqB hn28 (by omega)
  set τ9 := τ8.setVar q.n (2 * N) with hτ9
  have e10 : (Expr.var w.n3).evalB B τ9 = some (2 * N + N) :=
    evalB_var_eqB (by rw [hτ9, vars_setVar, if_neg mn3.2.2.2.2.1, hn38]) (by omega)
  set τ10 := τ9.setVar q.N (2 * N + N) with hτ10
  have e11 : (Expr.var w.Nr).evalB B τ10 = some N :=
    evalB_var_eqB (by rw [hτ10, vars_setVar, if_neg mNr.2.2.2.1, hτ9, vars_setVar,
      if_neg mNr.2.2.2.2.1, hNr8]) hNB
  set τ := τ10.setVar q.c N with hτ
  have valF : ∀ s, val F r q.WS τ s = val F r q.WS τ8 s := fun s => by
    rw [hτ, val_setVar F r hcW, hτ10, val_setVar F r hNW, hτ9, val_setVar F r hnW]
  have hqj : q.n ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hcj : q.c ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hqN' : q.n ≠ q.N := hq.ne_of (by intro h; simp [RNames.list, h])
  have hcN' : q.c ≠ q.N := hq.ne_of (by intro h; simp [RNames.list, h])
  have hcn' : q.c ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  refine ⟨τ, ?_, Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS8 hnS hnW _) hNS hNW _)
    hcS hcW N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((Run.assign (evalB_lit (σ := σ) (n := 0) (by omega))).seq ((Run.assign e2).seq
      ((Run.assign e3).seq ((Run.assign e4).seq (Run.assign e5))))).seq (hr6.seq (hr7.seq
      (hr8.seq ((Run.assign e9).seq ((Run.assign e10).seq (Run.assign e11))))))).mono
        (le_of_eq ?_)
    simp only [toeplitzCost, plus, Expr.size]
    try ring
  · intro s hs
    rw [valF, hf8 s (by omega) (Or.inl (by omega)), val7 s (by omega) (Or.inl hs)]
    exact zero6 s (by omega)
  · intro i
    have hi := i.isLt
    rw [valF, hf8 _ (by omega) (Or.inl (by omega))]
    unfold toepTarget
    by_cases h : i.val < N
    · rw [dif_pos h]; exact hx7' ⟨i.val, h⟩
    · rw [dif_neg h, val7 _ (by omega) (Or.inr (by omega))]
      exact zero6 _ (by omega)
  · intro u hu
    rw [valF, hf8 _ (by omega) (Or.inl (by omega)), val7 _ (by omega) (Or.inr (by omega))]
    exact zero6 _ (by omega)
  · intro a i; rw [valF]; exact hp8 a i
  · intro a u; rw [valF]; exact hs8 a u
  · intro s hs h
    rw [valF, hf8 s hs (Or.inr h), val7 s hs (Or.inr (by omega))]
    exact out6 s hs h
  · simp only [hτ, vars_setVar, if_neg hcn'.symm, hτ10, if_neg hqN', hτ9, if_true]
  · simp only [hτ, vars_setVar, if_neg hcN'.symm, hτ10, if_true]
  · simp only [hτ, vars_setVar, if_true]
  · rw [hτ, vars_setVar, if_neg mNr.2.2.2.2.2, hτ10, vars_setVar, if_neg mNr.2.2.2.1, hτ9,
      vars_setVar, if_neg mNr.2.2.2.2.1, hNr8]
  · rw [hτ, vars_setVar, if_neg mpS.2.2.2.2.2, hτ10, vars_setVar, if_neg mpS.2.2.2.1, hτ9,
      vars_setVar, if_neg mpS.2.2.2.2.1, hx8 _ mpS.1 mpS.2.2.1 n_pS_j n_pS_ra n_pS_ci,
      k7 _ mpS.1 mpS.2.2.1 n_pS_zr n_pS_n2 n_pS_n3 n_pS_L mpS.2.2.2.1 n_pS_s n_pS_ci, hps]
  · rw [hτ, vars_setVar, if_neg mqS.2.2.2.2.2, hτ10, vars_setVar, if_neg mqS.2.2.2.1, hτ9,
      vars_setVar, if_neg mqS.2.2.2.2.1, hx8 _ mqS.1 mqS.2.2.1 n_qS_j n_qS_ra n_qS_ci,
      k7 _ mqS.1 mqS.2.2.1 n_qS_zr n_qS_n2 n_qS_n3 n_qS_L mqS.2.2.2.1 n_qS_s n_qS_ci, hqs]
  · intro y a1 a2 a3 a4 a5 a6
    have hw' : ∀ z ∈ w.work, y ≠ z := fun z hz e => a6 (e ▸ hz)
    rw [hτ, vars_setVar, if_neg a5, hτ10, vars_setVar, if_neg a3, hτ9, vars_setVar, if_neg a4,
      hx8 y a1 a2 (hw' _ (by simp [TNames.work])) (hw' _ (by simp [TNames.work]))
        (hw' _ (by simp [TNames.work]))]
    exact k7 y a1 a2 (hw' _ (by simp [TNames.work])) (hw' _ (by simp [TNames.work]))
      (hw' _ (by simp [TNames.work])) (hw' _ (by simp [TNames.work])) a3
      (hw' _ (by simp [TNames.work])) (hw' _ (by simp [TNames.work]))
  · intro a h1 h2
    rw [hτ, arrs_setVar, hτ10, arrs_setVar, hτ9, arrs_setVar, ha8 a h1 h2, ha7 a h1 h2,
      ha6 a h1, hσ5, arrs_setVar, hσ4, arrs_setVar, hσ3, arrs_setVar, hσ2, arrs_setVar, hσ1,
      arrs_setVar]
  · rw [hτ, inp_setVar, hτ10, inp_setVar, hτ9, inp_setVar, hi8, hi7, hi6, hσ5, inp_setVar, hσ4,
      inp_setVar, hσ3, inp_setVar, hσ2, inp_setVar, hσ1, inp_setVar]
  · rw [hτ, out_setVar, hτ10, out_setVar, hτ9, out_setVar, ho8, ho7, ho6, hσ5, out_setVar, hσ4,
      out_setVar, hσ3, out_setVar, hσ2, out_setVar, hσ1, out_setVar]

/-! ## The form consumed by the coordinate routine -/

section Consumer

open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929

variable [DecidableEq K]

/-- **The Toeplitz bank in the consumer's form**: `restRows`/`rowVec` of the slot valuation are
the augmented rows of ASTRA's generators and the query of ASTRA's target. -/
theorem toeplitz_bank (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (w : TNames)
    (hw : w.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {N ps qs : ℕ}
    (hN : σ.vars w.Nr = N) (hps : σ.vars w.pS = ps) (hqs : σ.vars w.qS = qs)
    (hpL : rowStart (2 * N + N) N ≤ ps) (hpfit : ps + N ≤ Sn)
    (hqL : rowStart (2 * N + N) N ≤ qs) (hqfit : qs + N ≤ Sn)
    (p qv : Fin N → K)
    (hp : ∀ i : Fin N, val F r q.WS σ (ps + (N - 1 - i.val)) = p i)
    (hqv : ∀ i : Fin N, val F r q.WS σ (qs + (N - 1 - i.val)) = qv i) :
    ∃ τ, Run B (toeplitzCom M q w) σ τ (toeplitzCost M w N) ∧ Slots F r q.WS Sn B τ ∧
      val F r q.WS τ 0 = 0 ∧
      restRows (val F r q.WS τ) (2 * N + N) N 0 =
        (rows (toepGen qv)).map Problem18ArrayElimination20260929.read ∧
      rowVec (val F r q.WS τ) 5 (2 * N + N) =
        Problem18ArrayElimination20260929.read (query (m := N) (toepTarget p)) ∧
      τ.vars q.n = 2 * N ∧ τ.vars q.N = 2 * N + N ∧ τ.vars q.c = N ∧
      τ.vars w.Nr = N ∧ τ.vars w.pS = ps ∧ τ.vars w.qS = qs ∧
      (∀ s < Sn, rowStart (2 * N + N) N ≤ s → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ q.N → y ≠ q.n → y ≠ q.c → y ∉ w.work →
        τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  obtain ⟨τ, hr, hSτ, hz, hx, hzs, hrow, hid, hout, hn, hNN, hc, hNr, hpS, hqS, hvars, harr, hi,
    ho⟩ := toeplitz_run M q hq w hw hS hN hps hqs hpL hpfit hqL hqfit p qv hp hqv
  refine ⟨τ, hr, hSτ, hz 0 (by omega), ?_, ?_, hn, hNN, hc, hNr, hpS, hqS, hout, hvars, harr, hi,
    ho⟩
  · exact bank_rows (val F r q.WS τ) (toepGen qv) hrow hid
  · exact bank_query (val F r q.WS τ) (toepTarget p) hx hzs

end Consumer

/-! ## The canonical instance -/

/-- The frozen register names. -/
def tw : TNames :=
  ⟨"P18.toep.Nr", "P18.toep.pS", "P18.toep.qS", "P18.toep.n2", "P18.toep.n3", "P18.toep.L",
    "P18.toep.zr", "P18.toep.s", "P18.toep.j", "P18.toep.ra", "P18.toep.ci"⟩

end Mathproof.Problem18ClaudeIMPToeplitzBank20261002
end

