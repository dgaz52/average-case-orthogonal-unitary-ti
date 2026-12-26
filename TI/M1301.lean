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

-- Module 1296/1686: Mathproof.Meta.Problem18P34Assembly20261003Profiles
section
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Assembly20261003Profiles
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
open Problem18P34Machine20261002Resources Problem18RecursiveWorkspaceCost20261002
open Problem18ConcreteDescendantBudget20261002 Problem18RecursiveWorkspace20261002
open Problem18P34Control20261002Certificate Problem18ComponentParameters20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
attribute [local instance] Classical.propDecidable

/-- Number of scalar unknowns in each concrete bounded tensor reduction. -/
def variableCount (u : Bool) (a b : Nat) : Nat := if u then 2*(a*a+b*b) else a*a+b*b

def maxVariables (cutoff : Nat) : Nat := 4*cutoff^2

def maximum (f : Nat → Nat) (N : Nat) : Nat := (Finset.range (N+1)).sup f

theorem le_maximum (f : Nat → Nat) {n N : Nat} (hn : n ≤ N) : f n  ≤  maximum f N :=
  Finset.le_sup (Finset.mem_range.mpr (by omega))

def guard (d n : Nat) : Nat := n+d+12+envelope wordNeed n (n+1) d+
  threshold n d+(boxSize n d+1)+(threshold n d)^n

def reserve (cutoff d : Nat) : Nat := maximum (fun n=>envelope slotNeed n (n+1) d) (maxVariables cutoff)
def words (cutoff d : Nat) : Nat := maximum (guard d) (maxVariables cutoff)
def coefficient (cutoff d : Nat) : Nat :=
  maximum (fun n=>Problem18P34Control20261002Output.coefficient n d) (maxVariables cutoff)

theorem profile_bounds {n cutoff : Nat} (d : Nat) (hn : n ≤ maxVariables cutoff) :
    envelope slotNeed n (n+1) d  ≤  reserve cutoff d ∧
    envelope wordNeed n (n+1) d  ≤  words cutoff d ∧ n ≤ words cutoff d ∧ d ≤ words cutoff d ∧ 8 ≤ words cutoff d ∧
    threshold n d ≤ words cutoff d ∧ boxSize n d+1 ≤ words cutoff d ∧
    (threshold n d)^n ≤ words cutoff d ∧
    Problem18P34Control20261002Output.coefficient n d ≤ coefficient cutoff d := by
  have hg:=le_maximum (guard d) hn
  change guard d n ≤ words cutoff d at hg
  have hc:=le_maximum (fun n=>Problem18P34Control20261002Output.coefficient n d) hn
  have hs:=le_maximum (fun n=>envelope slotNeed n (n+1) d) hn
  unfold guard at hg
  exact ⟨hs,by omega,by omega,by omega,by omega,by omega,by omega,by omega,hc⟩

variable {K : Type} [Field K] [Fintype K]

def bound (F : FieldPresentation K) (cutoff d S : Nat) : Nat :=
  2^exponent (32*(S+1)) (words cutoff d+S+17) (bits (K:=K))

/-- Every numerical guard for every bounded format is discharged by the same
explicit bit width. Capacity S may grow polynomially with the input length. -/
theorem resources (F : FieldPresentation K) (cutoff d S : Nat) {n : Nat}
    (hn : n ≤ maxVariables cutoff) (hS : reserve cutoff d ≤ S) :
    memory F S < bound F cutoff d S ∧ 16*(F.e+1)<bound F cutoff d S ∧
    S+1 < bound F cutoff d S ∧ Fintype.card K < bound F cutoff d S ∧
    (F.p+1)^2 < bound F cutoff d S ∧ (F.p+1)^(F.e+1)<bound F cutoff d S ∧
    envelope slotNeed n (n+1) d ≤ S ∧ envelope wordNeed n (n+1) d < bound F cutoff d S ∧
    7 < bound F cutoff d S ∧ d < bound F cutoff d S ∧ n < bound F cutoff d S ∧
    threshold n d < bound F cutoff d S ∧ boxSize n d+1 < bound F cutoff d S ∧
    (threshold n d)^n < bound F cutoff d S := by
  obtain ⟨hm,hw,hq,ha,hi⟩:=word_bounds F (32*(S+1)) (words cutoff d+S+17)
  obtain ⟨hs,hww,hnw,hdw,h8,hth,hbox,hpow,hcoef⟩:=profile_bounds d hn
  have he:=F.degree_pos
  have hmm:memory F S ≤ memory F (32*(S+1)):=by unfold memory;nlinarith
  have hsc:16*(F.e+1) ≤ memory F (32*(S+1)):=by unfold memory;nlinarith
  change memory F (32*(S+1))<bound F cutoff d S at hm
  change words cutoff d+S+17 < bound F cutoff d S at hw
  exact ⟨hmm.trans_lt hm,hsc.trans_lt hm,by omega,hq,ha,hi,hs.trans hS,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Actual common all-format solver tail, using the already executed concrete
solver. Only the genuine raw coefficient memory and its meaning are inputs. -/
theorem solve [DecidableEq K]
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (cutoff d S n : Nat)
    (rows : List (Problem18MacaulayAlgorithm20260930.DenseInput n d K)) (σ : Env)
    (hn : n ≤ maxVariables cutoff) (hs : reserve cutoff d ≤ S)
    (hraw : Problem18P34Input20261002Banks.RawInput F n (n+1) d S (bound F cutoff d S) (memory F S) rows σ)
    (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) K,Problem18MacaulayAlgorithm20260930.ValidDenseInput d v p)
    (hdpos : 1 ≤ d) (hout : σ.out=[]) :
    ∃τ,Run (bound F cutoff d S) (Problem18P34Control20261002Output.program F n d) σ τ
      (coefficient cutoff d*(S+2012004)*(bits (K:=K))^5) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18P34Control20261002Output.feasible n d rows))) := by
  classical
  obtain ⟨hm,hsc,hS,hq,ha,hi,hrs,hrw,h7,h4,hnB,hth,hbox,hpow⟩:=resources F cutoff d S hn hs
  obtain ⟨τ,hr,ho⟩:=Problem18P34Control20261002Output.run L F n d S (bound F cutoff d S)
    (memory F S) rows σ hraw hrows hv (Problem18P34Control20261002Output.space n d hdpos)
    h4 hnB hth hbox hpow hout
  have hc:Problem18P34Control20261002Output.coefficient n d ≤ coefficient cutoff d:=
    (profile_bounds d hn).2.2.2.2.2.2.2.2
  have ht:=Nat.mul_le_mul hc (scale_bound F S)
  exact ⟨τ,hr.mono (by nlinarith [ht]),ho⟩

end Mathproof.Problem18P34Assembly20261003Profiles
end

-- Module 1298/1686: Mathproof.Meta.Problem18P34Input20261002PayloadFacts
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Input20261002PayloadFacts
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldAddition20261001 Problem18IMPFieldMultiplication20261001
open Problem18IMPFieldLoadedMemory20261001
open Problem18IMPTensorGather20261002 Problem18IMPRoutedPayloadLoader20261002
open Problem18RootRetainedValidatorIMP20261001 Problem18RAMUniformRootRuntime20261001
open Problem18P34Input20261002Header Problem18P34Input20261002Payload
variable {K : Type} [Field K] (F : FieldPresentation K)
variable (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) (ext : String → Nat)

theorem lengths (arr : String) :
    ((result F u q A T ext).arrs arr).length=ext arr := by
  simp only [result,readState,vars_setVar,arrs_setVar]
  rw [pointState_array_length]
  simp only [prepared,arrs_setVar,modLoaded,readState,arrs_setVar]
  rw [pointState_array_length]
  simp [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,initEnv]

theorem prepared_source :
    (prepared F u q A T ext).arrs memory=List.replicate (ext memory) 0 := by
  simp [prepared,modLoaded,readState,pointState,Names.point,modIO,modPrepared,
    after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,initEnv,memory]

theorem payload_cells (hfit : 2*(a*b*c*F.e) ≤ ext memory) (i : Nat)
    (hi : i<2*(a*b*c*F.e)) :
    ((result F u q A T ext).arrs memory).getD i 0=
      (tensorCoordinates F A++tensorCoordinates F T).getD i 0 := by
  have hlen : (tensorCoordinates F A++tensorCoordinates F T).length=2*(a*b*c*F.e) := by
    simp [Problem18TensorGatherRefinement20261002.tensorCoordinates_length]; omega
  have h:=readState_inside loadNames (prepared F u q A T ext)
    (tensorCoordinates F A++tensorCoordinates F T) []
    (by simp only [loadNames,hlen]; rw [prepared_source]; simpa [prepared,base,total] using hfit) i (by rwa [hlen])
  simpa [result,hlen,loadNames,prepared,base,total] using h

theorem modulus_cells (hfit : F.e ≤ ext canonical.mem) (i : Fin F.e) :
    ((result F u q A T ext).arrs canonical.mem).getD i.val 0=(F.modulus i).val := by
  have hlen : (modWords F).length=F.e := by simp [modWords]
  have h:=readState_inside modIO (modPrepared F u q A T ext) (modWords F)
    (tensorCoordinates F A++tensorCoordinates F T)
    (by simpa [modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,initEnv,modWords] using hfit)
    i.val (by simpa [hlen] using i.isLt)
  have hget : (modWords F).getD i.val 0=(F.modulus i).val := by
    simp [modWords,List.getD_eq_getElem, i.isLt]
  rw [hget] at h
  simpa [result,prepared,readState,pointState,Names.point,loadNames,memory,canonical,
    modLoaded,modIO,modPrepared,hlen] using h

theorem tapes : (result F u q A T ext).inp=[] ∧ (result F u q A T ext).out=[] := by
  have hlen : (tensorCoordinates F A++tensorCoordinates F T).length=2*(a*b*c*F.e) := by
    simp [Problem18TensorGatherRefinement20261002.tensorCoordinates_length]; omega
  constructor
  · simp only [result,readState,List.append_nil]
    exact List.drop_eq_nil_iff.mpr (by omega)
  · simp [result,readState,pointState,prepared,modLoaded,modPrepared,
      after,readEnv,headerNames,queryWords,header,List.append_assoc,initEnv]
end Mathproof.Problem18P34Input20261002PayloadFacts
end

-- Module 1299/1686: Mathproof.Meta.Problem18P34Input20261002Ready
section
/-! Actual query payload to initialized native field slots. Only variables change;
all tensor buffers remain available for matrix preprocessing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Input20261002Ready
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldAddition20261001 Problem18IMPFieldMultiplication20261001
open Problem18IMPFieldLoadedMemory20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18IMPRoutedPayloadLoader20261002
open Problem18RootRetainedValidatorIMP20261001 Problem18RAMUniformRootRuntime20261001
open Problem18P34Input20261002Header Problem18P34Input20261002Payload
open Problem18P34Input20261002PayloadFacts Problem18P34Input20261002Memory
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002 Problem18ConcreteFixedDataLoader20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) (ext : String → Nat)

def cardProgram : Com := .ite (.eq (.var "u") (.lit 0))
  (.assign canonical.exp (.var "q"))
  (.assign canonical.exp (.bin .mul (.var "q") (.var "q")))
def program : Com := .seq (.assign names.q.WS (.add (.var canonical.e) (.lit 1))) cardProgram

def ready : Env := ((result F u q A T ext).setVar names.q.WS (F.e+1)).setVar canonical.exp (Fintype.card K)

theorem scalar (x : String) (hx : x≠loadIndex ∧ x≠loadValue ∧ x≠base ∧ x≠total) :
    (result F u q A T ext).vars x=(modPrepared F u q A T ext).vars x := by
  simp only [result,prepared,modLoaded]
  rw [readState_vars _ _ _ _ _ _ hx.1 hx.2.1]
  simp only [vars_setVar,if_neg hx.2.2.2,if_neg hx.2.2.1]
  exact readState_vars _ _ _ _ _ _ hx.1 hx.2.1

theorem fields :
    (result F u q A T ext).vars canonical.e=F.e ∧
    (result F u q A T ext).vars canonical.p=F.p ∧
    (result F u q A T ext).vars canonical.modBase=0 ∧
    (result F u q A T ext).vars "u"=u.toNat ∧
    (result F u q A T ext).vars "q"=q := by
  repeat' constructor
  all_goals rw [scalar F u q A T ext _ (by decide)]
  all_goals simp [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical]

theorem zero_tail (i : Nat) (hi : i<ext canonical.mem) (hle : F.e ≤ i) :
    ((result F u q A T ext).arrs canonical.mem).getD i 0=0 := by
  have h:=readState_outside modIO (modPrepared F u q A T ext) (modWords F)
    (tensorCoordinates F A++tensorCoordinates F T) i
    (by simpa [modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,initEnv] using hi)
    (by right; simpa [modIO,modPrepared,modWords] using hle)
  have hz : ((modPrepared F u q A T ext).arrs canonical.mem).getD i 0=0 := by
    simp [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,initEnv]
  change _=((modPrepared F u q A T ext).arrs canonical.mem).getD i 0 at h
  rw [hz] at h
  simpa [result,prepared,readState,pointState,Names.point,loadNames,Problem18IMPTensorGather20261002.memory,canonical,
    modLoaded,modIO,modWords] using h

theorem card_run (B : Nat) (σ : Env) (hu : σ.vars "u"=u.toNat) (hq : σ.vars "q"=q)
    (hQ : (if u then q*q else q)=Fintype.card K) (hqB : q<B) (hcard : Fintype.card K<B) (h1 : 1<B) :
    Run B cardProgram σ (σ.setVar canonical.exp (Fintype.card K)) 10 := by
  have ev : (Expr.var "q").evalB B σ=some q := by simpa [hq] using evalB_var (B:=B) (σ:=σ) (x:="q") (hq ▸ hqB)
  cases u
  · simp only [Bool.false_eq_true,↓reduceIte] at hQ
    have cond : (Cond.eq (.var "u") (.lit 0)).evalB B σ=some true := by
      simpa [hu] using evalB_condEq (evalB_var (B:=B) (σ:=σ) (x:="u") (by simp [hu]; omega)) (evalB_lit (B:=B) (by omega : 0<B))
    have hr:=Run.ite_true (d:=.assign canonical.exp (.bin .mul (.var "q") (.var "q"))) cond (Run.assign (x:=canonical.exp) ev)
    try simp only [Bop.apply] at hr
    rw [hQ] at hr
    exact hr.mono (by simp [Cond.size,Expr.size])
  · simp only [↓reduceIte] at hQ
    have cond : (Cond.eq (.var "u") (.lit 0)).evalB B σ=some false := by
      simpa [hu] using evalB_condEq (evalB_var (B:=B) (σ:=σ) (x:="u") (by simpa [hu] using h1)) (evalB_lit (B:=B) (by omega : 0<B))
    have he:=evalB_bin (op:=.mul) ev ev (by simpa [hQ] using hcard)
    have hr:=Run.ite_false (c:=.assign canonical.exp (.var "q")) cond (Run.assign (x:=canonical.exp) he)
    try simp only [Bop.apply] at hr
    rw [hQ] at hr
    exact hr.mono (by simp [Cond.size,Expr.size])

theorem run (B : Nat) (hE : F.e+1<B) (hqB : q<B)
    (hQ : (if u then q*q else q)=Fintype.card K) (hcard : Fintype.card K<B) :
    Run B program (result F u q A T ext) (ready F u q A T ext) 20 := by
  have hf:=fields F u q A T ext
  have he : (Expr.var canonical.e).evalB B (result F u q A T ext)=some F.e := by
    simpa [hf.1] using evalB_var (B:=B) (σ:=result F u q A T ext) (x:=canonical.e) (by rw [hf.1]; omega)
  have hs:=Run.assign (x:=names.q.WS) (evalB_bin (op:=.add) he (evalB_lit (B:=B) (by omega : 1<B)) hE)
  have hc:=card_run (K:=K) u q B ((result F u q A T ext).setVar names.q.WS (F.e+1))
    (by simpa [names,cn] using hf.2.2.2.1) (by simpa [names,cn] using hf.2.2.2.2) hQ hqB hcard (by omega)
  exact (hs.seq hc).mono (by simp [Expr.size])

theorem slots (S B : Nat)
    (hmem : ext canonical.mem=extent F.e S) (hscr : ext canonical.scratch=16*(F.e+1))
    (hM : extent F.e S<B) (hScratch : 16*(F.e+1)<B) (hS : S<B)
    (hQ : Fintype.card K<B) (hArithmetic : (F.p+1)^2<B)
    (hInverse : (F.p+1)^(F.e+1)<B) :
    Slots F canonical names.q.WS S B (ready F u q A T ext) := by
  have hf:=fields F u q A T ext
  have hm : ((ready F u q A T ext).arrs canonical.mem).length=extent F.e S := by
    simpa [ready] using (lengths F u q A T ext canonical.mem).trans hmem
  have hs : ((ready F u q A T ext).arrs canonical.scratch).length=16*(F.e+1) := by
    simpa [ready] using (lengths F u q A T ext canonical.scratch).trans hscr
  have he : (ready F u q A T ext).vars canonical.e=F.e := by simpa [ready,names,cn,canonical] using hf.1
  have hp : (ready F u q A T ext).vars canonical.p=F.p := by simpa [ready,names,cn,canonical] using hf.2.1
  have hmod : (ready F u q A T ext).vars canonical.modBase=0 := by simpa [ready,names,cn,canonical] using hf.2.2.1
  have hws : (ready F u q A T ext).vars names.q.WS=F.e+1 := by simp [ready,names,cn,canonical]
  have hexp : (ready F u q A T ext).vars canonical.exp=Fintype.card K := by simp [ready]
  refine ⟨⟨canonical_valid,he,hp,hArithmetic,hInverse,by rwa [hm],by rwa [hs],
    by rw [hs],by rw [hmod,hm]; unfold extent; omega,?_,by rwa [hexp],?_⟩,
    by decide,by rw [hws,hm]; rfl,Or.inl (by rw [hmod,hws]; omega),?_,hS⟩
  · intro i
    rw [hmod,Nat.zero_add]
    exact modulus_cells F u q A T ext (by rw [hmem]; unfold extent; omega) i
  · decide
  · intro s hs' i
    unfold slice
    rw [hws]
    change ((result F u q A T ext).arrs canonical.mem).getD (F.e+1+s*F.e+i.val) 0<F.p
    rw [zero_tail F u q A T ext _ (by rw [hmem]; unfold extent; have := i.isLt; have := Nat.mul_le_mul_right F.e (show s+1≤S by omega); nlinarith) (by omega)]
    exact F.prime.pos

theorem zero_slots (S : Nat) (hmem : ext canonical.mem=extent F.e S) (s : Nat) (hs : s<S) :
    val F canonical names.q.WS (ready F u q A T ext) s=0 := by
  have hws : (ready F u q A T ext).vars names.q.WS=F.e+1 := by simp [ready,names,canonical]
  unfold val slice
  rw [hws]
  have hz : (fun i : Fin F.e=>((ready F u q A T ext).arrs canonical.mem).getD
      (F.e+1+s*F.e+i.val) 0)=fun _=>0 := by
    funext i
    exact zero_tail F u q A T ext _
      (by rw [hmem]; unfold extent; have := i.isLt; have := Nat.mul_le_mul_right F.e (show s+1≤S by omega); nlinarith)
      (by omega)
  rw [hz]
  simp [decode]

theorem frames :
    (∀arr,(ready F u q A T ext).arrs arr=(result F u q A T ext).arrs arr) ∧
    (ready F u q A T ext).inp=[] ∧ (ready F u q A T ext).out=[] := by
  exact ⟨fun _=>rfl,tapes F u q A T ext⟩

/-- Full actual query-to-ready-field execution; coefficient slots start at zero,
while both original tensors remain in the separate gather buffer. -/
theorem query_run (B : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h2 : 2<B) (hp : F.p<B)
    (hcount : 2*(a*b*c*F.e)<B)
    (hmem : F.e≤ext canonical.mem) (hmemB : ext canonical.mem<B)
    (hsource : 2*(a*b*c*F.e)≤ext memory) (hsourceB : ext memory<B)
    (hE : F.e+1<B) (hqB : q<B)
    (hQ : (if u then q*q else q)=Fintype.card K) (hcard : Fintype.card K<B) :
    Run B (.seq Problem18P34Input20261002Payload.program program)
      (initEnv ext ((queryWords F u q A T).length::queryWords F u q A T))
      (ready F u q A T ext) (120*(F.e+2*(a*b*c*F.e)+1)) := by
  exact ((Problem18P34Input20261002Payload.run F u q A T ext ha hb hc h2 hp hcount hmem hmemB hsource hsourceB).seq
    (run F u q A T ext B hE hqB hQ hcard)).mono (by omega)
theorem query_slots (S B : Nat) (hvalid : validSize K u q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (h2 : 2<B) (hp : F.p<B)
    (hcount : 2*(a*b*c*F.e)<B)
    (hmem : ext canonical.mem=extent F.e S) (hscr : ext canonical.scratch=16*(F.e+1))
    (hM : extent F.e S<B) (hScratch : 16*(F.e+1)<B) (hS : S<B)
    (hsource : 2*(a*b*c*F.e)≤ext Problem18IMPTensorGather20261002.memory)
    (hsourceB : ext Problem18IMPTensorGather20261002.memory<B)
    (hE : F.e+1<B) (hqB : q<B) (hcard : Fintype.card K<B)
    (hArithmetic : (F.p+1)^2<B) (hInverse : (F.p+1)^(F.e+1)<B) :
    let σ:=ready F u q A T ext
    Run B (.seq Problem18P34Input20261002Payload.program program)
      (initEnv ext ((queryWords F u q A T).length::queryWords F u q A T)) σ
      (120*(F.e+2*(a*b*c*F.e)+1)) ∧
    Slots F canonical names.q.WS S B σ ∧
    (∀s<S,val F canonical names.q.WS σ s=0) ∧
    (∀i<2*(a*b*c*F.e),(σ.arrs Problem18IMPTensorGather20261002.memory).getD i 0=
      (tensorCoordinates F A++tensorCoordinates F T).getD i 0) ∧
    σ.inp=[] ∧ σ.out=[] := by
  have hQ : (if u then q*q else q)=Fintype.card K := by
    cases u
    · exact hvalid
    · exact hvalid.2.symm
  refine ⟨query_run F u q A T ext B ha hb hc h2 hp hcount
    (by rw [hmem]; unfold extent; omega) (hmem ▸ hM) hsource hsourceB hE hqB hQ hcard,
    slots F u q A T ext S B hmem hscr hM hScratch hS hcard hArithmetic hInverse,
    fun s hs=>zero_slots F u q A T ext S hmem s hs,?_,(frames F u q A T ext).2⟩
  intro i hi
  exact payload_cells F u q A T ext hsource i hi
end
end Mathproof.Problem18P34Input20261002Ready
end

-- Module 1300/1686: Mathproof.Meta.Problem18P34Assembly20261003Prefix
section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Assembly20261003Prefix
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18P34Assembly20261003Profiles Problem18P34Machine20261002Resources
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteFixedDataLoader20261002
open Problem18RAMUniformRootRuntime20261001
open Problem18RecursiveBankRebuild20261002
open Problem18P34Input20261002PayloadFacts Problem18P34Input20261002Payload
open Problem18P34Input20261002Header Problem18RootRetainedValidatorIMP20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def allocation (S : Nat) : String → Nat := Problem18P34Input20261002Loader.extents 0 F.e S

def program : Com := .seq Problem18P34Input20261002Payload.program Problem18P34Input20261002Ready.program

def state (S : Nat) (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) : Env :=
  Problem18P34Input20261002Ready.ready F u q A T (allocation F S)

/-- All workspace banks are physically allocated, with zero contents; allocation
contains no tensor or field data. The loader subsequently reads the real input. -/
theorem allocation_facts (S n M : Nat) :
    allocation F S canonical.mem=memory F S ∧
    allocation F S canonical.scratch=16*(F.e+1) ∧
    allocation F S Problem18IMPTensorGather20261002.memory=memory F S ∧
    allocation F S (config n M).memoryBank=memory F S ∧
    allocation F S (config n M).layoutBank=7 ∧
    allocation F S (rawConfig n M).memoryBank=memory F S ∧
    allocation F S (rawConfig n M).layoutBank=7 ∧
    allocation F S Problem18RecursiveRebase20261002.stageBank=memory F S := by
  simp [allocation,Problem18P34Input20261002Loader.extents,config,rawConfig,
    Problem18ConcreteFixedNames20261002.config,canonical,Problem18IMPTensorGather20261002.memory,
    Problem18RecursiveRebase20261002.stageBank,memory,Problem18P34Input20261002Memory.extent]

theorem headers (S : Nat) (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) :
    (state F S u q A T).vars "a"=a ∧ (state F S u q A T).vars "b"=b ∧
    (state F S u q A T).vars "c"=c ∧ (state F S u q A T).vars "u"=u.toNat := by
  have hh (s : String) (hs : s="a" ∨ s="b" ∨ s="c" ∨ s="u") :
      (state F S u q A T).vars s=(modPrepared F u q A T (allocation F S)).vars s := by
    rcases hs with rfl|rfl|rfl|rfl
    all_goals simpa [state,Problem18P34Input20261002Ready.ready,names,cn,canonical] using
      Problem18P34Input20261002Ready.scalar F u q A T (allocation F S) _ (by decide)
  rw [hh "a" (by simp),hh "b" (by simp),hh "c" (by simp),hh "u" (by simp)]
  simp [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical]

theorem run (cutoff d S : Nat) (u : Bool) (q : Nat) {a b c : Nat}
    (A T : RectTensor a b c K) (hv : validSize K u q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hS : reserve cutoff d  ≤  S) (hdata : 2*(a*b*c)  ≤  S) :
    let τ:=state F S u q A T
    Run (bound F cutoff d S) program
      (initEnv (allocation F S) ((queryWords F u q A T).length::queryWords F u q A T)) τ
      (240*(Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T)+1)) ∧
    Slots F canonical names.q.WS S (bound F cutoff d S) τ ∧
    (∀s<S,val F canonical names.q.WS τ s=0) ∧
    (∀i<2*(a*b*c*F.e),(τ.arrs Problem18IMPTensorGather20261002.memory).getD i 0=
      (tensorCoordinates F A++tensorCoordinates F T).getD i 0) ∧
    τ.inp=[] ∧ τ.out=[] := by
  obtain ⟨hM,hScr,hSB,hQ,hAr,hIv,_,_,h7,_,_,_,_,_⟩:=resources F cutoff d S (n:=0) (by unfold maxVariables;omega) hS
  have halloc:=allocation_facts F S 0 0
  have hp:F.p<bound F cutoff d S:=(Problem18PresentationSize20260930.presentation_prime_le_card F).trans_lt hQ
  have hq:q ≤ Fintype.card K:=by
    cases u
    · exact hv.le
    · change (∃p k:Nat,p.Prime ∧ 0<k ∧ q=p^k) ∧ Fintype.card K=q*q at hv
      rw [hv.2]
      nlinarith
  have he:F.e+1<bound F cutoff d S:=by unfold memory at hM;omega
  have hsource:2*(a*b*c*F.e) ≤ memory F S:=by
    have hh:=Nat.mul_le_mul_right F.e hdata
    unfold memory;nlinarith
  obtain ⟨hr,hs,hz,hd,hi,ho⟩:=Problem18P34Input20261002Ready.query_slots F u q A T
    (allocation F S) S (bound F cutoff d S) hv ha hb hc (by omega) hp (hsource.trans_lt hM)
    halloc.1 halloc.2.1 hM hScr (by omega)
    (by rw [halloc.2.2.1];exact hsource) (halloc.2.2.1 ▸ hM) he (hq.trans_lt hQ) hQ hAr hIv
  have hbits:=Problem18P34Assembly20261003QueryBounds.bounds F u q A T hv ha hb hc
  exact ⟨hr.mono (by dsimp at hbits;omega),hs,hz,hd,hi,ho⟩

end
end Mathproof.Problem18P34Assembly20261003Prefix
end

-- Module 1308/1686: Mathproof.Meta.Problem18P34Frontend20261003Dense
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Frontend20261003Dense
open Problem18PolynomialCompression20261001
open Problem18BoundedEncoding20260930 Problem18ExpressionCoefficientBackend20261001
open Problem18ComponentParameters20261001 Problem18DenseMonomialEnumeration20260930
open Problem18MacaulayAlgorithm20260930 Problem18ArrayElimination20260929
open Problem18P34Frontend20261003OrdinaryTemplates Problem18QuantifierElimination20261001
open Problem18SpecializationSafeElimination20261001
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {a b c : Nat}

def degree (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) : Nat :=
  ps.length+(ps.map PolyExpr.degree).sum+1

theorem degree_positive (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) : 1 ≤ degree ps := by
  unfold degree;omega

theorem degree_bound (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) :
    ∀p∈ps,p.degree ≤ degree ps := by
  have hs : ∀xs:List Nat,∀x∈xs,x ≤ xs.sum := by
    intro xs
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp
      · have hh:=ih y hy;simp only [List.sum_cons];omega
  intro p hp
  have hh:=hs (ps.map PolyExpr.degree) p.degree (List.mem_map.mpr ⟨p,hp,rfl⟩)
  unfold degree;omega

theorem rows_bound (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) (ha : 0<a) :
    ps.length ≤ boxSize a (degree ps) := by
  have hh : degree ps+1 ≤ (degree ps+1)^a :=le_self_pow₀ (by omega) (by omega)
  change ps.length ≤ (boundedExponents a (degree ps)).length
  rw [boundedExponents_length]
  have hl : ps.length ≤ degree ps+1:=by unfold degree;omega
  exact hl.trans hh

def rows (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) (z : Fin c→K) :
    List (DenseInput a (degree ps) K) :=
  ps.map fun p=>(evaluateTemplate (Int.castRingHom K) z p (degree ps)).1

theorem rows_valid (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) (z : Fin c→K) :
    ∀v∈rows ps z,∃p:MvPolynomial (Fin a) K,ValidDenseInput (degree ps) v p := by
  intro v hv
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hv
  exact ⟨_,evaluateTemplate_valid _ _ _ _ (fun u hu=>(expand_bound id p u hu).trans (degree_bound ps p hp))⟩

theorem rows_zeros (ps : List (PolyExpr (Fin c ⊕ Fin a) Int)) (z : Fin c→K) (x : Fin a→K) :
    (∀v∈rows ps z,denseEval x (read v)=0) ↔
      ∀p∈ps,interpret (Int.castRingHom K) (Sum.elim z x) p=0 := by
  simp only [rows,List.forall_mem_map]
  exact forall₂_congr fun p hp=>by
    rw [evaluateTemplate_eval _ _ _ _ (fun u hu=>(expand_bound id p u hu).trans (degree_bound ps p hp))]

end
end Mathproof.Problem18P34Frontend20261003Dense
end

-- Module 1309/1686: Mathproof.Meta.Problem18P34Frontend20261003Load
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34Frontend20261003Load
open Problem18IMPConcreteEliminationBounds20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ConcreteFixedDataLoader20261002 Problem18ComponentParameters20261001
open Problem18BoundedEncoding20260930 Problem18P34Frontend20261003Dense
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18RecursiveMemoryWords20261002
open Problem18ClaudePolyExprCom20261001 Problem18ClaudeIMPClauseLoad20261001
open Problem18ExpressionCoefficientBackend20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ArrayElimination20260929
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p n : Nat}

def setup (N R : Nat) : Com :=.seq (.assign names.q.N (.lit N)) (.assign cn.R (.lit R))
def prepared (N R : Nat) (σ : Env) : Env :=(σ.setVar names.q.N N).setVar cn.R R

def program (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int))
    (x t : Nat) : Com :=
  .seq (setup (boxSize n (degree ps)) ps.length)
    (Problem18P34Frontend20261003Coefficients.program F ps (degree ps) x
      (inStart (boxSize n (degree ps)) 0) t)

def coefficient (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) (x t : Nat) : Nat :=
  4+Problem18P34Frontend20261003Coefficients.coefficient ps (degree ps) x
      (inStart (boxSize n (degree ps)) 0) t

theorem run (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int))
    (x t D S B : Nat) (z : Fin p→K) (σ : Env)
    (hS : Slots F canonical names.q.WS S B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : boxSize n (degree ps)<B) (hR : ps.length<B)
    (hx : x+p ≤ S) (hout : inStart (boxSize n (degree ps)) ps.length ≤ S)
    (ht : t+D ≤ S) (hxB : x<B) (htB : t<B) (htpos : 0<t)
    (hxt : ∀i<p,∀j<D,x+i≠t+j)
    (hxo : ∀i<p,∀j<ps.length*boxSize n (degree ps),x+i≠inStart (boxSize n (degree ps)) 0+j)
    (hto : ∀i<D,∀j<ps.length*boxSize n (degree ps),t+i≠inStart (boxSize n (degree ps)) 0+j)
    (hb : ∀r∈ps,∀e∈rowExprs r (degree ps),polyDepth e ≤ D ∧ constBound e<B)
    (hdata : ∀i,val F canonical names.q.WS σ (x+i.val)=z i) :
    ∃τ,Run B (program F ps x t) σ τ (coefficient ps x t*macroBudget F) ∧
      Slots F canonical names.q.WS S B τ ∧
      Loaded F canonical names.q cn (degree ps) (rows ps z) τ ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀v,v∉regNames canonical → v≠Problem18P34Frontend20261003Coefficients.ci →
        v≠names.q.N → v≠cn.R → τ.vars v=σ.vars v) ∧
      (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=prepared (boxSize n (degree ps)) ps.length σ
  have hr1 : Run B (setup (boxSize n (degree ps)) ps.length) σ ξ 4 := by
    exact (Run.assign (σ:=σ) (x:=names.q.N) (evalB_lit hN)).seq
      (Run.assign (σ:=σ.setVar names.q.N (boxSize n (degree ps))) (x:=cn.R) (evalB_lit hR))
  have hξ : Slots F canonical names.q.WS S B ξ :=
    (hS.setVar F canonical (by decide) (by decide) _).setVar F canonical (by decide) (by decide) _
  have hval (i : Nat) : val F canonical names.q.WS ξ i=val F canonical names.q.WS σ i := by
    simp only [ξ,prepared,val_setVar F canonical (show cn.R≠names.q.WS by decide),
      val_setVar F canonical (show names.q.N≠names.q.WS by decide)]
  have ho : inStart (boxSize n (degree ps)) 0+ps.length*boxSize n (degree ps) ≤ S := by
    unfold inStart at *;omega
  have hoB : inStart (boxSize n (degree ps)) 0<B :=by have:=hS.slots_word;omega
  obtain ⟨τ,hr2,hτ,hd,hframe,hvars,harr,hi,ho'⟩:=
    Problem18P34Frontend20261003Coefficients.run F ps (degree ps) x
      (inStart (boxSize n (degree ps)) 0) t D S B ξ hξ hx ho ht hxB hoB htB hxt hxo hto hb
  have hr : Run B (program F ps x t) σ τ (coefficient ps x t*macroBudget F) := by
    apply (hr1.seq hr2).mono
    have hh : 1 ≤ macroBudget F :=by unfold macroBudget;omega
    unfold coefficient
    nlinarith
  refine ⟨τ,hr,hτ,?_,?_,?_,(run_frame hr).2.2.1,hi,ho'⟩
  · refine ⟨?_,?_,?_⟩
    · rw [hvars names.q.N (by decide) (by decide)]
      simp [ξ,prepared,cn,names]
    · rw [hvars cn.R (by decide) (by decide)]
      simp [ξ,prepared,rows]
    · intro i hi j
      have hi' : i<ps.length:=by simpa [rows] using hi
      have hh:=hd i hi' j
      have hz' : (fun i:Fin p=>val F canonical names.q.WS ξ (x+i.val))=z :=by
        funext i;rw [hval,hdata]
      rw [hz'] at hh
      simpa [rows,inStart,Nat.add_assoc,Nat.mul_comm] using hh
  · rw [hframe 0 (by have:=hS.slots_word;unfold inStart at hout;omega)
      (Or.inl (by unfold inStart Problem18ClaudeIMPPivot20261001.rowStart;omega)) (Or.inl htpos),hval,hz]
  · intro v hreg hci hqn hcr
    rw [hvars v hreg hci]
    simp [ξ,prepared,hqn,hcr]

end
end Mathproof.Problem18P34Frontend20261003Load
end

-- Module 1312/1686: Mathproof.Meta.Problem18P34Frontend20261003DenseMap
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Frontend20261003DenseMap
open Problem18BoundedEncoding20260930 Problem18P34Frontend20261003Dense
open Problem18P34Subfield20261003Expressions
variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {p n : Nat}

theorem rows_map (f : K→+*L) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) (z : Fin p→K) :
    rows ps (fun i=>f (z i))=(rows ps z).map (fun v=>v.map f) := by
  simp [rows,List.map_map,int_template_map]
end Mathproof.Problem18P34Frontend20261003DenseMap
end

-- Module 1361/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedNames
section
/-! Concrete, collision-free names for the fixed-component controller. -/

set_option autoImplicit false

namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedNames
open Problem18P34Subfield20261003Semantics (SolverSize)

open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteFixedLevelRoutine

/-- The fixed controller only needs two numerical resource functions. All
register and bank names are fixed here once and for all. -/
def config (depth : Nat → Nat) (memoryCap : Nat → Nat → Nat)
    (hmono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R') : Config where
  depth := depth
  memoryCap := memoryCap
  memoryCap_mono := hmono
  memoryBank := "P34.fixed.memory.bank"
  layoutBank := "P34.fixed.layout.bank"
  idx := "P34.fixed.copy.index"
  count := "P34.fixed.memory.count"
  clauseFlag := Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z
  patternFlag := "P34.fixed.pattern.flag"
  fixedFlag := "P34.fixed.answer.flag"

theorem config_valid (depth : Nat → Nat) (memoryCap : Nat → Nat → Nat)
    (hmono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R') :
    (config depth memoryCap hmono).Valid := by
  constructor <;>
    simp [config, canonical, names, protectedNames, fixedTargets, regNames, scalarNames,
      Mathproof.Problem18ClaudeFieldMacros20261001.extraNames,
      Mathproof.Problem18IMPFieldPower20261001.callWrites,
      Mathproof.Problem18IMPFieldPower20261001.cardNames,
      Mathproof.Problem18IMPFieldPower20261001.innerNames,
      Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames]

end Mathproof.Problem18P34Subfield20261003NConcreteFixedNames
end

-- Module 1363/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveBankRebuild
section
/-! One complete physical rebuild: relocate raw rows into the global reserve,
save a raw image, compute the coefficient image, and save it separately.
The two images deliberately own separate layouts. No reference family or
execution oracle is an input to this reconstruction theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveBankRebuild
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18P34Subfield20261003NConcreteFixedDataLoader Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18RecursiveMemoryWords20261002 Problem18P34Subfield20261003NRecursiveCapture
open Problem18P34Subfield20261003NConcreteDescendantBudget
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def config (n M : Nat) : Config :=
  Problem18P34Subfield20261003NConcreteFixedNames.config (requiredDepth n) (fun _ _ => M) (by intros; rfl)
def rawConfig (n M : Nat) : Config :=
  { config n M with memoryBank := "P34.recursive.raw.memory", layoutBank := "P34.recursive.raw.layout" }
theorem config_valid (n M : Nat) : (config n M).Valid :=
  Problem18P34Subfield20261003NConcreteFixedNames.config_valid _ _ _
theorem rawConfig_valid (n M : Nat) : (rawConfig n M).Valid :=
  { config_valid n M with
    memory_name := by dsimp only [rawConfig]; decide
    memory_scratch := by dsimp only [rawConfig]; decide
    layout_name := by dsimp only [rawConfig]; decide
    layout_scratch := by dsimp only [rawConfig]; decide }

def program (F : FieldPresentation K) (n d R M : Nat) : Com :=
  .seq (Problem18P34Subfield20261003NRecursiveRawRebuild.program (config n M) n d R)
    (.seq (Problem18P34Subfield20261003NRecursiveCapture.program (rawConfig n M) (config n M).layoutBank)
      (.seq (Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program F n d)
        (Problem18P34Subfield20261003NRecursiveCapture.program (config n M) (config n M).layoutBank)))
def cost (F : FieldPresentation K) (n d R M c : Nat) : Nat :=
  Problem18P34Subfield20261003NRecursiveRawRebuild.cost F.e M n d R+24*M+66+
    compressCost (fieldMacros F) names.q cn (boxSize n d) R+
    Problem18P34Subfield20261003NConcreteFixedDataLoader.cost F n d c

structure RawImage (F : FieldPresentation K) (n d S B M Q : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : Slots F canonical names.q.WS S B ρ
  loaded : Loaded F canonical names.q cn d rows ρ
  zero : val F canonical names.q.WS ρ 0=0
  count : ρ.vars (config n M).count=M
  memoryLength : (ρ.arrs canonical.mem).length=M
  cardinal : ρ.vars names.qr=Q
  words : Words B canonical.mem ρ
structure CoefficientImage (F : FieldPresentation K) (n d S B M Q : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : Slots F canonical names.q.WS S B ρ
  data : ∀ i : Fin (boxSize n d*boxSize n d),
    val F canonical names.q.WS ρ (5+i.val)=flatData (rowData n d rows) i
  zero : val F canonical names.q.WS ρ 0=0
  count : ρ.vars (config n M).count=M
  memoryLength : (ρ.arrs canonical.mem).length=M
  cardinal : ρ.vars names.qr=Q
  words : Words B canonical.mem ρ

def BankPair (F : FieldPresentation K) (n d S B M Q : Nat)
    (rows : List (DenseInput n d K)) (τ : Env) : Prop :=
  ∃ ρr ρc, RawImage F n d S B M Q rows ρr ∧ CoefficientImage F n d S B M Q rows ρc ∧
    Ready F B ρr (rawConfig n M).memoryBank (rawConfig n M).layoutBank (rawConfig n M).count τ ∧
    Ready F B ρc (config n M).memoryBank (config n M).layoutBank (config n M).count τ

private theorem prepared_val_m1362 (F : FieldPresentation K) (n M Q : Nat) (σ : Env) (j : Nat) :
    val F canonical names.q.WS (prepared (config n M) M Q σ) j=val F canonical names.q.WS σ j := by
  unfold prepared
  rw [val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)),val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]
private theorem raw_prepared_val_m1362 (F : FieldPresentation K) (n M Q : Nat) (σ : Env) (j : Nat) :
    val F canonical names.q.WS (prepared (rawConfig n M) M Q σ) j=val F canonical names.q.WS σ j := by
  unfold prepared
  rw [val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)),val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]

/-- Reconstruct both Problem18P34Subfield20261003Semantics.child banks, their own layouts and the entire global slot
reservation. Every array copy, scalar setup and coefficient operation is executed. -/
theorem run (F : FieldPresentation K) (n d R S T B M Q : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (hR : rows.length=R) (hload : Loaded F canonical names.q cn d rows σ)
    (hglobal : Slots F canonical names.q.WS S B ρ)
    (hlocal : Slots F canonical names.q.WS T B σ)
    (hzero : val F canonical names.q.WS ρ 0=0)
    (hfit : inStart (boxSize n d) R ≤ S)
    (hlfit : R*boxSize n d ≠ 0 → inStart (boxSize n d) R ≤ T)
    (hcomp : inStart (boxSize n d) (boxSize n d) ≤ S)
    (hsquare : 5+boxSize n d*boxSize n d ≤ S)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars (config n M).count=M) (hM : (ρ.arrs canonical.mem).length=M)
    (hQ : ρ.vars names.qr=Q) (hQB : Q < B)
    (hseven : 7 < B) (himage : ∀ v ∈ image (config n M).count ρ, v < B)
    (hready : Ready F B ρ (config n M).memoryBank (config n M).layoutBank (config n M).count σ)
    (hstage : (R*boxSize n d)*F.e ≤ (σ.arrs Problem18P34Subfield20261003NRecursiveRebase.stageBank).length)
    (hrawMem : (σ.arrs (rawConfig n M).memoryBank).length=M)
    (hrawLayout : (σ.arrs (rawConfig n M).layoutBank).length=7)
    (hRB : R < B) (hNB : boxSize n d < B) :
    ∃ τ c, c ≤ boxSize n d ∧ Run B (program F n d R M) σ τ (cost F n d R M c) ∧
      BankPair F n d S B M Q rows τ ∧
      (τ.arrs canonical.mem).length=M ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨σ1,hr1,hL1,hS1,hz1,ha1,hw1,hi1,ho1⟩ :=
    Problem18P34Subfield20261003NRecursiveRawRebuild.run (config n M) (config_valid n M) F S T B n d R rows ρ σ
      hR hload hglobal hlocal hzero hfit hlfit hwords (hc.trans hM.symm) hseven himage hready hstage
      (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) hRB hNB
  have hm1 : (σ1.arrs canonical.mem).length=M :=
    ((run_frame hr1).2.2.1 canonical.mem).trans (hready.memLength.trans hM)
  have hcap1 : σ1.arrs (config n M).layoutBank=image (config n M).count ρ :=
    (ha1 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))).trans hready.layout
  have hcapCell1 : (σ1.arrs (config n M).layoutBank)[6]?=some M := by simp [hcap1,image,hc]
  have hcardCell1 : (σ1.arrs (config n M).layoutBank)[5]?=some Q := by simp [hcap1,image,hQ]
  obtain ⟨σ2,hr2,hSr,hS2,hreadyR,hm2,ha2,hv2,hi2,ho2⟩ :=
    Problem18P34Subfield20261003NRecursiveCapture.run (rawConfig n M) (rawConfig_valid n M) F S B M Q
      (config n M).layoutBank σ1 hS1 hm1 hcapCell1 hcardCell1 hQB
      (by rw [(run_frame hr1).2.2.1]; exact hrawMem)
      (by rw [(run_frame hr1).2.2.1]; exact hrawLayout) hw1 hseven (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))
  let ρr:=prepared (rawConfig n M) M Q σ1
  have hraw : RawImage F n d S B M Q rows ρr := by
    refine ⟨hSr,?_,?_,?_,hm1,?_,hw1⟩
    · refine ⟨?_,?_,?_⟩
      · simpa [ρr,prepared,rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config,names,cn] using hL1.1
      · simpa [ρr,prepared,rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config,names,cn] using hL1.2.1
      · intro t ht j
        rw [raw_prepared_val_m1362]
        exact hL1.2.2 t ht j
    · rw [raw_prepared_val_m1362]; exact hz1
    · simp [ρr,prepared,rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config,names]
    · simp [ρr,prepared]
  have hval2 (j : Nat) : val F canonical names.q.WS σ2 j=val F canonical names.q.WS σ1 j := by
    unfold val Problem18IMPFieldPresentation20261001.slice
    rw [hm2,hv2 names.q.WS (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]
  have hL2 : Loaded F canonical names.q cn d rows σ2 := by
    refine ⟨?_,?_,?_⟩
    · rw [hv2 names.q.N (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]; exact hL1.1
    · rw [hv2 cn.R (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]; exact hL1.2.1
    · intro t ht j; rw [hval2]; exact hL1.2.2 t ht j
  obtain ⟨σ3,c,hcN,hr3,hS3,hdata3,hz3,ha3,hi3,ho3⟩ :=
    Problem18P34Subfield20261003NRecursiveCoefficientRebuild.run F n d S B rows σ2 hL2 hS2
      (by rw [hval2]; exact hz1) (by omega) hNB (by rw [hR]; exact hfit) hcomp hsquare
  have hm3 : (σ3.arrs canonical.mem).length=M :=
    ((run_frame hr3).2.2.1 canonical.mem).trans (((run_frame hr2).2.2.1 canonical.mem).trans hm1)
  have hcap3 : σ3.arrs (config n M).layoutBank=σ1.arrs (config n M).layoutBank :=
    (ha3 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))).trans (ha2 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)))
  have hw3 : Words B canonical.mem σ3 :=
    run_words hr3 canonical.mem (run_words hr2 canonical.mem hw1)
  obtain ⟨τ,hr4,hSc,hSτ,hreadyC,hm4,ha4,hv4,hi4,ho4⟩ :=
    Problem18P34Subfield20261003NRecursiveCapture.run (config n M) (config_valid n M) F S B M Q
      (config n M).layoutBank σ3 hS3 hm3 (by rw [hcap3]; exact hcapCell1)
      (by rw [hcap3]; exact hcardCell1) hQB
      (by rw [(run_frame hr3).2.2.1,(run_frame hr2).2.2.1,(run_frame hr1).2.2.1,hready.memory]; exact hM)
      (by rw [hcap3,hcap1]; simp [image]) hw3 hseven (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))
  let ρc:=prepared (config n M) M Q σ3
  have hcoeff : CoefficientImage F n d S B M Q rows ρc := by
    refine ⟨hSc,?_,?_,?_,hm3,?_,hw3⟩
    · intro i; rw [prepared_val_m1362]; exact hdata3 i
    · rw [prepared_val_m1362]; exact hz3
    · simp [ρc,prepared,config,Problem18P34Subfield20261003NConcreteFixedNames.config,names]
    · simp [ρc,prepared]
  have hreadyRτ : Ready F B ρr (rawConfig n M).memoryBank (rawConfig n M).layoutBank (rawConfig n M).count τ := by
    refine ⟨hSτ.base,?_,?_,?_,?_⟩
    · rw [ha4 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)),ha3 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]; exact hreadyR.memory
    · rw [ha4 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)),ha3 _ (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide))]; exact hreadyR.layout
    · exact ((run_frame hr4).2.2.1 canonical.mem).trans (((run_frame hr3).2.2.1 canonical.mem).trans hreadyR.memLength)
    · exact hi4.trans (hi3.trans hreadyR.input)
  refine ⟨τ,c,hcN,?_,⟨ρr,ρc,hraw,hcoeff,hreadyRτ,hreadyC⟩,
    ((run_frame hr4).2.2.1 canonical.mem).trans hm3,hi4.trans (hi3.trans (hi2.trans hi1)),
    ho4.trans (ho3.trans (ho2.trans ho1))⟩
  apply (hr1.seq (hr2.seq (hr3.seq hr4))).mono
  simp only [cost,hM,hR]
  omega
end
end Mathproof.Problem18P34Subfield20261003NRecursiveBankRebuild
end

-- Module 1364/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveChildFootprint
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveChildFootprint
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18P34Subfield20261003NConcreteClauseBatch
open Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18FiniteParameterDecision20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPLoaded20261001
open Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

open Problem18P34Subfield20261003NConcreteAutoRawChild Problem18ClaudeIMPLoad20261001

theorem run (P : Config) (hP : P.Valid) (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18P34Subfield20261003NConcreteAutoScan.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hbox : childBox n d<B) :
    ∃ τ pc, Run B (program P cn n d) σ τ (cost F n d rows ρ) ∧
      pc∈childCands n d ∧
      Loaded F canonical names.q cn (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1 τ ∧
      Slots F canonical names.q.WS (Problem18P34Subfield20261003NConcreteAutoPack.pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧
      ((Problem18P34Subfield20261003Semantics.child n d rows).1.length*childBox n d ≠ 0 →
        inStart (childBox n d) (Problem18P34Subfield20261003Semantics.child n d rows).1.length ≤ Problem18P34Subfield20261003NConcreteAutoPack.pointSize pc) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨j,pc,hsel⟩ := Problem18P34Subfield20261003NConcreteAutoChild.select_exists n d rows href.descends
  have hfind : (childCands n d).find?
      (fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1)=some pc := by
    rw [← Problem18FirstMappedScan20261002.select_find _ 0,hsel]
    rfl
  have hpc := List.mem_of_find?_eq_some hfind
  obtain ⟨k,hjk,hk⟩ := Problem18FirstMappedScan20261002.select_index _ 0 _ j pc hsel
  have hjk' : j=k := by omega
  subst k
  have hj : j<(childCands n d).length := List.getElem?_eq_some_iff.mp hk |>.1
  obtain ⟨ξ,hr₁,hξ,houtξ,hselout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoScan.run P hP F n d B rows ρ σ href hready
  have hindex : ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index=j := by
    exact (show ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.flag=1 ∧ ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index=j from by simpa only [hsel] using hselout).2
  obtain ⟨υ,hr₂,hpoint,hrows,hin,hout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoRestore.extract_run P hP F n d B rows ρ ξ
      href hξ pc hpc hfind
  obtain ⟨τ,hrPack,hload,hslots,hzero,hiPack,hoPack⟩ :=
    Problem18P34Subfield20261003NConcreteAutoPack.run cn hcn F n d B
      (flatData (rowData n d rows)) pc hpc υ hpoint hbox
  have hbranch : Run B (branch P cn pc) ξ τ (extractCost F n d rows ρ pc) := by
    exact hr₂.seq hrPack
  have hget : ((childCands n d).map
      (branch P cn))[j]?=
      some (branch P cn pc) := by
    simp only [List.getElem?_map,hk,Option.map_some]
  have he : (Expr.var Problem18P34Subfield20261003NConcreteAutoScan.index).evalB B ξ=some (0+j) := by
    calc
      _ = some (ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index) :=
        evalB_var (by rw [hindex]; exact hj.trans href.candidates_word)
      _ = some (0+j) := by rw [hindex,Nat.zero_add]
  have hr₃ := Problem18P34Subfield20261003NConcreteStaticDispatch.run B _ 0 j _ _ ξ τ _ he
    (by simpa only [List.length_map,Nat.zero_add] using href.candidates_word) hget hbranch
  have hbound : extractCost F n d rows ρ pc ≤
      Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
        ((childCands n d).map (extractCost F n d rows ρ)) :=
    Problem18P34Subfield20261003NConcreteFixedStaticBounds.le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  refine ⟨τ,pc,?_,hpc,?_,hslots,hzero,?_,hiPack.trans (hin.trans hξ.input |>.trans hready.input.symm),?_⟩
  · apply (hr₁.seq hr₃).mono
    simp only [Expr.size,List.length_map,Problem18P34Subfield20261003NConcreteAutoRawChild.cost]
    change _ ≤ _ at hbound ⊢
    unfold extractCost at hbound ⊢
    omega
  · rw [hrows]; exact hload
  · intro hn
    have hlen : (Problem18P34Subfield20261003Semantics.child n d rows).1.length=pc.1.1 := by rw [hrows]; simp [childRowsOf]
    rw [hlen]
    have hk : 0 < pc.1.1 := by
      rw [hlen] at hn
      by_contra h
      have heq : pc.1.1=0 := by omega
      simp [heq] at hn
    have hdis:=Problem18P34Subfield20261003NConcreteChildPackingBounds.nonempty_disjoint n d
      (flatData (rowData n d rows)) pc hpc hk
    have hsource : Problem18P34Subfield20261003NConcreteChildStatePacking.source n d
        (flatData (rowData n d rows)) pc+pc.1.1*childBox n d ≤ Problem18P34Subfield20261003NConcreteAutoPack.pointSize pc := by
      unfold Problem18P34Subfield20261003NConcreteChildStatePacking.source Problem18P34Subfield20261003NConcreteAutoPack.pointSize
        Problem18ConcretePointStep20261002.size Problem18ConcretePointStep20261002.inBase
      rw [Problem18P34Subfield20261003NConcreteAutoPack.point_length]
      have hp : pc.1.1*childBox n d < parameterCount pc := by unfold parameterCount; omega
      omega
    change inStart (childBox n d) 0+pc.1.1*childBox n d ≤
      Problem18P34Subfield20261003NConcreteChildStatePacking.source n d (flatData (rowData n d rows)) pc at hdis
    have hh : inStart (childBox n d) pc.1.1=inStart (childBox n d) 0+pc.1.1*childBox n d := by unfold inStart; omega
    rw [hh]; omega
  · exact hoPack.trans (hout.trans houtξ)

end
end Mathproof.Problem18P34Subfield20261003NRecursiveChildFootprint
end

-- Module 1365/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveWorkspace
section
/-! Level-indexed recursive invariant with real bank contents. The numerical
reservation descends, and the executed Problem18P34Subfield20261003Semantics.child reconstruction restores that same
physical reserve. This replaces the previous inert level parameter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18P34Subfield20261003NConcreteFixedDataLoader Problem18ConcreteSlotTransport20261002
open Problem18P34Subfield20261003NRecursiveBankRebuild Problem18P34Subfield20261003NConcreteDescendantBudget
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18RecursiveMemoryWords20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def slotNeed (n d : Nat) : Nat :=
  max (localSlots n d) (inStart (boxSize n d) (boxSize n d)+5+boxSize n d*boxSize n d)
def wordNeed (n d : Nat) : Nat := max (localWords n d) (childBox n d+2)

structure Loaded (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop where
  banks : BankPair F n d S B M (SolverSize.card K) rows σ
  slots : envelope slotNeed n l d ≤ S
  words : envelope wordNeed n l d < B
  stage : (σ.arrs Problem18P34Subfield20261003NRecursiveRebase.stageBank).length=M
  seven : 7 < B
  cardinal : SolverSize.card K < B
  tape : σ.InpBounded B
  descends : Descends rows

/-- All global bank data needed by the old concrete candidate solver are derived
from the actual coefficient image and finite computed resource maxima. -/
theorem reference (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env)
    (h : CoefficientImage F n d S B M (SolverSize.card K) rows ρ)
    (hslots : envelope slotNeed n l d ≤ S) (hwords : envelope wordNeed n l d < B)
    (hseven : 7 < B) (hcard : SolverSize.card K < B) (htape : ρ.InpBounded B) (hdesc : Descends rows) :
    Problem18P34Subfield20261003NConcreteAutoScan.Reference (config n M) F n d B rows ρ := by
  have hs : localSlots n d ≤ S :=
    (Nat.le_max_left _ _).trans ((local_le_envelope slotNeed n l d).trans hslots)
  have hw : localWords n d < B :=
    (Nat.le_max_left _ _).trans_lt ((local_le_envelope wordNeed n l d).trans_lt hwords)
  have himage : ∀ v ∈ image (config n M).count ρ, v < B := by
    intro v hv
    simp only [image,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h.slots.base.degree]; exact e_lt F canonical h.slots.base
    · rw [h.slots.base.prime]; have := h.slots.base.arithmetic_word; nlinarith
    · have := h.slots.base.modulus_fit; have := h.slots.base.memory_word; omega
    · exact h.slots.base.exp_word
    · have := h.slots.fit; have := h.slots.base.memory_word; omega
    · rw [h.cardinal]; exact hcard
    · rw [h.count,← h.memoryLength]; exact h.slots.base.memory_word
  refine ⟨?_,?_,h.count.trans h.memoryLength.symm,hseven,himage,h.zero,h.cardinal,hcard,?_,h.data,?_,?_,hdesc⟩
  · intro pc hpc
    exact Problem18ConcreteSlotTransport20261002.Slots.prefix h.slots ((candidate_slots n 0 d pc hpc).trans hs)
  · intro k hk; exact h.words _ (List.getElem_mem hk)
  · intro pc hpc
    exact (candidate_words n 0 d pc hpc).trans_lt hw
  · exact htape
  · exact (candidate_count n 0 d).trans_lt hw
end
end Mathproof.Problem18P34Subfield20261003NRecursiveWorkspace
end

-- Module 1366/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveWorkspaceStep
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceStep
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPCompress20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18P34Subfield20261003NConcreteFixedDataLoader Problem18ConcreteSlotTransport20261002
open Problem18P34Subfield20261003NRecursiveBankRebuild Problem18P34Subfield20261003NConcreteDescendantBudget
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18RecursiveMemoryWords20261002 Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18P34Subfield20261003NConcreteSolverScopeAssembly
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def rebuilds (F : FieldPresentation K) (n d M : Nat) : List Com :=
  (List.range (childBox n d+1)).map fun R => Problem18P34Subfield20261003NRecursiveBankRebuild.program F n (collDeg n d) R M
def program (F : FieldPresentation K) (n d M : Nat) : Com :=
  .seq (Problem18P34Subfield20261003NConcreteAutoRawChild.program (config n M) cn n d)
    (Problem18P34Subfield20261003NCFirstChildAssembly.dispatch (rebuilds F n d M) 0 (.var cn.R))
def rebuildCost (F : FieldPresentation K) (n d M : Nat) : Nat :=
  maxList ((List.range (childBox n d+1)).flatMap fun R =>
    (List.range (childBox n d+1)).map fun c => Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n (collDeg n d) R M c)
def cost (F : FieldPresentation K) (n d M : Nat) : Nat :=
  Problem18P34Subfield20261003NConcreteAutoRawCost.totalCoefficient n d*
    (M+1+Problem18IMPConcreteEliminationBounds20261001.macroBudget F*((SolverSize.card K).size+1))+
    4*(childBox n d+1)+rebuildCost F n d M

/-- One actual collision descent fully rebuilds both banks and retains the
reservation for every remaining descendant. No Problem18P34Subfield20261003Semantics.child implementation is assumed. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F n (l+1) d S B M rows σ) :
    ∃ τ, Run B (program F n d M) σ τ (cost F n d M) ∧
      Loaded F n l (collDeg n d) S B M (Problem18P34Subfield20261003Semantics.child n d rows).1 τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρr,ρ,hr,hc,hreadyR,hready⟩ := h.banks
  have htape : ρ.InpBounded B := by simpa only [Env.InpBounded,hready.input] using h.tape
  have href := reference F n (l+1) d S B M rows ρ hc h.slots h.words h.seven h.cardinal htape h.descends
  have hbox : childBox n d+1 < B := by
    have hh : childBox n d+2 ≤ envelope wordNeed n (l+1) d :=
      (Nat.le_max_right _ _).trans (local_le_envelope wordNeed n (l+1) d)
    have := h.words; omega
  obtain ⟨ξ,pc,hr1,hpc,hL,hS,hz,hfoot,hi1,ho1⟩ :=
    Problem18P34Subfield20261003NRecursiveChildFootprint.run (config n M) (config_valid n M) cn cn_valid
      F n d B rows ρ σ href hready (by omega)
  have hscope := Problem18P34Subfield20261003NConcreteAutoChildBanks.scope_program (config n M) cn n d
  have hbankξ : ξ.arrs (config n M).memoryBank=σ.arrs (config n M).memoryBank :=
    caller_array_preserved hscope hr1 _ (config_valid n M).memory_name (config_valid n M).memory_scratch
  have hlayξ : ξ.arrs (config n M).layoutBank=σ.arrs (config n M).layoutBank :=
    caller_array_preserved hscope hr1 _ (config_valid n M).layout_name (config_valid n M).layout_scratch
  have hreadyξ : Ready F B ρ (config n M).memoryBank (config n M).layoutBank (config n M).count ξ :=
    ⟨hS.base,hbankξ.trans hready.memory,hlayξ.trans hready.layout,
      ((run_frame hr1).2.2.1 canonical.mem).trans hready.memLength,hi1.trans hready.input⟩
  have hres : envelope slotNeed n l (collDeg n d) ≤ S := descend slotNeed n l d S h.slots
  have hnext : slotNeed n (collDeg n d) ≤ S := (local_le_envelope slotNeed n l _).trans hres
  have hfull : inStart (childBox n d) (childBox n d)+5+childBox n d*childBox n d ≤ S :=
    (Nat.le_max_right _ _).trans hnext
  have hlen : (Problem18P34Subfield20261003Semantics.child n d rows).1.length ≤ childBox n d := Problem18P34Subfield20261003Descent.child_length n d rows
  have hrawfit : inStart (childBox n d) (Problem18P34Subfield20261003Semantics.child n d rows).1.length ≤ S := by
    have hm:=Nat.mul_le_mul_right (childBox n d) hlen
    unfold inStart at *
    omega
  have hstage : ((Problem18P34Subfield20261003Semantics.child n d rows).1.length*childBox n d)*F.e ≤
      (ξ.arrs Problem18P34Subfield20261003NRecursiveRebase.stageBank).length := by
    rw [(run_frame hr1).2.2.1,h.stage]
    have hsm : S*F.e ≤ M := by have hf:=hc.slots.fit; rw [hc.memoryLength] at hf; omega
    have hrs : (Problem18P34Subfield20261003Semantics.child n d rows).1.length*childBox n d ≤ S := by
      unfold inStart at hrawfit; omega
    exact (Nat.mul_le_mul_right F.e hrs).trans hsm
  obtain ⟨τ,c,hcN,hr2,hbanks,hMτ,hi2,ho2⟩ :=
    Problem18P34Subfield20261003NRecursiveBankRebuild.run F n (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1.length S
      (Problem18P34Subfield20261003NConcreteAutoPack.pointSize pc) B M (SolverSize.card K) (Problem18P34Subfield20261003Semantics.child n d rows).1 ρ ξ
      rfl hL hc.slots hS hc.zero hrawfit hfoot (by change inStart (childBox n d) (childBox n d) ≤ S; omega)
      (by change 5+childBox n d*childBox n d ≤ S; omega)
      href.memory_words hc.count hc.memoryLength hc.cardinal h.cardinal h.seven href.image_bound hreadyξ hstage
      (by rw [(run_frame hr1).2.2.1,hreadyR.memory]; exact hr.memoryLength)
      (by rw [(run_frame hr1).2.2.1,hreadyR.layout]; simp [image]) (by omega) (by exact Nat.lt_of_succ_lt hbox)
  have hget : (rebuilds F n d M)[(Problem18P34Subfield20261003Semantics.child n d rows).1.length]?=
      some (Problem18P34Subfield20261003NRecursiveBankRebuild.program F n (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1.length M) := by
    simp [rebuilds,List.getElem?_range,show (Problem18P34Subfield20261003Semantics.child n d rows).1.length < childBox n d+1 by omega]
  have he : (Expr.var cn.R).evalB B ξ=some (0+(Problem18P34Subfield20261003Semantics.child n d rows).1.length) := by
    have hh := evalB_var (show ξ.vars cn.R < B by rw [hL.2.1]; omega)
    simpa only [hL.2.1,Nat.zero_add] using hh
  have hdispatch := Problem18P34Subfield20261003NConcreteStaticDispatch.run B (rebuilds F n d M) 0
    (Problem18P34Subfield20261003Semantics.child n d rows).1.length (.var cn.R) _ ξ τ _ he
    (by simpa [rebuilds] using hbox) hget hr2
  have hcost2 : Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1.length M c ≤
      rebuildCost F n d M := by
    apply le_maxList_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨(Problem18P34Subfield20261003Semantics.child n d rows).1.length,by simp; omega,?_⟩
    apply List.mem_map.mpr
    exact ⟨c,by simpa only [List.mem_range] using Nat.lt_succ_of_le hcN,rfl⟩
  have hcost1 := Problem18P34Subfield20261003NConcreteAutoRawCost.total_cost F n d rows ρ
  rw [Problem18P34Subfield20261003NConcreteAutoChildTotalCost.budget,hc.memoryLength] at hcost1
  have hrun : Run B (program F n d M) σ τ (cost F n d M) := by
    apply (hr1.seq hdispatch).mono
    simp only [cost,Expr.size,rebuilds,List.length_map,List.length_range]
    omega
  refine ⟨τ,hrun,⟨hbanks,hres,?_,?_,h.seven,h.cardinal,hrun.inpBounded h.tape,child_descends h.descends⟩,hi2.trans hi1,ho2.trans ho1⟩
  · exact (child_le_envelope wordNeed n l d).trans_lt h.words
  · rw [(run_frame hrun).2.2.1]; exact h.stage
end
end Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceStep
end

-- Module 1367/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveCodeUniform
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Subfield20261003NRecursiveCodeUniform
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Problem18AllFormatRoot20260930
open Problem18ClaudeCodeCongruence20261001 Problem18ClaudeCodeCongruenceChosen20261002
noncomputable section
variable {K L : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]
  [Field L] [Fintype L] [DecidableEq L]
theorem coefficients (F : FieldPresentation K) (G : FieldPresentation L) (n d : Nat) :
    Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program F n d =
    Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program G n d := by
  simp only [Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program,
    Problem18P34Subfield20261003NConcreteFixedDataLoader.program,
    chosenCom_uniform F G, rgLoop_congr (fieldMacros_codeEq F G)]
  rfl

theorem banks (F : FieldPresentation K) (G : FieldPresentation L) (n d R M : Nat) :
    Problem18P34Subfield20261003NRecursiveBankRebuild.program F n d R M =
    Problem18P34Subfield20261003NRecursiveBankRebuild.program G n d R M := by
  simp only [Problem18P34Subfield20261003NRecursiveBankRebuild.program, coefficients F G]

theorem step (F : FieldPresentation K) (G : FieldPresentation L) (n d M : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.program F n d M =
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.program G n d M := by
  simp only [Problem18P34Subfield20261003NRecursiveWorkspaceStep.program,
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.rebuilds, banks F G]
end
end Mathproof.Problem18P34Subfield20261003NRecursiveCodeUniform
end

-- Module 1368/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveWorkspaceChain
section
/-! Arbitrarily many bounded collision descents, with exact Problem18P34Subfield20261003Semantics.child systems and a
single unchanged physical memory reservation throughout the entire execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceChain
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18MacaulayAlgorithm20260930 Problem18CollisionChild20261001
open Problem18CollisionLocus20261001 Problem18P34Subfield20261003NRecursiveWorkspace
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def descendants (n : Nat) : Nat → (Σ d, List (DenseInput n d K)) → (Σ d, List (DenseInput n d K))
  | 0,p => p
  | l+1,⟨d,rows⟩ => descendants n l ⟨collDeg n d,(Problem18P34Subfield20261003Semantics.child n d rows).1⟩
def program (F : FieldPresentation K) (n M : Nat) : Nat → Nat → Com
  | 0,_ => .skip
  | l+1,d => .seq (Problem18P34Subfield20261003NRecursiveWorkspaceStep.program F n d M)
      (program F n M l (collDeg n d))
def cost (F : FieldPresentation K) (n M : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | l+1,d => Problem18P34Subfield20261003NRecursiveWorkspaceStep.cost F n d M+cost F n M l (collDeg n d)

/-- Every subsequent recursive workspace is constructed by the program, with
correct Problem18P34Subfield20261003Semantics.child rows, intact bank snapshots, and the inherited remaining reserve. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F n l d S B M rows σ) :
    ∃ τ, Run B (program F n M l d) σ τ (cost F n M l d) ∧
      Loaded F n 0 (descendants n l ⟨d,rows⟩).1 S B M
        (descendants n l ⟨d,rows⟩).2 τ ∧
      (∀ a, (τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction l generalizing d rows σ with
  | zero => exact ⟨σ,Run.skip,h,fun _ => rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨ξ,hr1,hξ,hi1,ho1⟩ := Problem18P34Subfield20261003NRecursiveWorkspaceStep.run F n l d S B M rows σ h
    obtain ⟨τ,hr2,hτ,ha2,hi2,ho2⟩ := ih (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1 ξ hξ
    exact ⟨τ,hr1.seq hr2,hτ,fun a => (ha2 a).trans ((run_frame hr1).2.2.1 a),
      hi2.trans hi1,ho2.trans ho1⟩

theorem code_uniform {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (F : FieldPresentation K) (G : FieldPresentation L) (n M l d : Nat) :
    program F n M l d=program G n M l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
    unfold program
    rw [ih, Problem18P34Subfield20261003NRecursiveCodeUniform.step F G]
end
end Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceChain
end

-- Module 1369/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveWorkspaceCost
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceCost
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPBankLoad20261001 Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeIMPGather20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeCodeCongruenceChosen20261002
open Problem18P34Subfield20261003NConcreteFixedDataLoader Problem18ConcreteSolverNames20261002
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003NConcreteFixedStaticBounds Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def scale (F : FieldPresentation K) (M : Nat) : Nat :=
  M+1+macroBudget F*((SolverSize.card K).size+1)

theorem scale_bounds (F : FieldPresentation K) (M : Nat) :
    1 ≤ scale F M ∧ M ≤ scale F M ∧ F.e ≤ scale F M ∧ macroBudget F ≤ scale F M := by
  have hw : macroBudget F ≤ macroBudget F*((SolverSize.card K).size+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have he : F.e ≤ macroBudget F := by unfold macroBudget; omega
  unfold scale; omega

def loaderCoefficient (n d c : Nat) : Nat :=
  4+(42*(boxSize n d*boxSize n d)+6)+250*(boxSize n d+1)*(c+1)+6+
    ((37*(targetTbl n d d).length+9)*c+6)

theorem fill_bound (e L H : Nat) (he : e≤H) (hH : 1≤H) :
    fillCost e L ≤ (42*L+6)*H := by
  have hh : 4+fillStep e ≤42*H := by unfold fillStep; omega
  have hm:=Nat.mul_le_mul_right L hh
  unfold fillCost
  nlinarith

theorem gather_bound (F : FieldPresentation K) (N c H : Nat) (tbl : List (Option Nat))
    (hw : macroBudget F≤H) (hH : 1≤H) :
    rgCost (fieldMacros F) gatherNames N tbl c ≤ ((37*tbl.length+9)*c+6)*H := by
  have hp := (concrete_costBound F).point
  have hs : 36+(fieldMacros F).costPoint ≤37*H := by omega
  have ht:=Nat.mul_le_mul_left tbl.length hs
  have hc : 4+rgStep (fieldMacros F) gatherNames N tbl ≤ (37*tbl.length+9)*H := by
    simp only [rgStep,gatherCost,gatherStep,macSrc,rgDst,plus,Expr.size]
    nlinarith
  have hm:=Nat.mul_le_mul_right c hc
  unfold rgCost
  nlinarith

theorem loader_bound (F : FieldPresentation K) (n d c H : Nat)
    (he : F.e≤H) (hw : macroBudget F≤H) (hH : 1≤H) :
    Problem18P34Subfield20261003NConcreteFixedDataLoader.cost F n d c ≤ loaderCoefficient n d c*H := by
  have hf:=fill_bound F.e (boxSize n d*boxSize n d) H he hH
  have hg:=gather_bound F (boxSize n d) c H (targetTbl n d d) hw hH
  have hc: Problem18ClaudeIMPChosenPrefix20261002.chosenCost (fieldMacros F) names.q cn.cc
      chosenT chosenSrc chosenDst (boxSize n d) c ≤250*H*(boxSize n d+1)*(c+1) :=
    (chosenCost_le F names.q cn.cc chosenT chosenSrc chosenDst (boxSize n d) c).trans
      (by gcongr)
  unfold Problem18P34Subfield20261003NConcreteFixedDataLoader.cost loaderCoefficient
  nlinarith

def rebuildCoefficient (n d R c : Nat) : Nat :=
  32*(R*boxSize n d)+36+134+2100*(boxSize n d+1)^3*(R+1)+loaderCoefficient n d c

theorem rebuild_bound (F : FieldPresentation K) (n d R M c : Nat) :
    Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n d R M c ≤
      rebuildCoefficient n d R c*scale F M := by
  obtain ⟨h1,hM,he,hw⟩:=scale_bounds F M
  have hl:=loader_bound F n d c (scale F M) he hw h1
  have hc: Problem18ClaudeIMPCompress20261001.compressCost (fieldMacros F) names.q cn
      (boxSize n d) R ≤2100*scale F M*(boxSize n d+1)^3*(R+1) :=
    (compress_cost F names.q cn (boxSize n d) R).trans (by gcongr)
  have hr:=Nat.mul_le_mul_left (32*(R*boxSize n d)) he
  unfold Problem18P34Subfield20261003NRecursiveBankRebuild.cost Problem18P34Subfield20261003NRecursiveRawRebuild.cost
    Problem18P34Subfield20261003NRecursiveRebase.cost rebuildCoefficient
  nlinarith

def rebuildMaximum (n d : Nat) : Nat :=
  maxList ((List.range (Problem18CollisionChild20261001.childBox n d+1)).flatMap fun R =>
    (List.range (Problem18CollisionChild20261001.childBox n d+1)).map fun c =>
      rebuildCoefficient n (collDeg n d) R c)

theorem maximum_bound (xs : List Nat) (C : Nat) (h : ∀ x∈xs,x≤C) : maxList xs≤C := by
  induction xs with
  | nil => simp [maxList]
  | cons x xs ih =>
    exact max_le (h x List.mem_cons_self) (ih (fun y hy=>h y (List.mem_cons_of_mem x hy)))

theorem rebuild_maximum_bound (F : FieldPresentation K) (n d M : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.rebuildCost F n d M ≤ rebuildMaximum n d*scale F M := by
  apply maximum_bound
  intro x hx
  obtain ⟨R,hR,hx⟩:=List.mem_flatMap.mp hx
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx
  apply (rebuild_bound F n (collDeg n d) R M c).trans
  apply Nat.mul_le_mul_right
  exact le_maxList_of_mem (List.mem_flatMap.mpr ⟨R,hR,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)

def stepCoefficient (n d : Nat) : Nat :=
  Problem18P34Subfield20261003NConcreteAutoRawCost.totalCoefficient n d+
    4*(Problem18CollisionChild20261001.childBox n d+1)+rebuildMaximum n d

theorem step_bound (F : FieldPresentation K) (n d M : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.cost F n d M ≤ stepCoefficient n d*scale F M := by
  have hmax:=rebuild_maximum_bound F n d M
  have h1 : 1 ≤ scale F M := (scale_bounds F M).1
  have hc:=Nat.mul_le_mul_left (4*(Problem18CollisionChild20261001.childBox n d+1)) h1
  change Problem18P34Subfield20261003NConcreteAutoRawCost.totalCoefficient n d*scale F M+
    4*(Problem18CollisionChild20261001.childBox n d+1)+_≤_
  unfold stepCoefficient
  nlinarith

def coefficient (n : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | l+1,d => stepCoefficient n d+coefficient n l (collDeg n d)

theorem chain_bound (F : FieldPresentation K) (n M l d : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceChain.cost F n M l d ≤ coefficient n l d*scale F M := by
  induction l generalizing d with
  | zero => simpa only [Problem18P34Subfield20261003NRecursiveWorkspaceChain.cost, coefficient, Nat.one_mul] using (scale_bounds F M).1
  | succ l ih =>
    have hs:=step_bound F n d M
    have ht:=ih (collDeg n d)
    change Problem18P34Subfield20261003NRecursiveWorkspaceStep.cost F n d M+
      Problem18P34Subfield20261003NRecursiveWorkspaceChain.cost F n M l (collDeg n d) ≤
      (stepCoefficient n d+coefficient n l (collDeg n d))*scale F M
    nlinarith

/-- Full repeated reconstruction, with one format-only coefficient multiplying
memory extent plus a polynomial in the field presentation's bit parameters. -/
theorem run_bounded (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows σ) :
    ∃ τ, Run B (Problem18P34Subfield20261003NRecursiveWorkspaceChain.program F n M l d) σ τ
        (coefficient n l d*scale F M) ∧
      Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n 0
        (Problem18P34Subfield20261003NRecursiveWorkspaceChain.descendants n l ⟨d,rows⟩).1 S B M
        (Problem18P34Subfield20261003NRecursiveWorkspaceChain.descendants n l ⟨d,rows⟩).2 τ ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,ha,hi,ho⟩:=Problem18P34Subfield20261003NRecursiveWorkspaceChain.run F n l d S B M rows σ h
  exact ⟨τ,hr.mono (chain_bound F n M l d),hτ,ha,hi,ho⟩
end
end Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceCost
end

-- Module 1370/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveWorkspaceCertificate
section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceCertificate
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18MacaulayAlgorithm20260930 Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

/-- Capacity is read from runtime layout cells, not embedded in the program. -/
theorem step_memory_uniform (F : FieldPresentation K) (n d M M' : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.program F n d M =
      Problem18P34Subfield20261003NRecursiveWorkspaceStep.program F n d M' := by rfl

theorem memory_uniform (F : FieldPresentation K) (n l d M M' : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceChain.program F n M l d =
      Problem18P34Subfield20261003NRecursiveWorkspaceChain.program F n M' l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
    simp only [Problem18P34Subfield20261003NRecursiveWorkspaceChain.program, step_memory_uniform F n d M M', ih]

/-- One fixed program for the format handles every adequate runtime capacity.
The `0` in its syntax is irrelevant metadata, as `memory_uniform` proves; actual
copy lengths come from saved layouts. Its run preserves every allocated extent. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows σ) :
    ∃ τ, Run B (Problem18P34Subfield20261003NRecursiveWorkspaceChain.program F n 0 l d) σ τ
        (Problem18P34Subfield20261003NRecursiveWorkspaceCost.coefficient n l d*
          Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F M) ∧
      Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n 0
        (Problem18P34Subfield20261003NRecursiveWorkspaceChain.descendants n l ⟨d,rows⟩).1 S B M
        (Problem18P34Subfield20261003NRecursiveWorkspaceChain.descendants n l ⟨d,rows⟩).2 τ ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  simpa only [memory_uniform F n l d M 0] using
    Problem18P34Subfield20261003NRecursiveWorkspaceCost.run_bounded F n l d S B M rows σ h
end
end Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceCertificate
end

-- Module 1371/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedReferenceStatic
section
/-!
# Static discharge of the fixed-test reference bounds

The finite generated expression and workspace obligations are discharged from
computed maxima.  The remaining certificate contains only facts about the
chosen reference environment and its concrete loaded data.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedReferenceStatic
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Mathproof.Problem18P34Subfield20261003NConcreteFixedStaticBounds

noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

/-- The four numerical hypotheses which depend only on the fixed profile,
field cardinality, and selected machine word bound. -/
structure StaticRequirements (P : Config) (K : Type) [Fintype K] [SolverSize K]
    (n d B : Nat) : Prop where
  depth : requiredDepth n d ≤ P.depth d
  words : requiredWord n d < B
  seven : 7 < B
  cardinal : SolverSize.card K < B

/-- The genuinely environment-dependent portion of `Reference`.  In
particular, it contains no traversal over generated expressions or clauses
except for the actual solver slots that must be loaded. -/
structure DynamicReference (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)),
      Slots F canonical names.q.WS (size cl (P.depth d)) B ρ
  memory_words : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
    (ρ.arrs canonical.mem)[k] < B
  memory_length : (ρ.arrs canonical.mem).length ≤ P.memoryCap d rows.length
  count_value : ρ.vars P.count = (ρ.arrs canonical.mem).length
  image_bound : ∀ v ∈ image P.count ρ, v < B
  zero : val F canonical names.q.WS ρ 0 = 0
  cardinal : ρ.vars names.qr = SolverSize.card K
  data : ∀ i : Fin (boxSize n d * boxSize n d),
    val F canonical names.q.WS ρ (5 + i.val) =
      flatData (rowData n d rows) i
  tape : ρ.InpBounded B

/-- The computed maxima discharge both nested generated obligations of
`Reference`; callers need supply only the static resource inequalities and the
actual environment certificate. -/
theorem reference_of_static (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env)
    (hs : StaticRequirements P K n d B)
    (hd : DynamicReference P F n d B rows ρ) :
    Reference P F n d B rows ρ := by
  refine
    { slots := hd.slots
      memory_words := hd.memory_words
      memory_length := hd.memory_length
      count_value := hd.count_value
      seven := hs.seven
      image_bound := hd.image_bound
      zero := hd.zero
      cardinal := hd.cardinal
      cardinal_word := hs.cardinal
      expressions := ?_
      data := hd.data
      words := ?_
      tape := hd.tape }
  · intro pat hpat cl hcl p hp e he
    constructor
    · exact (depth_bound n d pat hpat cl hcl p hp e he).trans hs.depth
    · exact const_bound_lt n d B hs.words pat hpat cl hcl p hp e he
  · intro pat hpat cl hcl
    exact word_bound_lt n d B hs.words pat hpat cl hcl

/-- The smaller certificate directly supplies the `Loaded` invariant used by
the concrete fixed-level routine. -/
theorem loaded_of_static (P : Config) (F : FieldPresentation K)
    (n l d B : Nat) (rows : List (DenseInput n d K)) (ρ σ : Env)
    (hs : StaticRequirements P K n d B)
    (hd : DynamicReference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    Loaded P F n l d B rows σ := by
  exact ⟨ρ, reference_of_static P F n d B rows ρ hs hd, hready⟩

/-- End-to-end fixed execution from the reduced static/dynamic certificates. -/
theorem fixed_spec_of_static (P : Config) (hP : P.Valid)
    (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (hs : StaticRequirements P K n d B)
    (hd : DynamicReference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ, Run B (P.program n d) σ τ (P.fixedCost F n d rows.length) ∧
      τ.vars P.fixedFlag = (if (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 then 1 else 0) ∧
      Loaded P F n 1 d B rows τ := by
  apply fixed_spec_at_B P hP F n d B rows σ
  exact loaded_of_static P F n 1 d B rows ρ σ hs hd hready

end
end Mathproof.Problem18P34Subfield20261003NConcreteFixedReferenceStatic
end

-- Module 1372/1686: Mathproof.Meta.Problem18P34Subfield20261003NP34ControlFixed
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003NP34ControlFixed
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18P34Subfield20261003NRecursiveBankRebuild Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18P34Subfield20261003NConcreteDescendantBudget Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18MacaulayAlgorithm20260930 Problem18FixedComponentTest20261001
open Problem18P34Subfield20261003NConcreteSolverArrayScope Problem18P34Subfield20261003NConcreteSolverScopeAssembly
open Problem18P34Subfield20261003NConcreteFixedReferenceStatic Problem18IndexedSequencers20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

/-- The complete physical recursion invariant survives a destructive routine
that retains its two saved images and leaves a valid field base. -/
theorem transport (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ τ : Env)
    (h : Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows σ)
    (hb : Base F canonical B τ)
    (ha : ∀ a,a≠canonical.mem→a≠canonical.scratch→τ.arrs a=σ.arrs a)
    (hlen : ∀ a,(τ.arrs a).length=(σ.arrs a).length) (hi : τ.inp=σ.inp) :
    Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows τ := by
  obtain ⟨ρr,ρc,hr,hc,hrr,hrc⟩:=h.banks
  refine ⟨⟨ρr,ρc,hr,hc,?_,?_⟩,h.slots,h.words,?_,h.seven,h.cardinal,?_,h.descends⟩
  · exact ⟨hb,(ha _ (rawConfig_valid n M).memory_name (rawConfig_valid n M).memory_scratch).trans hrr.memory,
      (ha _ (rawConfig_valid n M).layout_name (rawConfig_valid n M).layout_scratch).trans hrr.layout,
      (hlen _).trans hrr.memLength,hi.trans hrr.input⟩
  · exact ⟨hb,(ha _ (config_valid n M).memory_name (config_valid n M).memory_scratch).trans hrc.memory,
      (ha _ (config_valid n M).layout_name (config_valid n M).layout_scratch).trans hrc.layout,
      (hlen _).trans hrc.memLength,hi.trans hrc.input⟩
  · exact (hlen _).trans h.stage
  · simpa only [Env.InpBounded,hi] using h.tape

theorem fixedReference (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (h : Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows σ)
    (hc : CoefficientImage F n d S B M (SolverSize.card K) rows ρ)
    (hr : Ready F B ρ (config n M).memoryBank (config n M).layoutBank (config n M).count σ) :
    Reference (config n M) F n d B rows ρ := by
  have ht : ρ.InpBounded B := by simpa only [Env.InpBounded,hr.input] using h.tape
  have hauto:=Problem18P34Subfield20261003NRecursiveWorkspace.reference F n l d S B M rows ρ hc h.slots h.words h.seven h.cardinal ht h.descends
  have hs : localSlots n d≤S:= (Nat.le_max_left _ _).trans
    ((local_le_envelope Problem18P34Subfield20261003NRecursiveWorkspace.slotNeed n l d).trans h.slots)
  have hw : requiredWord n d<B:= (Nat.le_max_right _ _).trans_lt
    ((Nat.le_max_left _ _).trans_lt ((local_le_envelope Problem18P34Subfield20261003NRecursiveWorkspace.wordNeed n l d).trans_lt h.words))
  apply reference_of_static (config n M) F n d B rows ρ
  · exact ⟨le_rfl,hw,h.seven,h.cardinal⟩
  · refine ⟨?_,hauto.memory_words,?_,hc.count.trans hc.memoryLength.symm,hauto.image_bound,
      hc.zero,hc.cardinal,hc.data,ht⟩
    · intro pat hp cl hcl
      exact Problem18ConcreteSlotTransport20261002.Slots.prefix hc.slots
        ((fixed_slots n 0 d pat hp cl hcl).trans hs)
    · change (ρ.arrs canonical.mem).length≤M
      exact hc.memoryLength.le

theorem scope_exists {α : Type} (f : α → Com) (flag acc : String) (xs : List α)
    (h : ∀ x∈xs,Scoped canonical (f x)) : Scoped canonical (existsMappedCom f flag acc xs) := by
  induction xs with
  | nil => simp [existsMappedCom]
  | cons x xs ih =>
    simp only [existsMappedCom]
    simp [h x List.mem_cons_self,ih (fun y hy=>h y (List.mem_cons_of_mem x hy))]

theorem scope_fixed (n d M : Nat) : Scoped canonical ((config n M).program n d) := by
  simp only [Config.program,Problem18P34Subfield20261003NConcreteFixedTestProgram.program,scope_seq,scope_assign,true_and]
  apply scope_exists
  intro pat hp
  simp only [Problem18P34Subfield20261003NConcreteFixedTestProgram.patternProgram,
    Problem18P34Subfield20261003NConcretePatternProgram.program,scope_seq,scope_assign,true_and,
    Problem18P34Subfield20261003NConcreteClauseBatch.program]
  apply scope_exists
  intro cl hcl
  simp [Problem18P34Subfield20261003NConcreteClauseBatch.compile,Problem18P34Subfield20261003NConcretePreparedClause.program,
    Problem18P34Subfield20261003NConcreteClauseSandbox.program,Problem18ConcreteLayoutBank20261002.program,
    Problem18ConcreteArrayCopy20261002.program,Problem18ConcreteArrayCopy20261002.body]

theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows σ) :
    ∃ τ,Run B ((config n M).program n d) σ τ ((config n M).fixedCost F n d rows.length) ∧
      τ.vars (config n M).fixedFlag=(if (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 then 1 else 0) ∧
      Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows τ ∧ τ.inp=σ.inp := by
  obtain ⟨ρr,ρc,hraw,hcoef,hrr,hrc⟩:=h.banks
  have href:=fixedReference F n l d S B M rows ρc σ h hcoef hrc
  let P:=config n M
  have hP:=config_valid n M
  obtain ⟨τ,hr0,hready',hflag⟩ := Problem18P34Subfield20261003NConcreteFixedTestProgram.run F n d (P.depth d) B rows
    P.memoryBank P.layoutBank P.idx P.count P.clauseFlag P.patternFlag P.fixedFlag
    ρc σ hrc href.slots href.memory_words href.count_value
    hP.memory_name hP.memory_scratch hP.layout_name hP.layout_scratch
    hP.idx_count hP.idx_protected hP.count_fresh href.seven href.image_bound
    href.zero href.cardinal href.cardinal_word href.expressions href.data href.words href.tape
    hP.clause_flag hP.clause_pattern hP.pattern_reg hP.pattern_fixed hP.fixed_reg
  have hr : Run B (P.program n d) σ τ (P.fixedCost F n d rows.length) :=
    hr0.mono (exactCost_le_fixedCost P F n d B rows ρc href)
  have ha:=caller_array_preserved (scope_fixed n d M) hr
  have hi : τ.inp=σ.inp := hready'.input.trans hrc.input.symm
  exact ⟨τ,hr,hflag,transport F n l d S B M rows σ τ h hready'.base ha (run_frame hr).2.2.1 hi,hi⟩
end
end Mathproof.Problem18P34Subfield20261003NP34ControlFixed
end

-- Module 1373/1686: Mathproof.Meta.Problem18P34Subfield20261003NP34ControlCost
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003NP34ControlCost
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Problem18AllFormatRoot20260930 Problem18P34Subfield20261003NRecursiveWorkspaceCost
open Problem18P34Subfield20261003NConcreteFixedLevelRoutine Problem18IndexedSequencers20261002
open Problem18FixedComponentTest20261001 Problem18ComponentParameters20261001
open Problem18ComponentParametersGeom20261001 Problem18QuantifierElimination20261001
open Problem18QuantifiedFormulaElimination20261001 Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18IMPConcreteEliminationBounds20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def clauseCoeff {a b : Nat} (cl : Clause (Fin (a+b)) Int) (D : Nat) : Nat :=
  40+Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient cl D

def patternCoeff (n d D : Nat) (pat : Σ k : Nat,Fin k → Fin (boxSize n (cpE n d))) : Nat :=
  2+existsMappedCost (fun cl => clauseCoeff cl D) (clauses (qe (template n d pat)))

def fixedCoeff (n d : Nat) : Nat :=
  2+existsMappedCost (patternCoeff n d (requiredDepth n d)) (patterns (boxSize n (cpE n d)))

theorem mapped_bound {α : Type} (f g : α → Nat) (H : Nat) (hH : 1 ≤ H)
    (xs : List α) (h : ∀x∈xs,f x ≤ g x*H) : existsMappedCost f xs ≤ existsMappedCost g xs*H := by
  induction xs with
  | nil => simpa [existsMappedCost] using hH
  | cons x xs ih =>
    have hx:=h x List.mem_cons_self
    have ht:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    simp only [existsMappedCost]
    nlinarith

theorem clause_bound (F : FieldPresentation K) (M D : Nat) {a b : Nat}
    (cl : Clause (Fin (a+b)) Int) : clauseCostBound F D M cl ≤ clauseCoeff cl D*scale F M := by
  have hc:=Problem18P34Subfield20261003NConcreteClausePolynomial.cost_bound F cl D
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have hM:M ≤ scale F M := (scale_bounds F M).2.1
  have hw:macroBudget F*((SolverSize.card K).size+1) ≤ scale F M := by unfold scale; omega
  have ht:=Nat.mul_le_mul_left (Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient cl D) hw
  unfold clauseCostBound clauseCoeff
  nlinarith

theorem pattern_bound (F : FieldPresentation K) (n d D M : Nat)
    (pat : Σ k : Nat,Fin k → Fin (boxSize n (cpE n d))) :
    patternCostBound F n d D M pat ≤ patternCoeff n d D pat*scale F M := by
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have ht:=mapped_bound (clauseCostBound F D M) (fun cl=>clauseCoeff cl D) (scale F M) h1
    (clauses (qe (template n d pat))) (fun cl _=>clause_bound F M D cl)
  unfold patternCostBound patternCoeff
  nlinarith

theorem fixed_bound (F : FieldPresentation K) (n d M R : Nat) :
    (Problem18P34Subfield20261003NRecursiveBankRebuild.config n M).fixedCost F n d R ≤ fixedCoeff n d*scale F M := by
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have ht:=mapped_bound (patternCostBound F n d (requiredDepth n d) M)
    (patternCoeff n d (requiredDepth n d)) (scale F M) h1
    (patterns (boxSize n (cpE n d))) (fun pat _=>pattern_bound F n d (requiredDepth n d) M pat)
  change 2+existsMappedCost (patternCostBound F n d (requiredDepth n d) M) (patterns (boxSize n (cpE n d))) ≤ _
  unfold fixedCoeff
  nlinarith
end
end Mathproof.Problem18P34Subfield20261003NP34ControlCost
end

-- Module 1374/1686: Mathproof.Meta.Problem18P34Subfield20261003Value
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Subfield20261003Value
open Problem18MacaulayAlgorithm20260930 Problem18CollisionLocus20261001
open Problem18P34Subfield20261003Semantics
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] [SolverSize K]
def value (n : Nat) : (l d : Nat)→List (DenseInput n d K)→Bool
  | 0,_,_=>false
  | l+1,d,rows=>if (fixedTest n d rows).1 then true else value n l (collDeg n d) (child n d rows).1
variable {L : Type} [Field L] [DecidableEq L] [Fintype L] [SolverSize L]
theorem value_map (f : K→+*L) (hQ : SolverSize.card L=SolverSize.card K) (n l d : Nat)
    (rows : List (DenseInput n d K)) : value n l d (rows.map (fun v=>v.map f))=value n l d rows := by
  induction l generalizing d rows with
  | zero=>rfl
  | succ l ih=>simp only [value,fixedTest_map f hQ,child_map f hQ,ih]
theorem value_standard (hQ : SolverSize.card K=Fintype.card K) (n l d : Nat)
    (rows : List (DenseInput n d K)) : value n l d rows=Problem18P34Control20261002Math.value n l d rows := by
  induction l generalizing d rows with
  | zero=>rfl
  | succ l ih=>simp only [value,fixedTest_standard hQ,child_standard hQ,ih,Problem18P34Control20261002Math.value]
end Mathproof.Problem18P34Subfield20261003Value
end

-- Module 1375/1686: Mathproof.Meta.Problem18P34Subfield20261003Code
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18P34Subfield20261003Code
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34Machine20261002IO Problem18IMPFieldLayout20261001
open Problem18QuantifierElimination20261001
noncomputable section
@[simp] theorem io_clause {c m : Nat} (cl : Clause (Fin (c+m)) Int) (D : Nat) :
    TapeSafe canonical (Problem18P34Subfield20261003NConcreteClauseDecision.program cl D) := by
  simp [Problem18P34Subfield20261003NConcreteClauseDecision.program,field_tapeSafe]

@[simp] theorem io_prepared {c m : Nat} (cl : Clause (Fin (c+m)) Int) (D : Nat)
    (memoryBank layoutBank idx count : String) :
    TapeSafe canonical (Problem18P34Subfield20261003NConcretePreparedClause.program cl D memoryBank layoutBank idx count) := by
  simp [Problem18P34Subfield20261003NConcretePreparedClause.program,Problem18P34Subfield20261003NConcreteClauseSandbox.program]

@[simp] theorem io_pattern (n d D : Nat) (memoryBank layoutBank idx count clauseFlag patternFlag : String)
    (pat : Σ k : Nat, Fin k → Fin (Problem18ComponentParameters20261001.boxSize n (Problem18ComponentParametersGeom20261001.cpE n d))) :
    TapeSafe canonical (Problem18P34Subfield20261003NConcreteFixedTestProgram.patternProgram n d D
      memoryBank layoutBank idx count clauseFlag patternFlag pat) := by
  simp [Problem18P34Subfield20261003NConcreteFixedTestProgram.patternProgram,
    Problem18P34Subfield20261003NConcretePatternProgram.program,Problem18P34Subfield20261003NConcreteClauseBatch.program,
    Problem18P34Subfield20261003NConcreteClauseBatch.compile]

@[simp] theorem fixed_tapeSafe (n M d : Nat) :
    TapeSafe canonical ((Problem18P34Subfield20261003NRecursiveBankRebuild.config n M).program n d) := by
  simp [Problem18P34Subfield20261003NConcreteFixedLevelRoutine.Config.program,
    Problem18P34Subfield20261003NConcreteFixedTestProgram.program]

theorem fixed_noWrite (n M d : Nat) :
    ((Problem18P34Subfield20261003NRecursiveBankRebuild.config n M).program n d).NoWrite :=
  (fixed_tapeSafe n M d).2

end
end Mathproof.Problem18P34Subfield20261003Code
end

-- Module 1376/1686: Mathproof.Meta.Problem18P34Subfield20261003NP34ControlRun
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Subfield20261003NP34ControlRun
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18CollisionLocus20261001 Problem18CollisionChild20261001
open Problem18P34Subfield20261003NRecursiveBankRebuild Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18P34Subfield20261003NRecursiveWorkspaceCost Problem18P34Subfield20261003NP34ControlCost
open Problem18FixedComponentTest20261001 Problem18P34Subfield20261003Value
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def program (F : FieldPresentation K) (n M : Nat) (answer : String) : Nat → Nat → Com
  | 0,_ => .assign answer (.lit 0)
  | l+1,d => .seq ((config n M).program n d)
      (.ite (.eq (.var (config n M).fixedFlag) (.lit 1)) (.assign answer (.lit 1))
        (.seq (Problem18P34Subfield20261003NRecursiveWorkspaceStep.program F n d M)
          (program F n M answer l (collDeg n d))))

def cost (F : FieldPresentation K) (n M : Nat) : Nat → Nat → Nat
  | 0,_ => 2
  | l+1,d => (config n M).fixedCost F n d 0+6+
      Problem18P34Subfield20261003NRecursiveWorkspaceStep.cost F n d M+cost F n M l (collDeg n d)

def coefficient (n : Nat) : Nat → Nat → Nat
  | 0,_ => 2
  | l+1,d => fixedCoeff n d+6+stepCoefficient n d+coefficient n l (collDeg n d)

theorem cost_bound (F : FieldPresentation K) (n M l d : Nat) :
    cost F n M l d ≤ coefficient n l d*scale F M := by
  induction l generalizing d with
  | zero => simpa [cost,coefficient] using Nat.mul_le_mul_left 2 (scale_bounds F M).1
  | succ l ih =>
    have hf:=fixed_bound F n d M 0
    have hs:=step_bound F n d M
    have ht:=ih (collDeg n d)
    have h1:1 ≤ scale F M := (scale_bounds F M).1
    simp only [cost,coefficient]
    nlinarith

/-- Executes the entire large-field decision controller, including every physical
Problem18P34Subfield20261003Semantics.child rebuild. The only state premise is the initial checked workspace invariant. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat) (answer : String)
    (rows : List (DenseInput n d K)) (σ : Env) (h : Loaded F n l d S B M rows σ) :
    ∃τ,Run B (program F n M answer l d) σ τ (cost F n M l d) ∧
      τ.vars answer=(if value n l d rows then 1 else 0) ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction l generalizing d rows σ with
  | zero =>
    refine ⟨σ.setVar answer 0,Run.assign (evalB_lit (by have hh:=h.seven; omega)),?_,?_,rfl,rfl⟩
    · simp [value,vars_setVar]
    · intro a; rfl
  | succ l ih =>
    obtain ⟨ξ,hf,hflag,hξ,hi⟩:=Problem18P34Subfield20261003NP34ControlFixed.run F n (l+1) d S B M rows σ h
    have hout:ξ.out=σ.out:=hf.out_eq (Problem18P34Subfield20261003Code.fixed_noWrite n M d)
    have hflagB:ξ.vars (config n M).fixedFlag<B:=by rw [hflag]; split <;> have hh:=h.seven <;> omega
    have he: (Cond.eq (.var (config n M).fixedFlag) (.lit 1)).evalB B ξ =
        some (ξ.vars (config n M).fixedFlag == 1) :=
      evalB_condEq (evalB_var hflagB) (evalB_lit (by have hh:=h.seven; omega))
    cases hv : (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 with
    | true =>
      have hcond:(Cond.eq (.var (config n M).fixedFlag) (.lit 1)).evalB B ξ=some true := by
        simpa [hflag,hv] using he
      have ha:=Run.assign (B:=B) (σ:=ξ) (x:=answer) (evalB_lit (n:=1) (by have hh:=h.seven; omega))
      refine ⟨ξ.setVar answer 1,(hf.seq (Run.ite_true (d:=_) hcond ha)).mono ?_,?_,?_,hi,hout⟩
      · simp only [cost,Cond.size,Expr.size]
        have hc:(config n M).fixedCost F n d rows.length=(config n M).fixedCost F n d 0:=rfl
        omega
      · simp [value,hv,vars_setVar]
      · intro a; exact (run_frame hf).2.2.1 a
    | false =>
      have hcond:(Cond.eq (.var (config n M).fixedFlag) (.lit 1)).evalB B ξ=some false := by
        simpa [hflag,hv] using he
      obtain ⟨υ,hs,hυ,hi2,ho2⟩:=Problem18P34Subfield20261003NRecursiveWorkspaceStep.run F n l d S B M rows ξ hξ
      obtain ⟨τ,ht,hanswer,hlen,hi3,ho3⟩:=ih (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1 υ hυ
      refine ⟨τ,(hf.seq (Run.ite_false (c:=_) hcond (hs.seq ht))).mono ?_,?_,?_,
        hi3.trans (hi2.trans hi),ho3.trans (ho2.trans hout)⟩
      · simp only [cost,Cond.size,Expr.size]
        have hc:(config n M).fixedCost F n d rows.length=(config n M).fixedCost F n d 0:=rfl
        omega
      · simpa [value,hv] using hanswer
      · intro a; exact (hlen a).trans (((run_frame hs).2.2.1 a).trans ((run_frame hf).2.2.1 a))

theorem run_bounded (F : FieldPresentation K) (n l d S B M : Nat) (answer : String)
    (rows : List (DenseInput n d K)) (σ : Env) (h : Loaded F n l d S B M rows σ) :
    ∃τ,Run B (program F n M answer l d) σ τ (coefficient n l d*scale F M) ∧
      τ.vars answer=(if value n l d rows then 1 else 0) ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,rest⟩:=run F n l d S B M answer rows σ h
  exact ⟨τ,hr.mono (cost_bound F n M l d),rest⟩
end
end Mathproof.Problem18P34Subfield20261003NP34ControlRun
end

-- Module 1377/1686: Mathproof.Meta.Problem18P34Subfield20261003Banks
section
/-! Executed entry into the dual-bank recursive invariant. The input is an
actual canonical raw-row memory, not a supplied reference family. All snapshot,
compression, coefficient loading, and bank writes execute in the statement. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003Banks
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPLoaded20261001
open Problem18P34Subfield20261003NConcreteFixedDataLoader Problem18ConcreteLayoutBank20261002
open Problem18P34Subfield20261003NRecursiveBankRebuild Problem18RecursiveMemoryWords20261002
open Problem18P34Subfield20261003NConcreteDescendantBudget Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def program (F : FieldPresentation K) (n d R M : Nat) : Com :=
  .seq (Problem18P34Subfield20261003NRecursiveSnapshot.program (config n M))
    (Problem18P34Subfield20261003NRecursiveBankRebuild.program F n d R M)

/-- A concrete input-state contract: loaded raw coefficients and allocated banks.
No coefficient image, child solver, execution oracle, or reference family is supplied. -/
structure RawInput (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop where
  raw : RawImage F n d S B M (SolverSize.card K) rows σ
  rowFit : inStart (boxSize n d) rows.length ≤ S
  rowBound : rows.length < B
  boxBound : boxSize n d < B
  reserve : envelope slotNeed n l d ≤ S
  words : envelope wordNeed n l d < B
  memory : (σ.arrs (config n M).memoryBank).length=M
  layout : (σ.arrs (config n M).layoutBank).length=7
  rawMemory : (σ.arrs (rawConfig n M).memoryBank).length=M
  rawLayout : (σ.arrs (rawConfig n M).layoutBank).length=7
  stage : (σ.arrs Problem18P34Subfield20261003NRecursiveRebase.stageBank).length=M
  seven : 7 < B
  cardinal : SolverSize.card K < B
  tape : σ.InpBounded B
  descends : Descends rows

theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : RawInput F n l d S B M rows σ) :
    ∃ τ c, c ≤ boxSize n d ∧
      Run B (program F n d rows.length M) σ τ
        (12*M+27+Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n d rows.length M c) ∧
      Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n l d S B M rows τ ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have himage : ∀ v ∈ image (config n M).count σ, v < B := by
    intro v hv
    simp only [image,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h.raw.slots.base.degree]; exact e_lt F canonical h.raw.slots.base
    · rw [h.raw.slots.base.prime]; have := h.raw.slots.base.arithmetic_word; nlinarith
    · have := h.raw.slots.base.modulus_fit; have := h.raw.slots.base.memory_word; omega
    · exact h.raw.slots.base.exp_word
    · have := h.raw.slots.fit; have := h.raw.slots.base.memory_word; omega
    · rw [h.raw.cardinal]; exact h.cardinal
    · rw [h.raw.count,←h.raw.memoryLength]; exact h.raw.slots.base.memory_word
  obtain ⟨ξ,hr1,hS1,hready,hm1,ha1,hv1,hi1,ho1⟩ :=
    Problem18P34Subfield20261003NRecursiveSnapshot.run (config n M) (config_valid n M) F S B σ
      h.raw.slots (h.raw.count.trans h.raw.memoryLength.symm)
      (h.memory.trans h.raw.memoryLength.symm) h.layout
      (fun k hk=>h.raw.words _ (List.getElem_mem hk)) himage h.seven
      (by dsimp only [config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)
  have hv (j : Nat) : val F canonical names.q.WS ξ j=val F canonical names.q.WS σ j := by
    unfold val Problem18IMPFieldPresentation20261001.slice
    rw [hm1,hv1 names.q.WS (by dsimp only [config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)]
  have hL : Problem18ClaudeIMPLoaded20261001.Loaded F canonical names.q cn d rows ξ := by
    refine ⟨?_,?_,?_⟩
    · rw [hv1 names.q.N (by dsimp only [config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)]; exact h.raw.loaded.1
    · rw [hv1 cn.R (by dsimp only [config,Problem18P34Subfield20261003NConcreteFixedNames.config]; decide)]; exact h.raw.loaded.2.1
    · intro t ht j; rw [hv]; exact h.raw.loaded.2.2 t ht j
  have hs : inStart (boxSize n d) (boxSize n d)+5+boxSize n d*boxSize n d ≤ S :=
    (Nat.le_max_right _ _).trans ((local_le_envelope slotNeed n l d).trans h.reserve)
  have hstage : (rows.length*boxSize n d)*F.e ≤ (ξ.arrs Problem18P34Subfield20261003NRecursiveRebase.stageBank).length := by
    rw [(run_frame hr1).2.2.1,h.stage,←h.raw.memoryLength]
    have hi : rows.length*boxSize n d ≤ S := by
      have hh := h.rowFit
      unfold inStart Problem18ClaudeIMPPivot20261001.rowStart at hh; omega
    exact (Nat.mul_le_mul_right F.e hi).trans (Nat.le_add_left _ _ |>.trans h.raw.slots.fit)
  obtain ⟨τ,c,hc,hr2,hbanks,hm2,hi2,ho2⟩ :=
    Problem18P34Subfield20261003NRecursiveBankRebuild.run F n d rows.length S S B M (SolverSize.card K)
      rows σ ξ rfl hL h.raw.slots hS1 h.raw.zero h.rowFit (fun _=>h.rowFit)
      (by omega) (by omega) (fun k hk=>h.raw.words _ (List.getElem_mem hk))
      h.raw.count h.raw.memoryLength h.raw.cardinal h.cardinal h.seven himage hready hstage
      (by rw [(run_frame hr1).2.2.1]; exact h.rawMemory)
      (by rw [(run_frame hr1).2.2.1]; exact h.rawLayout) h.rowBound h.boxBound
  have hr : Run B (program F n d rows.length M) σ τ
      (12*M+27+Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n d rows.length M c) := by
    simpa only [program,h.raw.memoryLength] using hr1.seq hr2
  refine ⟨τ,c,hc,hr,⟨hbanks,h.reserve,h.words,?_,h.seven,h.cardinal,?_,h.descends⟩,
    (run_frame hr).2.2.1,hi2.trans hi1,ho2.trans ho1⟩
  · rw [(run_frame hr).2.2.1]; exact h.stage
  · simpa only [Env.InpBounded,hi2,hi1] using h.tape
end
end Mathproof.Problem18P34Subfield20261003Banks
end

-- Module 1378/1686: Mathproof.Meta.Problem18P34Subfield20261003Large
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Subfield20261003Large
open Problem18P34Subfield20261003Descent

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
open Problem18P34Subfield20261003Semantics
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]

theorem memory_uniform (F : FieldPresentation K) (n M M' l d : Nat) (answer : String) :
    Problem18P34Subfield20261003NP34ControlRun.program F n M answer l d=
      Problem18P34Subfield20261003NP34ControlRun.program F n M' answer l d := by
  induction l generalizing d with
  | zero=>rfl
  | succ l ih=>
    simp only [Problem18P34Subfield20261003NP34ControlRun.program,ih,
      Problem18P34Subfield20261003NRecursiveWorkspaceCertificate.step_memory_uniform F n d M M']
    rfl

theorem field_uniform {J : Type} [Field J] [Fintype J] [DecidableEq J]
    (F : FieldPresentation K) (G : FieldPresentation J) (n M l d : Nat) (answer : String) :
    Problem18P34Subfield20261003NP34ControlRun.program F n M answer l d=
      Problem18P34Subfield20261003NP34ControlRun.program G n M answer l d := by
  induction l generalizing d with
  | zero=>rfl
  | succ l ih=>simp only [Problem18P34Subfield20261003NP34ControlRun.program,ih,
      Problem18P34Subfield20261003NRecursiveCodeUniform.step F G]

variable (S : Subfield K) [Fintype S]

theorem value_eq_subfield (hQ : SolverSize.card K=Fintype.card S) (n l d : Nat)
    (rows : List (DenseInput n d S)) :
    Problem18P34Subfield20261003Value.value n l d (rows.map (fun v=>v.map S.subtype))=
      Problem18P34Control20261002Math.value n l d rows := by
  exact (Problem18P34Subfield20261003Value.value_map S.subtype hQ n l d rows).trans
    (Problem18P34Subfield20261003Value.value_standard (K:=S) rfl n l d rows)

/-- Full large-field recursive execution over the subfield, using the
ambient presentation and a field-independent physical IMP program. -/
theorem run_correct (F : FieldPresentation K) (n d Slots B M : Nat) (answer : String)
    (rows : List (DenseInput n d S)) (σ : Env)
    (hQ : SolverSize.card K=Fintype.card S)
    (h : Problem18P34Subfield20261003NRecursiveWorkspace.Loaded F n (n+1) d Slots B M
      (rows.map (fun v=>v.map S.subtype)) σ)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) S,ValidDenseInput d v p)
    (hq : Problem18P34Control20261002Certificate.threshold n d<Fintype.card S) :
    ∃τ,Run B (Problem18P34Subfield20261003NP34ControlRun.program F n 0 answer (n+1) d) σ τ
      (Problem18P34Subfield20261003NP34ControlRun.coefficient n (n+1) d*
        Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F M) ∧
      (τ.vars answer=1 ↔ ∃x:Fin n→S,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars answer ≤ 1 ∧ (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hflag,hlen,hi,ho⟩:=Problem18P34Subfield20261003NP34ControlRun.run_bounded F n (n+1) d Slots B M answer _ σ h
  refine ⟨τ,?_,?_,?_,hlen,hi,ho⟩
  · simpa only [memory_uniform F n M 0 (n+1) d answer] using hr
  · rw [←Problem18P34Control20261002Certificate.correct (AlgebraicClosure S) n d rows hv hq,hflag,value_eq_subfield S hQ]
    cases Problem18P34Control20261002Math.value n (n+1) d rows <;> simp
  · rw [hflag]; split <;> omega
end
end Mathproof.Problem18P34Subfield20261003Large
end

-- Module 1379/1686: Mathproof.Meta.Problem18P34Subfield20261003SmallMath
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003SmallMath
open MvPolynomial
open Problem18BoundedEncoding20260930 Problem18SpecializationSafeElimination20261001
open Problem18QuantifierElimination20261001 Problem18QuantifiedFormulaElimination20261001 Problem18ComponentParameters20261001
open Problem18FixedComponentTest20261001 Problem18MacaulayAlgorithm20260930
open Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
noncomputable section
variable {K L : Type} [Field K] [DecidableEq K] [Fintype K] [Field L]

def cv (n d : Nat) (r j : Fin (boxSize n d)) : Fin (boxSize n d*boxSize n d+n) :=
  Fin.castAdd n (finProdFinEquiv (r,j))
def xv (n d : Nat) (i : Fin n) : Fin (boxSize n d*boxSize n d+n) := i.natAdd _
def smallClause (n d q : Nat) : Clause (Fin (boxSize n d*boxSize n d+n)) Int :=
  ((List.finRange (boxSize n d)).map fun r=>(boxExpr n d (cv n d r) (xv n d),true)) ++
  ((List.finRange n).map fun i=>(PolyExpr.sub (powExpr (xv n d i) q) (.var (xv n d i)),true))

theorem holds_smallClause (n d q : Nat) (a : Fin (boxSize n d*boxSize n d)→L) (x : Fin n→L) :
    clauseHolds (Int.castRingHom L) (Fin.append a x) (smallClause n d q) ↔
      (∀r,denseEval x (fun j=>a (finProdFinEquiv (r,j)))=0) ∧ (∀i,x i^q=x i) := by
  simp only [smallClause,clauseHolds,List.mem_append,or_imp,forall_and,List.forall_mem_map,
    List.mem_finRange,forall_true_left,literalHolds,ite_true]
  simp only [interpret_boxExpr,cv,xv,Function.comp_def,Fin.append_left,Fin.append_right,
    PolyExpr.sub,PolyExpr.neg,interpret,interpret_powExpr,map_neg,map_one,neg_mul,one_mul,
    ←sub_eq_add_neg,sub_eq_zero]

theorem rowData_zero_iff (n d : Nat) (rows : List (DenseInput n d K)) (x : Fin n→K) :
    (∀r,denseEval x (rowData n d rows r)=0) ↔ ∀v∈rows,denseEval x (read v)=0 := by
  rw [←compress_linear_zeros rows (denseEval x)]
  constructor
  · intro h v hv
    obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hv
    have hl: (compress rows).1.length ≤ boxSize n d:=compress_length rows
    simpa only [rowData_of_lt n d rows ⟨i,hi.trans_le hl⟩ hi] using h ⟨i,hi.trans_le hl⟩
  · intro h r
    by_cases hr:r.val<(compress rows).1.length
    · rw [rowData_of_lt n d rows r hr]
      exact h _ (List.getElem_mem hr)
    · rw [rowData_of_ge n d rows r hr,map_zero]

theorem finite_frobenius (q : Nat) (hq : 1<q) : Set.Finite {x:L | x^q=x} := by
  have hp : (Polynomial.X^q-Polynomial.X : Polynomial L)≠0:=FiniteField.X_pow_card_sub_X_ne_zero hq
  simpa only [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero] using Polynomial.finite_setOfPred_isRoot hp

theorem finite_points (n q : Nat) (hq : 1<q) : Set.Finite {x:Fin n→L | ∀i,x i^q=x i} := by
  let S:Set L:={x | x^q=x}
  have hS:S.Finite:=finite_frobenius q hq
  letI:Finite S:=hS.to_subtype
  have hr : Set.Finite (Set.range (fun x:Fin n→S => fun i=>(x i).val)) := Set.finite_range _
  exact hr.subset (fun x hx => ⟨fun i=>⟨x i,hx i⟩,rfl⟩)

theorem finite_clause_points (n d q : Nat) (hq : 1<q)
    (a : Fin (boxSize n d*boxSize n d)→L) :
    Set.Finite {x:Fin n→L | clauseHolds (Int.castRingHom L) (Fin.append a x) (smallClause n d q)} :=
  (finite_points n q hq).subset (fun x hx=>(holds_smallClause n d q a x).mp hx |>.2)

/-- A finite clause locus gives a finite closed equation-system locus; the inverse
variable is uniquely determined, so no quantifier-elimination premise is needed. -/
theorem clause_locus_finite_direct [Algebra K L] {c0 m : Nat}
    (c : Clause (Fin (c0+m)) Int) (a : Fin c0→K)
    (hfin : Set.Finite {u:Fin m→L | clauseHolds (Int.castRingHom L)
      (Fin.append (fun i=>algebraMap K L (a i)) u) c}) :
    (zeroLocus L (generatedIdeal ((clausePolys c a).toFinset : Set (MvPolynomial (Fin (m+1)) K)))).Finite := by
  classical
  let aL:Fin c0→L:=fun i=>algebraMap K L (a i)
  refine (hfin.image fun u=>Fin.snoc u (interpret (Int.castRingHom L) (Fin.append aL u)
    (exprProduct (nonzeroExpressions c)))⁻¹).subset ?_
  intro z hz
  rw [mem_zeroLocus_iff] at hz
  have hs:∀p∈sysExprs c,interpret (Int.castRingHom L) (Sum.elim aL z) p=0 := by
    intro p hp
    rw [←aeval_clausePoly]
    apply hz
    apply Ideal.subset_span
    simp only [Finset.mem_coe,List.mem_toFinset,clausePolys,List.mem_map]
    exact ⟨p,hp,rfl⟩
  obtain ⟨hc,hp⟩:=(sysExprs_zero_iff c aL z).mp hs
  refine ⟨Fin.init z,hc,?_⟩
  dsimp only
  rw [←eq_inv_of_mul_eq_one_left hp]
  exact Fin.snoc_init_self z

theorem smallClause_correct (n d : Nat) (rows : List (DenseInput n d K)) :
    (Problem18FixedComponentTest20261001.clauseRun (smallClause n d (Fintype.card K))
      (flatData (rowData n d rows))).1=true ↔
      ∃x:Fin n→K,∀v∈rows,denseEval x (read v)=0 := by
  rw [clauseRun_correct (L:=AlgebraicClosure K) _ _
    (clause_locus_finite_direct _ _ (finite_clause_points n d (Fintype.card K) (Fintype.one_lt_card) _))]
  refine exists_congr fun x=>?_
  rw [holds_smallClause]
  have hf: (fun r j=>flatData (rowData n d rows) (finProdFinEquiv (r,j)))=rowData n d rows := by funext r j; simp [flatData]
  have hr (r) : (fun j=>flatData (rowData n d rows) (finProdFinEquiv (r,j)))=rowData n d rows r := congrFun hf r
  simp only [hr,FiniteField.pow_card,implies_true,and_true,rowData_zero_iff]
end
end Mathproof.Problem18P34Subfield20261003SmallMath
end

-- Module 1380/1686: Mathproof.Meta.Problem18P34Subfield20261003Small
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003Small
open Problem18P34Subfield20261003Descent

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18MacaulayAlgorithm20260930 Problem18FixedComponentTest20261001
open Problem18P34Subfield20261003Semantics (SolverSize)
open Problem18P34Subfield20261003SmallMath
open Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18P34Subfield20261003NRecursiveBankRebuild
open Problem18P34Subfield20261003NConcreteClauseAutoPoint
open Problem18P34Subfield20261003NConcreteClauseDecision
open Problem18ConcreteLayoutBank20261002
open Problem18FiniteParameterDecision20261001 Problem18ClaudeIMPClauseLoad20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]

def program (n d q : Nat) : Com :=
  let P:=config n 0
  Problem18P34Subfield20261003NConcretePreparedClause.program (smallClause n d q)
    (depth (smallClause n d q)) P.memoryBank P.layoutBank P.idx P.count

def slotNeed (n d q : Nat) : Nat := size (smallClause n d q) (depth (smallClause n d q))
def wordNeed (n d q : Nat) : Nat := Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed (smallClause n d q)
def cost (F : FieldPresentation K) (n d q M : Nat) : Nat :=
  28+12*M+Problem18P34Subfield20261003NConcreteClauseDecision.cost F (smallClause n d q) (depth (smallClause n d q))

theorem run (F : FieldPresentation K) (n l d q S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F n l d S B M rows σ)
    (hs : slotNeed n d q ≤ S) (hw : wordNeed n d q < B) :
    ∃τ,Run B (program n d q) σ τ (cost F n d q M) ∧
      (τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z=1 ↔
        (Problem18P34Subfield20261003Semantics.clauseRun (smallClause n d q) (flatData (rowData n d rows))).1=true) ∧
      τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρr,ρ,hr,hc,hrr,hrc⟩:=h.banks
  have ht:ρ.InpBounded B:=by simpa only [Env.InpBounded,hrc.input] using h.tape
  have href:=reference F n l d S B M rows ρ hc h.slots h.words h.seven h.cardinal ht h.descends
  have hP:=config_valid n M
  have hwords: words (smallClause n d q)<B := by
    have he:=Nat.le_max_right
      (Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
        ((sysExprs (smallClause n d q)).flatMap fun p=>
          (Problem18ClaudeIMPClauseLoad20261001.rowExprs p (clauseDeg (smallClause n d q))).map
            Problem18ClaudePolyExprCom20261001.constBound))
      (words (smallClause n d q)+Problem18ClaudeIMPMacaulay20261001.lenM (n+1)
        (Problem18ConcretePointStep20261002.E (n+1) (pointDegree (smallClause n d q))))
    change max _ _ < B at hw
    omega
  obtain ⟨τ,hrun,ha,hbit,hbase,hmem,hlay,hlen,hi,ho⟩:=
    Problem18P34Subfield20261003NConcretePreparedClause.run F (smallClause n d q)
      (depth (smallClause n d q)) B (flatData (rowData n d rows))
      (config n M).memoryBank (config n M).layoutBank (config n M).idx (config n M).count ρ σ
      (Problem18ConcreteSlotTransport20261002.Slots.prefix hc.slots hs)
      hrc.base hrc.memory href.memory_words hrc.layout hrc.memLength href.count
      hP.memory_name hP.memory_scratch hP.layout_name hP.layout_scratch
      hP.idx_count hP.idx_protected hP.count_fresh h.seven href.image_bound
      hc.zero hc.cardinal h.cardinal (expression_bounds _ B hw) hc.data hwords ht hrc.input
  refine ⟨τ,?_,ha,hbit,hi.trans hrc.input.symm,ho⟩
  have hm:(σ.arrs (config n M).memoryBank).length=M:=by rw [hrc.memory,hc.memoryLength]
  have hm':(σ.arrs "P34.fixed.memory.bank").length=M := by
    simpa only [config,Problem18P34Subfield20261003NConcreteFixedNames.config] using hm
  have hr:Run B (program n d q) σ τ
      (22+(12*M+6+Problem18P34Subfield20261003NConcreteClauseDecision.cost F (smallClause n d q) (depth (smallClause n d q)))) := by
    simpa only [program,config,Problem18P34Subfield20261003NConcreteFixedNames.config,hm'] using hrun
  exact hr.mono (by unfold cost; omega)

variable (U : Subfield K) [Fintype U]
theorem mapped_correct (hQ : SolverSize.card K=Fintype.card U) (n d : Nat)
    (rows : List (DenseInput n d U)) :
    (Problem18P34Subfield20261003Semantics.clauseRun (smallClause n d (Fintype.card U))
      (flatData (rowData n d (rows.map (fun v=>v.map U.subtype))))).1=true ↔
      ∃x:Fin n→U,∀v∈rows,Problem18PolynomialCompression20261001.denseEval x
        (Problem18ArrayElimination20260929.read v)=0 := by
  have he : flatData (rowData n d (rows.map (fun v=>v.map U.subtype)))=
      fun i=>U.subtype (flatData (rowData n d rows) i) := by
    rw [Problem18P34Subfield20261003Expressions.rowData_map]
    rfl
  rw [he,Problem18P34Subfield20261003Semantics.clauseRun_map U.subtype hQ,
    Problem18P34Subfield20261003Semantics.clauseRun_standard (K:=U) rfl]
  exact smallClause_correct n d rows
end
end Mathproof.Problem18P34Subfield20261003Small
end

-- Module 1381/1686: Mathproof.Meta.Problem18P34Subfield20261003SmallBounds
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Subfield20261003SmallBounds
open Problem18P34Subfield20261003Descent

open Problem18AllFormatRoot20260930 Problem18P34Subfield20261003Semantics
open Problem18P34Subfield20261003SmallMath
open Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18P34Subfield20261003NRecursiveWorkspaceCost
open Problem18IMPConcreteEliminationBounds20261001
open Problem18P34Control20261002Certificate (threshold)
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]
def coefficient (n d q : Nat) : Nat := 40+
  Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient (smallClause n d q)
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth (smallClause n d q))
def slots (n d : Nat) : Nat := maxList ((List.range (threshold n d+1)).map (Problem18P34Subfield20261003Small.slotNeed n d))
def words (n d : Nat) : Nat := maxList ((List.range (threshold n d+1)).map (Problem18P34Subfield20261003Small.wordNeed n d))
def maxCoefficient (n d : Nat) : Nat := maxList ((List.range (threshold n d+1)).map (coefficient n d))
theorem slot_le (n d q : Nat) (hq : q ≤ threshold n d) : Problem18P34Subfield20261003Small.slotNeed n d q ≤ slots n d :=
  le_maxList_of_mem (by exact List.mem_map_of_mem (List.mem_range.mpr (by omega)))
theorem word_le (n d q : Nat) (hq : q ≤ threshold n d) : Problem18P34Subfield20261003Small.wordNeed n d q ≤ words n d :=
  le_maxList_of_mem (by exact List.mem_map_of_mem (List.mem_range.mpr (by omega)))
theorem coefficient_le (n d q : Nat) (hq : q ≤ threshold n d) : coefficient n d q ≤ maxCoefficient n d :=
  le_maxList_of_mem (by exact List.mem_map_of_mem (List.mem_range.mpr (by omega)))
theorem cost_bound (F : FieldPresentation K) (n d q M : Nat) :
    Problem18P34Subfield20261003Small.cost F n d q M ≤ coefficient n d q*scale F M := by
  have hc:=Problem18P34Subfield20261003NConcreteClausePolynomial.cost_bound F (smallClause n d q)
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth (smallClause n d q))
  have hh:macroBudget F*((SolverSize.card K).size+1) ≤ scale F M:=by unfold scale; omega
  have hc':=Nat.mul_le_mul_left (Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient
    (smallClause n d q) (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth (smallClause n d q))) hh
  obtain ⟨h1,hM,he,hm⟩:=scale_bounds F M
  unfold Problem18P34Subfield20261003Small.cost coefficient
  nlinarith
end
end Mathproof.Problem18P34Subfield20261003SmallBounds
end

-- Module 1382/1686: Mathproof.Meta.Problem18P34Subfield20261003Raw
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003Raw
open Problem18P34Subfield20261003Descent

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Banks
open Problem18P34Subfield20261003NRecursiveWorkspaceCost
open Problem18P34Subfield20261003NRecursiveBankRebuild
open Problem18P34Control20261002Certificate (threshold)
open Problem18ComponentParameters20261001 Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]
def answer : String := "P34.answer"
def large (F : FieldPresentation K) (n d R : Nat) : Com :=
  .seq (Problem18P34Subfield20261003Banks.program F n d R 0)
    (Problem18P34Subfield20261003NP34ControlRun.program F n 0 answer (n+1) d)
def small (F : FieldPresentation K) (n d R q : Nat) : Com :=
  .seq (Problem18P34Subfield20261003Banks.program F n d R 0)
    (.seq (Problem18P34Subfield20261003Small.program n d q)
      (.assign answer (.var Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z)))
def initCoefficient (n d : Nat) : Nat := 39+rebuildCoefficient n d (boxSize n d) (boxSize n d)
def largeCoefficient (n d : Nat) : Nat := initCoefficient n d+Problem18P34Subfield20261003NP34ControlRun.coefficient n (n+1) d
def smallCoefficient (n d : Nat) : Nat := initCoefficient n d+Problem18P34Subfield20261003SmallBounds.maxCoefficient n d+2

theorem rebuildCoefficient_mono (n d R R' c c' : Nat) (hR:R ≤ R') (hc:c ≤ c') :
    rebuildCoefficient n d R c ≤ rebuildCoefficient n d R' c' := by
  unfold rebuildCoefficient loaderCoefficient
  gcongr

variable (U : Subfield K) [Fintype U]
theorem large_run (F : FieldPresentation K) (n d S B M : Nat)
    (rows : List (DenseInput n d U)) (σ : Env) (hQ : SolverSize.card K=Fintype.card U)
    (h : RawInput F n (n+1) d S B M (rows.map (fun v=>v.map U.subtype)) σ)
    (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) U,ValidDenseInput d v p)
    (hq : threshold n d<Fintype.card U) :
    ∃τ,Run B (large F n d rows.length) σ τ (largeCoefficient n d*scale F M) ∧
      (τ.vars answer=1 ↔ ∃x:Fin n→U,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars answer ≤ 1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,c,hc,hr1,hξ,hlen,hi1,ho1⟩:=Problem18P34Subfield20261003Banks.run F n (n+1) d S B M _ σ h
  obtain ⟨τ,hr2,ha,hb,hlen2,hi2,ho2⟩:=Problem18P34Subfield20261003Large.run_correct U F n d S B M answer rows ξ hQ hξ hv hq
  have hh:=rebuild_bound F n d rows.length M c
  have hm:=Nat.mul_le_mul_right (scale F M)
    (rebuildCoefficient_mono n d rows.length (boxSize n d) c (boxSize n d) hrows hc)
  obtain ⟨h1,hM,he,hw⟩:=scale_bounds F M
  have hr1':Run B (Problem18P34Subfield20261003Banks.program F n d rows.length 0) σ ξ
      (12*M+27+Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n d rows.length M c) := by
    have hp:Problem18P34Subfield20261003Banks.program F n d rows.length M=
        Problem18P34Subfield20261003Banks.program F n d rows.length 0:=by rfl
    simpa only [List.length_map,hp] using hr1
  refine ⟨τ,(hr1'.seq hr2).mono ?_,ha,hb,hi2.trans hi1,ho2.trans ho1⟩
  unfold largeCoefficient initCoefficient
  nlinarith

theorem small_run (F : FieldPresentation K) (n d S B M : Nat)
    (rows : List (DenseInput n d U)) (σ : Env) (hQ : SolverSize.card K=Fintype.card U)
    (h : RawInput F n (n+1) d S B M (rows.map (fun v=>v.map U.subtype)) σ)
    (hrows : rows.length ≤ boxSize n d)
    (hq : Fintype.card U ≤ threshold n d)
    (hslots : Problem18P34Subfield20261003SmallBounds.slots n d ≤ S)
    (hwords : Problem18P34Subfield20261003SmallBounds.words n d < B) :
    ∃τ,Run B (small F n d rows.length (Fintype.card U)) σ τ (smallCoefficient n d*scale F M) ∧
      (τ.vars answer=1 ↔ ∃x:Fin n→U,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars answer ≤ 1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,c,hc,hr1,hξ,hlen,hi1,ho1⟩:=Problem18P34Subfield20261003Banks.run F n (n+1) d S B M _ σ h
  obtain ⟨τ,hr2,ha,hb,hi2,ho2⟩:=Problem18P34Subfield20261003Small.run F n (n+1) d (Fintype.card U) S B M _ ξ hξ
    ((Problem18P34Subfield20261003SmallBounds.slot_le n d _ hq).trans hslots)
    ((Problem18P34Subfield20261003SmallBounds.word_le n d _ hq).trans_lt hwords)
  have ha':τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z=1 ↔ ∃x:Fin n→U,∀v∈rows,denseEval x (read v)=0:=ha.trans (Problem18P34Subfield20261003Small.mapped_correct U hQ n d rows)
  have hh:=rebuild_bound F n d rows.length M c
  have hm:=Nat.mul_le_mul_right (scale F M)
    (rebuildCoefficient_mono n d rows.length (boxSize n d) c (boxSize n d) hrows hc)
  have hs:Problem18P34Subfield20261003Small.cost F n d (Fintype.card U) M ≤ Problem18P34Subfield20261003SmallBounds.maxCoefficient n d*scale F M:=
    (Problem18P34Subfield20261003SmallBounds.cost_bound F n d _ M).trans
      (Nat.mul_le_mul_right _ (Problem18P34Subfield20261003SmallBounds.coefficient_le n d _ hq))
  obtain ⟨h1,hM,he,hw⟩:=scale_bounds F M
  have hr1':Run B (Problem18P34Subfield20261003Banks.program F n d rows.length 0) σ ξ
      (12*M+27+Problem18P34Subfield20261003NRecursiveBankRebuild.cost F n d rows.length M c) := by
    have hp:Problem18P34Subfield20261003Banks.program F n d rows.length M=
        Problem18P34Subfield20261003Banks.program F n d rows.length 0:=by rfl
    simpa only [List.length_map,hp] using hr1
  have hzB:τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z<B:=by have hh:=h.seven; omega
  have hw:=Run.assign (x:=answer) (evalB_var hzB)
  refine ⟨_,(hr1'.seq (hr2.seq hw)).mono ?_,?_,?_,hi2.trans hi1,ho2.trans ho1⟩
  · unfold smallCoefficient initCoefficient
    simp only [Expr.size]
    nlinarith
  · simpa [vars_setVar] using ha'
  · simpa [vars_setVar] using hb

end
end Mathproof.Problem18P34Subfield20261003Raw
end

-- Module 1383/1686: Mathproof.Meta.Problem18P34Subfield20261003All
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003All
open Problem18P34Subfield20261003Descent

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Banks
open Problem18P34Subfield20261003NRecursiveWorkspaceCost
open Problem18P34Subfield20261003Raw
open Problem18P34Control20261002Certificate (threshold)
open Problem18ComponentParameters20261001 Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
open Problem18ConcreteSolverNames20261002 Problem18P34Subfield20261003NConcreteFixedDataLoader
open Problem18CFirstChildAssembly20261002 (dispatch)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]
def smallChoices (F : FieldPresentation K) (n d R : Nat) : List Com :=
  (List.range (threshold n d+1)).map (small F n d R)
def branch (F : FieldPresentation K) (n d R : Nat) : Com :=
  .ite (.lt (.lit (threshold n d)) (.var names.qr)) (large F n d R)
    (dispatch (smallChoices F n d R) 0 (.var names.qr))
def choices (F : FieldPresentation K) (n d : Nat) : List Com :=
  (List.range (boxSize n d+1)).map (branch F n d)
def program (F : FieldPresentation K) (n d : Nat) : Com :=
  .seq (dispatch (choices F n d) 0 (.var cn.R)) (.write (.var answer))
def branchCoefficient (n d : Nat) : Nat :=
  4+4*(threshold n d+1)+largeCoefficient n d+smallCoefficient n d
def coefficient (n d : Nat) : Nat := 4*(boxSize n d+1)+branchCoefficient n d+2

variable (U : Subfield K) [Fintype U]
theorem branch_run (F : FieldPresentation K) (n d S B M : Nat)
    (rows : List (DenseInput n d U)) (σ : Env) (hQ : SolverSize.card K=Fintype.card U)
    (h : RawInput F n (n+1) d S B M (rows.map (fun v=>v.map U.subtype)) σ)
    (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) U,ValidDenseInput d v p)
    (hslots : Problem18P34Subfield20261003SmallBounds.slots n d ≤ S)
    (hwords : Problem18P34Subfield20261003SmallBounds.words n d < B)
    (hth : threshold n d+1<B) :
    ∃τ,Run B (branch F n d rows.length) σ τ (branchCoefficient n d*scale F M) ∧
      (τ.vars answer=1 ↔ ∃x:Fin n→U,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars answer ≤ 1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have he:(Cond.lt (.lit (threshold n d)) (.var names.qr)).evalB B σ=some (decide (threshold n d<Fintype.card U)) := by
    rw [evalB_condLt (evalB_lit (by omega)) (evalB_var (h.raw.cardinal ▸ h.cardinal)),h.raw.cardinal,hQ]
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  by_cases hq:threshold n d<Fintype.card U
  · obtain ⟨τ,hr,ha,hb,hi,ho⟩:=large_run U F n d S B M rows σ hQ h hrows hv hq
    refine ⟨τ,(Run.ite_true (d:=dispatch (smallChoices F n d rows.length) 0 (.var names.qr))
      (by simpa [hq] using he) hr).mono ?_,ha,hb,hi,ho⟩
    simp only [Cond.size,Expr.size]
    unfold branchCoefficient
    nlinarith
  · obtain ⟨τ,hr,ha,hb,hi,ho⟩:=small_run U F n d S B M rows σ hQ h hrows (by omega) hslots hwords
    have hget:(smallChoices F n d rows.length)[Fintype.card U]?=some (small F n d rows.length (Fintype.card U)) := by
      simp [smallChoices,List.getElem?_range,show Fintype.card U<threshold n d+1 by omega]
    have hqvar:(Expr.var names.qr).evalB B σ=some (0+Fintype.card U) := by
      simpa only [h.raw.cardinal,hQ,Nat.zero_add] using evalB_var (B:=B) (σ:=σ) (x:=names.qr) (h.raw.cardinal ▸ h.cardinal)
    have hd:=Problem18ConcreteStaticDispatch20261002.run B (smallChoices F n d rows.length) 0 (Fintype.card U)
      (.var names.qr) _ σ τ _ hqvar (by simpa [smallChoices] using hth) hget hr
    refine ⟨τ,(Run.ite_false (c:=large F n d rows.length) (by simpa [hq] using he) hd).mono ?_,ha,hb,hi,ho⟩
    simp only [Cond.size,Expr.size,smallChoices,List.length_map,List.length_range]
    unfold branchCoefficient
    nlinarith

/-- Complete all-field-size subfield feasibility in ambient coordinates. Both
branches execute literal fixed code, including bank construction and output. -/
theorem run (F : FieldPresentation K) (n d S B M : Nat)
    (rows : List (DenseInput n d U)) (σ : Env) (hQ : SolverSize.card K=Fintype.card U)
    (h : RawInput F n (n+1) d S B M (rows.map (fun v=>v.map U.subtype)) σ)
    (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) U,ValidDenseInput d v p)
    (hslots : Problem18P34Subfield20261003SmallBounds.slots n d ≤ S)
    (hwords : Problem18P34Subfield20261003SmallBounds.words n d < B)
    (hth : threshold n d+1<B) (hbox : boxSize n d+1<B) (hout : σ.out=[]) :
    ∃τ,Run B (program F n d) σ τ (coefficient n d*scale F M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (∃x:Fin n→U,∀v∈rows,denseEval x (read v)=0))) := by
  obtain ⟨ξ,hr,ha,hb,hi,ho⟩:=branch_run U F n d S B M rows σ hQ h hrows hv hslots hwords hth
  have hget:(choices F n d)[rows.length]?=some (branch F n d rows.length) := by
    simp [choices,List.getElem?_range,show rows.length<boxSize n d+1 by omega]
  have hrow:(Expr.var cn.R).evalB B σ=some (0+rows.length) := by
    have hlen:σ.vars cn.R=rows.length:=by simpa only [List.length_map] using h.raw.loaded.2.1
    have hB:σ.vars cn.R<B:=by rw [hlen]; simpa only [List.length_map] using h.rowBound
    simpa only [hlen,Nat.zero_add] using evalB_var (B:=B) (σ:=σ) (x:=cn.R) hB
  have hd:=Problem18ConcreteStaticDispatch20261002.run B (choices F n d) 0 rows.length
    (.var cn.R) _ σ ξ _ hrow (by simpa [choices] using hbox) hget hr
  have hab:ξ.vars answer<B:=by have hh:=h.seven; omega
  have hw:=Run.write (σ:=ξ) (evalB_var hab)
  refine ⟨_,(hd.seq hw).mono ?_,?_⟩
  · have h1:1 ≤ scale F M := (scale_bounds F M).1
    simp only [Expr.size,choices,List.length_map,List.length_range]
    unfold coefficient
    nlinarith
  · simp only [ho,hout,List.nil_append]
    by_cases hf:∃x:Fin n→U,∀v∈rows,denseEval x (read v)=0
    · have hbit:ξ.vars answer=1:=ha.mpr hf
      simp [hf,hbit,Problem18RAMAnswerCodec20261001.answerWords]
    · have hbit:ξ.vars answer=0:=by have hn:ξ.vars answer≠1:=fun h=>hf (ha.mp h); omega
      simp [hf,hbit,Problem18RAMAnswerCodec20261001.answerWords]
end
end Mathproof.Problem18P34Subfield20261003All
end

-- Module 1384/1686: Mathproof.Meta.Problem18P34Frontend20261003SubfieldSolve
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34Frontend20261003SubfieldSolve
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoad20261001 Problem18P34Subfield20261003NConcreteFixedDataLoader
open Problem18ComponentParameters20261001 Problem18BoundedEncoding20260930
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Load
open Problem18RecursiveMemoryWords20261002 Problem18P34Subfield20261003NRecursiveBankRebuild
open Problem18P34Subfield20261003NConcreteDescendantBudget Problem18P34Subfield20261003NRecursiveWorkspace
open Problem18P34Subfield20261003Banks Problem18P34Subfield20261003NRecursiveWorkspaceCost
open Problem18ClaudePolyExprCom20261001 Problem18ClaudeIMPClauseLoad20261001
open Problem18IMPConcreteEliminationBounds20261001
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K] {p n : Nat}

/-- Concrete allocation/register invariant before coefficient materialization.
Every field is a check on the physical environment or a numerical bound. -/
structure Storage (F : FieldPresentation K) (n d S B M : Nat) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS S B σ
  zero : val F canonical names.q.WS σ 0=0
  count : σ.vars (config n M).count=M
  memoryLength : (σ.arrs canonical.mem).length=M
  cardinal : σ.vars names.qr=SolverSize.card K
  words : Words B canonical.mem σ
  reserve : envelope slotNeed n (n+1) d ≤ S
  wordBound : envelope wordNeed n (n+1) d < B
  memory : (σ.arrs (config n M).memoryBank).length=M
  layout : (σ.arrs (config n M).layoutBank).length=7
  rawMemory : (σ.arrs (rawConfig n M).memoryBank).length=M
  rawLayout : (σ.arrs (rawConfig n M).layoutBank).length=7
  stage : (σ.arrs Problem18P34Subfield20261003NRecursiveRebase.stageBank).length=M
  seven : 7<B
  cardBound : SolverSize.card K<B
  tape : σ.InpBounded B

def program (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) (x t : Nat) : Com :=
  .seq (Problem18P34Frontend20261003Load.program F ps x t)
    (Problem18P34Subfield20261003All.program F n (degree ps))

theorem run (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int))
    (x t D S B M : Nat) (z : Fin p→base K) (σ : Env) (hQ : SolverSize.card K=Fintype.card (base K))
    (h : Storage F n (degree ps) S B M σ) (hnpos : 0<n)
    (hN : boxSize n (degree ps)<B) (hR : ps.length<B)
    (hx : x+p ≤ S) (hfit : inStart (boxSize n (degree ps)) ps.length ≤ S)
    (ht : t+D ≤ S) (hxB : x<B) (htB : t<B) (htpos : 0<t)
    (hxt : ∀i<p,∀j<D,x+i≠t+j)
    (hxo : ∀i<p,∀j<ps.length*boxSize n (degree ps),x+i≠inStart (boxSize n (degree ps)) 0+j)
    (hto : ∀i<D,∀j<ps.length*boxSize n (degree ps),t+i≠inStart (boxSize n (degree ps)) 0+j)
    (hb : ∀r∈ps,∀e∈rowExprs r (degree ps),polyDepth e ≤ D ∧ constBound e<B)
    (hdata : ∀i,val F canonical names.q.WS σ (x+i.val)=((z i):K))
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots n (degree ps) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words n (degree ps)<B)
    (hth : Problem18P34Control20261002Certificate.threshold n (degree ps)+1<B)
    (hbox : boxSize n (degree ps)+1<B)
    (hout : σ.out=[]) :
    ∃τ,Run B (program F ps x t) σ τ
      (Problem18P34Frontend20261003Load.coefficient ps x t*macroBudget F+
        Problem18P34Subfield20261003All.coefficient n (degree ps)*
          Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18P34Control20261002Output.feasible n (degree ps) (rows ps z)))) := by
  classical
  obtain ⟨ξ,hr,hS,hL,hz,hv,ha,hi,ho⟩:=Problem18P34Frontend20261003Load.run F ps x t D S B (fun i=>(z i:K)) σ
    h.slots h.zero hN hR hx hfit ht hxB htB htpos hxt hxo hto hb hdata
  have hrowsmap : rows ps (fun i=>(z i:K))=(rows ps z).map (fun v=>v.map (base K).subtype) :=
    Problem18P34Frontend20261003DenseMap.rows_map (base K).subtype ps z
  rw [hrowsmap] at hL
  have raw : RawInput F n (n+1) (degree ps) S B M ((rows ps z).map (fun v=>v.map (base K).subtype)) ξ := by
    refine ⟨⟨hS,hL,hz,?_,?_,?_,run_words hr canonical.mem h.words⟩,?_,?_,hN,
      h.reserve,h.wordBound,?_,?_,?_,?_,?_,h.seven,h.cardBound,?_,?_⟩
    · rw [hv (config n M).count (by dsimp [config,Problem18P34Subfield20261003NConcreteFixedNames.config];decide)
        (by dsimp [config,Problem18P34Subfield20261003NConcreteFixedNames.config];decide)
        (by dsimp [config,Problem18P34Subfield20261003NConcreteFixedNames.config];decide)
        (by dsimp [config,Problem18P34Subfield20261003NConcreteFixedNames.config];decide)]
      exact h.count
    · rw [ha];exact h.memoryLength
    · rw [hv names.qr (by decide) (by decide) (by decide) (by decide)];exact h.cardinal
    · simpa [rows] using hfit
    · simpa [rows] using hR
    · rw [ha];exact h.memory
    · rw [ha];exact h.layout
    · rw [ha];exact h.rawMemory
    · rw [ha];exact h.rawLayout
    · rw [ha];exact h.stage
    · simpa [Env.InpBounded,hi] using h.tape
    · exact ⟨hQ,rows ps z,rfl⟩
  obtain ⟨τ,hr2,ho2⟩:=Problem18P34Subfield20261003All.run (base K) F n (degree ps) S B M
    (rows ps z) ξ hQ raw (by simpa [rows] using rows_bound ps hnpos) (rows_valid ps z)
    hsmallS hsmallB hth hbox (ho.trans hout)
  refine ⟨τ,hr.seq hr2,?_⟩
  rw [ho2]
  congr 2
  simp only [decide_eq_decide,Problem18P34Control20261002Output.feasible]

end
end Mathproof.Problem18P34Frontend20261003SubfieldSolve
end

-- Module 1385/1686: Mathproof.Meta.Problem18P34Subfield20261003Storage
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003Storage
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSolverNames20261002 Problem18RecursiveMemoryWords20261002
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18P34Subfield20261003NRecursiveBankRebuild
open Problem18P34Subfield20261003NRecursiveWorkspace Problem18P34Subfield20261003NConcreteDescendantBudget
open Problem18P34Frontend20261003SubfieldSolve (Storage)
noncomputable section

def capacity (C a b c : Nat) : Nat := C*(a+b+c+1)^2
def count : String := "P34.fixed.memory.count"
def sumExpr : Expr := .add (.add (.add (.var "a") (.var "b")) (.var "c")) (.lit 1)
def capacityExpr (C : Nat) : Expr := .mul (.lit C) (.mul sumExpr sumExpr)
def memoryExpr (C : Nat) : Expr := .add (.add (.var canonical.e) (.lit 1))
  (.mul (capacityExpr C) (.var canonical.e))
def program (C : Nat) : Com := .seq (.assign count (memoryExpr C)) (.assign names.qr (.var "q"))
def finish (σ : Env) (M q : Nat) : Env := (σ.setVar count M).setVar names.qr q

theorem capacity_eval (C a b c B : Nat) (σ : Env) (hC : 0<C)
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c)
    (hS : capacity C a b c<B) : (capacityExpr C).evalB B σ=some (capacity C a b c) := by
  have ht:1 ≤ a+b+c+1:=by omega
  have ht2:a+b+c+1 ≤ (a+b+c+1)^2:=by simpa only [pow_two] using Nat.le_mul_of_pos_right (a+b+c+1) (by omega : 0<a+b+c+1)
  have hs2:(a+b+c+1)^2 ≤ capacity C a b c:=Nat.le_mul_of_pos_left _ hC
  have hCB:C<B:=(Nat.le_mul_of_pos_right C (by positivity : 0<(a+b+c+1)^2)).trans_lt hS
  have ea:(Expr.var "a").evalB B σ=some a:=by simpa only [ha] using evalB_var (B:=B) (σ:=σ) (x:="a") (by omega)
  have eb:(Expr.var "b").evalB B σ=some b:=by simpa only [hb] using evalB_var (B:=B) (σ:=σ) (x:="b") (by omega)
  have ec:(Expr.var "c").evalB B σ=some c:=by simpa only [hc] using evalB_var (B:=B) (σ:=σ) (x:="c") (by omega)
  have es:sumExpr.evalB B σ=some (a+b+c+1):=
    evalB_bin (op:=.add) (evalB_bin (op:=.add) (evalB_bin (op:=.add) ea eb (by dsimp only [Bop.apply]; omega)) ec (by dsimp only [Bop.apply]; omega))
      (evalB_lit (by omega)) (by dsimp only [Bop.apply]; omega)
  have esq:=evalB_bin (op:=.mul) es es (by simpa only [Bop.apply,pow_two] using hs2.trans_lt hS)
  have hprod:C*((a+b+c+1)*(a+b+c+1))<B:=by simpa only [capacity,pow_two] using hS
  simpa only [capacityExpr,capacity,pow_two,Bop.apply] using evalB_bin (op:=.mul) (evalB_lit hCB) esq hprod

theorem run (C a b c e q B : Nat) (σ : Env) (hC:0<C)
    (ha:σ.vars "a"=a) (hb:σ.vars "b"=b) (hc:σ.vars "c"=c)
    (he:σ.vars canonical.e=e) (hq:σ.vars "q"=q) (hepos:0<e)
    (hM:e+1+capacity C a b c*e<B) (hqB:q<B) :
    Run B (program C) σ (finish σ (e+1+capacity C a b c*e) q) (3+(memoryExpr C).size) := by
  have hS:capacity C a b c<B:=by have hh:=Nat.le_mul_of_pos_right (capacity C a b c) hepos; omega
  have ee:(Expr.var canonical.e).evalB B σ=some e:=by
    simpa only [he] using evalB_var (B:=B) (σ:=σ) (x:=canonical.e) (by omega)
  have es:=capacity_eval C a b c B σ hC ha hb hc hS
  have ev:(memoryExpr C).evalB B σ=some (e+1+capacity C a b c*e):=
    evalB_bin (op:=.add) (evalB_bin (op:=.add) ee (evalB_lit (by omega)) (by dsimp only [Bop.apply]; omega))
      (evalB_bin (op:=.mul) es ee (by dsimp only [Bop.apply]; omega)) hM
  have hq':(σ.setVar count (e+1+capacity C a b c*e)).vars "q"=q:=by simpa [vars_setVar,count] using hq
  have eq:(Expr.var "q").evalB B (σ.setVar count (e+1+capacity C a b c*e))=some q:=by
    simpa only [hq'] using evalB_var (B:=B) (σ:=σ.setVar count (e+1+capacity C a b c*e)) (x:="q") (hq' ▸ hqB)
  exact (Run.assign (x:=count) ev |>.seq (Run.assign (x:=names.qr) eq)).mono (by simp [Expr.size];omega)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]

theorem slots_finish (F : FieldPresentation K) {S B : Nat} {σ : Env}
    (h:Slots F canonical names.q.WS S B σ) (M q : Nat) :
    Slots F canonical names.q.WS S B (finish σ M q) := by
  apply Problem18ConcreteSlotTransport20261002.Slots.transport h
  all_goals simp [finish,vars_setVar,count,names,canonical]

theorem val_finish (F : FieldPresentation K) (σ : Env) (M q s : Nat) :
    val F canonical names.q.WS (finish σ M q) s=val F canonical names.q.WS σ s := by
  unfold val Problem18IMPFieldPresentation20261001.slice
  simp [finish,vars_setVar,count,names,canonical]

/-- Any executed matrix/preprocessing prefix transports solver storage once its
checked Slots/zero-cell and two scalar frames are supplied. Array lengths and
all memory-word bounds follow from the actual Run automatically. -/
theorem run_storage (F : FieldPresentation K) {n d S B M t : Nat} {code : Com} {σ τ : Env}
    (h:Storage F n d S B M σ) (hr:Run B code σ τ t)
    (hs:Slots F canonical names.q.WS S B τ) (hz:val F canonical names.q.WS τ 0=0)
    (hcount:τ.vars (config n M).count=σ.vars (config n M).count)
    (hcard:τ.vars names.qr=σ.vars names.qr) : Storage F n d S B M τ := by
  have hl:∀arr,(τ.arrs arr).length=(σ.arrs arr).length:=(run_frame hr).2.2.1
  exact ⟨hs,hz,hcount.trans h.count,(hl _).trans h.memoryLength,hcard.trans h.cardinal,
    run_words hr canonical.mem h.words,h.reserve,h.wordBound,(hl _).trans h.memory,
    (hl _).trans h.layout,(hl _).trans h.rawMemory,(hl _).trans h.rawLayout,
    (hl _).trans h.stage,h.seven,h.cardBound,hr.inpBounded h.tape⟩
/-- Actual query prefix followed by two executed metadata assignments initializes
all lifted solver banks. Allocation is zero-filled; all input data still comes
from queryWords. The remaining premises are only explicit numerical resources. -/
theorem query_storage (F : FieldPresentation K) (C cutoff d n ds : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (hv:validSize K u q)
    (ha:0<a) (hb:0<b) (hc:0<c) (hC:0<C)
    (hQ:SolverSize.card K=q)
    (hreserve:Problem18P34Assembly20261003Profiles.reserve cutoff d ≤ capacity C a b c)
    (hdata:2*(a*b*c) ≤ capacity C a b c)
    (hslots:envelope slotNeed n (n+1) ds ≤ capacity C a b c)
    (hwords:envelope wordNeed n (n+1) ds < Problem18P34Assembly20261003Profiles.bound F cutoff d (capacity C a b c)) :
    let S:=capacity C a b c
    let B:=Problem18P34Assembly20261003Profiles.bound F cutoff d S
    let M:=Problem18P34Machine20261002Resources.memory F S
    let σ:=Problem18P34Assembly20261003Prefix.state F S u q A T
    let τ:=finish σ M q
    Run B (.seq Problem18P34Assembly20261003Prefix.program (program C))
      (initEnv (Problem18P34Assembly20261003Prefix.allocation F S)
        ((Problem18RAMUniformRootRuntime20261001.queryWords F u q A T).length::
          Problem18RAMUniformRootRuntime20261001.queryWords F u q A T)) τ
      (240*(Lax51.BinaryWordEncoding.bitSize (Problem18RAMUniformRootRuntime20261001.queryWords F u q A T)+1)+3+(memoryExpr C).size) ∧
    Storage F n ds S B M τ ∧
    (∀arr,τ.arrs arr=σ.arrs arr) ∧ τ.inp=[] ∧ τ.out=[] := by
  dsimp only
  let S:=capacity C a b c
  let B:=Problem18P34Assembly20261003Profiles.bound F cutoff d S
  let M:=Problem18P34Machine20261002Resources.memory F S
  let σ:=Problem18P34Assembly20261003Prefix.state F S u q A T
  have hr:=Problem18P34Assembly20261003Prefix.run F cutoff d S u q A T hv ha hb hc hreserve hdata
  obtain ⟨hM,hScr,hS,hcard,hAr,hIv,_,_,h7,_,_,_,_,_⟩:=Problem18P34Assembly20261003Profiles.resources F cutoff d S
    (n:=0) (by unfold Problem18P34Assembly20261003Profiles.maxVariables;omega) hreserve
  have hq:q ≤ Fintype.card K:=by
    cases u
    · exact hv.le
    · change (∃p k:Nat,p.Prime ∧ 0<k ∧ q=p^k) ∧ Fintype.card K=q*q at hv
      rw [hv.2];nlinarith
  have hf:=Problem18P34Input20261002Ready.fields F u q A T (Problem18P34Assembly20261003Prefix.allocation F S)
  have he:σ.vars canonical.e=F.e:=by
    simpa [σ,Problem18P34Assembly20261003Prefix.state,Problem18P34Input20261002Ready.ready,vars_setVar,names,canonical] using hf.1
  have hq':σ.vars "q"=q:=by
    simpa [σ,Problem18P34Assembly20261003Prefix.state,Problem18P34Input20261002Ready.ready,vars_setVar,names,canonical] using hf.2.2.2.2
  obtain ⟨hav,hbv,hcv,huv⟩:=Problem18P34Assembly20261003Prefix.headers F S u q A T
  have hrun:=run C a b c F.e q B σ hC hav hbv hcv he hq' F.degree_pos hM (hq.trans_lt hcard)
  have hal:=Problem18P34Assembly20261003Prefix.allocation_facts F S n M
  have hlen (arr:String):(σ.arrs arr).length=Problem18P34Assembly20261003Prefix.allocation F S arr:=
    Problem18P34Input20261002PayloadFacts.lengths F u q A T _ arr
  have hw:Words B canonical.mem σ:=run_words hr.1 canonical.mem (by
    intro v hv
    simp only [initEnv,List.mem_replicate] at hv
    omega)
  have hs0:0<S:=by dsimp [S,capacity];positivity
  refine ⟨hr.1.seq hrun |>.mono (by omega),?_,fun _=>rfl,hr.2.2.2.2.1,hr.2.2.2.2.2⟩
  refine ⟨slots_finish F hr.2.1 M q,?_,?_,?_,?_,hw,hslots,hwords,?_,?_,?_,?_,?_,h7,?_,?_⟩
  · rw [val_finish];exact hr.2.2.1 0 hs0
  · simp [finish,count,config,Problem18P34Subfield20261003NConcreteFixedNames.config,vars_setVar,names]
  · exact (hlen canonical.mem).trans hal.1
  · simp [finish,vars_setVar,hQ]
  · simpa only [finish,arrs_setVar,σ,S,config,Problem18P34Subfield20261003NConcreteFixedNames.config,Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config] using (hlen _).trans hal.2.2.2.1
  · simpa only [finish,arrs_setVar,σ,S,config,Problem18P34Subfield20261003NConcreteFixedNames.config,Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config] using (hlen _).trans hal.2.2.2.2.1
  · simpa only [finish,arrs_setVar,σ,S,rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config,Problem18RecursiveBankRebuild20261002.rawConfig,Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config] using (hlen _).trans hal.2.2.2.2.2.1
  · simpa only [finish,arrs_setVar,σ,S,rawConfig,config,Problem18P34Subfield20261003NConcreteFixedNames.config,Problem18RecursiveBankRebuild20261002.rawConfig,Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config] using (hlen _).trans hal.2.2.2.2.2.2.1
  · exact (hlen _).trans hal.2.2.2.2.2.2.2
  · rw [hQ];exact hq.trans_lt hcard
  · change σ.InpBounded B
    have hi:σ.inp=[]:=hr.2.2.2.2.1
    simp [Env.InpBounded,hi]
end
end Mathproof.Problem18P34Subfield20261003Storage
end

-- Module 1386/1686: Mathproof.Meta.Problem18P34Frontend20261003Solve
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34Frontend20261003Solve
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoad20261001 Problem18ConcreteFixedDataLoader20261002
open Problem18ComponentParameters20261001 Problem18BoundedEncoding20260930
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Load
open Problem18RecursiveMemoryWords20261002 Problem18RecursiveBankRebuild20261002
open Problem18ConcreteDescendantBudget20261002 Problem18RecursiveWorkspace20261002
open Problem18P34Input20261002Banks Problem18RecursiveWorkspaceCost20261002
open Problem18ClaudePolyExprCom20261001 Problem18ClaudeIMPClauseLoad20261001
open Problem18IMPConcreteEliminationBounds20261001
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p n : Nat}

/-- Concrete allocation/register invariant before coefficient materialization.
Every field is a check on the physical environment or a numerical bound. -/
structure Storage (F : FieldPresentation K) (n d S B M : Nat) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS S B σ
  zero : val F canonical names.q.WS σ 0=0
  count : σ.vars (config n M).count=M
  memoryLength : (σ.arrs canonical.mem).length=M
  cardinal : σ.vars names.qr=Fintype.card K
  words : Words B canonical.mem σ
  reserve : envelope slotNeed n (n+1) d ≤ S
  wordBound : envelope wordNeed n (n+1) d < B
  memory : (σ.arrs (config n M).memoryBank).length=M
  layout : (σ.arrs (config n M).layoutBank).length=7
  rawMemory : (σ.arrs (rawConfig n M).memoryBank).length=M
  rawLayout : (σ.arrs (rawConfig n M).layoutBank).length=7
  stage : (σ.arrs Problem18RecursiveRebase20261002.stageBank).length=M
  seven : 7<B
  cardBound : Fintype.card K<B
  tape : σ.InpBounded B

def program (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) (x t : Nat) : Com :=
  .seq (Problem18P34Frontend20261003Load.program F ps x t)
    (Problem18P34Control20261002Output.program F n (degree ps))

theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int))
    (x t D S B M : Nat) (z : Fin p→K) (σ : Env)
    (h : Storage F n (degree ps) S B M σ) (hnpos : 0<n)
    (hN : boxSize n (degree ps)<B) (hR : ps.length<B)
    (hx : x+p ≤ S) (hfit : inStart (boxSize n (degree ps)) ps.length ≤ S)
    (ht : t+D ≤ S) (hxB : x<B) (htB : t<B) (htpos : 0<t)
    (hxt : ∀i<p,∀j<D,x+i≠t+j)
    (hxo : ∀i<p,∀j<ps.length*boxSize n (degree ps),x+i≠inStart (boxSize n (degree ps)) 0+j)
    (hto : ∀i<D,∀j<ps.length*boxSize n (degree ps),t+i≠inStart (boxSize n (degree ps)) 0+j)
    (hb : ∀r∈ps,∀e∈rowExprs r (degree ps),polyDepth e ≤ D ∧ constBound e<B)
    (hdata : ∀i,val F canonical names.q.WS σ (x+i.val)=z i)
    (hd : degree ps<B) (hn : n<B)
    (hth : Problem18P34Control20261002Certificate.threshold n (degree ps)<B)
    (hbox : boxSize n (degree ps)+1<B)
    (hpow : (Problem18P34Control20261002Certificate.threshold n (degree ps))^n<B)
    (hout : σ.out=[]) :
    ∃τ,Run B (program F ps x t) σ τ
      (Problem18P34Frontend20261003Load.coefficient ps x t*macroBudget F+
        Problem18P34Control20261002Output.coefficient n (degree ps)*
          Problem18RecursiveWorkspaceCost20261002.scale F M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18P34Control20261002Output.feasible n (degree ps) (rows ps z)))) := by
  classical
  obtain ⟨ξ,hr,hS,hL,hz,hv,ha,hi,ho⟩:=Problem18P34Frontend20261003Load.run F ps x t D S B z σ
    h.slots h.zero hN hR hx hfit ht hxB htB htpos hxt hxo hto hb hdata
  have raw : RawInput F n (n+1) (degree ps) S B M (rows ps z) ξ := by
    refine ⟨⟨hS,hL,hz,?_,?_,?_,run_words hr canonical.mem h.words⟩,?_,?_,hN,
      h.reserve,h.wordBound,?_,?_,?_,?_,?_,h.seven,h.cardBound,?_⟩
    · rw [hv (config n M).count (by dsimp [config,Problem18ConcreteFixedNames20261002.config];decide)
        (by dsimp [config,Problem18ConcreteFixedNames20261002.config];decide)
        (by dsimp [config,Problem18ConcreteFixedNames20261002.config];decide)
        (by dsimp [config,Problem18ConcreteFixedNames20261002.config];decide)]
      exact h.count
    · rw [ha];exact h.memoryLength
    · rw [hv names.qr (by decide) (by decide) (by decide) (by decide)];exact h.cardinal
    · simpa [rows] using hfit
    · simpa [rows] using hR
    · rw [ha];exact h.memory
    · rw [ha];exact h.layout
    · rw [ha];exact h.rawMemory
    · rw [ha];exact h.rawLayout
    · rw [ha];exact h.stage
    · simpa [Env.InpBounded,hi] using h.tape
  obtain ⟨τ,hr2,ho2⟩:=Problem18P34Control20261002Output.run L F n (degree ps) S B M
    (rows ps z) ξ raw (by simpa [rows] using rows_bound ps hnpos) (rows_valid ps z)
    (Problem18P34Control20261002Output.space n (degree ps) (degree_positive ps)) hd hn hth hbox hpow
    (ho.trans hout)
  exact ⟨τ,hr.seq hr2,ho2⟩

end
end Mathproof.Problem18P34Frontend20261003Solve
end

-- Module 1387/1686: Mathproof.Meta.Problem18P34Subfield20261003StorageOrdinary
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003StorageOrdinary
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18P34Subfield20261003Storage
open Problem18ConcreteDescendantBudget20261002 Problem18RecursiveWorkspace20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The two native solver families share the same concrete banks and registers.
Only the cardinality and numerical resource envelopes require conversion. -/
theorem convertStorage [SolverSize K] [SolverBase K] (F : FieldPresentation K)
    {n d S B M : Nat} {σ : Env}
    (h : Problem18P34Frontend20261003SubfieldSolve.Storage F n d S B M σ)
    (hQ : SolverSize.card K=Fintype.card K)
    (hs : envelope slotNeed n (n+1) d ≤ S)
    (hw : envelope wordNeed n (n+1) d < B) :
    Problem18P34Frontend20261003Solve.Storage F n d S B M σ := by
  refine ⟨h.slots,h.zero,?_,h.memoryLength,?_,h.words,hs,hw,?_,?_,?_,?_,h.stage,h.seven,?_,h.tape⟩
  · exact h.count
  · exact h.cardinal.trans hQ
  · exact h.memory
  · exact h.layout
  · exact h.rawMemory
  · exact h.rawLayout
  · simpa only [hQ] using h.cardBound

/-- An executed ordinary preprocessing program carries all allocation and word
invariants; its only semantic frames are zero, cardinality, and memory count. -/
theorem run_storage (F : FieldPresentation K) {n d S B M t : Nat} {code : Com} {σ τ : Env}
    (h : Problem18P34Frontend20261003Solve.Storage F n d S B M σ)
    (hr : Run B code σ τ t)
    (hs : Problem18ClaudeIMPSlots20261001.Slots F Problem18IMPFieldLayout20261001.canonical
      Problem18ConcreteSolverNames20261002.names.q.WS S B τ)
    (hz : Problem18ClaudeIMPSlots20261001.val F Problem18IMPFieldLayout20261001.canonical
      Problem18ConcreteSolverNames20261002.names.q.WS τ 0=0)
    (hcount : τ.vars (Problem18RecursiveBankRebuild20261002.config n M).count=
      σ.vars (Problem18RecursiveBankRebuild20261002.config n M).count)
    (hcard : τ.vars Problem18ConcreteSolverNames20261002.names.qr=
      σ.vars Problem18ConcreteSolverNames20261002.names.qr) :
    Problem18P34Frontend20261003Solve.Storage F n d S B M τ := by
  have hl : ∀arr,(τ.arrs arr).length=(σ.arrs arr).length := (Problem18IMPFieldLayout20261001.run_frame hr).2.2.1
  exact ⟨hs,hz,hcount.trans h.count,(hl _).trans h.memoryLength,hcard.trans h.cardinal,
    Problem18RecursiveMemoryWords20261002.run_words hr _ h.words,h.reserve,h.wordBound,
    (hl _).trans h.memory,(hl _).trans h.layout,(hl _).trans h.rawMemory,
    (hl _).trans h.rawLayout,(hl _).trans h.stage,h.seven,h.cardBound,hr.inpBounded h.tape⟩
end Mathproof.Problem18P34Subfield20261003StorageOrdinary
end

-- Module 1388/1686: Mathproof.Meta.Problem18P34Frontend20261003Packed
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Mathproof.Problem18P34Frontend20261003Packed
open Problem18BoundedEncoding20260930 Problem18P34Frontend20261003OrdinaryTemplates
open Problem18QuantifierElimination20261001 Problem18QuantifiedFormulaElimination20261001
open Problem18SpecializationSafeElimination20261001
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {a b c : Nat}

def paramEquiv (a b : Nat) : Params a b ≃ Fin (4*((a*b+1)*(a*b+1))) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def varEquiv (a b : Nat) : OuterVar a b ≃ Fin (a*a+b*b) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def templates (a b : Nat) :
    List (PolyExpr (Fin (4*((a*b+1)*(a*b+1))) ⊕ Fin (a*a+b*b)) Int) :=
  (Problem18P34Frontend20261003OrdinaryTemplates.templates a b).map
    (reindex (Sum.map (paramEquiv a b) (varEquiv a b)))

def values (F G : Matrix (Fin c) (Fin a × Fin b) K) : Fin (4*((a*b+1)*(a*b+1)))→K :=
  data F G ∘ (paramEquiv a b).symm

theorem address (z : Params a b) :
    (paramEquiv a b z).val=z.1.val*((a*b+1)*(a*b+1))+z.2.1.val*(a*b+1)+z.2.2.val := by
  simp [paramEquiv,finProdFinEquiv,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]

theorem values_at (F G : Matrix (Fin c) (Fin a × Fin b) K) (z : Params a b) :
    values F G (paramEquiv a b z)=data F G z := by simp [values]

theorem zeros (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : Problem18BoundedComputedPreprocessing20261001.ranksMatch F G) (x : OuterVar a b→K) :
    (∀p∈templates a b,interpret (Int.castRingHom K)
      (Sum.elim (values F G) (x ∘ (varEquiv a b).symm)) p=0) ↔
      ∀p∈Problem18P34Frontend20261003FiniteSystem.equations F G,p.eval x=0 := by
  simp only [templates,List.forall_mem_map,interpret_reindex]
  have hv : Sum.elim (values F G) (x ∘ (varEquiv a b).symm) ∘
      Sum.map (paramEquiv a b) (varEquiv a b)=Sum.elim (data F G) x := by
    funext z
    cases z <;> simp [values]
  rw [hv]
  exact Problem18P34Frontend20261003OrdinaryTemplates.zeros F G h x

theorem equivalence [Fintype K] (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : Problem18BoundedComputedPreprocessing20261001.ranksMatch F G) :
    (∃x:Fin (a*a+b*b)→K,∀p∈templates a b,
      interpret (Int.castRingHom K) (Sum.elim (values F G) x) p=0) ↔
        Problem18OrthogonalAssembly.RectOrthogonalEquivalent F G := by
  rw [←Problem18P34Frontend20261003FiniteSystem.equivalence]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ varEquiv a b,?_⟩
    apply (zeros F G h _).mp
    simpa [Function.comp_def] using hx
  · rintro ⟨x,hx⟩
    exact ⟨x ∘ (varEquiv a b).symm,(zeros F G h x).mpr hx⟩

theorem feasible [Fintype K] (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : Problem18BoundedComputedPreprocessing20261001.ranksMatch F G) :
    Problem18P34Control20261002Output.feasible (a*a+b*b)
      (Problem18P34Frontend20261003Dense.degree (templates a b))
      (Problem18P34Frontend20261003Dense.rows (templates a b) (values F G)) ↔
        Problem18OrthogonalAssembly.RectOrthogonalEquivalent F G := by
  simp only [Problem18P34Control20261002Output.feasible,Problem18P34Frontend20261003Dense.rows_zeros]
  exact equivalence F G h

end
end Mathproof.Problem18P34Frontend20261003Packed
end

-- Module 1389/1686: Mathproof.Meta.Problem18P34Frontend20261003Layout
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P34Frontend20261003Layout
open Problem18BoundedEncoding20260930 Problem18P34Frontend20261003Dense
open Problem18P34Frontend20261003Coefficients Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ComponentParameters20261001
open Problem18ClaudeIMPLoad20261001 Problem18DenseMonomialEnumeration20260930
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p n : Nat}

def depth (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) : Nat :=
  ((exprs ps (degree ps)).map polyDepth).sum+1
def constant (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) : Nat :=
  ((exprs ps (degree ps)).map constBound).sum+1
def params (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) : Nat :=
  inStart (boxSize n (degree ps)) 0+ps.length*boxSize n (degree ps)+1
def scratch (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) : Nat :=params ps+p+1
def space (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) : Nat :=scratch ps+depth ps+1

theorem member_sum (xs : List Nat) (x : Nat) (hx : x∈xs) : x ≤ xs.sum := by
  induction xs with
  | nil=>simp at hx
  | cons y ys ih=>
    rcases List.mem_cons.mp hx with rfl|hx
    · simp
    · have hh:=ih hx;simp only [List.sum_cons];omega

theorem expression_bounds (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) :
    ∀r∈ps,∀e∈rowExprs r (degree ps),polyDepth e ≤ depth ps ∧ constBound e<constant ps := by
  intro r hr e he
  have hem : e∈exprs ps (degree ps):=List.mem_flatMap.mpr ⟨r,hr,he⟩
  have hd:=member_sum _ _ (List.mem_map.mpr ⟨e,hem,rfl⟩ : polyDepth e∈(exprs ps (degree ps)).map polyDepth)
  have hc:=member_sum _ _ (List.mem_map.mpr ⟨e,hem,rfl⟩ : constBound e∈(exprs ps (degree ps)).map constBound)
  unfold depth constant
  omega

theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int))
    (S B M : Nat) (z : Fin p→K) (σ : Env)
    (h : Problem18P34Frontend20261003Solve.Storage F n (degree ps) S B M σ)
    (hnpos : 0<n) (hspace : space ps ≤ S) (hconst : constant ps ≤ B)
    (hd : degree ps<B) (hn : n<B)
    (hth : Problem18P34Control20261002Certificate.threshold n (degree ps)<B)
    (hbox : boxSize n (degree ps)+1<B)
    (hpow : (Problem18P34Control20261002Certificate.threshold n (degree ps))^n<B)
    (hdata : ∀i,val F canonical names.q.WS σ (params ps+i.val)=z i)
    (hout : σ.out=[]) :
    ∃τ,Run B (Problem18P34Frontend20261003Solve.program F ps (params ps) (scratch ps)) σ τ
      (Problem18P34Frontend20261003Load.coefficient ps (params ps) (scratch ps)*
        Problem18IMPConcreteEliminationBounds20261001.macroBudget F+
        Problem18P34Control20261002Output.coefficient n (degree ps)*
          Problem18RecursiveWorkspaceCost20261002.scale F M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18P34Control20261002Output.feasible n (degree ps) (rows ps z)))) := by
  have hSB:=h.slots.slots_word
  have hrow:=rows_bound ps hnpos
  apply Problem18P34Frontend20261003Solve.run L F ps (params ps) (scratch ps) (depth ps) S B M z σ
    h hnpos (by omega) (by omega)
  · unfold space scratch at hspace;omega
  · unfold space scratch params inStart at *;omega
  · unfold space at hspace;omega
  · unfold space scratch at hspace;omega
  · unfold space at hspace;omega
  · unfold scratch;omega
  · intro i hi j hj;unfold scratch;omega
  · intro i hi j hj;unfold params;omega
  · intro i hi j hj;unfold scratch params;omega
  · intro r hr e he
    obtain ⟨he1,he2⟩:=expression_bounds ps r hr e he
    exact ⟨he1,he2.trans_le hconst⟩
  · exact hdata
  · exact hd
  · exact hn
  · exact hth
  · exact hbox
  · exact hpow
  · exact hout

end
end Mathproof.Problem18P34Frontend20261003Layout
end

-- Module 1390/1686: Mathproof.Meta.Problem18P34Frontend20261003SubfieldLayout
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P34Frontend20261003SubfieldLayout
open Problem18BoundedEncoding20260930 Problem18P34Frontend20261003Dense
open Problem18P34Frontend20261003Coefficients Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ComponentParameters20261001
open Problem18ClaudeIMPLoad20261001 Problem18DenseMonomialEnumeration20260930
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p n : Nat}

open Problem18P34Frontend20261003Layout
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
variable [SolverSize K] [SolverBase K]

theorem run (F : FieldPresentation K) (ps : List (PolyExpr (Fin p ⊕ Fin n) Int))
    (S B M : Nat) (z : Fin p→base K) (σ : Env) (hQ : SolverSize.card K=Fintype.card (base K))
    (h : Problem18P34Frontend20261003SubfieldSolve.Storage F n (degree ps) S B M σ)
    (hnpos : 0<n) (hspace : space ps ≤ S) (hconst : constant ps ≤ B)
    (hth : Problem18P34Control20261002Certificate.threshold n (degree ps)+1<B)
    (hbox : boxSize n (degree ps)+1<B)
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots n (degree ps) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words n (degree ps)<B)
    (hdata : ∀i,val F canonical names.q.WS σ (params ps+i.val)=(z i:K))
    (hout : σ.out=[]) :
    ∃τ,Run B (Problem18P34Frontend20261003SubfieldSolve.program F ps (params ps) (scratch ps)) σ τ
      (Problem18P34Frontend20261003Load.coefficient ps (params ps) (scratch ps)*
        Problem18IMPConcreteEliminationBounds20261001.macroBudget F+
        Problem18P34Subfield20261003All.coefficient n (degree ps)*
          Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18P34Control20261002Output.feasible n (degree ps) (rows ps z)))) := by
  have hSB:=h.slots.slots_word
  have hrow:=rows_bound ps hnpos
  apply Problem18P34Frontend20261003SubfieldSolve.run F ps (params ps) (scratch ps) (depth ps) S B M z σ hQ
    h hnpos (by omega) (by omega)
  · unfold space scratch at hspace;omega
  · unfold space scratch params inStart at *;omega
  · unfold space at hspace;omega
  · unfold space scratch at hspace;omega
  · unfold space at hspace;omega
  · unfold scratch;omega
  · intro i hi j hj;unfold scratch;omega
  · intro i hi j hj;unfold params;omega
  · intro i hi j hj;unfold scratch params;omega
  · intro r hr e he
    obtain ⟨he1,he2⟩:=expression_bounds ps r hr e he
    exact ⟨he1,he2.trans_le hconst⟩
  · exact hdata
  · exact hsmallS
  · exact hsmallB
  · exact hth
  · exact hbox
  · exact hout

end
end Mathproof.Problem18P34Frontend20261003SubfieldLayout
end

-- Module 1391/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitarySystem
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34Frontend20261003UnitarySystem
open Problem18BoundedKernelGramBridge20260930
open Matrix Problem18BoundedEncoding20260930 Problem18BoundedEncodingMatrixCorrectness20260930
open Problem18BoundedUnitarySystem20261001 Problem18QuadraticExpressionCompiler20261001
open Problem18UnitaryRootField20260930 Problem18P34Frontend20261003Padding
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c k q : Nat}

def matrix (F : Matrix (Fin c) (Fin a × Fin b) K) : Matrix (Fin c) (Fin (a*b)) K :=
  F.submatrix id finProdFinEquiv.symm

def source (F : Matrix (Fin c) (Fin a × Fin b) K) : Matrix (Fin (a*b)) (Fin a × Fin b) K :=
  fun i j=>padded (matrix F) i (finProdFinEquiv j)

def testExpr (F : Matrix (Fin c) (Fin a × Fin b) K)
    (ker : Fin k→(Fin a × Fin b)→K) (s : Fin c) (t : Fin k) : StarExpr (OuterVar a b) K :=
  sxSumPair a b (fun ij=>.mul (transformedExpr F s ij) (.const (ker t ij)))

def tests (x : OuterVar a b→K) (ker : Fin k→(Fin a × Fin b)→K) : Matrix (Fin (a*b)) (Fin k) K :=
  fun j t=>((kronecker (pMatrix x) (rMatrix x)).transpose*ᵥker t) (finProdFinEquiv.symm j)

theorem entry (d : UnitaryFieldData (K:=K) q) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (ker : Fin k→(Fin a × Fin b)→K) (x : OuterVar a b→K) (s : Fin c) (t : Fin k) :
    (matrix F*tests x ker) s t=(testExpr F ker s t).eval d x := by
  have he : (testExpr F ker s t).eval d x=(transformedMatrix x F*ᵥker t) s := by
    simp only [testExpr,sxSumPair_eval,StarExpr.eval,transformedExpr_eval,Matrix.mulVec,dotProduct]
  rw [he,transformedMatrix,←Matrix.mulVec_mulVec]
  change (F.submatrix id finProdFinEquiv.symm*ᵥ
    (((kronecker (pMatrix x) (rMatrix x)).transpose*ᵥker t) ∘ finProdFinEquiv.symm)) s=_
  simp only [Matrix.submatrix_mulVec_equiv,Function.comp_def,id_eq,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem matrix_source (F : Matrix (Fin c) (Fin a × Fin b) K) :
    matrix (source F)=padded (matrix F) := by
  ext i j
  change padded (matrix F) i (finProdFinEquiv (finProdFinEquiv.symm j))=padded (matrix F) i j
  rw [Equiv.apply_symm_apply]

theorem kernel_zero (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b→K) :
    (∀s t,(testExpr (source F) (kernelFamily G) s t).eval d x=0) ↔
      ∀s t,(kernelExpr F G s t).eval d x=0 := by
  change (∀s t,(testExpr (source F) (kernelFamily G) s t).eval d x=0) ↔
    ∀s t,(testExpr F (kernelFamily G) s t).eval d x=0
  simp only [←entry d]
  have hz (A : Matrix (Fin c) (Fin (a*b)) K) :
      (∀s t,(A*tests x (kernelFamily G)) s t=0) ↔ A*tests x (kernelFamily G)=0 :=
    ⟨fun h=>by ext i j;exact h i j,fun h i j=>congrFun (congrFun h i) j⟩
  have hz' (A : Matrix (Fin (a*b)) (Fin (a*b)) K) :
      (∀s t,(A*tests x (kernelFamily G)) s t=0) ↔ A*tests x (kernelFamily G)=0 :=
    ⟨fun h=>by ext i j;exact h i j,fun h i j=>congrFun (congrFun h i) j⟩
  rw [hz,hz',matrix_source,right_zero]

def equations (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    List (StarExpr (OuterVar a b) K) :=
  if ranksMatch F G then
    ((List.finRange a).flatMap fun i=>(List.finRange a).map fun j=>preserveP i j) ++
    ((List.finRange b).flatMap fun i=>(List.finRange b).map fun j=>preserveQ i j) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>testExpr (source F) (kernelFamily G) i j) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>
      gramExpr (gram d F) (gram d G) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
  else [.const 1]

theorem zeros (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b→K) :
    (∀p∈equations d F G,p.eval d x=0) ↔
      ∀p∈Problem18BoundedUnitarySystem20261001.equations d F G,p.eval d x=0 := by
  unfold equations Problem18BoundedUnitarySystem20261001.equations
  split_ifs with h
  · simp only [List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
      List.mem_finRange,forall_true_left]
    rw [kernel_zero]
  · rfl

theorem equivalence (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    letI : StarRing K:=d.starRing
    (∃x:OuterVar a b→K,∀p∈equations d F G,p.eval d x=0) ↔
      Problem18Assembly.RectUnitaryEquivalent F G := by
  letI : StarRing K:=d.starRing
  simp_rw [zeros]
  exact equations_equivalence d F G

end
end Mathproof.Problem18P34Frontend20261003UnitarySystem
end

-- Module 1392/1686: Mathproof.Meta.Problem18P34Frontend20261003StarTemplates
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003StarTemplates
open Problem18BoundedEncoding20260930 Problem18QuadraticExpressionCompiler20261001
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18RootQuadraticBasis20261001
open Problem18InvolutionNorm20260930 Problem18QuantifierElimination20261001
open Problem18SpecializationSafeElimination20261001
open Meta.Problem18BoundedQuadraticCoordinates20260930
noncomputable section
variable {K P V : Type} [Field K] [Fintype K] {q : Nat}

abbrev Params (P : Type) :=Fin 2 ⊕ (Fin 2 × P)
abbrev Pair (P V : Type) :=PolyExpr (Params P ⊕ (Fin 2 × V)) Int × PolyExpr (Params P ⊕ (Fin 2 × V)) Int

def specialize (z : P→K) : StarExpr (P ⊕ V) Int→StarExpr V K
  | .const c=>.const c
  | .var (.inl i)=>.const (z i)
  | .var (.inr i)=>.var i
  | .add a b=>.add (specialize z a) (specialize z b)
  | .mul a b=>.mul (specialize z a) (specialize z b)
  | .conj a=>.conj (specialize z a)

def compile : StarExpr (P ⊕ V) Int→Pair P V
  | .const c=>(.const c,.const 0)
  | .var (.inl i)=>(.var (.inl (.inr (0,i))),.var (.inl (.inr (1,i))))
  | .var (.inr i)=>(.var (.inr (0,i)),.var (.inr (1,i)))
  | .add a b=>let u:=compile a;let v:=compile b;(.add u.1 v.1,.add u.2 v.2)
  | .mul a b=>let u:=compile a;let v:=compile b
    (.add (.mul u.1 v.1) (.mul (.mul (.var (.inl (.inl 0))) u.2) v.2),
      .add (.add (.mul u.1 v.2) (.mul u.2 v.1)) (.mul (.mul (.var (.inl (.inl 1))) u.2) v.2))
  | .conj a=>let u:=compile a
    (.add u.1 (.mul (.var (.inl (.inl 1))) u.2),PolyExpr.neg u.2)

def values (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (z : P→K) : Params P→fixedField d.automorphism :=
  Sum.elim (fun i=>Fin.cases (rootNegNorm F d) (fun _=>rootTrace F d) i)
    (fun i=>Fin.cases (rootCoordinates F d (z i.2)).1 (fun _=>(rootCoordinates F d (z i.2)).2) i.1)

def evaluate (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (z : P→K)
    (x : V→K) (p : Pair P V) :=
  (interpret (Int.castRingHom (fixedField d.automorphism))
      (Sum.elim (values F d z) (coordinateAssignment F d x)) p.1,
   interpret (Int.castRingHom (fixedField d.automorphism))
      (Sum.elim (values F d z) (coordinateAssignment F d x)) p.2)

theorem coordinates_int (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (c : Int) :
    rootCoordinates F d (c:K)=((c:fixedField d.automorphism),0) := by
  apply Prod.ext <;> apply Subtype.ext
  all_goals simp [rootCoordinates,coordinateEquiv,coordinates,coefficientA,coefficientB]

theorem correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (z : P→K)
    (x : V→K) (p : StarExpr (P ⊕ V) Int) :
    evaluate F d z x (compile p)=rootCoordinates F d ((specialize z p).eval d x) := by
  induction p with
  | const c=>simp [compile,evaluate,interpret,specialize,StarExpr.eval,coordinates_int]
  | var i=>cases i <;> rfl
  | add a b iha ihb=>
    rw [specialize,StarExpr.eval,rootCoordinates_add,←iha,←ihb]
    rfl
  | mul a b iha ihb=>
    rw [specialize,StarExpr.eval,coordinates_mul,←iha,←ihb]
    rfl
  | conj a iha=>
    rw [specialize,StarExpr.eval,coordinates_conjugate,←iha]
    simp [compile,evaluate,interpret,PolyExpr.neg,coordinateConj,values]
    left; rfl

end
end Mathproof.Problem18P34Frontend20261003StarTemplates
end

-- Module 1393/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryTemplates
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003UnitaryTemplates
open Matrix Problem18BoundedEncoding20260930 Problem18QuadraticExpressionCompiler20261001
open Problem18BoundedUnitarySystem20261001 Problem18UnitaryRootField20260930
open Problem18P34Frontend20261003StarTemplates
noncomputable section
variable {K V : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

abbrev Params (a b : Nat) :=Fin 4 × Fin (a*b) × Fin (a*b)
def sum : List (StarExpr V Int)→StarExpr V Int
  | []=>.const 0
  | p::ps=>.add p (sum ps)
def sumFin (n : Nat) (f : Fin n→StarExpr V Int) : StarExpr V Int :=sum ((List.finRange n).map f)
def sumPair (a b : Nat) (f : Fin a×Fin b→StarExpr V Int) :=sumFin a fun i=>sumFin b fun j=>f (i,j)
def sub (p r : StarExpr V Int) :=StarExpr.add p (.mul (.const (-1)) r)

theorem specialize_sum {P : Type} (z : P→K) (ps : List (StarExpr (P ⊕ V) Int)) :
    specialize z (sum ps)=sxSum (ps.map (specialize z)) := by
  induction ps <;> simp_all [sum,specialize,sxSum]

theorem specialize_sumFin {P : Type} (z : P→K) (n : Nat) (f : Fin n→StarExpr (P ⊕ V) Int) :
    specialize z (sumFin n f)=sxSumFin n (fun i=>specialize z (f i)) := by
  simp [sumFin,sxSumFin,specialize_sum,List.map_map,Function.comp_def]

theorem specialize_sumPair {P : Type} (z : P→K) (a b : Nat) (f : Fin a×Fin b→StarExpr (P ⊕ V) Int) :
    specialize z (sumPair a b f)=sxSumPair a b (fun i=>specialize z (f i)) := by
  simp [sumPair,sxSumPair,specialize_sumFin]

def data (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K) : Params a b→K :=fun z=>
  match z.1.val with
  | 0=>Problem18P34Frontend20261003Padding.padded (Problem18P34Frontend20261003UnitarySystem.matrix F) z.2.1 z.2.2
  | 1=>kernelFamily G z.2.1 (finProdFinEquiv.symm z.2.2)
  | 2=>gram d F (finProdFinEquiv.symm z.2.1) (finProdFinEquiv.symm z.2.2)
  | _=>gram d G (finProdFinEquiv.symm z.2.1) (finProdFinEquiv.symm z.2.2)

def tensor {P : Type} (ij uv : Fin a×Fin b) : StarExpr (P ⊕ OuterVar a b) Int :=
  .mul (.var (.inr (.inl (ij.1,uv.1)))) (.var (.inr (.inr (ij.2,uv.2))))

def isoP (i j : Fin a) : StarExpr (Params a b ⊕ OuterVar a b) Int :=
  sub (sumFin a fun u=>.mul (.conj (.var (.inr (.inl (u,i))))) (.var (.inr (.inl (u,j)))))
    (.const (if i=j then 1 else 0))
def isoR (i j : Fin b) : StarExpr (Params a b ⊕ OuterVar a b) Int :=
  sub (sumFin b fun u=>.mul (.conj (.var (.inr (.inr (u,i))))) (.var (.inr (.inr (u,j)))))
    (.const (if i=j then 1 else 0))

def row (s t : Fin (a*b)) : StarExpr (Params a b ⊕ OuterVar a b) Int :=
  sumPair a b fun ij=>.mul (sumPair a b fun uv=>
    .mul (.var (.inl (0,s,finProdFinEquiv uv))) (tensor ij uv))
    (.var (.inl (1,t,finProdFinEquiv ij)))

def gramT (ij kl : Fin a×Fin b) : StarExpr (Params a b ⊕ OuterVar a b) Int :=
  sub (sumPair a b fun u=>sumPair a b fun v=>
    .mul (.mul (.conj (tensor ij u)) (.var (.inl (2,finProdFinEquiv u,finProdFinEquiv v)))) (tensor kl v))
    (.var (.inl (3,finProdFinEquiv ij,finProdFinEquiv kl)))

theorem isoP_spec (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin a) :
    specialize (data d F G) (isoP i j)=preserveP (b:=b) i j := by
  simp [isoP,sub,specialize,specialize_sumFin,preserveP,sxSub,sxNeg]

theorem isoR_spec (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin b) :
    specialize (data d F G) (isoR i j)=preserveQ (a:=a) i j := by
  simp [isoR,sub,specialize,specialize_sumFin,preserveQ,sxSub,sxNeg]

theorem row_spec (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K) (s t : Fin (a*b)) :
    specialize (data d F G) (row s t)=
      Problem18P34Frontend20261003UnitarySystem.testExpr
        (Problem18P34Frontend20261003UnitarySystem.source F) (kernelFamily G) s t := by
  simp [row,specialize_sumPair,specialize,data,tensor,tensorExpr,transformedExpr,
    Problem18P34Frontend20261003UnitarySystem.testExpr,Problem18P34Frontend20261003UnitarySystem.source]

theorem gram_spec (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K) (ij kl : Fin a×Fin b) :
    specialize (data d F G) (gramT ij kl)=gramExpr (gram d F) (gram d G) ij kl := by
  simp [gramT,sub,specialize_sumPair,specialize,data,tensor,gramExpr,sxSub,sxNeg,tensorExpr]

def templates (a b : Nat) : List (StarExpr (Params a b ⊕ OuterVar a b) Int) :=
    ((List.finRange a).flatMap fun i=>(List.finRange a).map fun j=>isoP i j) ++
    ((List.finRange b).flatMap fun i=>(List.finRange b).map fun j=>isoR i j) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>row i j) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>
      gramT (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))

theorem zeros (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K)
    (h : ranksMatch F G) (x : OuterVar a b→K) :
    (∀p∈templates a b,(specialize (data d F G) p).eval d x=0) ↔
      ∀p∈Problem18P34Frontend20261003UnitarySystem.equations d F G,p.eval d x=0 := by
  simp only [templates,Problem18P34Frontend20261003UnitarySystem.equations,h,ite_true,
    List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,List.mem_finRange,
    forall_true_left,isoP_spec,isoR_spec,row_spec,gram_spec]

end
end Mathproof.Problem18P34Frontend20261003UnitaryTemplates
end

-- Module 1394/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryPacked
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003UnitaryPacked
open Problem18BoundedEncoding20260930 Problem18QuadraticExpressionCompiler20261001
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18InvolutionNorm20260930
open Problem18QuantifierElimination20261001 Problem18QuantifiedFormulaElimination20261001
open Problem18SpecializationSafeElimination20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

abbrev UParams (a b : Nat) :=Problem18P34Frontend20261003UnitaryTemplates.Params a b
abbrev CParams (a b : Nat) :=Problem18P34Frontend20261003StarTemplates.Params (UParams a b)

def matrixEquiv (a b : Nat) : UParams a b ≃ Fin (4*((a*b)*(a*b))) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def paramEquiv (a b : Nat) : CParams a b ≃ Fin (2+2*(4*((a*b)*(a*b)))) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) (matrixEquiv a b)).trans finProdFinEquiv)).trans
    finSumFinEquiv

def varEquiv (a b : Nat) : OuterCoordVar a b ≃ Fin (2*(a*a+b*b)) :=
  (Equiv.prodCongr (Equiv.refl _) (Problem18P34Frontend20261003Packed.varEquiv a b)).trans finProdFinEquiv

def ground (a b : Nat) : List (PolyExpr (CParams a b ⊕ OuterCoordVar a b) Int) :=
  (Problem18P34Frontend20261003UnitaryTemplates.templates a b).flatMap fun p=>
    [(Problem18P34Frontend20261003StarTemplates.compile p).1,(Problem18P34Frontend20261003StarTemplates.compile p).2]

def templates (a b : Nat) : List (PolyExpr (Fin (2+2*(4*((a*b)*(a*b)))) ⊕ Fin (2*(a*a+b*b))) Int) :=
  (ground a b).map (reindex (Sum.map (paramEquiv a b) (varEquiv a b)))

def coefficients (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) : CParams a b→fixedField d.automorphism :=
  Problem18P34Frontend20261003StarTemplates.values F d
    (Problem18P34Frontend20261003UnitaryTemplates.data d A T)

def values (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) : Fin (2+2*(4*((a*b)*(a*b))))→fixedField d.automorphism :=
  coefficients F d A T ∘ (paramEquiv a b).symm

theorem compiled_zero {P V : Type} (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (z : P→K) (x : V→K) (p : StarExpr (P ⊕ V) Int) :
    (interpret (Int.castRingHom (fixedField d.automorphism))
        (Sum.elim (Problem18P34Frontend20261003StarTemplates.values F d z) (coordinateAssignment F d x))
        (Problem18P34Frontend20261003StarTemplates.compile p).1=0 ∧
     interpret (Int.castRingHom (fixedField d.automorphism))
        (Sum.elim (Problem18P34Frontend20261003StarTemplates.values F d z) (coordinateAssignment F d x))
        (Problem18P34Frontend20261003StarTemplates.compile p).2=0) ↔
      (Problem18P34Frontend20261003StarTemplates.specialize z p).eval d x=0 := by
  have hh:=Problem18P34Frontend20261003StarTemplates.correct F d z x p
  constructor
  · intro h
    apply (rootCoordinates F d).injective
    rw [rootCoordinates_zero,←hh]
    exact Prod.ext h.1 h.2
  · intro h
    rw [h,rootCoordinates_zero] at hh
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

theorem ground_zeros (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (h : Problem18BoundedUnitarySystem20261001.ranksMatch A T)
    (x : OuterVar a b→K) :
    (∀p∈ground a b,interpret (Int.castRingHom (fixedField d.automorphism))
      (Sum.elim (coefficients F d A T) (coordinateAssignment F d x)) p=0) ↔
      ∀p∈Problem18P34Frontend20261003UnitarySystem.equations d A T,p.eval d x=0 := by
  rw [←Problem18P34Frontend20261003UnitaryTemplates.zeros d A T h x]
  constructor
  · intro hz p hp
    apply (compiled_zero F d (Problem18P34Frontend20261003UnitaryTemplates.data d A T) x p).mp
    exact ⟨hz _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩),
      hz _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)⟩
  · intro hz p hp
    obtain ⟨r,hr,hp⟩:=List.mem_flatMap.mp hp
    have hh:=(compiled_zero F d (Problem18P34Frontend20261003UnitaryTemplates.data d A T) x r).mpr (hz r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact hh.1
    · exact hh.2

theorem zeros (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (h : Problem18BoundedUnitarySystem20261001.ranksMatch A T)
    (x : OuterVar a b→K) :
    (∀p∈templates a b,interpret (Int.castRingHom (fixedField d.automorphism))
      (Sum.elim (values F d A T) (coordinateAssignment F d x ∘ (varEquiv a b).symm)) p=0) ↔
      ∀p∈Problem18P34Frontend20261003UnitarySystem.equations d A T,p.eval d x=0 := by
  simp only [templates,List.forall_mem_map,interpret_reindex]
  have hv : Sum.elim (values F d A T) (coordinateAssignment F d x ∘ (varEquiv a b).symm) ∘
      Sum.map (paramEquiv a b) (varEquiv a b)=Sum.elim (coefficients F d A T) (coordinateAssignment F d x) := by
    funext z
    cases z <;> simp [values]
  rw [hv]
  exact ground_zeros F d A T h x

theorem equivalence (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (h : Problem18BoundedUnitarySystem20261001.ranksMatch A T) :
    letI : StarRing K:=d.starRing
    (∃y:Fin (2*(a*a+b*b))→fixedField d.automorphism,∀p∈templates a b,
      interpret (Int.castRingHom (fixedField d.automorphism)) (Sum.elim (values F d A T) y) p=0) ↔
        Problem18Assembly.RectUnitaryEquivalent A T := by
  letI : StarRing K:=d.starRing
  rw [←Problem18P34Frontend20261003UnitarySystem.equivalence d A T]
  constructor
  · rintro ⟨y,hy⟩
    let x:OuterVar a b→K:=(coordinateAssignment F d).symm (y ∘ varEquiv a b)
    refine ⟨x,(zeros F d A T h x).mp ?_⟩
    simpa [x,Function.comp_def] using hy
  · rintro ⟨x,hx⟩
    exact ⟨coordinateAssignment F d x ∘ (varEquiv a b).symm,(zeros F d A T h x).mpr hx⟩

theorem feasible (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (h : Problem18BoundedUnitarySystem20261001.ranksMatch A T) :
    letI : StarRing K:=d.starRing
    Problem18P34Control20261002Output.feasible (2*(a*a+b*b))
      (Problem18P34Frontend20261003Dense.degree (templates a b))
      (Problem18P34Frontend20261003Dense.rows (templates a b) (values F d A T)) ↔
        Problem18Assembly.RectUnitaryEquivalent A T := by
  letI : StarRing K:=d.starRing
  simp only [Problem18P34Control20261002Output.feasible,Problem18P34Frontend20261003Dense.rows_zeros]
  exact equivalence F d A T h

end
end Mathproof.Problem18P34Frontend20261003UnitaryPacked
end

-- Module 1395/1686: Mathproof.Meta.Problem18P34Frontend20261003Rank
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Frontend20261003Rank
open Problem18BoundedKernelGramBridge20260930
open Problem18BoundedComputedPreprocessing20261001 Problem18P34Input20261002Compression
open Problem18PolynomialCompression20261001 Problem18BoundedAllRankRecovery20260930
open Problem18BoundedEncoding20260930 Problem18UnitaryRootField20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

def ordinary (F : Matrix (Fin c) (Fin a×Fin b) K) : Nat :=
  (compress (rowFamily (Problem18P34Frontend20261003FiniteSystem.matrix F (marker c)))).1.length

def unitary (F : Matrix (Fin c) (Fin a×Fin b) K) : Nat :=
  (compress (rowFamily (Problem18P34Frontend20261003UnitarySystem.matrix F))).1.length

theorem ordinary_rank (F : Matrix (Fin c) (Fin a×Fin b) K) :
    ordinary F=(augmentedConstantMatrix F (marker c)).rank := by
  rw [ordinary,compressed_rank]
  exact Matrix.rank_submatrix _ (Equiv.refl _) (augmentedIndex a b)

theorem unitary_rank (F : Matrix (Fin c) (Fin a×Fin b) K) : unitary F=F.rank := by
  rw [unitary,compressed_rank]
  exact Matrix.rank_submatrix _ (Equiv.refl _) finProdFinEquiv.symm

theorem ordinary_test (F G : Matrix (Fin c) (Fin a×Fin b) K) :
    ordinary F=ordinary G ↔ ranksMatch F G=true := by
  rw [ranksMatch_correct,ordinary_rank,ordinary_rank]

theorem unitary_test (F G : Matrix (Fin c) (Fin a×Fin b) K) :
    unitary F=unitary G ↔ Problem18BoundedUnitarySystem20261001.ranksMatch F G=true := by
  simp [Problem18BoundedUnitarySystem20261001.ranksMatch,computedRank_correct,unitary_rank]

theorem ordinary_reject (F G : Matrix (Fin c) (Fin a×Fin b) K)
    (h : ordinary F≠ordinary G) : ¬Problem18OrthogonalAssembly.RectOrthogonalEquivalent F G := by
  intro he
  obtain ⟨x,hx⟩:=(Problem18P34Frontend20261003FiniteSystem.equivalence F G).mpr he
  have hn : ranksMatch F G≠true:=fun hh=>h ((ordinary_test F G).mpr hh)
  have hh:=hx (.const 1) (by simp [Problem18P34Frontend20261003FiniteSystem.equations,hn])
  exact one_ne_zero hh

theorem unitary_reject (d : UnitaryFieldData (K:=K) q) (F G : Matrix (Fin c) (Fin a×Fin b) K)
    (h : unitary F≠unitary G) :
    letI : StarRing K:=d.starRing
    ¬Problem18Assembly.RectUnitaryEquivalent F G := by
  letI : StarRing K:=d.starRing
  intro he
  obtain ⟨x,hx⟩:=(Problem18P34Frontend20261003UnitarySystem.equivalence d F G).mpr he
  have hn : Problem18BoundedUnitarySystem20261001.ranksMatch F G≠true:=fun hh=>h ((unitary_test F G).mpr hh)
  have hh:=hx (.const 1) (by simp [Problem18P34Frontend20261003UnitarySystem.equations,hn])
  exact one_ne_zero hh

end
end Mathproof.Problem18P34Frontend20261003Rank
end

-- Module 1396/1686: Mathproof.Meta.Problem18P34Frontend20261003Unitary
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P34Frontend20261003Unitary
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003UnitaryPacked
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18UnitaryRootField20260930 Problem18InvolutionNorm20260930
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

def sourceRank : String := "P34.rank.source"
def targetRank : String := "P34.rank.target"
def program [SolverSize K] [SolverBase K] (F : FieldPresentation K) (a b : Nat) : Com :=
  .ite (.eq (.var sourceRank) (.var targetRank))
    (Problem18P34Frontend20261003SubfieldSolve.program F (templates a b)
      (params (templates a b)) (scratch (templates a b))) (.write (.lit 0))
def cost [SolverSize K] (F : FieldPresentation K) (a b M : Nat) : Nat :=
  Problem18P34Frontend20261003Load.coefficient (templates a b)
    (params (templates a b)) (scratch (templates a b))*
      Problem18IMPConcreteEliminationBounds20261001.macroBudget F+
    Problem18P34Subfield20261003All.coefficient (2*(a*a+b*b)) (degree (templates a b))*
      Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F M+8

theorem run (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (A T : Matrix (Fin c) (Fin a×Fin b) K) :
    letI : SolverSize K:=⟨q⟩
    letI : SolverBase K:=⟨fixedField d.automorphism⟩
    letI : StarRing K:=d.starRing
    ∀(S B M : Nat) (σ : Env)
    (h : Problem18P34Frontend20261003SubfieldSolve.Storage F (2*(a*a+b*b)) (degree (templates a b)) S B M σ)
    (hnpos : 0<2*(a*a+b*b)) (hspace : space (templates a b) ≤ S) (hconst : constant (templates a b) ≤ B)
    (hth : Problem18P34Control20261002Certificate.threshold (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hbox : Problem18ComponentParameters20261001.boxSize (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots (2*(a*a+b*b)) (degree (templates a b)) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words (2*(a*a+b*b)) (degree (templates a b))<B)
    (hdata : ∀i,val F canonical names.q.WS σ (params (templates a b)+i.val)=(values F d A T i:K))
    (hsource : σ.vars sourceRank=Problem18P34Frontend20261003Rank.unitary A)
    (htarget : σ.vars targetRank=Problem18P34Frontend20261003Rank.unitary T)
    (hsB : σ.vars sourceRank<B) (htB : σ.vars targetRank<B) (hout : σ.out=[]),
    ∃τ,Run B (program F a b) σ τ (cost F a b M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18Assembly.RectUnitaryEquivalent A T))) := by
  letI : SolverSize K:=⟨q⟩
  letI : SolverBase K:=⟨fixedField d.automorphism⟩
  letI : StarRing K:=d.starRing
  intro S B M σ h hnpos hspace hconst hth hbox hsmallS hsmallB hdata hsource htarget hsB htB hout
  have hQ:SolverSize.card K=Fintype.card (base K) := by
    rw [←Nat.card_eq_fintype_card]
    exact d.fixed_card.symm
  have he:(Cond.eq (.var sourceRank) (.var targetRank)).evalB B σ=
      some (decide (Problem18P34Frontend20261003Rank.unitary A=Problem18P34Frontend20261003Rank.unitary T)) := by
    rw [evalB_condEq (evalB_var hsB) (evalB_var htB),hsource,htarget]
    by_cases hh:Problem18P34Frontend20261003Rank.unitary A=Problem18P34Frontend20261003Rank.unitary T <;> simp [hh]
  by_cases hrank:Problem18P34Frontend20261003Rank.unitary A=Problem18P34Frontend20261003Rank.unitary T
  · obtain ⟨τ,hr,ho⟩:=Problem18P34Frontend20261003SubfieldLayout.run F (templates a b) S B M (values F d A T) σ hQ
      h hnpos hspace hconst hth hbox hsmallS hsmallB hdata hout
    refine ⟨τ,(Run.ite_true (d:=.write (.lit 0)) (by simpa [hrank] using he) hr).mono ?_,?_⟩
    · simp only [cost,Cond.size,Expr.size];omega
    · rw [ho]
      simp only [feasible F d A T ((Problem18P34Frontend20261003Rank.unitary_test A T).mp hrank)]
  · have hfalse:=Problem18P34Frontend20261003Rank.unitary_reject d A T hrank
    have hw:=Run.write (σ:=σ) (evalB_lit (show 0<B by have :=h.seven;omega))
    refine ⟨_,(Run.ite_false (c:=Problem18P34Frontend20261003SubfieldSolve.program F (templates a b)
      (params (templates a b)) (scratch (templates a b))) (by simpa [hrank] using he) hw).mono ?_,?_⟩
    · simp only [cost,Cond.size,Expr.size];omega
    · simp [hout,hfalse,Problem18RAMAnswerCodec20261001.answerWords]
end
end Mathproof.Problem18P34Frontend20261003Unitary
end

-- Module 1397/1686: Mathproof.Meta.Problem18P34Frontend20261003Ordinary
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P34Frontend20261003Ordinary
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003Packed
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c : Nat}

def sourceRank : String := "P34.rank.source"
def targetRank : String := "P34.rank.target"
def program (F : FieldPresentation K) (a b : Nat) : Com :=
  .ite (.eq (.var sourceRank) (.var targetRank))
    (Problem18P34Frontend20261003Solve.program F (templates a b)
      (params (templates a b)) (scratch (templates a b))) (.write (.lit 0))
def cost (F : FieldPresentation K) (a b M : Nat) : Nat :=
  Problem18P34Frontend20261003Load.coefficient (templates a b)
    (params (templates a b)) (scratch (templates a b))*
      Problem18IMPConcreteEliminationBounds20261001.macroBudget F+
    Problem18P34Control20261002Output.coefficient (a*a+b*b) (degree (templates a b))*
      Problem18RecursiveWorkspaceCost20261002.scale F M+8

theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (A T : Matrix (Fin c) (Fin a×Fin b) K)
    (S B M : Nat) (σ : Env)
    (h : Problem18P34Frontend20261003Solve.Storage F (a*a+b*b) (degree (templates a b)) S B M σ)
    (hnpos : 0<a*a+b*b) (hspace : space (templates a b) ≤ S) (hconst : constant (templates a b) ≤ B)
    (hd : degree (templates a b)<B) (hn : a*a+b*b<B)
    (hth : Problem18P34Control20261002Certificate.threshold (a*a+b*b) (degree (templates a b))<B)
    (hbox : Problem18ComponentParameters20261001.boxSize (a*a+b*b) (degree (templates a b))+1<B)
    (hpow : (Problem18P34Control20261002Certificate.threshold (a*a+b*b) (degree (templates a b)))^(a*a+b*b)<B)
    (hdata : ∀i,val F canonical names.q.WS σ (params (templates a b)+i.val)=values A T i)
    (hsource : σ.vars sourceRank=Problem18P34Frontend20261003Rank.ordinary A)
    (htarget : σ.vars targetRank=Problem18P34Frontend20261003Rank.ordinary T)
    (hsB : σ.vars sourceRank<B) (htB : σ.vars targetRank<B) (hout : σ.out=[]) :
    ∃τ,Run B (program F a b) σ τ (cost F a b M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18OrthogonalAssembly.RectOrthogonalEquivalent A T))) := by
  have he:(Cond.eq (.var sourceRank) (.var targetRank)).evalB B σ=
      some (decide (Problem18P34Frontend20261003Rank.ordinary A=Problem18P34Frontend20261003Rank.ordinary T)) := by
    rw [evalB_condEq (evalB_var hsB) (evalB_var htB),hsource,htarget]
    by_cases hh:Problem18P34Frontend20261003Rank.ordinary A=Problem18P34Frontend20261003Rank.ordinary T <;> simp [hh]
  by_cases hrank:Problem18P34Frontend20261003Rank.ordinary A=Problem18P34Frontend20261003Rank.ordinary T
  · obtain ⟨τ,hr,ho⟩:=Problem18P34Frontend20261003Layout.run L F (templates a b) S B M (values A T) σ
      h hnpos hspace hconst hd hn hth hbox hpow hdata hout
    refine ⟨τ,(Run.ite_true (d:=.write (.lit 0)) (by simpa [hrank] using he) hr).mono ?_,?_⟩
    · simp only [cost,Cond.size,Expr.size];omega
    · rw [ho]
      simp only [feasible A T ((Problem18P34Frontend20261003Rank.ordinary_test A T).mp hrank)]
  · have hfalse:=Problem18P34Frontend20261003Rank.ordinary_reject A T hrank
    have hw:=Run.write (σ:=σ) (evalB_lit (show 0<B by have :=h.seven;omega))
    refine ⟨_,(Run.ite_false (c:=Problem18P34Frontend20261003Solve.program F (templates a b)
      (params (templates a b)) (scratch (templates a b))) (by simpa [hrank] using he) hw).mono ?_,?_⟩
    · simp only [cost,Cond.size,Expr.size];omega
    · simp [hout,hfalse,Problem18RAMAnswerCodec20261001.answerWords]
end
end Mathproof.Problem18P34Frontend20261003Ordinary
end

-- Module 1398/1686: Mathproof.Meta.Problem18P34Frontend20261003OrdinaryCost
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Frontend20261003OrdinaryCost
open Problem18AllFormatRoot20260930 Problem18P34Machine20261002Resources
open Problem18P34Frontend20261003Packed Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Ordinary
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def coefficient (a b : Nat) : Nat :=
  Problem18P34Frontend20261003Load.coefficient (templates a b)
    (params (templates a b)) (scratch (templates a b))*2012001+
      Problem18P34Control20261002Output.coefficient (a*a+b*b) (degree (templates a b))+8

theorem bound (F : FieldPresentation K) (a b S : Nat) :
    cost F a b (memory F S) ≤ coefficient a b*(S+2012004)*(bits (K:=K))^5 := by
  have ht:1 ≤ bits (K:=K):=(field_bounds F).1
  have hp:(bits (K:=K))^4 ≤ (bits (K:=K))^5:=Nat.pow_le_pow_right ht (by omega)
  have hm:=macro_bound F
  have hs:=scale_bound F S
  let D:=(S+2012004)*(bits (K:=K))^5
  have hd:1 ≤ D:=by
    have hh:1 ≤ (bits (K:=K))^5:=one_le_pow₀ ht
    dsimp [D]
    nlinarith
  have hb:(bits (K:=K))^5 ≤ D:=by dsimp [D];nlinarith
  have hmacro:Problem18IMPConcreteEliminationBounds20261001.macroBudget F ≤ 2012001*D:=
    hm.trans (Nat.mul_le_mul_left _ (hp.trans hb))
  have hload:=Nat.mul_le_mul_left
    (Problem18P34Frontend20261003Load.coefficient (templates a b)
      (params (templates a b)) (scratch (templates a b))) hmacro
  have hsolve:=Nat.mul_le_mul_left
    (Problem18P34Control20261002Output.coefficient (a*a+b*b) (degree (templates a b))) hs
  unfold cost coefficient
  dsimp only [D] at hload hd
  nlinarith
end Mathproof.Problem18P34Frontend20261003OrdinaryCost
end

-- Module 1401/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPUniformBanks20261002
section
/-!
# Uniform normalized banks

`ubankCom M q w` is one literal `Com`, the same for every `n, m, K, F`: the dimensions are the
runtime values of the registers `w.nR = n`, `w.mR = m`.  It zero-fills the bank region
`[L, (m+1)·L)` (`N = n+1+m`, `L = 5+N+m·N`) by a runtime loop of constant loads, then runs a
loop over `k < m·m` with `j = k / m`, `i = k % m` that writes, in bank `j` at `(j+1)·L`, the
query one at `5+n`, the identity one at coordinate `n+1+i` of row `i`, the pivot one at
coordinate `n` of row `i` when `i = j`, and copies column `i` of the matrix (slots
`5+i·n, …`) into the first `n` coordinates of row `i`.  Finally `q.N := N`, `q.n := n+1`,
`q.c := m`.  Claude lane, 2026-10-02.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Mathproof.Problem18ClaudeIMPUniformBanks20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeIMPNormalizedBanks20261001

/-! ## Registers -/

/-- The loop registers of the bank builder. `nR`, `mR` are inputs. -/
structure UNames where
  nR : String
  mR : String
  NR : String
  LR : String
  tot : String
  s : String
  k : String
  j : String
  i : String
  bb : String
  base : String
  src : String
  ci : String

def UNames.list (w : UNames) : List String :=
  [w.nR, w.mR, w.NR, w.LR, w.tot, w.s, w.k, w.j, w.i, w.bb, w.base, w.src, w.ci]

/-- The registers are distinct, avoid the field-macro registers and the control registers. -/
structure UNames.Valid (r : FieldNames) (q : RNames) (w : UNames) : Prop where
  nodup : w.list.Nodup
  reg : ∀ x ∈ w.list, x ∉ regNames r
  ctl : ∀ x ∈ w.list, x ∉ q.list

theorem UNames.Valid.ne_ctl {r : FieldNames} {q : RNames} {w : UNames} (hw : w.Valid r q)
    {x y : String} (hx : x ∈ w.list) (hy : y ∈ q.list) : x ≠ y := fun h => hw.ctl x hx (h ▸ hy)

theorem UNames.Valid.ctl_ne {r : FieldNames} {q : RNames} {w : UNames} (hw : w.Valid r q)
    {x y : String} (hx : x ∈ q.list) (hy : y ∈ w.list) : x ≠ y := fun h => hw.ctl y hy (h ▸ hx)

/-- Discharges `x ≠ y` for two distinct listed registers. -/
syntax "wdisch " term : tactic
macro_rules
  | `(tactic| wdisch $hw) => `(tactic| first
      | (refine UNames.Valid.ne_ctl $hw ?_ ?_ <;> (simp [UNames.list, RNames.list]; done))
      | (refine UNames.Valid.ctl_ne $hw ?_ ?_ <;> (simp [UNames.list, RNames.list]; done))
      | (intro hh; have hnd := ($hw).nodup; simp [UNames.list, hh] at hnd; done))

theorem vars_setVar_same (σ : Env) (x : String) (v : ℕ) : (σ.setVar x v).vars x = v := by simp

theorem vars_setVar_other {σ : Env} {x y : String} {v : ℕ} (h : y ≠ x) :
    (σ.setVar x v).vars y = σ.vars y := by simp [h]

theorem evalB_var_eq {B : ℕ} {σ : Env} {x : String} {v : ℕ} (h : σ.vars x = v) (hv : v < B) :
    (Expr.var x).evalB B σ = some v := by
  rw [← h]; exact evalB_var (by rw [h]; exact hv)

theorem evalB_bin_eq {B : ℕ} {σ : Env} {op : Bop} {e f : Expr} {a b v : ℕ}
    (he : e.evalB B σ = some a) (hf : f.evalB B σ = some b) (h : op.apply a b = v) (hv : v < B) :
    (Expr.bin op e f).evalB B σ = some v := by
  rw [← h]; exact evalB_bin he hf (by rw [h]; exact hv)

theorem evalB_mul_eq {B : ℕ} {σ : Env} {e f : Expr} {a b v : ℕ}
    (he : e.evalB B σ = some a) (hf : f.evalB B σ = some b) (h : a * b = v) (hv : v < B) :
    (Expr.bin .mul e f).evalB B σ = some v := evalB_bin_eq he hf h hv

theorem evalB_div_eq {B : ℕ} {σ : Env} {e f : Expr} {a b v : ℕ}
    (he : e.evalB B σ = some a) (hf : f.evalB B σ = some b) (h : a / b = v) (hv : v < B) :
    (Expr.bin .div e f).evalB B σ = some v := evalB_bin_eq he hf h hv

theorem evalB_sub_eq {B : ℕ} {σ : Env} {e f : Expr} {a b v : ℕ}
    (he : e.evalB B σ = some a) (hf : f.evalB B σ = some b) (h : a - b = v) (hv : v < B) :
    (Expr.bin .sub e f).evalB B σ = some v := evalB_bin_eq he hf h hv

theorem evalB_plus_eq {B : ℕ} {σ : Env} {e f : Expr} {a b v : ℕ}
    (he : e.evalB B σ = some a) (hf : f.evalB B σ = some b) (h : a + b = v) (hv : v < B) :
    (plus e f).evalB B σ = some v := by
  unfold plus; exact evalB_bin_eq he hf h hv

/-! ## The program -/

def jExpr (w : UNames) : Expr := .bin .div (.var w.k) (.var w.mR)
def iExpr (w : UNames) : Expr := .bin .sub (.var w.k) (.bin .mul (.var w.j) (.var w.mR))
def bbExpr (w : UNames) : Expr := .bin .mul (plus (.var w.j) (.lit 1)) (.var w.LR)
/-- The query slot `bb + 5 + n`. -/
def qExpr (w : UNames) : Expr := plus (plus (.var w.bb) (.lit 5)) (.var w.nR)
/-- The start of row `i` of the bank. -/
def baseExpr (w : UNames) : Expr :=
  plus (plus (plus (.var w.bb) (.lit 5)) (.var w.NR)) (.bin .mul (.var w.i) (.var w.NR))
/-- Coordinate `n + 1 + i` of row `i`. -/
def eExpr (w : UNames) : Expr := plus (plus (plus (.var w.base) (.var w.nR)) (.lit 1)) (.var w.i)
/-- Coordinate `n` of row `i`. -/
def dExpr (w : UNames) : Expr := plus (.var w.base) (.var w.nR)
/-- Column `i` of the matrix. -/
def srcExpr (w : UNames) : Expr := plus (.lit 5) (.bin .mul (.var w.i) (.var w.nR))
def kCond (w : UNames) : Cond := .lt (.var w.k) (.bin .mul (.var w.mR) (.var w.mR))

def usetup (q : RNames) (w : UNames) : Com :=
  .seq (.assign w.NR (plus (plus (.var w.nR) (.lit 1)) (.var w.mR)))
    (.seq (.assign w.LR (plus (plus (.lit 5) (.var w.NR)) (.bin .mul (.var w.mR) (.var w.NR))))
      (.seq (.assign w.tot (.bin .mul (plus (.var w.mR) (.lit 1)) (.var w.LR)))
        (.assign q.N (.var w.nR))))

def zeroBody (r : FieldNames) (q : RNames) (w : UNames) : Com :=
  .seq (constLoad r q w.ci (.var w.s) 0) (.assign w.s (plus (.var w.s) (.lit 1)))

def zeroFill (r : FieldNames) (q : RNames) (w : UNames) : Com :=
  .seq (.assign w.s (.var w.LR)) (.while (.lt (.var w.s) (.var w.tot)) (zeroBody r q w))

section prog
variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def ubody (M : FieldMacros F r) (q : RNames) (w : UNames) : Com :=
  .seq (.assign w.j (jExpr w))
  (.seq (.assign w.i (iExpr w))
  (.seq (.assign w.bb (bbExpr w))
  (.seq (constLoad r q w.ci (qExpr w) 1)
  (.seq (.assign w.base (baseExpr w))
  (.seq (constLoad r q w.ci (eExpr w) 1)
  (.seq (.ite (.eq (.var w.i) (.var w.j)) (constLoad r q w.ci (dExpr w) 1) .skip)
  (.seq (.assign w.src (srcExpr w))
  (.seq (copyLoop M q (.var w.base) (.var w.src))
        (.assign w.k (plus (.var w.k) (.lit 1)))))))))))

def ufinish (q : RNames) (w : UNames) : Com :=
  .seq (.assign q.N (.var w.NR))
    (.seq (.assign q.n (plus (.var w.nR) (.lit 1))) (.assign q.c (.var w.mR)))

/-- **The uniform bank builder**: one literal command. -/
def ubankCom (M : FieldMacros F r) (q : RNames) (w : UNames) : Com :=
  .seq (usetup q w) (.seq (zeroFill r q w) (.seq (.assign w.k (.lit 0))
    (.seq (.while (kCond w) (ubody M q w)) (ufinish q w))))

def zeroStep (w : UNames) (e : ℕ) : ℕ := constCost (.var w.s) e + 4

def zeroCost (w : UNames) (e n m : ℕ) : ℕ := 2 + ((4 + zeroStep w e) * (m * bankL n m) + 4)

def bodyCost (M : FieldMacros F r) (w : UNames) (n : ℕ) : ℕ :=
  4 + 6 + 6 + constCost (qExpr w) F.e + 10 + constCost (eExpr w) F.e +
    (4 + constCost (dExpr w) F.e) + 6 + copyCost M (.var w.base) (.var w.src) n + 4

/-- The exact cost bound of `ubankCom`. -/
def ubankCost (M : FieldMacros F r) (w : UNames) (n m : ℕ) : ℕ :=
  22 + zeroCost w F.e n m + 2 + ((6 + bodyCost M w n) * (m * m) + 6) + 8

end prog

/-! ## The values -/

section vals
variable {K : Type} [Field K]

/-- Coordinate `t` of row `i` of bank `j`: `A(·,i) ‖ δ(i,j) ‖ e_i`. -/
def rowVal {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j i t : ℕ) : K :=
  if h : t < n ∧ i < m then A ⟨t, h.1⟩ ⟨i, h.2⟩
  else if t = n then (if i = j then 1 else 0) else if t = n + 1 + i then 1 else 0

/-- Offset `s` of bank `j` after `k` steps of the row loop. -/
def slotGoal {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (k j s : ℕ) : K :=
  if s < 5 then 0
  else if s < 5 + bankN n m then (if s - 5 = n ∧ j * m < k then 1 else 0)
  else if j * m + (s - (5 + bankN n m)) / bankN n m < k then
    rowVal A j ((s - (5 + bankN n m)) / bankN n m) ((s - (5 + bankN n m)) % bankN n m)
  else 0

/-- The whole workspace after `k` steps of the row loop; `h` outside the bank region. -/
def memGoal {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K) (k a : ℕ) : K :=
  if bankL n m ≤ a ∧ a < (m + 1) * bankL n m then
    slotGoal A k (a / bankL n m - 1) (a % bankL n m)
  else h a

/-- The effect of one step `(j, i)` of the row loop on the workspace `g`. -/
def bodyVal (g : ℕ → K) (n m j i a : ℕ) : K :=
  if (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m ≤ a ∧
      a < (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n then
    g (5 + i * n + (a - ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m)))
  else if i = j ∧ a = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n then 1
  else if a = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n + 1 + i then 1
  else if a = (j + 1) * bankL n m + 5 + n then 1
  else g a

theorem bankN_eq (n m : ℕ) : bankN n m = n + 1 + m := rfl
theorem bankL_eq (n m : ℕ) : bankL n m = 5 + bankN n m + m * bankN n m := rfl

theorem rowVal_lt {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j : ℕ) {i t : ℕ} (ht : t < n)
    (hi : i < m) : rowVal A j i t = A ⟨t, ht⟩ ⟨i, hi⟩ := by
  unfold rowVal; rw [dif_pos ⟨ht, hi⟩]

theorem rowVal_n {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j i : ℕ) :
    rowVal A j i n = if i = j then 1 else 0 := by
  unfold rowVal; rw [dif_neg (by pomega), if_pos rfl]

theorem rowVal_e {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j i u : ℕ) :
    rowVal A j i (n + 1 + u) = if u = i then 1 else 0 := by
  unfold rowVal
  rw [dif_neg (by pomega), if_neg (by pomega)]
  by_cases h : u = i
  · rw [if_pos (by pomega), if_pos h]
  · rw [if_neg (by pomega), if_neg h]

theorem slotGoal_scratch {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (k j : ℕ) {s : ℕ} (hs : s < 5) :
    slotGoal A k j s = 0 := by
  unfold slotGoal; rw [if_pos hs]

theorem slotGoal_query {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (k j : ℕ) {t : ℕ}
    (ht : t < bankN n m) : slotGoal A k j (5 + t) = if t = n ∧ j * m < k then 1 else 0 := by
  unfold slotGoal; rw [if_neg (by pomega), if_pos (by pomega), Nat.add_sub_cancel_left]

theorem slotGoal_row {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (k j I : ℕ) {t : ℕ}
    (ht : t < bankN n m) :
    slotGoal A k j (5 + bankN n m + I * bankN n m + t) =
      if j * m + I < k then rowVal A j I t else 0 := by
  obtain ⟨hd, hm⟩ := divmod_row (i := I) ht
  have e : 5 + bankN n m + I * bankN n m + t - (5 + bankN n m) = I * bankN n m + t := by pomega
  unfold slotGoal; rw [if_neg (by pomega), if_neg (by pomega), e, hd, hm]

theorem slotGoal_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j s : ℕ) :
    slotGoal A 0 j s = 0 := by
  unfold slotGoal
  split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; pomega) | simp_all

theorem slot_cases {n m S : ℕ} (hS : S < bankL n m) :
    S < 5 ∨ (∃ t, t < bankN n m ∧ S = 5 + t) ∨
      (∃ I t, I < m ∧ t < bankN n m ∧ S = 5 + bankN n m + I * bankN n m + t) := by
  have hN0 : 0 < bankN n m := by unfold bankN; pomega
  have hL := bankL_eq n m
  by_cases h5 : S < 5
  · exact Or.inl h5
  by_cases hq : S < 5 + bankN n m
  · exact Or.inr (Or.inl ⟨S - 5, by pomega, by pomega⟩)
  refine Or.inr (Or.inr ⟨(S - (5 + bankN n m)) / bankN n m, (S - (5 + bankN n m)) % bankN n m,
    (Nat.div_lt_iff_lt_mul hN0).mpr (by pomega), Nat.mod_lt _ hN0, ?_⟩)
  have := Nat.div_add_mod (S - (5 + bankN n m)) (bankN n m)
  rw [Nat.mul_comm] at this
  pomega

theorem region_decomp {n m a : ℕ} (h : bankL n m ≤ a ∧ a < (m + 1) * bankL n m) :
    ∃ J S, J < m ∧ S < bankL n m ∧ a = (J + 1) * bankL n m + S := by
  have hL0 : 0 < bankL n m := by unfold bankL; pomega
  have h1 : 1 ≤ a / bankL n m := (Nat.le_div_iff_mul_le hL0).mpr (by pomega)
  refine ⟨a / bankL n m - 1, a % bankL n m, ?_, Nat.mod_lt _ hL0, ?_⟩
  · have := (Nat.div_lt_iff_lt_mul hL0).mpr h.2; pomega
  · have e : a / bankL n m - 1 + 1 = a / bankL n m := by pomega
    rw [e, Nat.mul_comm]; exact (Nat.div_add_mod a (bankL n m)).symm

theorem memGoal_at {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K) (k : ℕ) {J S : ℕ}
    (hJ : J < m) (hS : S < bankL n m) :
    memGoal h A k ((J + 1) * bankL n m + S) = slotGoal A k J S := by
  obtain ⟨hd, hm⟩ := divmod_row (i := J + 1) hS
  have h1 : bankL n m ≤ (J + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
  have h2 : (J + 1) * bankL n m + bankL n m ≤ (m + 1) * bankL n m := by
    have := Nat.mul_le_mul_right (bankL n m) (show J + 1 + 1 ≤ m + 1 by pomega)
    have e : (J + 1 + 1) * bankL n m = (J + 1) * bankL n m + bankL n m := by ring
    pomega
  unfold memGoal; rw [if_pos ⟨by pomega, by pomega⟩, hd, hm, Nat.add_sub_cancel]

theorem memGoal_out {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K) (k : ℕ) {a : ℕ}
    (ha : ¬ (bankL n m ≤ a ∧ a < (m + 1) * bankL n m)) : memGoal h A k a = h a := by
  unfold memGoal; rw [if_neg ha]

theorem mul_sep {L J j : ℕ} (hJ : J ≠ j) : J * L + L ≤ j * L ∨ j * L + L ≤ J * L := by
  rcases Nat.lt_or_gt_of_ne hJ with h | h
  · left
    have := Nat.mul_le_mul_right L (show J + 1 ≤ j by pomega)
    have e : (J + 1) * L = J * L + L := by ring
    pomega
  · right
    have := Nat.mul_le_mul_right L (show j + 1 ≤ J by pomega)
    have e : (j + 1) * L = j * L + L := by ring
    pomega

theorem idx_eq {m J j x i : ℕ} (hx : x < m) (hi : i < m) (h : J * m + x = j * m + i) : J = j := by
  have h1 := (divmod_row (N := m) (i := J) hx).1
  have h2 := (divmod_row (N := m) (i := j) hi).1
  rw [h] at h1; pomega

end vals


section vals2
variable {K : Type} [Field K]

theorem bodyVal_congr {g g' : ℕ → K} {Sn n m j i a : ℕ} (hg : ∀ s < Sn, g s = g' s)
    (ha : a < Sn) (hsrc : 5 + i * n + n ≤ Sn) :
    bodyVal g n m j i a = bodyVal g' n m j i a := by
  unfold bodyVal
  split_ifs with h1
  · exact hg _ (by pomega)
  all_goals first | rfl | exact hg a ha

/-- **One step of the row loop** on the abstract workspace. -/
theorem goal_step {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K)
    (hA : ∀ t i (ht : t < n) (hi : i < m), h (5 + i * n + t) = A ⟨t, ht⟩ ⟨i, hi⟩)
    {j i : ℕ} (hj : j < m) (hi : i < m) (a : ℕ) :
    bodyVal (memGoal h A (j * m + i)) n m j i a = memGoal h A (j * m + i + 1) a := by
  have hN := bankN_eq n m
  have hL := bankL_eq n m
  have hRN : i * bankN n m + bankN n m ≤ m * bankN n m := by
    have := Nat.mul_le_mul_right (bankN n m) (show i + 1 ≤ m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hin : i * n + n ≤ m * bankN n m := by
    have h1 := Nat.mul_le_mul_right n (show i + 1 ≤ m by pomega)
    have h2 := Nat.mul_le_mul_left m (show n ≤ bankN n m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at h1; pomega
  have hPL : bankL n m ≤ (j + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
  have hPT : (j + 1) * bankL n m + bankL n m ≤ (m + 1) * bankL n m := by
    have := Nat.mul_le_mul_right (bankL n m) (show j + 1 + 1 ≤ m + 1 by pomega)
    have e : (j + 1 + 1) * bankL n m = (j + 1) * bankL n m + bankL n m := by ring
    pomega
  by_cases hreg : bankL n m ≤ a ∧ a < (m + 1) * bankL n m
  · obtain ⟨J, S, hJ, hS, rfl⟩ := region_decomp hreg
    rw [memGoal_at h A _ hJ hS]
    by_cases hJj : J = j
    · subst hJj
      rcases slot_cases hS with hs5 | ⟨t, ht, rfl⟩ | ⟨I, t, hI, ht, rfl⟩
      · unfold bodyVal
        rw [if_neg (by pomega), if_neg (by pomega), if_neg (by pomega), if_neg (by pomega),
          memGoal_at h A _ hJ hS, slotGoal_scratch _ _ _ hs5, slotGoal_scratch _ _ _ hs5]
      · unfold bodyVal
        rw [if_neg (by pomega), if_neg (by pomega), if_neg (by pomega), slotGoal_query _ _ _ ht]
        by_cases htn : t = n
        · rw [if_pos (by pomega), if_pos ⟨htn, by pomega⟩]
        · rw [if_neg (by pomega), memGoal_at h A _ hJ hS, slotGoal_query _ _ _ ht,
            if_neg (fun hh => htn hh.1), if_neg (fun hh => htn hh.1)]
      · rw [slotGoal_row _ _ _ _ ht]
        by_cases hIi : I = i
        · subst hIi
          rw [if_pos (by pomega)]
          unfold bodyVal
          by_cases htn : t < n
          · rw [if_pos ⟨by pomega, by pomega⟩]
            rw [show (J + 1) * bankL n m + (5 + bankN n m + I * bankN n m + t) -
                ((J + 1) * bankL n m + 5 + bankN n m + I * bankN n m) = t by pomega]
            have hlow : ¬ (bankL n m ≤ 5 + I * n + t ∧ 5 + I * n + t < (m + 1) * bankL n m) := by
              pomega
            rw [memGoal_out h A _ hlow, hA t I htn hI, rowVal_lt A J htn hI]
          · rw [if_neg (by pomega)]
            by_cases hte : t = n
            · by_cases hij : I = J
              · rw [if_pos ⟨hij, by pomega⟩, hte, rowVal_n, if_pos hij]
              · rw [if_neg (fun hh => hij hh.1), if_neg (by pomega), if_neg (by pomega),
                  memGoal_at h A _ hJ hS, slotGoal_row _ _ _ _ ht, if_neg (by pomega), hte,
                  rowVal_n, if_neg hij]
            · obtain ⟨u, rfl⟩ : ∃ u, t = n + 1 + u := ⟨t - (n + 1), by pomega⟩
              rw [if_neg (by pomega), rowVal_e]
              by_cases hui : u = I
              · rw [if_pos (by pomega), if_pos hui]
              · rw [if_neg (by pomega), if_neg (by pomega), memGoal_at h A _ hJ hS,
                  slotGoal_row _ _ _ _ ht, if_neg (by pomega), if_neg hui]
        · have hsep := mul_sep (L := bankN n m) hIi
          unfold bodyVal
          rw [if_neg (by pomega), if_neg (by pomega), if_neg (by pomega), if_neg (by pomega),
            memGoal_at h A _ hJ hS, slotGoal_row _ _ _ _ ht]
          by_cases hlt : I < i
          · rw [if_pos (by pomega), if_pos (by pomega)]
          · rw [if_neg (by pomega), if_neg (by pomega)]
    · have hsep := mul_sep (L := bankL n m) (show J + 1 ≠ j + 1 by pomega)
      unfold bodyVal
      rw [if_neg (by pomega), if_neg (by pomega), if_neg (by pomega), if_neg (by pomega),
        memGoal_at h A _ hJ hS]
      rcases slot_cases hS with hs5 | ⟨t, ht, rfl⟩ | ⟨I, t, hI, ht, rfl⟩
      · rw [slotGoal_scratch _ _ _ hs5, slotGoal_scratch _ _ _ hs5]
      · have hne : J * m ≠ j * m + i := fun hh => hJj (idx_eq (x := 0) (by pomega) hi (by pomega))
        rw [slotGoal_query _ _ _ ht, slotGoal_query _ _ _ ht]
        by_cases hc : t = n ∧ J * m < j * m + i
        · rw [if_pos hc, if_pos ⟨hc.1, by pomega⟩]
        · rw [if_neg hc, if_neg (by pomega)]
      · have hne : J * m + I ≠ j * m + i := fun hh => hJj (idx_eq hI hi hh)
        rw [slotGoal_row _ _ _ _ ht, slotGoal_row _ _ _ _ ht]
        by_cases hlt : J * m + I < j * m + i
        · rw [if_pos hlt, if_pos (by pomega)]
        · rw [if_neg hlt, if_neg (by pomega)]
  · unfold bodyVal
    rw [if_neg (by pomega), if_neg (by pomega), if_neg (by pomega), if_neg (by pomega),
      memGoal_out h A _ hreg, memGoal_out h A _ hreg]

theorem goal_final_scratch {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K) (k : ℕ)
    {j s : ℕ} (hj : j < m) (hs : s < 5) : memGoal h A k ((j + 1) * bankL n m + s) = 0 := by
  rw [memGoal_at h A _ hj (by unfold bankL; pomega), slotGoal_scratch _ _ _ hs]

theorem goal_final_query {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K)
    {j t : ℕ} (hj : j < m) (ht : t < bankN n m) :
    memGoal h A (m * m) ((j + 1) * bankL n m + 5 + t) = if t = n then 1 else 0 := by
  have e : (j + 1) * bankL n m + 5 + t = (j + 1) * bankL n m + (5 + t) := by pomega
  have hjm : j * m < m * m := by
    have := Nat.mul_le_mul_right m (show j + 1 ≤ m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at this; pomega
  rw [e, memGoal_at h A _ hj (by unfold bankL; pomega), slotGoal_query _ _ _ ht]
  by_cases htn : t = n
  · rw [if_pos ⟨htn, hjm⟩, if_pos htn]
  · rw [if_neg (fun hh => htn hh.1), if_neg htn]

theorem goal_final_row {n m : ℕ} (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K)
    {j i t : ℕ} (hj : j < m) (hi : i < m) (ht : t < bankN n m) :
    memGoal h A (m * m) ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + t) =
      rowVal A j i t := by
  have hRN : i * bankN n m + bankN n m ≤ m * bankN n m := by
    have := Nat.mul_le_mul_right (bankN n m) (show i + 1 ≤ m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have e : (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + t =
      (j + 1) * bankL n m + (5 + bankN n m + i * bankN n m + t) := by pomega
  have hjm : j * m + m ≤ m * m := by
    have := Nat.mul_le_mul_right m (show j + 1 ≤ m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at this; pomega
  rw [e, memGoal_at h A _ hj (by unfold bankL; pomega), slotGoal_row _ _ _ _ ht,
    if_pos (by pomega)]

end vals2


/-! ## Runs -/

section runs
variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

theorem usetup_run (q : RNames) (hq : q.Valid r) (w : UNames) (hw : w.Valid r q)
    {Sn B : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {n m : ℕ}
    (hn : σ.vars w.nR = n) (hm : σ.vars w.mR = m) (hcap : (m + 1) * bankL n m ≤ Sn) :
    ∃ σ1, Run B (usetup q w) σ σ1 22 ∧ Slots F r q.WS Sn B σ1 ∧
      σ1.vars w.nR = n ∧ σ1.vars w.mR = m ∧ σ1.vars w.NR = bankN n m ∧
      σ1.vars w.LR = bankL n m ∧ σ1.vars w.tot = (m + 1) * bankL n m ∧ σ1.vars q.N = n ∧
      (∀ x, x ≠ w.NR → x ≠ w.LR → x ≠ w.tot → x ≠ q.N → σ1.vars x = σ.vars x) ∧
      (∀ a, val F r q.WS σ1 a = val F r q.WS σ a) ∧ σ1.arrs = σ.arrs ∧ σ1.inp = σ.inp ∧
      σ1.out = σ.out := by
  have hSB := hS.slots_word
  have hLT : bankL n m ≤ (m + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
  have hL := bankL_eq n m
  have hN := bankN_eq n m
  have hmN : m ≤ bankN n m := by pomega
  have hmm : m * bankN n m ≤ bankL n m := by pomega
  have hNW : w.NR ≠ q.WS := hw.ne_ctl (by simp [UNames.list]) q.WS_mem
  have hLW : w.LR ≠ q.WS := hw.ne_ctl (by simp [UNames.list]) q.WS_mem
  have hTW : w.tot ≠ q.WS := hw.ne_ctl (by simp [UNames.list]) q.WS_mem
  have hQW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hQS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have e1 : (plus (plus (.var w.nR) (.lit 1)) (.var w.mR)).evalB B σ = some (bankN n m) :=
    evalB_plus_eq (evalB_plus_eq (evalB_var_eq hn (by pomega)) (evalB_lit (by pomega)) rfl
      (by pomega)) (evalB_var_eq hm (by pomega)) rfl (by pomega)
  set σa := σ.setVar w.NR (bankN n m) with hσa
  have e2 : (plus (plus (.lit 5) (.var w.NR)) (.bin .mul (.var w.mR) (.var w.NR))).evalB B σa =
      some (bankL n m) := by
    have hNa : σa.vars w.NR = bankN n m := by simp [hσa]
    have hma : σa.vars w.mR = m := by
      rw [hσa, vars_setVar_other (by wdisch hw)]; exact hm
    exact evalB_plus_eq (evalB_plus_eq (evalB_lit (by pomega)) (evalB_var_eq hNa (by pomega)) rfl
      (by pomega)) (evalB_mul_eq (evalB_var_eq hma (by pomega)) (evalB_var_eq hNa (by pomega)) rfl
      (by pomega)) rfl (by pomega)
  set σb := σa.setVar w.LR (bankL n m) with hσb
  have e3 : (Expr.bin .mul (plus (.var w.mR) (.lit 1)) (.var w.LR)).evalB B σb =
      some ((m + 1) * bankL n m) := by
    have hLb : σb.vars w.LR = bankL n m := by simp [hσb]
    have hmb : σb.vars w.mR = m := by
      rw [hσb, vars_setVar_other (by wdisch hw), hσa, vars_setVar_other (by wdisch hw)]; exact hm
    exact evalB_mul_eq (evalB_plus_eq (evalB_var_eq hmb (by pomega)) (evalB_lit (by pomega)) rfl
      (by pomega)) (evalB_var_eq hLb (by pomega)) rfl (by pomega)
  set σc := σb.setVar w.tot ((m + 1) * bankL n m) with hσc
  have e4 : (Expr.var w.nR).evalB B σc = some n := by
    have hnc : σc.vars w.nR = n := by
      rw [hσc, vars_setVar_other (by wdisch hw), hσb, vars_setVar_other (by wdisch hw), hσa,
        vars_setVar_other (by wdisch hw)]; exact hn
    exact evalB_var_eq hnc (by pomega)
  refine ⟨σc.setVar q.N n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Run.assign e1).seq ((Run.assign e2).seq ((Run.assign e3).seq
      (Run.assign e4)))).mono (le_of_eq ?_)
    simp only [plus, Expr.size]
  · exact Slots.setVar F r (Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS
      (hw.reg _ (by simp [UNames.list])) hNW _) (hw.reg _ (by simp [UNames.list])) hLW _)
      (hw.reg _ (by simp [UNames.list])) hTW _) hQS hQW _
  · rw [vars_setVar_other (by wdisch hw), hσc, vars_setVar_other (by wdisch hw), hσb,
      vars_setVar_other (by wdisch hw), hσa, vars_setVar_other (by wdisch hw)]; exact hn
  · rw [vars_setVar_other (by wdisch hw), hσc, vars_setVar_other (by wdisch hw), hσb,
      vars_setVar_other (by wdisch hw), hσa, vars_setVar_other (by wdisch hw)]; exact hm
  · rw [vars_setVar_other (by wdisch hw), hσc, vars_setVar_other (by wdisch hw), hσb,
      vars_setVar_other (by wdisch hw), hσa, vars_setVar_same]
  · rw [vars_setVar_other (by wdisch hw), hσc, vars_setVar_other (by wdisch hw), hσb,
      vars_setVar_same]
  · rw [vars_setVar_other (by wdisch hw), hσc, vars_setVar_same]
  · rw [vars_setVar_same]
  · intro x h1 h2 h3 h4
    rw [vars_setVar_other h4, hσc, vars_setVar_other h3, hσb, vars_setVar_other h2, hσa,
      vars_setVar_other h1]
  · intro a
    rw [val_setVar F r hQW, hσc, val_setVar F r hTW, hσb, val_setVar F r hLW, hσa,
      val_setVar F r hNW]
  · rfl
  · rfl
  · rfl

theorem uzero_run (q : RNames) (hq : q.Valid r) (w : UNames) (hw : w.Valid r q)
    {Sn B : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {L T : ℕ} (hLv : σ.vars w.LR = L)
    (hTv : σ.vars w.tot = T) (hLT : L ≤ T) (hT : T ≤ Sn) :
    ∃ τ, Run B (zeroFill r q w) σ τ (2 + ((4 + zeroStep w F.e) * (T - L) + 4)) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ a < Sn, val F r q.WS τ a = if L ≤ a ∧ a < T then 0 else val F r q.WS σ a) ∧
      (∀ x, x ≠ w.s → x ≠ w.ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hsS : w.s ∉ regNames r := hw.reg _ (by simp [UNames.list])
  have hsW : w.s ≠ q.WS := hw.ne_ctl (by simp [UNames.list]) q.WS_mem
  have hciS : w.ci ∉ regNames r := hw.reg _ (by simp [UNames.list])
  have hciW : w.ci ≠ q.WS := hw.ne_ctl (by simp [UNames.list]) q.WS_mem
  have hsci : w.s ≠ w.ci := by wdisch hw
  have hts : w.tot ≠ w.s := by wdisch hw
  have htc : w.tot ≠ w.ci := by wdisch hw
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ L ≤ τ.vars w.s ∧ τ.vars w.s ≤ T ∧
    (∀ x, x ≠ w.s → x ≠ w.ci → τ.vars x = σ.vars x) ∧
    (∀ a < Sn, val F r q.WS τ a = if L ≤ a ∧ a < τ.vars w.s then 0 else val F r q.WS σ a) ∧
    (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar w.s L) := by
    refine ⟨Slots.setVar F r hS hsS hsW L, by simp, by simp; pomega, ?_, ?_, fun _ _ => rfl,
      rfl, rfl⟩
    · intro x h1 _; rw [vars_setVar_other h1]
    · intro a _
      rw [val_setVar F r hsW, vars_setVar_same, if_neg (by pomega)]
  have htot : ∀ τ, I τ → τ.vars w.tot = T := fun τ hτ => by rw [hτ.2.2.2.1 _ hts htc, hTv]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var w.s) (.var w.tot)).evalB B τ = some v :=
    fun τ hτ => evalB_condLt_vars (by have := hτ.2.2.1; pomega) (by rw [htot τ hτ]; pomega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var w.s) (.var w.tot)).evalB B τ = some true →
      ∃ τ', Run B (zeroBody r q w) τ τ' (zeroStep w F.e) ∧ I τ' ∧
        T - τ'.vars w.s < T - τ.vars w.s := by
    intro τ hτ hc
    have hT' := htot τ hτ
    obtain ⟨hSτ, hL1, hle, hfix, hval, harr, hinp, hout⟩ := hτ
    have hlt : τ.vars w.s < T := by
      rw [evalB_condLt (evalB_var (by pomega)) (evalB_var (by rw [hT']; pomega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hT'] at hc; exact hc
    obtain ⟨τ1, r1, hS1, hv1, hk1, hfix1, harr1, hinp1, hout1⟩ :=
      const_run q w.ci hciS hciW [w.s] (by simp; exact hsci) (.var w.s) (by simp [VarsIn]) hSτ
        (evalB_var (by pomega)) (by pomega) (v := 0) F.prime.pos
    have hs1 : τ1.vars w.s = τ.vars w.s := hfix1 _ hsci
    have hinc : (plus (.var w.s) (.lit 1)).evalB B τ1 = some (τ.vars w.s + 1) :=
      evalB_plus_eq (evalB_var_eq hs1 (by pomega)) (evalB_lit (by pomega)) rfl (by pomega)
    refine ⟨τ1.setVar w.s (τ.vars w.s + 1), (r1.seq (Run.assign hinc)).mono ?_,
      ⟨Slots.setVar F r hS1 hsS hsW _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · unfold zeroStep; simp only [plus, Expr.size]; pomega
    · rw [vars_setVar_same]; pomega
    · rw [vars_setVar_same]; pomega
    · intro x h1 h2; rw [vars_setVar_other h1, hfix1 x h2, hfix x h1 h2]
    · intro a ha
      rw [val_setVar F r hsW, vars_setVar_same]
      by_cases hae : a = τ.vars w.s
      · rw [if_pos ⟨by pomega, by pomega⟩, hae, hv1, Nat.cast_zero]
      · rw [hk1 a ha hae, hval a ha]
        by_cases hlo : L ≤ a ∧ a < τ.vars w.s
        · rw [if_pos hlo, if_pos ⟨hlo.1, by pomega⟩]
        · rw [if_neg hlo, if_neg (by pomega)]
    · intro a ha; simp only [arrs_setVar]; rw [harr1 a ha, harr a ha]
    · simp only [inp_setVar]; rw [hinp1, hinp]
    · simp only [out_setVar]; rw [hout1, hout]
    · rw [vars_setVar_same]; pomega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => T - τ.vars w.s) (zeroStep w F.e)
    hdef hstep hI0
  have hT' := htot τw hIw
  obtain ⟨hSw, hL1, hle, hfix, hval, harr, hinp, hout⟩ := hIw
  have hseq : τw.vars w.s = T := by
    rw [evalB_condLt (evalB_var (by pomega)) (evalB_var (by rw [hT']; pomega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [hT'] at hcw; pomega
  refine ⟨τw, ?_, hSw, ?_, fun x h1 h2 => hfix x h1 h2, harr, hinp, hout⟩
  · refine ((Run.assign (x := w.s) (evalB_var_eq hLv (by pomega))).seq hrw).mono (le_of_eq ?_)
    simp only [vars_setVar_same, Expr.size, Cond.size]
  · intro a ha; rw [hval a ha, hseq]

end runs


section runs2
variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- **One step of the row loop.** -/
theorem ubody_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (w : UNames)
    (hw : w.Valid r q) {Sn B : ℕ} {τ : Env} (hS : Slots F r q.WS Sn B τ) {n m k : ℕ}
    (hn : τ.vars w.nR = n) (hm : τ.vars w.mR = m) (hN : τ.vars w.NR = bankN n m)
    (hL : τ.vars w.LR = bankL n m) (hqN : τ.vars q.N = n) (hk : τ.vars w.k = k)
    (hkm : k < m * m) (hcap : (m + 1) * bankL n m ≤ Sn) :
    ∃ τ', Run B (ubody M q w) τ τ' (bodyCost M w n) ∧ Slots F r q.WS Sn B τ' ∧
      τ'.vars w.k = k + 1 ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ w.j → x ≠ w.i → x ≠ w.bb → x ≠ w.base →
        x ≠ w.src → x ≠ w.ci → x ≠ w.k → τ'.vars x = τ.vars x) ∧
      (∀ a < Sn, val F r q.WS τ' a = bodyVal (val F r q.WS τ) n m (k / m) (k % m) a) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ'.arrs a = τ.arrs a) ∧ τ'.inp = τ.inp ∧
      τ'.out = τ.out := by
  have hSB := hS.slots_word
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hkm)
  have hj : k / m < m := (Nat.div_lt_iff_lt_mul hm0).mpr hkm
  have hi : k % m < m := Nat.mod_lt _ hm0
  have hkji : k / m * m + k % m = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k m
  have hjB : k / m < B := by
    have : bankL n m ≤ (m + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
    have := bankL_eq n m; have := bankN_eq n m; pomega
  generalize hjd : k / m = j at hj hkji hjB ⊢
  generalize hid : k % m = i at hi hkji ⊢
  have hNe := bankN_eq n m
  have hLe := bankL_eq n m
  have hmN : m * m ≤ m * bankN n m := Nat.mul_le_mul_left _ (by pomega)
  have hRN : i * bankN n m + bankN n m ≤ m * bankN n m := by
    have := Nat.mul_le_mul_right (bankN n m) (show i + 1 ≤ m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hin : i * n + n ≤ m * bankN n m := by
    have h1 := Nat.mul_le_mul_right n (show i + 1 ≤ m by pomega)
    have h2 := Nat.mul_le_mul_left m (show n ≤ bankN n m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at h1; pomega
  have hPL : bankL n m ≤ (j + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
  have hPT : (j + 1) * bankL n m + bankL n m ≤ (m + 1) * bankL n m := by
    have := Nat.mul_le_mul_right (bankL n m) (show j + 1 + 1 ≤ m + 1 by pomega)
    have e : (j + 1 + 1) * bankL n m = (j + 1) * bankL n m + bankL n m := by ring
    pomega
  have hjm : j * m ≤ k := by pomega
  have regW : ∀ x ∈ w.list, x ∉ regNames r ∧ x ≠ q.WS :=
    fun x hx => ⟨hw.reg x hx, hw.ne_ctl hx q.WS_mem⟩
  obtain ⟨hjS, hjW⟩ := regW w.j (by simp [UNames.list])
  obtain ⟨hiS, hiW⟩ := regW w.i (by simp [UNames.list])
  obtain ⟨hbbS, hbbW⟩ := regW w.bb (by simp [UNames.list])
  obtain ⟨hbaseS, hbaseW⟩ := regW w.base (by simp [UNames.list])
  obtain ⟨hsrcS, hsrcW⟩ := regW w.src (by simp [UNames.list])
  obtain ⟨hciS, hciW⟩ := regW w.ci (by simp [UNames.list])
  obtain ⟨hkS, hkW⟩ := regW w.k (by simp [UNames.list])
  -- 1. j := k / m
  have e1 : (jExpr w).evalB B τ = some j := by
    rw [← hjd]
    exact evalB_div_eq (evalB_var_eq hk (by pomega)) (evalB_var_eq hm (by pomega)) rfl (by pomega)
  set τ1 := τ.setVar w.j j with hτ1
  have f1 : ∀ x, x ≠ w.j → τ1.vars x = τ.vars x := fun x hx => vars_setVar_other hx
  have o1 : τ1.vars w.j = j := vars_setVar_same _ _ _
  -- 2. i := k - j m
  have k1 : τ1.vars w.k = k := by rw [f1 w.k (by wdisch hw)]; exact hk
  have m1 : τ1.vars w.mR = m := by rw [f1 w.mR (by wdisch hw)]; exact hm
  have e2 : (iExpr w).evalB B τ1 = some i :=
    evalB_sub_eq (evalB_var_eq k1 (by pomega))
      (evalB_mul_eq (evalB_var_eq o1 (by pomega)) (evalB_var_eq m1 (by pomega)) rfl (by pomega))
      (by pomega) (by pomega)
  set τ2 := τ1.setVar w.i i with hτ2
  have f2 : ∀ x, x ≠ w.i → τ2.vars x = τ1.vars x := fun x hx => vars_setVar_other hx
  have o2 : τ2.vars w.i = i := vars_setVar_same _ _ _
  -- 3. bb := (j + 1) L
  have j2 : τ2.vars w.j = j := by rw [f2 w.j (by wdisch hw), o1]
  have L2 : τ2.vars w.LR = bankL n m := by
    rw [f2 w.LR (by wdisch hw), f1 w.LR (by wdisch hw)]; exact hL
  have e3 : (bbExpr w).evalB B τ2 = some ((j + 1) * bankL n m) :=
    evalB_mul_eq (evalB_plus_eq (evalB_var_eq j2 (by pomega)) (evalB_lit (by pomega)) rfl
      (by pomega)) (evalB_var_eq L2 (by pomega)) rfl (by pomega)
  set τ3 := τ2.setVar w.bb ((j + 1) * bankL n m) with hτ3
  have f3 : ∀ x, x ≠ w.bb → τ3.vars x = τ2.vars x := fun x hx => vars_setVar_other hx
  have o3 : τ3.vars w.bb = (j + 1) * bankL n m := vars_setVar_same _ _ _
  have hS3 : Slots F r q.WS Sn B τ3 :=
    Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS hjS hjW _) hiS hiW _) hbbS hbbW _
  -- 4. the query one
  have n3 : τ3.vars w.nR = n := by
    rw [f3 w.nR (by wdisch hw), f2 w.nR (by wdisch hw), f1 w.nR (by wdisch hw)]; exact hn
  have e4 : (qExpr w).evalB B τ3 = some ((j + 1) * bankL n m + 5 + n) :=
    evalB_plus_eq (evalB_plus_eq (evalB_var_eq o3 (by pomega)) (evalB_lit (by pomega)) rfl
      (by pomega)) (evalB_var_eq n3 (by pomega)) rfl (by pomega)
  obtain ⟨τ4, r4, hS4, hv4, hk4, f4, ha4, hi4, ho4⟩ :=
    const_run q w.ci hciS hciW [w.bb, w.nR]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> wdisch hw)
      (qExpr w) (by simp [qExpr, plus, VarsIn]) hS3 e4 (by pomega) (v := 1)
      (by have := F.prime.two_le; pomega)
  -- 5. base := bb + 5 + N + i N
  have bb4 : τ4.vars w.bb = (j + 1) * bankL n m := by rw [f4 w.bb (by wdisch hw), o3]
  have N4 : τ4.vars w.NR = bankN n m := by
    rw [f4 w.NR (by wdisch hw), f3 w.NR (by wdisch hw), f2 w.NR (by wdisch hw),
      f1 w.NR (by wdisch hw)]; exact hN
  have i4 : τ4.vars w.i = i := by
    rw [f4 w.i (by wdisch hw), f3 w.i (by wdisch hw), o2]
  have e5 : (baseExpr w).evalB B τ4 =
      some ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m) :=
    evalB_plus_eq (evalB_plus_eq (evalB_plus_eq (evalB_var_eq bb4 (by pomega))
      (evalB_lit (by pomega)) rfl (by pomega)) (evalB_var_eq N4 (by pomega)) rfl (by pomega))
      (evalB_mul_eq (evalB_var_eq i4 (by pomega)) (evalB_var_eq N4 (by pomega)) rfl (by pomega))
      rfl (by pomega)
  set τ5 := τ4.setVar w.base ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m) with hτ5
  have f5 : ∀ x, x ≠ w.base → τ5.vars x = τ4.vars x := fun x hx => vars_setVar_other hx
  have o5 : τ5.vars w.base = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m :=
    vars_setVar_same _ _ _
  have hS5 : Slots F r q.WS Sn B τ5 := Slots.setVar F r hS4 hbaseS hbaseW _
  -- 6. the identity one at coordinate n + 1 + i
  have n5 : τ5.vars w.nR = n := by
    rw [f5 w.nR (by wdisch hw), f4 w.nR (by wdisch hw)]; exact n3
  have i5 : τ5.vars w.i = i := by rw [f5 w.i (by wdisch hw)]; exact i4
  have e6 : (eExpr w).evalB B τ5 =
      some ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n + 1 + i) :=
    evalB_plus_eq (evalB_plus_eq (evalB_plus_eq (evalB_var_eq o5 (by pomega))
      (evalB_var_eq n5 (by pomega)) rfl (by pomega)) (evalB_lit (by pomega)) rfl (by pomega))
      (evalB_var_eq i5 (by pomega)) rfl (by pomega)
  obtain ⟨τ6, r6, hS6, hv6, hk6, f6, ha6, hi6, ho6⟩ :=
    const_run q w.ci hciS hciW [w.base, w.nR, w.i]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> wdisch hw)
      (eExpr w) (by simp [eExpr, plus, VarsIn]) hS5 e6 (by pomega) (v := 1)
      (by have := F.prime.two_le; pomega)
  -- 7. the pivot one at coordinate n when i = j
  have i6 : τ6.vars w.i = i := by rw [f6 w.i (by wdisch hw)]; exact i5
  have j6 : τ6.vars w.j = j := by
    rw [f6 w.j (by wdisch hw), f5 w.j (by wdisch hw), f4 w.j (by wdisch hw),
      f3 w.j (by wdisch hw)]; exact j2
  have base6 : τ6.vars w.base = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m := by
    rw [f6 w.base (by wdisch hw), o5]
  have n6 : τ6.vars w.nR = n := by rw [f6 w.nR (by wdisch hw)]; exact n5
  have hcnd : (Cond.eq (.var w.i) (.var w.j)).evalB B τ6 = some (i == j) :=
    evalB_condEq (evalB_var_eq i6 (by pomega)) (evalB_var_eq j6 (by pomega))
  obtain ⟨τ7, r7, hS7, hval7, f7, ha7, hi7, ho7⟩ : ∃ τ7,
      Run B (.ite (.eq (.var w.i) (.var w.j)) (constLoad r q w.ci (dExpr w) 1) .skip) τ6 τ7
        (4 + constCost (dExpr w) F.e) ∧ Slots F r q.WS Sn B τ7 ∧
      (∀ s < Sn, val F r q.WS τ7 s =
        if i = j ∧ s = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n then 1
        else val F r q.WS τ6 s) ∧
      (∀ x, x ≠ w.ci → τ7.vars x = τ6.vars x) ∧ (∀ a, a ≠ r.mem → τ7.arrs a = τ6.arrs a) ∧
      τ7.inp = τ6.inp ∧ τ7.out = τ6.out := by
    by_cases hij : i = j
    · have ed : (dExpr w).evalB B τ6 =
          some ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n) :=
        evalB_plus_eq (evalB_var_eq base6 (by pomega)) (evalB_var_eq n6 (by pomega)) rfl (by pomega)
      obtain ⟨τ7, r7, hS7, hv7, hk7, hf7, ha7, hi7, ho7⟩ :=
        const_run q w.ci hciS hciW [w.base, w.nR]
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> wdisch hw)
          (dExpr w) (by simp [dExpr, plus, VarsIn]) hS6 ed (by pomega) (v := 1)
          (by have := F.prime.two_le; pomega)
      refine ⟨τ7, (Run.ite_true (by rw [hcnd]; simp [hij]) r7).mono ?_, hS7, ?_, hf7, ha7, hi7,
        ho7⟩
      · simp only [Cond.size, Expr.size] <;> pomega
      · intro s hs
        by_cases hsd : s = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n
        · rw [if_pos ⟨hij, hsd⟩, hsd, hv7, Nat.cast_one]
        · rw [if_neg (fun hh => hsd hh.2), hk7 s hs hsd]
    · refine ⟨τ6, (Run.ite_false (by rw [hcnd]; simp [hij]) Run.skip).mono ?_, hS6,
        fun s _ => by rw [if_neg (fun hh => hij hh.1)], fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      simp only [Cond.size, Expr.size]; unfold constCost; pomega
  -- 8. src := 5 + i n
  have i7 : τ7.vars w.i = i := by rw [f7 w.i (by wdisch hw)]; exact i6
  have n7 : τ7.vars w.nR = n := by rw [f7 w.nR (by wdisch hw)]; exact n6
  have e8 : (srcExpr w).evalB B τ7 = some (5 + i * n) :=
    evalB_plus_eq (evalB_lit (by pomega))
      (evalB_mul_eq (evalB_var_eq i7 (by pomega)) (evalB_var_eq n7 (by pomega)) rfl (by pomega))
      rfl (by pomega)
  set τ8 := τ7.setVar w.src (5 + i * n) with hτ8
  have f8 : ∀ x, x ≠ w.src → τ8.vars x = τ7.vars x := fun x hx => vars_setVar_other hx
  have o8 : τ8.vars w.src = 5 + i * n := vars_setVar_same _ _ _
  have hS8 : Slots F r q.WS Sn B τ8 := Slots.setVar F r hS7 hsrcS hsrcW _
  -- 9. copy column i of the matrix into row i
  have base8 : τ8.vars w.base = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m := by
    rw [f8 w.base (by wdisch hw), f7 w.base (by wdisch hw)]; exact base6
  have qN8 : τ8.vars q.N = n := by
    rw [f8 q.N (by wdisch hw), f7 q.N (by wdisch hw), f6 q.N (by wdisch hw),
      f5 q.N (by wdisch hw), f4 q.N (by wdisch hw), f3 q.N (by wdisch hw),
      f2 q.N (by wdisch hw), f1 q.N (by wdisch hw)]; exact hqN
  obtain ⟨τ9, r9, hS9, hc9, hf9, f9, hj9, ha9, hi9, ho9⟩ :=
    copy_run M q hq [w.base, w.src]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hbaseS, hw.ne_ctl (by simp [UNames.list]) q.j_mem⟩
          · exact ⟨hsrcS, hw.ne_ctl (by simp [UNames.list]) q.j_mem⟩)
      (.var w.base) (.var w.src) (by simp [VarsIn]) (by simp [VarsIn]) hS8
      (evalB_var_eq base8 (by pomega)) (evalB_var_eq o8 (by pomega)) qN8 (by pomega) (by pomega)
      (Or.inr (by pomega))
  -- 10. k := k + 1
  have k9 : τ9.vars w.k = k := by
    rw [f9 w.k hkS (hw.ne_ctl (by simp [UNames.list]) q.j_mem), f8 w.k (by wdisch hw),
      f7 w.k (by wdisch hw), f6 w.k (by wdisch hw), f5 w.k (by wdisch hw),
      f4 w.k (by wdisch hw), f3 w.k (by wdisch hw), f2 w.k (by wdisch hw)]; exact k1
  have e10 : (plus (.var w.k) (.lit 1)).evalB B τ9 = some (k + 1) :=
    evalB_plus_eq (evalB_var_eq k9 (by pomega)) (evalB_lit (by pomega)) rfl (by pomega)
  refine ⟨τ9.setVar w.k (k + 1), ?_, Slots.setVar F r hS9 hkS hkW _, vars_setVar_same _ _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Run.assign e1).seq ((Run.assign e2).seq ((Run.assign e3).seq (r4.seq
      ((Run.assign e5).seq (r6.seq (r7.seq ((Run.assign e8).seq
      (r9.seq (Run.assign e10)))))))))).mono (le_of_eq ?_)
    unfold bodyCost
    simp only [jExpr, iExpr, bbExpr, baseExpr, srcExpr, plus, Expr.size] <;> pomega
  · intro x hR hqj h1 h2 h3 h4 h5 h6 h7
    rw [vars_setVar_other h7, f9 x hR hqj, f8 x h5, f7 x h6, f6 x h6, f5 x h4, f4 x h6, f3 x h3,
      f2 x h2, f1 x h1]
  · intro a ha
    rw [val_setVar F r hkW]
    unfold bodyVal
    by_cases hc : (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m ≤ a ∧
        a < (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n
    · rw [if_pos hc]
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < n ∧
          a = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + t :=
        ⟨a - ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m), by pomega, by pomega⟩
      rw [hc9 t ht, Nat.add_sub_cancel_left, hτ8, val_setVar F r hsrcW, hval7 _ (by pomega),
        if_neg (by pomega), hk6 _ (by pomega) (by pomega), hτ5, val_setVar F r hbaseW,
        hk4 _ (by pomega) (by pomega), hτ3, val_setVar F r hbbW, hτ2, val_setVar F r hiW, hτ1,
        val_setVar F r hjW]
    · rw [if_neg hc, hf9 a ha (by pomega), hτ8, val_setVar F r hsrcW, hval7 a ha]
      by_cases h1 : i = j ∧ a = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : a = (j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + n + 1 + i
        · rw [if_pos h2, h2, hv6, Nat.cast_one]
        · rw [if_neg h2, hk6 a ha h2, hτ5, val_setVar F r hbaseW]
          by_cases h3 : a = (j + 1) * bankL n m + 5 + n
          · rw [if_pos h3, h3, hv4, Nat.cast_one]
          · rw [if_neg h3, hk4 a ha h3, hτ3, val_setVar F r hbbW, hτ2, val_setVar F r hiW, hτ1,
              val_setVar F r hjW]
  · intro a h1 h2
    change τ9.arrs a = τ.arrs a
    rw [ha9 a h1 h2]
    change τ7.arrs a = τ.arrs a
    rw [ha7 a h1, ha6 a h1]
    change τ4.arrs a = τ.arrs a
    rw [ha4 a h1]; rfl
  · change τ9.inp = τ.inp
    rw [hi9]; change τ7.inp = τ.inp; rw [hi7, hi6]; change τ4.inp = τ.inp; rw [hi4]; rfl
  · change τ9.out = τ.out
    rw [ho9]; change τ7.out = τ.out; rw [ho7, ho6]; change τ4.out = τ.out; rw [ho4]; rfl

/-- **The row loop.** -/
theorem ukloop_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (w : UNames)
    (hw : w.Valid r q) {Sn B : ℕ} {ρ : Env} (hS : Slots F r q.WS Sn B ρ) {n m : ℕ}
    (h : ℕ → K) (A : Matrix (Fin n) (Fin m) K)
    (hA : ∀ t i (ht : t < n) (hi : i < m), h (5 + i * n + t) = A ⟨t, ht⟩ ⟨i, hi⟩)
    (hn : ρ.vars w.nR = n) (hm : ρ.vars w.mR = m) (hN : ρ.vars w.NR = bankN n m)
    (hL : ρ.vars w.LR = bankL n m) (hqN : ρ.vars q.N = n) (hk : ρ.vars w.k = 0)
    (hcap : (m + 1) * bankL n m ≤ Sn) (hmem : ∀ a < Sn, val F r q.WS ρ a = memGoal h A 0 a) :
    ∃ τ, Run B (.while (kCond w) (ubody M q w)) ρ τ ((6 + bodyCost M w n) * (m * m) + 6) ∧
      Slots F r q.WS Sn B τ ∧ (∀ a < Sn, val F r q.WS τ a = memGoal h A (m * m) a) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ w.j → x ≠ w.i → x ≠ w.bb → x ≠ w.base →
        x ≠ w.src → x ≠ w.ci → x ≠ w.k → τ.vars x = ρ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = ρ.arrs a) ∧ τ.inp = ρ.inp ∧
      τ.out = ρ.out := by
  have hSB := hS.slots_word
  have hLe := bankL_eq n m
  have hNm : m ≤ bankN n m := by unfold bankN; pomega
  have hmN : m * m ≤ m * bankN n m := Nat.mul_le_mul_left _ hNm
  have hLT : bankL n m ≤ (m + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
  have hin0 : ∀ i < m, 5 + i * n + n ≤ Sn := by
    intro i hi
    have h1 := Nat.mul_le_mul_right n (show i + 1 ≤ m by pomega)
    have h2 := Nat.mul_le_mul_left m (show n ≤ bankN n m by unfold bankN; pomega)
    rw [Nat.add_mul, Nat.one_mul] at h1; pomega
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars w.k ≤ m * m ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ w.j → x ≠ w.i → x ≠ w.bb → x ≠ w.base →
        x ≠ w.src → x ≠ w.ci → x ≠ w.k → τ.vars x = ρ.vars x) ∧
    (∀ a < Sn, val F r q.WS τ a = memGoal h A (τ.vars w.k) a) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = ρ.arrs a) ∧ τ.inp = ρ.inp ∧ τ.out = ρ.out
  have keep : ∀ x ∈ w.list, x ≠ w.j → x ≠ w.i → x ≠ w.bb → x ≠ w.base → x ≠ w.src →
      x ≠ w.ci → x ≠ w.k → ∀ τ, I τ → τ.vars x = ρ.vars x :=
    fun x hx a3 a4 a5 a6 a7 a8 a9 τ hτ =>
      hτ.2.2.1 x (hw.reg x hx) (hw.ne_ctl hx q.j_mem) a3 a4 a5 a6 a7 a8 a9
  have kn : ∀ τ, I τ → τ.vars w.nR = n := fun τ hτ => by
    rw [keep w.nR (by simp [UNames.list]) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) τ hτ, hn]
  have km : ∀ τ, I τ → τ.vars w.mR = m := fun τ hτ => by
    rw [keep w.mR (by simp [UNames.list]) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) τ hτ, hm]
  have kN : ∀ τ, I τ → τ.vars w.NR = bankN n m := fun τ hτ => by
    rw [keep w.NR (by simp [UNames.list]) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) τ hτ, hN]
  have kL : ∀ τ, I τ → τ.vars w.LR = bankL n m := fun τ hτ => by
    rw [keep w.LR (by simp [UNames.list]) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) τ hτ, hL]
  have kqN : ∀ τ, I τ → τ.vars q.N = n := fun τ hτ => by
    rw [hτ.2.2.1 q.N (hq.2 _ q.N_mem) (hq.ne_of (by intro h; simp [RNames.list, h]))
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw), hqN]
  have hI0 : I ρ := ⟨hS, by pomega, fun _ _ _ _ _ _ _ _ _ _ => rfl,
    fun a ha => by rw [hk]; exact hmem a ha, fun _ _ _ => rfl, rfl, rfl⟩
  have hcond : ∀ τ, I τ → (kCond w).evalB B τ = some (decide (τ.vars w.k < m * m)) :=
    fun τ hτ => by
      unfold kCond
      exact evalB_condLt (evalB_var (by have := hτ.2.1; pomega))
        (evalB_mul_eq (evalB_var_eq (km τ hτ) (by pomega)) (evalB_var_eq (km τ hτ) (by pomega))
          rfl (by pomega))
  have hdef : ∀ τ, I τ → ∃ v, (kCond w).evalB B τ = some v := fun τ hτ => ⟨_, hcond τ hτ⟩
  have hstep : ∀ τ, I τ → (kCond w).evalB B τ = some true →
      ∃ τ', Run B (ubody M q w) τ τ' (bodyCost M w n) ∧ I τ' ∧
        m * m - τ'.vars w.k < m * m - τ.vars w.k := by
    intro τ hτ hc
    have hlt : τ.vars w.k < m * m := by
      rw [hcond τ hτ] at hc; simpa using hc
    obtain ⟨τ', r', hS', hk', hfix', hval', harr', hinp', hout'⟩ :=
      ubody_run M q hq w hw hτ.1 (kn τ hτ) (km τ hτ) (kN τ hτ) (kL τ hτ) (kqN τ hτ) rfl hlt hcap
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    refine ⟨τ', r', ⟨hS', by pomega, ?_, ?_, ?_, ?_, ?_⟩, by pomega⟩
    · intro x a1 a2 a3 a4 a5 a6 a7 a8 a9
      rw [hfix' x a1 a2 a3 a4 a5 a6 a7 a8 a9]; exact hτ.2.2.1 x a1 a2 a3 a4 a5 a6 a7 a8 a9
    · intro a ha
      rw [hval' a ha, hk', bodyVal_congr hτ.2.2.2.1 ha (hin0 _ (Nat.mod_lt _ hm0))]
      have hkji : τ.vars w.k / m * m + τ.vars w.k % m = τ.vars w.k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have := goal_step h A hA ((Nat.div_lt_iff_lt_mul hm0).mpr hlt) (Nat.mod_lt (τ.vars w.k) hm0) a
      rw [hkji] at this; exact this
    · intro a h1 h2; rw [harr' a h1 h2]; exact hτ.2.2.2.2.1 a h1 h2
    · rw [hinp']; exact hτ.2.2.2.2.2.1
    · rw [hout']; exact hτ.2.2.2.2.2.2
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => m * m - τ.vars w.k)
    (bodyCost M w n) hdef hstep hI0
  have hkf : τf.vars w.k = m * m := by
    have hle := hIf.2.1
    rw [hcond τf hIf] at hcf; simp at hcf; pomega
  obtain ⟨hSf, -, hfixf, hvalf, harrf, hinpf, houtf⟩ := hIf
  refine ⟨τf, hrf.mono (le_of_eq ?_), hSf, fun a ha => by rw [hvalf a ha, hkf], hfixf, harrf,
    hinpf, houtf⟩
  simp only [hk, Nat.sub_zero, kCond, Cond.size, Expr.size] <;> ring

end runs2


section main
variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- **The uniform bank builder.** From the dense matrix `A` (column-major at `5 + i·n + t`) and
the dimension registers, the single command `ubankCom` writes every normalized bank, leaves the
work region `[0, L)` and everything above the banks untouched, and installs `q.N = N`,
`q.n = n + 1`, `q.c = m`. -/
theorem ubank_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (w : UNames)
    (hw : w.Valid r q) {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) {Sn B : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) (hn : σ.vars w.nR = n) (hm : σ.vars w.mR = m)
    (hcap : (m + 1) * bankL n m ≤ Sn)
    (hA : ∀ (t : Fin n) (i : Fin m), val F r q.WS σ (5 + i.val * n + t.val) = A t i) :
    ∃ τ, Run B (ubankCom M q w) σ τ (ubankCost M w n m) ∧ Slots F r q.WS Sn B τ ∧
      (∀ j < m, ∀ s < 5, val F r q.WS τ ((j + 1) * bankL n m + s) = 0) ∧
      (∀ j < m, ∀ t < bankN n m,
        val F r q.WS τ ((j + 1) * bankL n m + 5 + t) = if t = n then 1 else 0) ∧
      (∀ j < m, ∀ i < m, ∀ t < bankN n m,
        val F r q.WS τ ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + t) =
          rowVal A j i t) ∧
      (∀ s < bankL n m, val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ s < Sn, (m + 1) * bankL n m ≤ s → val F r q.WS τ s = val F r q.WS σ s) ∧
      τ.vars q.N = bankN n m ∧ τ.vars q.n = n + 1 ∧ τ.vars q.c = m ∧
      τ.vars w.nR = n ∧ τ.vars w.mR = m ∧
      (∀ x, x ∉ regNames r → x ∉ w.list → x ≠ q.j → x ≠ q.N → x ≠ q.n → x ≠ q.c →
        τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hLT : bankL n m ≤ (m + 1) * bankL n m := Nat.le_mul_of_pos_left _ (by pomega)
  have hLe := bankL_eq n m
  have hNe := bankN_eq n m
  have hbk : ∀ j < m, (j + 1) * bankL n m + bankL n m ≤ (m + 1) * bankL n m := by
    intro j hj
    have := Nat.mul_le_mul_right (bankL n m) (show j + 1 + 1 ≤ m + 1 by pomega)
    have e : (j + 1 + 1) * bankL n m = (j + 1) * bankL n m + bankL n m := by ring
    pomega
  have hrow : ∀ i < m, i * bankN n m + bankN n m ≤ m * bankN n m := by
    intro i hi
    have := Nat.mul_le_mul_right (bankN n m) (show i + 1 ≤ m by pomega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  -- setup and zero fill
  obtain ⟨σ1, r1, hS1, h1n, h1m, h1N, h1L, h1T, h1qN, hfr1, hval1, harr1, hinp1, hout1⟩ :=
    usetup_run q hq w hw hS hn hm hcap
  obtain ⟨σ2, r2, hS2, hval2, hfr2, harr2, hinp2, hout2⟩ :=
    uzero_run q hq w hw hS1 h1L h1T hLT hcap
  have eTL : (m + 1) * bankL n m - bankL n m = m * bankL n m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  rw [eTL] at r2
  have hkS : w.k ∉ regNames r := hw.reg _ (by simp [UNames.list])
  have hkW : w.k ≠ q.WS := hw.ne_ctl (by simp [UNames.list]) q.WS_mem
  -- k := 0
  have r3 : Run B (.assign w.k (.lit 0)) σ2 (σ2.setVar w.k 0) 2 :=
    Run.assign (evalB_lit (by pomega))
  have hS3 := Slots.setVar F r hS2 hkS hkW 0
  have rd3 : ∀ x, x ≠ w.k → x ≠ w.s → x ≠ w.ci → (σ2.setVar w.k 0).vars x = σ1.vars x :=
    fun x h1 h2 h3 => by rw [vars_setVar_other h1, hfr2 x h2 h3]
  have hA' : ∀ t i (ht : t < n) (hi : i < m),
      val F r q.WS σ (5 + i * n + t) = A ⟨t, ht⟩ ⟨i, hi⟩ := fun t i ht hi => hA ⟨t, ht⟩ ⟨i, hi⟩
  have hmem3 : ∀ a < Sn,
      val F r q.WS (σ2.setVar w.k 0) a = memGoal (val F r q.WS σ) A 0 a := by
    intro a ha
    rw [val_setVar F r hkW, hval2 a ha, hval1]
    unfold memGoal
    split_ifs
    · exact (slotGoal_zero A _ _).symm
    · rfl
  -- the row loop
  obtain ⟨τ, r4, hS4, hval4, hfix4, harr4, hinp4, hout4⟩ :=
    ukloop_run M q hq w hw hS3 (val F r q.WS σ) A hA'
      (by rw [rd3 w.nR (by wdisch hw) (by wdisch hw) (by wdisch hw)]; exact h1n)
      (by rw [rd3 w.mR (by wdisch hw) (by wdisch hw) (by wdisch hw)]; exact h1m)
      (by rw [rd3 w.NR (by wdisch hw) (by wdisch hw) (by wdisch hw)]; exact h1N)
      (by rw [rd3 w.LR (by wdisch hw) (by wdisch hw) (by wdisch hw)]; exact h1L)
      (by rw [rd3 q.N (by wdisch hw) (by wdisch hw) (by wdisch hw)]; exact h1qN)
      (vars_setVar_same _ _ _) hcap hmem3
  have hfx : ∀ x, x ∉ regNames r → x ≠ q.j → x ≠ w.j → x ≠ w.i → x ≠ w.bb → x ≠ w.base →
      x ≠ w.src → x ≠ w.ci → x ≠ w.k → x ≠ w.s → τ.vars x = σ1.vars x :=
    fun x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
      rw [hfix4 x a1 a2 a3 a4 a5 a6 a7 a8 a9, rd3 x a9 a10 a8]
  have tN : τ.vars w.NR = bankN n m := by
    rw [hfx w.NR (hw.reg _ (by simp [UNames.list])) (hw.ne_ctl (by simp [UNames.list]) q.j_mem)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw)]; exact h1N
  have tn : τ.vars w.nR = n := by
    rw [hfx w.nR (hw.reg _ (by simp [UNames.list])) (hw.ne_ctl (by simp [UNames.list]) q.j_mem)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw)]; exact h1n
  have tm : τ.vars w.mR = m := by
    rw [hfx w.mR (hw.reg _ (by simp [UNames.list])) (hw.ne_ctl (by simp [UNames.list]) q.j_mem)
      (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw) (by wdisch hw)
      (by wdisch hw) (by wdisch hw)]; exact h1m
  -- finish
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hnW : q.n ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hcW : q.c ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNn : q.N ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNc : q.N ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have hnc : q.n ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNS : q.N ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have hnS : q.n ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have hcS : q.c ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have e5 : (Expr.var w.NR).evalB B τ = some (bankN n m) := evalB_var_eq tN (by pomega)
  set τa := τ.setVar q.N (bankN n m) with hτa
  have e6 : (plus (.var w.nR) (.lit 1)).evalB B τa = some (n + 1) :=
    evalB_plus_eq (evalB_var_eq (by rw [hτa, vars_setVar_other (by wdisch hw)]; exact tn)
      (by pomega)) (evalB_lit (by pomega)) rfl (by pomega)
  set τb := τa.setVar q.n (n + 1) with hτb
  have e7 : (Expr.var w.mR).evalB B τb = some m :=
    evalB_var_eq (by rw [hτb, vars_setVar_other (by wdisch hw), hτa,
      vars_setVar_other (by wdisch hw)]; exact tm) (by pomega)
  set τf := τb.setVar q.c m with hτf
  have hvf : ∀ a, val F r q.WS τf a = val F r q.WS τ a := fun a => by
    rw [hτf, val_setVar F r hcW, hτb, val_setVar F r hnW, hτa, val_setVar F r hNW]
  have hgoal : ∀ a < Sn, val F r q.WS τf a = memGoal (val F r q.WS σ) A (m * m) a :=
    fun a ha => by rw [hvf, hval4 a ha]
  refine ⟨τf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (r1.seq (r2.seq (r3.seq (r4.seq ((Run.assign e5).seq ((Run.assign e6).seq
      (Run.assign e7))))))).mono (le_of_eq ?_)
    unfold ubankCost zeroCost
    simp only [plus, Expr.size] <;> pomega
  · exact Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS4 hNS hNW _) hnS hnW _) hcS hcW _
  · intro j hj s hs
    rw [hgoal _ (by have := hbk j hj; pomega), goal_final_scratch _ A _ hj hs]
  · intro j hj t ht
    rw [hgoal _ (by have := hbk j hj; pomega), goal_final_query _ A hj ht]
  · intro j hj i hi t ht
    rw [hgoal _ (by have := hbk j hj; have := hrow i hi; pomega), goal_final_row _ A hj hi ht]
  · intro s hs
    rw [hgoal s (by pomega), memGoal_out _ A _ (by pomega)]
  · intro s hs hs'
    rw [hgoal s hs, memGoal_out _ A _ (by pomega)]
  · rw [hτf, vars_setVar_other hNc, hτb, vars_setVar_other hNn, hτa, vars_setVar_same]
  · rw [hτf, vars_setVar_other hnc, hτb, vars_setVar_same]
  · rw [hτf, vars_setVar_same]
  · rw [hτf, vars_setVar_other (by wdisch hw), hτb, vars_setVar_other (by wdisch hw), hτa,
      vars_setVar_other (by wdisch hw)]; exact tn
  · rw [hτf, vars_setVar_other (by wdisch hw), hτb, vars_setVar_other (by wdisch hw), hτa,
      vars_setVar_other (by wdisch hw)]; exact tm
  · intro x hR hW hj hN hn' hc
    have hx : ∀ y ∈ w.list, x ≠ y := fun y hy hxy => hW (hxy ▸ hy)
    rw [hτf, vars_setVar_other hc, hτb, vars_setVar_other hn', hτa, vars_setVar_other hN,
      hfx x hR hj (hx _ (by simp [UNames.list])) (hx _ (by simp [UNames.list]))
        (hx _ (by simp [UNames.list])) (hx _ (by simp [UNames.list]))
        (hx _ (by simp [UNames.list])) (hx _ (by simp [UNames.list]))
        (hx _ (by simp [UNames.list])) (hx _ (by simp [UNames.list])),
      hfr1 x (hx _ (by simp [UNames.list])) (hx _ (by simp [UNames.list]))
        (hx _ (by simp [UNames.list])) hN]
  · intro a h1 h2
    change τ.arrs a = σ.arrs a
    rw [harr4 a h1 h2]
    change σ2.arrs a = σ.arrs a
    rw [harr2 a h1, harr1]
  · change τ.inp = σ.inp
    rw [hinp4]; change σ2.inp = σ.inp; rw [hinp2, hinp1]
  · change τ.out = σ.out
    rw [hout4]; change σ2.out = σ.out; rw [hout2, hout1]

end main


/-! ## The canonical instance -/

/-- The frozen register names of the canonical bank builder. -/
def uw : UNames :=
  ⟨"P18.ubank.nR", "P18.ubank.mR", "P18.ubank.NR", "P18.ubank.LR", "P18.ubank.tot",
    "P18.ubank.s", "P18.ubank.k", "P18.ubank.j", "P18.ubank.i", "P18.ubank.bb",
    "P18.ubank.base", "P18.ubank.src", "P18.ubank.ci"⟩

theorem uw_valid : uw.Valid canonical Problem18IMPIntertwinerScan20261001.q := by
  constructor <;> decide

section canon
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- **The canonical uniform bank builder**: Astra's scan names, `fieldMacros F`, and the frozen
names `uw`; the result is `Problem18IMPIntertwinerScan20261001.Banks F A τ`. -/
theorem ubank_run_canonical {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn B σ)
    (hn : σ.vars uw.nR = n) (hm : σ.vars uw.mR = m)
    (hcap : (m + 1) * Problem18IMPIntertwinerScan20261001.blockSize n m ≤ Sn)
    (hA : ∀ (t : Fin n) (i : Fin m),
      val F canonical Problem18IMPIntertwinerScan20261001.q.WS σ (5 + i.val * n + t.val) = A t i) :
    ∃ τ, Run B (ubankCom (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F)
        Problem18IMPIntertwinerScan20261001.q uw) σ τ
        (ubankCost (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F) uw n m) ∧
      Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn B τ ∧
      Problem18IMPIntertwinerScan20261001.Banks F A τ ∧
      (∀ (t : Fin n) (i : Fin m), val F canonical Problem18IMPIntertwinerScan20261001.q.WS τ
        (5 + i.val * n + t.val) = A t i) ∧
      (∀ s < Sn, (s < Problem18IMPIntertwinerScan20261001.blockSize n m ∨
          (m + 1) * Problem18IMPIntertwinerScan20261001.blockSize n m ≤ s) →
        val F canonical Problem18IMPIntertwinerScan20261001.q.WS τ s =
          val F canonical Problem18IMPIntertwinerScan20261001.q.WS σ s) ∧
      τ.vars Problem18IMPIntertwinerScan20261001.q.N = (n + 1) + m ∧
      τ.vars Problem18IMPIntertwinerScan20261001.q.n = n + 1 ∧
      τ.vars Problem18IMPIntertwinerScan20261001.q.c = m ∧
      τ.vars uw.nR = n ∧ τ.vars uw.mR = m ∧
      (∀ x, x ∉ regNames canonical → x ∉ uw.list →
        x ≠ Problem18IMPIntertwinerScan20261001.q.j → x ≠ Problem18IMPIntertwinerScan20261001.q.N →
        x ≠ Problem18IMPIntertwinerScan20261001.q.n → x ≠ Problem18IMPIntertwinerScan20261001.q.c →
        τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hSτ, h1, h2, h3, h4, h5, hN, hn', hc, hnR, hmR, hfr, harr, hinp, hout⟩ :=
    ubank_run (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F)
      Problem18IMPIntertwinerScan20261001.q Problem18IMPIntertwinerScan20261001.q_valid uw
      uw_valid A hS hn hm hcap hA
  refine ⟨τ, hr, hSτ,
    Problem18ClaudeScanBanksValues20261002.banks_of_clauses F A τ h1 h2
      (fun j hj i hi t ht => h3 j hj i hi t ht), ?_, ?_, hN, hn', hc, hnR, hmR, hfr, harr,
    hinp, hout⟩
  · intro t i
    have h1' := Nat.mul_le_mul_right n (show i.val + 1 ≤ m by pomega)
    have h2' := Nat.mul_le_mul_left m (show n ≤ bankN n m by unfold bankN; pomega)
    have hL := bankL_eq n m
    rw [Nat.add_mul, Nat.one_mul] at h1'
    rw [h4 _ (by have := t.isLt; pomega)]; exact hA t i
  · intro s hs hso
    rcases hso with h | h
    · exact h4 s h
    · exact h5 s hs h

end canon

end Mathproof.Problem18ClaudeIMPUniformBanks20261002
end

-- Module 1407/1686: Mathproof.Meta.Problem18P34Frontend20261003SubfieldResources
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Frontend20261003SubfieldResources
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]

theorem cardinal_le (hQ : SolverSize.card K=Fintype.card (base K)) :
    SolverSize.card K ≤ Fintype.card K := by
  rw [hQ]
  exact Fintype.card_le_of_injective (fun x:base K=>(x:K)) Subtype.val_injective

theorem scale_le (F : FieldPresentation K) (M : Nat)
    (hQ : SolverSize.card K=Fintype.card (base K)) :
    Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F M ≤
      Problem18RecursiveWorkspaceCost20261002.scale F M := by
  have hs:=Nat.size_le_size (cardinal_le hQ)
  unfold Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale
    Problem18RecursiveWorkspaceCost20261002.scale
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs 1)) _

theorem scale_bound (F : FieldPresentation K) (S : Nat)
    (hQ : SolverSize.card K=Fintype.card (base K)) :
    Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F
      (Problem18P34Machine20261002Resources.memory F S) ≤
      (S+2012004)*(Problem18P34Machine20261002Resources.bits (K:=K))^5 :=
  (scale_le F _ hQ).trans (Problem18P34Machine20261002Resources.scale_bound F S)
end Mathproof.Problem18P34Frontend20261003SubfieldResources
end

-- Module 1408/1686: Mathproof.Meta.Problem18P34Frontend20261003Uniform
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Frontend20261003Uniform
open Problem18AllFormatRoot20260930 Problem18BoundedEncoding20260930
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Field J] [Fintype J] [DecidableEq J]
variable {p n : Nat}

theorem load (F : FieldPresentation K) (G : FieldPresentation J)
    (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) (x t : Nat) :
    Problem18P34Frontend20261003Load.program F ps x t=Problem18P34Frontend20261003Load.program G ps x t := by
  simp only [Problem18P34Frontend20261003Load.program,Problem18P34Frontend20261003Coefficients.uniform F G]

theorem solve (F : FieldPresentation K) (G : FieldPresentation J)
    (ps : List (PolyExpr (Fin p ⊕ Fin n) Int)) (x t : Nat) :
    Problem18P34Frontend20261003Solve.program F ps x t=Problem18P34Frontend20261003Solve.program G ps x t := by
  simp only [Problem18P34Frontend20261003Solve.program,load F G,Problem18P34Control20261002Output.field_uniform F G]
end Mathproof.Problem18P34Frontend20261003Uniform
end

-- Module 1409/1686: Mathproof.Meta.Problem18P34Subfield20261003Uniform
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
namespace Mathproof.Problem18P34Subfield20261003Uniform
open Problem18P34Subfield20261003Descent

open Problem18AllFormatRoot20260930 Problem18P34Subfield20261003Semantics
noncomputable section
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]
variable [Field J] [Fintype J] [DecidableEq J] [SolverSize J] [SolverBase J]

theorem coefficients_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d : Nat) :
    Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program F n d=
      Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program G n d := by
  simp only [Problem18P34Subfield20261003NRecursiveCoefficientRebuild.program,
    Problem18P34Subfield20261003NConcreteFixedDataLoader.program,
    Problem18ClaudeCodeCongruenceChosen20261002.chosenCom_uniform F G,
    Problem18ClaudeCodeCongruence20261001.rgLoop_congr
      (Problem18ClaudeCodeCongruence20261001.fieldMacros_codeEq F G)]
  rfl

theorem bankCode_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d R M : Nat) :
    Problem18P34Subfield20261003NRecursiveBankRebuild.program F n d R M=
      Problem18P34Subfield20261003NRecursiveBankRebuild.program G n d R M := by
  simp only [Problem18P34Subfield20261003NRecursiveBankRebuild.program,coefficients_uniform F G]

theorem step_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d M : Nat) :
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.program F n d M=
      Problem18P34Subfield20261003NRecursiveWorkspaceStep.program G n d M := by
  simp only [Problem18P34Subfield20261003NRecursiveWorkspaceStep.program,
    Problem18P34Subfield20261003NRecursiveWorkspaceStep.rebuilds,bankCode_uniform F G]

theorem controller_uniform (F : FieldPresentation K) (G : FieldPresentation J)
    (n M l d : Nat) (answer : String) :
    Problem18P34Subfield20261003NP34ControlRun.program F n M answer l d=
      Problem18P34Subfield20261003NP34ControlRun.program G n M answer l d := by
  induction l generalizing d with
  | zero=>rfl
  | succ l ih=>simp only [Problem18P34Subfield20261003NP34ControlRun.program,ih,step_uniform F G]

theorem banks_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d R : Nat) :
    Problem18P34Subfield20261003Banks.program F n d R 0=Problem18P34Subfield20261003Banks.program G n d R 0 := by
  simp only [Problem18P34Subfield20261003Banks.program,bankCode_uniform F G]

theorem large_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d R : Nat) :
    Problem18P34Subfield20261003Raw.large F n d R=Problem18P34Subfield20261003Raw.large G n d R := by
  simp only [Problem18P34Subfield20261003Raw.large,banks_uniform F G,controller_uniform F G]

theorem small_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d R q : Nat) :
    Problem18P34Subfield20261003Raw.small F n d R q=Problem18P34Subfield20261003Raw.small G n d R q := by
  simp only [Problem18P34Subfield20261003Raw.small,banks_uniform F G]

theorem branch_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d R : Nat) :
    Problem18P34Subfield20261003All.branch F n d R=Problem18P34Subfield20261003All.branch G n d R := by
  have hs:Problem18P34Subfield20261003Raw.small F n d R=Problem18P34Subfield20261003Raw.small G n d R :=
    funext (small_uniform F G n d R)
  simp only [Problem18P34Subfield20261003All.branch,Problem18P34Subfield20261003All.smallChoices,
    large_uniform F G,hs]

theorem field_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d : Nat) :
    Problem18P34Subfield20261003All.program F n d=Problem18P34Subfield20261003All.program G n d := by
  have hb:Problem18P34Subfield20261003All.branch F n d=Problem18P34Subfield20261003All.branch G n d :=
    funext (branch_uniform F G n d)
  simp only [Problem18P34Subfield20261003All.program,Problem18P34Subfield20261003All.choices,hb]

end
end Mathproof.Problem18P34Subfield20261003Uniform
end

