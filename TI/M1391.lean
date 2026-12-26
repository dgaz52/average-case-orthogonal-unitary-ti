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

-- Module 1402/1686: Mathproof.Meta.Problem18P34MachineFrontend20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34MachineFrontend20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPConst20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPZero20261001
open Problem18IMPIntertwinerScan20261001
open Problem18ClaudeIMPUniformBanks20261002
open Problem18Elimination20260929 Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open Problem18EliminationKernelFamily20261001
noncomputable section
def anchor_m1401 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def dest : String := "P34.frontend.kernel.destination"
def ci : String := "P34.frontend.kernel.constantIndex"
def source : Expr := plus (.lit 5) (.var q.n)
def entrySource (j : Nat) : Expr := plus source (.lit j)
def entryDest (j : Nat) : Expr := plus (.var dest) (.lit j)
def materialize (j : Nat) : Com :=
  .seq (constLoad canonical q ci (.lit 1) 1)
    (.seq (.assign q.N (.var q.c))
      (.seq (copyLoop (fieldMacros anchor_m1401) q (.var dest) source)
        (.seq (mcall canonical q (fieldMacros anchor_m1401).add (entrySource j) (.lit 1) (entryDest j))
          (.assign q.N (plus (.var q.n) (.var q.c))))))
def step (j : Nat) : Com :=
  .seq (Problem18IMPIntertwinerTrialBank20261001.program q flag zeroIndex bank) (materialize j)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def materializeCost (m : Nat) : Nat :=
  constCost (.lit 1) F.e+copyCost (fieldMacros F) (.var dest) source m+
    (fieldMacros F).costPoint+50

theorem materialize_run {B Sn n m dv : Nat} {σ : Env} (j : Fin m)
    (hS : Slots F canonical q.WS Sn B σ)
    (hn : σ.vars q.n=n) (hm : σ.vars q.c=m) (hd : σ.vars dest=dv)
    (hsep : rowStart (n+m) m ≤ dv) (hfit : dv+m ≤ Sn)
    (v : Fin m → K) (hv : ∀i:Fin m,val F canonical q.WS σ (5+(n+i.val))=v i) :
    ∃τ,Run B (materialize j.val) σ τ (materializeCost F m) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i:Fin m,val F canonical q.WS τ (dv+i.val)=v i+(if i=j then 1 else 0)) ∧
      (∀ s < Sn, s ≠ 1  →  (s < dv ∨ dv + m  ≤  s)  →  val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x ∉ regNames canonical  →  x ≠ ci  →  x ≠ q.N  →  x ≠ q.j  →  τ.vars x=σ.vars x) ∧
      τ.vars q.N=n+m ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hmpos:=j.isLt
  have hSB:=hS.slots_word
  have hL : 5+(n+m) ≤ rowStart (n+m) m := by unfold rowStart; omega
  have hNB : n+m<B := by omega
  obtain ⟨s1,r1,hs1,hv1,hf1,hr1,ha1,hi1,ho1⟩:=
    const_run (F:=F) q ci (by decide) (by decide) [] (by simp) (.lit 1) trivial
      hS (evalB_lit (by omega)) (by omega) F.prime.one_lt
  have hn1 : s1.vars q.n=n := (hr1 q.n (by decide)).trans hn
  have hm1 : s1.vars q.c=m := (hr1 q.c (by decide)).trans hm
  have hd1 : s1.vars dest=dv := (hr1 dest (by decide)).trans hd
  let s2:=s1.setVar q.N m
  have r2 : Run B (.assign q.N (.var q.c)) s1 s2 2 :=
    Run.assign (evalB_var_eq hm1 (by omega))
  have hs2 : Slots F canonical q.WS Sn B s2 := hs1.setVar F canonical (by decide) (by decide) m
  have hn2 : s2.vars q.n=n := by simpa [s2,q] using hn1
  have hd2 : s2.vars dest=dv := by simpa [s2,q,dest] using hd1
  have es : source.evalB B s2=some (5+n) :=
    evalB_plus_eq (evalB_lit (by omega)) (evalB_var_eq hn2 (by omega)) rfl (by omega)
  obtain ⟨s3,r3,hs3,hv3,hf3,hr3,hj3,ha3,hi3,ho3⟩:=
    copy_run (fieldMacros F) q q_valid [dest,q.n] (by
      intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> constructor <;> decide)
      (.var dest) source (by simp [VarsIn]) (by simp [source,plus,VarsIn]) hs2
      (evalB_var_eq hd2 (by omega)) es (by simp [s2]) hfit (by omega) (Or.inr (by omega))
  have hn3 : s3.vars q.n=n := (hr3 q.n (by decide) (by decide)).trans hn2
  have hm3 : s3.vars q.c=m := by
    rw [hr3 q.c (by decide) (by decide)]
    simpa [s2,q] using hm1
  have hd3 : s3.vars dest=dv := (hr3 dest (by decide) (by decide)).trans hd2
  have evs : (entrySource j.val).evalB B s3=some (5+n+j.val) := by
    exact evalB_plus_eq
      (evalB_plus_eq (evalB_lit (by omega)) (evalB_var_eq hn3 (by omega)) rfl (by omega))
      (evalB_lit (by omega)) rfl (by omega)
  have evd : (entryDest j.val).evalB B s3=some (dv+j.val) :=
    evalB_plus_eq (evalB_var_eq hd3 (by omega)) (evalB_lit (by omega)) rfl (by omega)
  obtain ⟨s4,r4,hv4,hc4⟩:=slot_call F canonical (fieldMacros F).add_spec hs3
    (entrySource j.val) (.lit 1) (entryDest j.val) evs (evalB_lit (by omega)) evd
    trivial (by simp [entryDest,plus,NoVar,dest,canonical])
    (by simp [entryDest,plus,NoVar,dest,canonical]) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hr4 := call_regs_all hc4
  have hn4 : s4.vars q.n=n := (hr4 q.n (by decide)).trans hn3
  have hm4 : s4.vars q.c=m := (hr4 q.c (by decide)).trans hm3
  have en : (plus (.var q.n) (.var q.c)).evalB B s4=some (n+m) :=
    evalB_plus_eq (evalB_var_eq hn4 (by omega)) (evalB_var_eq hm4 (by omega)) rfl hNB
  let τ:=s4.setVar q.N (n+m)
  have hvs (s : Nat) : val F canonical q.WS τ s=val F canonical q.WS s4 s :=
    val_setVar F canonical (by decide) _ _ _
  have hs2val (s : Nat) : val F canonical q.WS s2 s=val F canonical q.WS s1 s :=
    val_setVar F canonical (by decide) _ _ _
  have hold (i : Fin m) : val F canonical q.WS s3 (5+n+i.val)=v i := by
    rw [hf3 _ (by have:=i.isLt;omega) (Or.inl (by have:=i.isLt;omega)),hs2val,
      hf1 _ (by have:=i.isLt;omega) (by omega)]
    simpa [Nat.add_assoc] using hv i
  have hone : val F canonical q.WS s3 1=1 := by
    rw [hf3 _ (by omega) (Or.inl (by omega)),hs2val,hv1]
    simp
  refine ⟨τ,?_,hc4.slots.setVar F canonical (by decide) (by decide) _,?_,?_,?_,?_,?_,?_⟩
  · exact (r1.seq (r2.seq (r3.seq (r4.seq (Run.assign en))))).mono (by
      dsimp only [materializeCost,entrySource,entryDest,source,plus,Expr.size]
      omega)
  · intro i
    rw [hvs]
    by_cases hij:i=j
    · subst i
      rw [hv4,hold,hone,if_pos rfl]
    · rw [call_val hc4 (by have:=i.isLt;omega) (by
        intro he;apply hij;apply Fin.ext;omega),hv3 i.val i.isLt,hs2val,
        hf1 _ (by have:=i.isLt;omega) (by omega)]
      simpa [Nat.add_assoc,hij] using hv i
  · intro s hs hs1 hsd
    rw [hvs,call_val hc4 hs (by omega),hf3 s hs hsd,hs2val,hf1 s hs hs1]
  · intro x hx hxc hxN hxj
    rw [vars_setVar_other hxN,hr4 x hx,hr3 x hx hxj,vars_setVar_other hxN,hr1 x hxc]
  · simp [τ]
  · exact hc4.inp.trans (hi3.trans hi1)
  · exact hc4.out.trans (ho3.trans ho1)

def stepCost (n m : Nat) : Nat :=
  copyCost (fieldMacros F) (.lit 0) (.var bank) (rowStart (n+m) m)+
    reduceCost (fieldMacros F) q (n+m) n m+zeroCost (fieldMacros F) n+18+materializeCost F m

/-- One actual augmented-coordinate trial materializes the corresponding member
of the complete kernel spanning family, including dependent and zero columns. -/
theorem step_run {B Sn n m dv : Nat} {σ : Env} (A : Matrix (Fin n) (Fin m) K) (j : Fin m)
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n+m) (hn : σ.vars q.n=n) (hm : σ.vars q.c=m) (hd : σ.vars dest=dv)
    (hsep : rowStart (n+m) m ≤ σ.vars bank)
    (hbankfit : σ.vars bank+rowStart (n+m) m ≤ Sn)
    (hz : val F canonical q.WS σ (σ.vars bank)=0)
    (hrows : restRows (fun s=>val F canonical q.WS σ (σ.vars bank+s)) (n+m) m 0=
      (rows (fun j i=>A i j)).map read)
    (hquery : rowVec (fun s=>val F canonical q.WS σ (σ.vars bank+s)) 5 (n+m)=
      read (query (m:=m) (fun i=>A i j)))
    (houtsep : rowStart (n+m) m ≤ dv) (houtfit : dv+m ≤ Sn) :
    ∃τ,Run B (step j.val) σ τ (stepCost F n m) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i:Fin m,val F canonical q.WS τ (dv+i.val)=matrixKernelFamily A j i) ∧
      (∀ s < Sn,rowStart (n+m) m ≤ s  →  (s < dv ∨ dv + m  ≤  s)  →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x ∉ regNames canonical  →  x ∉ q.moving  →  x ≠ q.N  →  x ≠ flag  →  x ≠ zeroIndex  →  x ≠ ci  →
        τ.vars x=σ.vars x) ∧
      τ.vars q.N=n+m ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hNξ,hflag,hiff,hcoord,hframe,hregs,hin,hout⟩:=
    Problem18IMPIntertwinerTrialBank20261001.bank_trial_run F q q_valid flag zeroIndex bank
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hS (fun j i=>A i j) (fun i=>A i j)
      hN hn hm hbankfit hsep hz hrows hquery
  have hnξ : ξ.vars q.n=n := by
    rw [hregs q.n (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn
  have hmξ : ξ.vars q.c=m := by
    rw [hregs q.c (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hm
  have hdξ : ξ.vars dest=dv := by
    rw [hregs dest (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hd
  obtain ⟨τ,hmrun,hτ,hval,hmem,hvar,hNτ,hi,ho⟩:=materialize_run F j hξ hnξ hmξ hdξ
    houtsep houtfit (fun i=>-read (coordinates (fun j i=>A i j) (fun i=>A i j)) i) hcoord
  refine ⟨τ,hr.seq hmrun,hτ,?_,?_,?_,hNτ,hi.trans hin,ho.trans hout⟩
  · intro i
    rw [hval i]
    simp only [matrixKernelFamily,kernelFamily,kernelArray,read_ofFn]
    ring
  · intro s hs hL hd
    rw [hmem s hs (by unfold rowStart at hL;omega) hd,hframe s hs hL]
  · intro x hx hxm hxN hxf hxz hxci
    rw [hvar x hx hxci hxN (by intro he;apply hxm;rw [he];simp [RNames.moving]),
      hregs x hx hxm hxN hxf hxz]

def banksBase : String := "P34.frontend.kernel.banksBase"
def outputBase : String := "P34.frontend.kernel.outputBase"
def select (j : Nat) : Com :=
  .seq (.assign bank (plus (.var banksBase) (.bin .mul (.lit j) (rowBase q (.var q.c)))))
    (.assign dest (plus (.var outputBase) (.bin .mul (.lit j) (.var q.c))))
def family : Nat  →  Com
  | 0 => .skip
  | k+1 => .seq (family k) (.seq (select k) (step k))

def BankRep {n m : Nat} (A : Matrix (Fin n) (Fin m) K) (j : Fin m) (b : Nat) (σ : Env) : Prop :=
  val F canonical q.WS σ b=0 ∧
  restRows (fun s=>val F canonical q.WS σ (b+s)) (n+m) m 0=(rows (fun j i=>A i j)).map read ∧
  rowVec (fun s=>val F canonical q.WS σ (b+s)) 5 (n+m)=read (query (m:=m) (fun i=>A i j))

theorem bankRep_transport {n m b : Nat} (A : Matrix (Fin n) (Fin m) K) (j : Fin m)
    {σ τ : Env} (h : BankRep F A j b σ)
    (hf : ∀ s < rowStart (n+m) m,val F canonical q.WS τ (b+s)=val F canonical q.WS σ (b+s)) :
    BankRep F A j b τ := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.add_zero] using (hf 0 (by unfold rowStart;omega)).trans h.1
  · rw [←h.2.1]
    unfold restRows
    apply List.map_congr_left
    intro u hu
    simp only [List.mem_range] at hu
    funext i
    apply hf
    have hh:=Nat.mul_le_mul_right (n+m) (show u+1 ≤ m by omega)
    have:=i.isLt
    unfold rowStart
    nlinarith
  · rw [←h.2.2]
    funext i
    apply hf
    have:=i.isLt
    unfold rowStart
    omega

def Preserved (x : String) : Prop :=
  x ∉ regNames canonical ∧ x ∉ q.moving ∧ x ≠ q.N ∧ x ≠ flag ∧ x ≠ zeroIndex ∧ x ≠ ci ∧ x ≠ bank ∧ x ≠ dest

theorem select_run {B Sn n m bs os : Nat} {σ : Env} (j : Fin m)
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n+m) (hm : σ.vars q.c=m)
    (hb : σ.vars banksBase=bs) (ho : σ.vars outputBase=os)
    (hbf : bs+m*rowStart (n+m) m ≤ Sn) (hof : os+m*m ≤ Sn) :
    ∃τ,Run B (select j.val) σ τ 50 ∧
      Slots F canonical q.WS Sn B τ ∧
      τ.vars bank=bs+j.val*rowStart (n+m) m ∧ τ.vars dest=os+j.val*m ∧
      (∀s,val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x ≠ bank  →  x ≠ dest  →  τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hj:=j.isLt
  have hSB:=hS.slots_word
  have hL : 0< rowStart (n+m) m := by unfold rowStart;omega
  have hmul:=Nat.mul_le_mul_right (rowStart (n+m) m) hj.le
  have hjm:=Nat.mul_le_mul_right m hj.le
  have hmn : m ≤ rowStart (n+m) m := by unfold rowStart;nlinarith
  have hLB : rowStart (n+m) m<B := by nlinarith
  have hmB : m<B := by omega
  have eb : (plus (.var banksBase) (.bin .mul (.lit j.val) (rowBase q (.var q.c)))).evalB B σ=
      some (bs+j.val*rowStart (n+m) m) :=
    evalB_plus_eq (evalB_var_eq hb (by omega))
      (evalB_bin (evalB_lit (by omega))
        (evalB_rowBase q (evalB_var_eq hm hmB) hN hLB) (by change j.val*rowStart (n+m) m<B;omega)) rfl (by omega)
  let s1:=σ.setVar bank (bs+j.val*rowStart (n+m) m)
  have eo : (plus (.var outputBase) (.bin .mul (.lit j.val) (.var q.c))).evalB B s1=
      some (os+j.val*m) :=
    evalB_plus_eq (evalB_var_eq (by simpa [s1,outputBase,bank] using ho) (by omega))
      (evalB_bin (evalB_lit (by omega))
        (evalB_var_eq (by simpa [s1,q,bank] using hm) hmB) (by change j.val*m<B;omega)) rfl (by omega)
  let τ:=s1.setVar dest (os+j.val*m)
  refine ⟨τ,((Run.assign eb).seq (Run.assign eo)).mono (by
    simp [rowBase,plus,Expr.size]),
    (hS.setVar F canonical (by decide) (by decide) _).setVar F canonical (by decide) (by decide) _,
    ?_,?_,?_,?_,rfl,rfl⟩
  · simp [τ,s1,bank,dest]
  · simp [τ]
  · intro s
    rw [val_setVar F canonical (show dest ≠ q.WS by decide),
      val_setVar F canonical (show bank ≠ q.WS by decide)]
  · intro x hxb hxd
    rw [vars_setVar_other hxd,vars_setVar_other hxb]

/-- All m projected columns are computed by one literal program. `n` is a
runtime dimension; the static family length m is bounded by the median cutoff. -/
theorem family_run {B Sn n m bs os : Nat} {σ : Env}
    (A : Matrix (Fin n) (Fin m) K) (k : Nat) (hk : k ≤ m)
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n+m) (hn : σ.vars q.n=n) (hm : σ.vars q.c=m)
    (hb : σ.vars banksBase=bs) (ho : σ.vars outputBase=os)
    (hbs : rowStart (n+m) m ≤ bs) (hbo : bs+m*rowStart (n+m) m ≤ os)
    (hof : os+m*m ≤ Sn)
    (hdata : ∀j:Fin m,BankRep F A j (bs+j.val*rowStart (n+m) m) σ) :
    ∃τ,Run B (family k) σ τ (k*(stepCost F n m+50)+1) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀j:Fin m,j.val<k  →  ∀i:Fin m,
        val F canonical q.WS τ (os+j.val*m+i.val)=matrixKernelFamily A j i) ∧
      (∀ s < Sn,rowStart (n+m) m ≤ s  →  (s < os ∨ os+k*m ≤ s)  →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,Preserved x  →  τ.vars x=σ.vars x) ∧
      τ.vars q.N=n+m ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction k with
  | zero =>
    refine ⟨σ,by simpa only [family,Nat.zero_mul,Nat.zero_add] using (Run.skip (B:=B) (σ:=σ)),hS,?_,fun _ _ _ _=>rfl,fun _ _=>rfl,hN,rfl,rfl⟩
    intro j hj
    omega
  | succ k ih =>
    obtain ⟨ξ,r0,hξ,hout,hframe,hregs,hNξ,hi0,ho0⟩:=ih (by omega)
    have hnξ : ξ.vars q.n=n := (hregs q.n (by unfold Preserved;decide)).trans hn
    have hmξ : ξ.vars q.c=m := (hregs q.c (by unfold Preserved;decide)).trans hm
    have hbξ : ξ.vars banksBase=bs := (hregs banksBase (by unfold Preserved;decide)).trans hb
    have hoξ : ξ.vars outputBase=os := (hregs outputBase (by unfold Preserved;decide)).trans ho
    let j : Fin m:=⟨k,by omega⟩
    have hLpos : 0< rowStart (n+m) m := by unfold rowStart;omega
    have hkj:=Nat.mul_le_mul_right (rowStart (n+m) m) (show k+1 ≤ m by omega)
    have hkm:=Nat.mul_le_mul_right m (show k+1 ≤ m by omega)
    have hDj : BankRep F A j (bs+k*rowStart (n+m) m) ξ := by
      apply bankRep_transport F A j (hdata j)
      intro s hs
      apply hframe _ (by nlinarith) (by omega) (Or.inl (by nlinarith))
    obtain ⟨s1,r1,hs1,hbank1,hdest1,hval1,hvar1,hi1,ho1⟩:=
      select_run F j hξ hNξ hmξ hbξ hoξ (by omega) hof
    have hDj1 : BankRep F A j (bs+k*rowStart (n+m) m) s1 :=
      bankRep_transport F A j hDj (fun s _=>hval1 _)
    obtain ⟨τ,r2,hτ,hrow,hmem,hvar,hNτ,hi2,ho2⟩:=step_run F A j hs1
      ((hvar1 q.N (by decide) (by decide)).trans hNξ)
      ((hvar1 q.n (by decide) (by decide)).trans hnξ)
      ((hvar1 q.c (by decide) (by decide)).trans hmξ) hdest1
      (by rw [hbank1];dsimp [j];omega) (by rw [hbank1];dsimp [j];nlinarith)
      (by rw [hbank1];exact hDj1.1)
      (by rw [hbank1];exact hDj1.2.1)
      (by rw [hbank1];exact hDj1.2.2)
      (by dsimp [j];omega) (by dsimp [j];nlinarith)
    refine ⟨τ,(r0.seq (r1.seq r2)).mono (by nlinarith),hτ,?_,?_,?_,hNτ,
      hi2.trans (hi1.trans hi0),ho2.trans (ho1.trans ho0)⟩
    · intro j' hj' i
      by_cases he:j'.val=k
      · have hje:j'=j:=Fin.ext he
        subst j'
        exact hrow i
      · have hjk:j'.val<k:=by omega
        have hmul:=Nat.mul_le_mul_right m (show j'.val+1 ≤ k by omega)
        have hi:=i.isLt
        rw [hmem _ (by nlinarith) (by omega) (Or.inl (by dsimp [j];nlinarith)),hval1]
        exact hout j' hjk i
    · intro s hs hLs hside
      rw [hmem s hs hLs (by dsimp [j];rcases hside with h|h;exact Or.inl (by omega);exact Or.inr (by nlinarith)),
        hval1,hframe s hs hLs (by rcases hside with h|h;exact Or.inl h;exact Or.inr (by nlinarith))]
    · intro x hx
      rcases hx with ⟨hx,hxm,hxN,hxf,hxz,hxc,hxb,hxd⟩
      rw [hvar x hx hxm hxN hxf hxz hxc,hvar1 x hxb hxd,hregs x ⟨hx,hxm,hxN,hxf,hxz,hxc,hxb,hxd⟩]

end
end Mathproof.Problem18P34MachineFrontend20261002
end

-- Module 1403/1686: Mathproof.Meta.Problem18P34MachineFrontendBanks20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34MachineFrontendBanks20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPIntertwinerScan20261001 Problem18ClaudeIMPUniformBanks20261002
open Problem18ClaudeIMPBankLoad20261001 Problem18P34MachineFrontend20261002
noncomputable section
def anchor_m1402 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def matrixBase : String := "P34.frontend.kernel.matrixBase"
def loader : LNames :=
  ⟨bank,"P34.frontend.kernel.querySource",matrixBase,q.n,q.c,
    "P34.frontend.kernel.load.N","P34.frontend.kernel.load.L","P34.frontend.kernel.load.k",
    "P34.frontend.kernel.load.i","P34.frontend.kernel.load.ra","P34.frontend.kernel.load.sa",
    "P34.frontend.kernel.load.ci"⟩
theorem loader_valid : loader.Valid canonical q := by constructor <;> decide

def loadStep (j : Nat) : Com := .seq (select j)
  (.seq (.assign loader.xs (plus (.var matrixBase) (.bin .mul (.lit j) (.var q.n))))
    (loadCom (fieldMacros anchor_m1402) q loader))
def prepare : Nat  →  Com
  | 0 => .skip
  | k+1 => .seq (prepare k) (loadStep k)
def program (m : Nat) : Com := .seq (prepare m) (family m)

def Protected (x : String) : Prop := x ∉ regNames canonical ∧ x ≠ q.j ∧ x ≠ q.N ∧
  x ∉ loader.work ∧ x ≠ bank ∧ x ≠ dest ∧ x ≠ loader.xs

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem loadStep_run {B Sn n m bs os vb : Nat} {σ : Env}
    (A : Matrix (Fin n) (Fin m) K) (j : Fin m)
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n+m) (hn : σ.vars q.n=n) (hm : σ.vars q.c=m)
    (hb : σ.vars banksBase=bs) (ho : σ.vars outputBase=os) (hv : σ.vars matrixBase=vb)
    (hbs : rowStart (n+m) m ≤ bs) (hbo : bs+m*rowStart (n+m) m ≤ os)
    (hov : os+m*m ≤ vb) (hvf : vb+m*n ≤ Sn)
    (hdata : ∀i:Fin m,∀t:Fin n,val F canonical q.WS σ (vb+i.val*n+t.val)=A t i) :
    ∃τ,Run B (loadStep j.val) σ τ (loadCost (fieldMacros F).costPoint F.e n m+60) ∧
      Slots F canonical q.WS Sn B τ ∧ BankRep F A j (bs+j.val*rowStart (n+m) m) τ ∧
      (∀ s < Sn,(s < bs+j.val*rowStart (n+m) m ∨ bs+(j.val+1)*rowStart (n+m) m ≤ s)  →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,Protected x  →  τ.vars x=σ.vars x) ∧
      τ.vars q.N=n+m ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hj:=j.isLt
  have hL : 0< rowStart (n+m) m := by unfold rowStart;omega
  have hSB:=hS.slots_word
  have hjL:=Nat.mul_le_mul_right (rowStart (n+m) m) (show j.val+1 ≤ m by omega)
  have hjn:=Nat.mul_le_mul_right n (show j.val+1 ≤ m by omega)
  obtain ⟨ξ,r0,hξ,hbank,hdest,hval,hvar,hi0,ho0⟩:=
    select_run F j hS hN hm hb ho (by omega) (by omega)
  have hnv : ξ.vars q.n=n := (hvar q.n (by decide) (by decide)).trans hn
  have hmv : ξ.vars q.c=m := (hvar q.c (by decide) (by decide)).trans hm
  have hvv : ξ.vars matrixBase=vb := (hvar matrixBase (by decide) (by decide)).trans hv
  have hnmB : n+m<B := by unfold rowStart at hbs;omega
  have ex : (plus (.var matrixBase) (.bin .mul (.lit j.val) (.var q.n))).evalB B ξ=
      some (vb+j.val*n) :=
    evalB_plus_eq (evalB_var_eq hvv (by omega))
      (evalB_bin (evalB_lit (by omega)) (evalB_var_eq hnv (by omega))
        (by change j.val*n<B;nlinarith)) rfl (by nlinarith)
  let η:=ξ.setVar loader.xs (vb+j.val*n)
  have hη : Slots F canonical q.WS Sn B η := hξ.setVar F canonical (by decide) (by decide) _
  have hev (s : Nat) : val F canonical q.WS η s=val F canonical q.WS σ s :=
    (val_setVar F canonical (by decide) _ _ _).trans (hval s)
  obtain ⟨τ,rl,hτ,hzero,hrows,hquery,hNτ,hbankτ,hmem,hregs,harr,hi,ho'⟩:=
    load_bank_trial (fieldMacros F) q q_valid loader loader_valid hη (xb := vb+j.val*n) (vb := vb) (bb := bs+j.val*rowStart (n+m) m)
      (by simpa [η,loader,q,bank] using hbank)
      (by simp [η])
      (by simpa [η,loader,matrixBase] using hvv)
      (by simpa [η,loader,q] using hnv)
      (by simpa [η,loader,q] using hmv)
      (by nlinarith) (by nlinarith) hvf
      (Or.inr (by nlinarith)) (Or.inr (by nlinarith))
      (fun t=>A t j) (fun i t=>A t i)
      (fun t=>by rw [hev];exact hdata j t)
      (fun i t=>by rw [hev];exact hdata i t)
  refine ⟨τ,(r0.seq ((Run.assign ex).seq rl)).mono (by simp only [plus,Expr.size];omega),
    hτ,⟨hzero,hrows,hquery⟩,?_,?_,hNτ,hi.trans hi0,ho'.trans ho0⟩
  · intro s hs hside
    rw [hmem s hs (by rcases hside with h|h;exact Or.inl h;exact Or.inr (by nlinarith)),hev]
  · intro x hx
    rcases hx with ⟨hx,hxj,hxN,hxw,hxb,hxd,hxx⟩
    rw [hregs x hx hxj hxN hxw,vars_setVar_other hxx,hvar x hxb hxd]

theorem prepare_run {B Sn n m bs os vb : Nat} {σ : Env}
    (A : Matrix (Fin n) (Fin m) K) (k : Nat) (hk : k ≤ m)
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n+m) (hn : σ.vars q.n=n) (hm : σ.vars q.c=m)
    (hb : σ.vars banksBase=bs) (ho : σ.vars outputBase=os) (hv : σ.vars matrixBase=vb)
    (hbs : rowStart (n+m) m ≤ bs) (hbo : bs+m*rowStart (n+m) m ≤ os)
    (hov : os+m*m ≤ vb) (hvf : vb+m*n ≤ Sn)
    (hdata : ∀i:Fin m,∀t:Fin n,val F canonical q.WS σ (vb+i.val*n+t.val)=A t i) :
    ∃τ,Run B (prepare k) σ τ (k*(loadCost (fieldMacros F).costPoint F.e n m+60)+1) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀j:Fin m,j.val<k  →  BankRep F A j (bs+j.val*rowStart (n+m) m) τ) ∧
      (∀ s < Sn,(s < bs ∨ bs+k*rowStart (n+m) m ≤ s)  →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,Protected x  →  τ.vars x=σ.vars x) ∧
      τ.vars q.N=n+m ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction k with
  | zero =>
    refine ⟨σ,by simpa [prepare] using (Run.skip (B:=B) (σ:=σ)),hS,?_,fun _ _ _=>rfl,
      fun _ _=>rfl,hN,rfl,rfl⟩
    intro j hj;omega
  | succ k ih =>
    obtain ⟨ξ,r0,hξ,hbank,hmem,hregs,hNξ,hi0,ho0⟩:=ih (by omega)
    have hnξ : ξ.vars q.n=n := (hregs q.n (by unfold Protected;decide)).trans hn
    have hmξ : ξ.vars q.c=m := (hregs q.c (by unfold Protected;decide)).trans hm
    have hbξ : ξ.vars banksBase=bs := (hregs banksBase (by unfold Protected;decide)).trans hb
    have hoξ : ξ.vars outputBase=os := (hregs outputBase (by unfold Protected;decide)).trans ho
    have hvξ : ξ.vars matrixBase=vb := (hregs matrixBase (by unfold Protected;decide)).trans hv
    have hkL:=Nat.mul_le_mul_right (rowStart (n+m) m) (show k ≤ m by omega)
    have hdataξ : ∀i:Fin m,∀t:Fin n,val F canonical q.WS ξ (vb+i.val*n+t.val)=A t i := by
      intro i t
      have him:=Nat.mul_le_mul_right n (show i.val+1 ≤ m by omega)
      have ht:=t.isLt
      rw [hmem _ (by nlinarith) (Or.inr (by omega)),hdata]
    let j : Fin m:=⟨k,by omega⟩
    obtain ⟨τ,r1,hτ,hnew,hframe,hvar,hNτ,hi1,ho1⟩:=
      loadStep_run F A j hξ hNξ hnξ hmξ hbξ hoξ hvξ hbs hbo hov hvf hdataξ
    refine ⟨τ,(r0.seq r1).mono (by nlinarith),hτ,?_,?_,?_,hNτ,hi1.trans hi0,ho1.trans ho0⟩
    · intro j' hj'
      by_cases he:j'.val=k
      · have hje:j'=j:=Fin.ext he
        subst j';exact hnew
      · have hjk:j'.val<k:=by omega
        have hjL:=Nat.mul_le_mul_right (rowStart (n+m) m) (show j'.val+1 ≤ k by omega)
        apply bankRep_transport F A j' (hbank j' hjk)
        intro s hs
        apply hframe _ (by nlinarith) (Or.inl (by dsimp [j];nlinarith))
    · intro s hs hside
      rw [hframe s hs (by dsimp [j];rcases hside with h|h;exact Or.inl (by omega);exact Or.inr h),
        hmem s hs (by rcases hside with h|h;exact Or.inl h;exact Or.inr (by nlinarith))]
    · intro x hx
      exact (hvar x hx).trans (hregs x hx)

/-- Complete kernel-family construction from dense matrix entries. Every saved
bank is produced by the existing native loader before the complete batch runs. -/
theorem run {B Sn n m bs os vb : Nat} {σ : Env}
    (A : Matrix (Fin n) (Fin m) K)
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n+m) (hn : σ.vars q.n=n) (hm : σ.vars q.c=m)
    (hb : σ.vars banksBase=bs) (ho : σ.vars outputBase=os) (hv : σ.vars matrixBase=vb)
    (hbs : rowStart (n+m) m ≤ bs) (hbo : bs+m*rowStart (n+m) m ≤ os)
    (hov : os+m*m ≤ vb) (hvf : vb+m*n ≤ Sn)
    (hdata : ∀i:Fin m,∀t:Fin n,val F canonical q.WS σ (vb+i.val*n+t.val)=A t i) :
    ∃τ,Run B (program m) σ τ
      (m*(loadCost (fieldMacros F).costPoint F.e n m+stepCost F n m+110)+2) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀j i:Fin m,val F canonical q.WS τ (os+j.val*m+i.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily A j i) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,r0,hξ,hbanks,hmem,hregs,hNξ,hi0,ho0⟩:=
    prepare_run F A m le_rfl hS hN hn hm hb ho hv hbs hbo hov hvf hdata
  obtain ⟨τ,r1,hτ,hfamily,hframe,hvar,hNτ,hi1,ho1⟩:=
    family_run F A m le_rfl hξ hNξ
      ((hregs q.n (by unfold Protected;decide)).trans hn)
      ((hregs q.c (by unfold Protected;decide)).trans hm)
      ((hregs banksBase (by unfold Protected;decide)).trans hb)
      ((hregs outputBase (by unfold Protected;decide)).trans ho)
      hbs hbo (by omega) (fun j=>hbanks j j.isLt)
  exact ⟨τ,(r0.seq r1).mono (by nlinarith),hτ,fun j i=>hfamily j j.isLt i,hi1.trans hi0,ho1.trans ho0⟩

def capacity (n m : Nat) : Nat := (m+1)*rowStart (n+m) m+m*m+m*n

end
end Mathproof.Problem18P34MachineFrontendBanks20261002
end

-- Module 1404/1686: Mathproof.Meta.Problem18P34AssemblyMatrixLayout20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34AssemblyMatrixLayout20261003
open Problem18ClaudeIMPPivot20261001

def banks (r c m : Nat) := r+rowStart (c+m) m
def kernel (r c m : Nat) := r+(m+1)*rowStart (c+m) m
def transpose (r c m : Nat) := kernel r c m+m*m
def target (r c m : Nat) := transpose r c m+c*m
def targetGram (r c m : Nat) := target r c m+c*m
def targetWork (r c m : Nat) := targetGram r c m+m*m
def sourceTranspose (r c m : Nat) := targetWork r c m+3
def source (r c m : Nat) := sourceTranspose r c m+c*m
def sourceGram (r c m : Nat) := source r c m+c*m
def sourceWork (r c m : Nat) := sourceGram r c m+m*m
def capacity (r c m : Nat) := sourceWork r c m+3

theorem kernel_layout (r c m : Nat) :
    rowStart (c+m) m ≤ banks r c m ∧
    banks r c m+m*rowStart (c+m) m ≤ kernel r c m ∧
    kernel r c m+m*m ≤ transpose r c m ∧
    transpose r c m+m*c ≤ capacity r c m := by
  unfold banks kernel transpose capacity sourceWork sourceGram source sourceTranspose targetWork targetGram target
  constructor
  · omega
  constructor
  · nlinarith
  constructor
  · rfl
  · dsimp [transpose,kernel]
    nlinarith

theorem capacity_bound (r c m : Nat) :
    capacity r c m ≤ (r+(m+1)^2*(m+5)+3*m*m+4*m+6)*(c+1) := by
  unfold capacity sourceWork sourceGram source sourceTranspose targetWork targetGram target transpose kernel rowStart
  nlinarith [Nat.zero_le (r*c),Nat.zero_le (c*(m+1)^2*(m+5)),
    Nat.zero_le (c*(m+1)^2),Nat.zero_le (c*m*m)]

open Lax13Proofs.Imp Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The shared source/target layout supplies the Gram routine's concrete
nonoverlap requirements; all saved data occupy ordinary decoded workspace slots. -/
theorem target_input {B S r c m : Nat} (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars height=c) (hm : σ.vars width=m) (hc0 : 0 < c) (hm0 : 0 < m)
    (hcB : c < B) (hmB : m < B) (hnB : F.e*(c*m) < B) (hmmB : m*m < B)
    (ha : σ.vars adj=F.e+1+transpose r c m*F.e)
    (hb : σ.vars src=F.e+1+target r c m*F.e)
    (ho : σ.vars dst=F.e+1+targetGram r c m*F.e)
    (ht : σ.vars work=F.e+1+targetWork r c m*F.e)
    (hcap : capacity r c m ≤ S) :
    Problem18P34AssemblyMatrixGram20261003.Input F B S c m σ := by
  have hfit:=hs.fit
  rw [hw] at hfit
  refine ⟨hv,hs,hc,hm,hc0,hm0,hcB,hmB,hnB,hmmB,?_,?_,?_,?_,?_⟩
  · rw [hz,ha];omega
  · rw [ha,hb];unfold target;nlinarith
  · rw [hb,ho];unfold targetGram;nlinarith
  · rw [ho,ht];unfold targetWork;nlinarith
  · rw [ht]
    have hh:targetWork r c m+3 ≤ capacity r c m:=by
      unfold capacity sourceWork sourceGram source sourceTranspose;omega
    have hmul:=Nat.mul_le_mul_right F.e (hh.trans hcap)
    nlinarith

theorem source_input {B S r c m : Nat} (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars height=c) (hm : σ.vars width=m) (hc0 : 0 < c) (hm0 : 0 < m)
    (hcB : c < B) (hmB : m < B) (hnB : F.e*(c*m) < B) (hmmB : m*m < B)
    (ha : σ.vars adj=F.e+1+sourceTranspose r c m*F.e)
    (hb : σ.vars src=F.e+1+source r c m*F.e)
    (ho : σ.vars dst=F.e+1+sourceGram r c m*F.e)
    (ht : σ.vars work=F.e+1+sourceWork r c m*F.e)
    (hcap : capacity r c m ≤ S) :
    Problem18P34AssemblyMatrixGram20261003.Input F B S c m σ := by
  have hfit:=hs.fit
  rw [hw] at hfit
  refine ⟨hv,hs,hc,hm,hc0,hm0,hcB,hmB,hnB,hmmB,?_,?_,?_,?_,?_⟩
  · rw [hz,ha];omega
  · rw [ha,hb];unfold source;nlinarith
  · rw [hb,ho];unfold sourceGram;nlinarith
  · rw [ho,ht];unfold sourceWork;nlinarith
  · rw [ht]
    have hmul:=Nat.mul_le_mul_right F.e hcap
    unfold capacity at hmul;nlinarith

end Mathproof.Problem18P34AssemblyMatrixLayout20261003
end

-- Module 1405/1686: Mathproof.Meta.Problem18P34AssemblyMatrixReserve20261003
section
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18ClaudeIMPLoad20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Problem18ClaudeIMPSlots20261001

def base (R c m : Nat) :=R+inStart m c
def coefficient (R m w : Nat) :=R+inStart m 0+m+(m+1)^2*(m+5)+3*m*m+4*m+6+w+1
def slots (R c m w : Nat) :=coefficient R m w*(c+1)^2
def expression (R m w : Nat) (cv : String) : Expr :=
  .bin .mul (.bin .mul (.lit (coefficient R m w)) (.bin .add (.var cv) (.lit 1)))
    (.bin .add (.var cv) (.lit 1))

theorem capacity (R c m w : Nat) :
    Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m+c*w ≤ slots R c m w := by
  have h:=capacity_bound (base R c m) c m
  have hbase:base R c m ≤ (R+inStart m 0+m)*(c+1):=by unfold base inStart;nlinarith
  have hmul:=Nat.mul_le_mul_right (c+1)
    (show base R c m+(m+1)^2*(m+5)+3*m*m+4*m+6 ≤
      (R+inStart m 0+m+(m+1)^2*(m+5)+3*m*m+4*m+6)*(c+1) by
        have hh:=Nat.add_le_add hbase
          (Nat.le_mul_of_pos_right ((m+1)^2*(m+5)+3*m*m+4*m+6) (by omega : 0 < c+1))
        nlinarith only [hh])
  unfold slots coefficient
  nlinarith [Nat.zero_le (c*c*w),Nat.zero_le ((c+1)^2)]

theorem base_lower (R c m : Nat) : R ≤ base R c m ∧ inStart m c ≤ base R c m := by
  unfold base;omega

theorem eval {B R c m w : Nat} (cv : String) (σ : Env)
    (hc : σ.vars cv=c) (hS : slots R c m w < B) :
    (expression R m w cv).evalB B σ=some (slots R c m w) := by
  have hK:0 < coefficient R m w:=by unfold coefficient;omega
  have hs:coefficient R m w*(c+1)*(c+1) < B:=by simpa [slots,pow_two,Nat.mul_assoc] using hS
  have hprod:coefficient R m w*(c+1) ≤ coefficient R m w*(c+1)*(c+1):=
    Nat.le_mul_of_pos_right _ (by omega)
  have hp:coefficient R m w*(c+1) < B:=hprod.trans_lt hs
  have hcB:c+1 < B:=(Nat.le_mul_of_pos_left _ hK).trans_lt hp
  have hKB:coefficient R m w < B:=(Nat.le_mul_of_pos_right _ (by omega : 0 < c+1)).trans_lt hp
  have ec:(Expr.var cv).evalB B σ=some c:=by simpa only [hc] using evalB_var (σ:=σ) (x:=cv) (by rw [hc];omega)
  have ep:(Expr.bin .add (.var cv) (.lit 1)).evalB B σ=some (c+1):=
    evalB_bin (op:=Bop.add) ec (evalB_lit (by omega)) hcB
  have eh:=evalB_bin (op:=Bop.mul) (evalB_bin (op:=Bop.mul) (evalB_lit hKB) ep hp) ep hs
  simpa only [expression,slots,pow_two,Bop.apply,Nat.mul_assoc] using eh
end Mathproof.Problem18P34AssemblyMatrixReserve20261003
end

-- Module 1406/1686: Mathproof.Meta.Problem18P34Subfield20261003Profiles
section
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace Mathproof.Problem18P34Subfield20261003Profiles
open Problem18AllFormatRoot20260930
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Layout
noncomputable section

abbrev Profile (cutoff : Nat) := Bool × Fin (cutoff+1) × Fin (cutoff+1)
def mode {cutoff : Nat} (i : Profile cutoff) : Bool := i.1
def a {cutoff : Nat} (i : Profile cutoff) : Nat := i.2.1.val
def b {cutoff : Nat} (i : Profile cutoff) : Nat := i.2.2.val
def n {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34Assembly20261003Profiles.variableCount (mode i) (a i) (b i)
def d {cutoff : Nat} (i : Profile cutoff) : Nat :=
  if mode i then degree (Problem18P34Frontend20261003UnitaryPacked.templates (a i) (b i))
  else degree (Problem18P34Frontend20261003Packed.templates (a i) (b i))
def layoutSpace {cutoff : Nat} (i : Profile cutoff) : Nat :=
  if mode i then space (Problem18P34Frontend20261003UnitaryPacked.templates (a i) (b i))
  else space (Problem18P34Frontend20261003Packed.templates (a i) (b i))
def layoutConstant {cutoff : Nat} (i : Profile cutoff) : Nat :=
  if mode i then constant (Problem18P34Frontend20261003UnitaryPacked.templates (a i) (b i))
  else constant (Problem18P34Frontend20261003Packed.templates (a i) (b i))
def oldSlots {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18ConcreteDescendantBudget20261002.envelope Problem18RecursiveWorkspace20261002.slotNeed
    (n i) (n i+1) (d i)
def oldWords {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18ConcreteDescendantBudget20261002.envelope Problem18RecursiveWorkspace20261002.wordNeed
    (n i) (n i+1) (d i)
def subSlots {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34Subfield20261003NConcreteDescendantBudget.envelope
    Problem18P34Subfield20261003NRecursiveWorkspace.slotNeed (n i) (n i+1) (d i)
def subWords {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34Subfield20261003NConcreteDescendantBudget.envelope
    Problem18P34Subfield20261003NRecursiveWorkspace.wordNeed (n i) (n i+1) (d i)
def smallSlots {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34Subfield20261003SmallBounds.slots (n i) (d i)
def smallWords {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34Subfield20261003SmallBounds.words (n i) (d i)
def threshold {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34Control20261002Certificate.threshold (n i) (d i)
def box {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18ComponentParameters20261001.boxSize (n i) (d i)
def width {cutoff : Nat} (i : Profile cutoff) : Nat := a i*b i
def columns {cutoff : Nat} (i : Profile cutoff) : Nat :=width i+1
/-- Coordinates require generator-square input plus four saved blocks,
eight work cells, twice as many outputs, and a copy scratch cell. -/
def coordinateSlots {cutoff : Nat} (i : Profile cutoff) : Nat :=
  3*(4*(width i)^2+1)+16
/-- Fixed reserve below runtime-sized matrix buffers. -/
def base {cutoff : Nat} (i : Profile cutoff) : Nat :=
  layoutSpace i+coordinateSlots i+oldSlots i+subSlots i+smallSlots i+
    Problem18ClaudeIMPLoad20261001.inStart (columns i) (columns i)+5+(columns i)^2
def matrixCoefficient {cutoff : Nat} (i : Profile cutoff) : Nat :=
  Problem18P34AssemblyMatrixReserve20261003.coefficient (base i) (columns i) (width i)+coordinateSlots i
/-- All numerical guards are fixed by cutoff, not by the input field. -/
def demands {cutoff : Nat} (i : Profile cutoff) : List Nat :=
  [layoutSpace i,layoutConstant i,oldSlots i,oldWords i,subSlots i,subWords i,
    smallSlots i,smallWords i,n i,d i,threshold i+1,box i+1,(threshold i)^(n i),
    base i,matrixCoefficient i,coordinateSlots i,2*width i,columns i+1]
def coefficient (cutoff : Nat) : Nat :=
  1+Problem18P34Assembly20261003Profiles.reserve cutoff 1+
    Finset.univ.sup (fun i : Profile cutoff => (demands i).sum)

theorem positive (cutoff : Nat) : 0<coefficient cutoff := by unfold coefficient;omega

theorem prefix_le (cutoff : Nat) :
    Problem18P34Assembly20261003Profiles.reserve cutoff 1 ≤ coefficient cutoff := by
  unfold coefficient;omega

theorem demand_le {cutoff : Nat} (i : Profile cutoff) {x : Nat} (hx : x∈demands i) :
    x ≤ coefficient cutoff := by
  have hsum:=Problem18P34Frontend20261003Layout.member_sum (demands i) x hx
  have hm:(demands i).sum ≤ Finset.univ.sup (fun j:Profile cutoff=>(demands j).sum):=
    Finset.le_sup (f:=fun j:Profile cutoff=>(demands j).sum) (Finset.mem_univ i)
  exact hsum.trans (hm.trans (Nat.le_add_left _ _))

theorem demand_at {cutoff : Nat} (i : Profile cutoff) (j : Nat) (hj : j<(demands i).length) :
    (demands i)[j] ≤ coefficient cutoff := demand_le i (List.getElem_mem hj)

theorem resources {cutoff : Nat} (i : Profile cutoff) :
    layoutSpace i ≤ coefficient cutoff ∧ layoutConstant i ≤ coefficient cutoff ∧
    oldSlots i ≤ coefficient cutoff ∧ oldWords i ≤ coefficient cutoff ∧
    subSlots i ≤ coefficient cutoff ∧ subWords i ≤ coefficient cutoff ∧
    smallSlots i ≤ coefficient cutoff ∧ smallWords i ≤ coefficient cutoff ∧
    n i ≤ coefficient cutoff ∧ d i ≤ coefficient cutoff ∧
    threshold i+1 ≤ coefficient cutoff ∧ box i+1 ≤ coefficient cutoff ∧
    (threshold i)^(n i) ≤ coefficient cutoff ∧ base i ≤ coefficient cutoff ∧
    matrixCoefficient i ≤ coefficient cutoff ∧ coordinateSlots i ≤ coefficient cutoff ∧
    2*width i ≤ coefficient cutoff ∧ columns i+1 ≤ coefficient cutoff := by
  exact ⟨by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 0 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 1 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 2 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 3 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 4 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 5 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 6 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 7 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 8 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 9 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 10 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 11 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 12 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 13 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 14 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 15 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 16 (by simp only [demands,List.length_cons,List.length_nil];omega)),
    by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 17 (by simp only [demands,List.length_cons,List.length_nil];omega))⟩

theorem constant_le_capacity (cutoff A B C : Nat) :
    coefficient cutoff ≤ Problem18P34Subfield20261003Storage.capacity (coefficient cutoff) A B C :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem matrix_capacity {cutoff : Nat} (i : Profile cutoff) (A B C c : Nat)
    (hc : c ≤ A+B+C) :
    Problem18P34AssemblyMatrixLayout20261003.capacity
      (Problem18P34AssemblyMatrixReserve20261003.base (base i) c (columns i)) c (columns i)+
        c*width i+coordinateSlots i ≤
      Problem18P34Subfield20261003Storage.capacity (coefficient cutoff) A B C := by
  have h:=Problem18P34AssemblyMatrixReserve20261003.capacity (base i) c (columns i) (width i)
  have hm:matrixCoefficient i ≤ coefficient cutoff:=by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 14 (by simp only [demands,List.length_cons,List.length_nil];omega))
  have hp:1 ≤ (c+1)^2:=by nlinarith [Nat.zero_le (c*c)]
  have hd:=Nat.mul_le_mul_left (coordinateSlots i) hp
  have hs:(c+1)^2 ≤ (A+B+C+1)^2:=Nat.pow_le_pow_left (by omega) 2
  have hb:=Nat.mul_le_mul hm hs
  unfold Problem18P34AssemblyMatrixReserve20261003.slots at h
  unfold Problem18P34Subfield20261003Storage.capacity
  unfold matrixCoefficient at hb
  nlinarith only [h,hd,hb]
end
end Mathproof.Problem18P34Subfield20261003Profiles
end

-- Module 1410/1686: Mathproof.Meta.Problem18P34Subfield20261003QueryResources
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003QueryResources
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18P34Subfield20261003Profiles
open Problem18P34Subfield20261003Storage
open Problem18P34Assembly20261003QueryBounds
open Problem18P34Machine20261002Resources
noncomputable section

def slotPolynomial (cutoff : Nat) : Polynomial Nat :=
  Polynomial.C (coefficient cutoff)*(3*Polynomial.X+1)^2

theorem capacity_bound (cutoff A B C x : Nat) (ha : A≤x) (hb : B≤x) (hc : C≤x) :
    capacity (coefficient cutoff) A B C ≤ (slotPolynomial cutoff).eval x := by
  norm_num [slotPolynomial,capacity]
  gcongr
  omega

theorem volume_coefficient (cutoff : Nat) : 2*cutoff^2 ≤ coefficient cutoff := by
  let i : Profile cutoff := (false,⟨cutoff,by omega⟩,⟨cutoff,by omega⟩)
  have h : 2*width i ≤ coefficient cutoff := by simpa only [demands,List.getElem_cons_zero,List.getElem_cons_succ] using (demand_at i 16 (by simp only [demands,List.length_cons,List.length_nil];omega))
  simpa [i,width,a,b,pow_two] using h

theorem data_capacity (cutoff A B C : Nat)
    (hv : A*B*C ≤ cutoff^2*(A+B+C)) :
    2*(A*B*C) ≤ capacity (coefficient cutoff) A B C := by
  have hm:=Nat.mul_le_mul_right (A+B+C) (volume_coefficient cutoff)
  have hp:A+B+C ≤ (A+B+C+1)^2:=by nlinarith [Nat.zero_le ((A+B+C)*(A+B+C))]
  have hc:=Nat.mul_le_mul_left (coefficient cutoff) hp
  unfold capacity
  nlinarith only [hv,hm,hc]

theorem median_volume (cutoff A B C : Nat)
    (hm : Problem18AllFormatRoot20260930.median A B C<cutoff) :
    A*B*C ≤ cutoff^2*(A+B+C) := by
  let o:=Problem18TensorSorting20261001.sortOrder A B C
  let s:=Problem18TensorSorting20261001.shape o A B C
  have hsort:=Problem18TensorSorting20261001.sorted_shape A B C
  have hmid:s.2.1<cutoff:=by
    simpa only [s,o,Problem18TensorSorting20261001.sorted_middle_median] using hm
  have hfirst:s.1≤ cutoff:=by change s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 at hsort;omega
  have hlast:s.2.2≤A+B+C:=by
    dsimp [s];cases o <;> simp [Problem18TensorSorting20261001.shape] <;> omega
  have hmul:=Nat.mul_le_mul (Nat.mul_le_mul hfirst (Nat.le_of_lt hmid)) hlast
  rw [Problem18TensorSorting20261001.shape_product o A B C] at hmul
  simpa only [pow_two] using hmul

variable {K : Type} [Field K] [Fintype K]

theorem guards (F : FieldPresentation K) {cutoff A B C : Nat} (i : Profile cutoff) :
    let S:=capacity (coefficient cutoff) A B C
    let W:=Problem18P34Assembly20261003Profiles.bound F cutoff 1 S
    layoutSpace i ≤ S ∧ layoutConstant i < W ∧
    oldSlots i ≤ S ∧ oldWords i < W ∧ subSlots i ≤ S ∧ subWords i < W ∧
    smallSlots i ≤ S ∧ smallWords i < W ∧ n i < W ∧ d i < W ∧
    threshold i+1 < W ∧ box i+1 < W ∧ (threshold i)^(n i)<W ∧
    7<W ∧ Fintype.card K<W ∧ S+1<W := by
  dsimp only
  have hC:=constant_le_capacity cutoff A B C
  have hp:Problem18P34Assembly20261003Profiles.reserve cutoff 1 ≤
      capacity (coefficient cutoff) A B C:=(prefix_le cutoff).trans hC
  obtain ⟨_,_,hS,hK,_,_,_,_,h7,_⟩:=Problem18P34Assembly20261003Profiles.resources F cutoff 1 _
    (n:=0) (by unfold Problem18P34Assembly20261003Profiles.maxVariables;omega) hp
  obtain ⟨h1,h2,h3,h4,h5,h6,h7',h8,h9,h10,h11,h12,h13,_⟩:=resources i
  exact ⟨h1.trans hC,by omega,h3.trans hC,by omega,h5.trans hC,by omega,
    h7'.trans hC,by omega,by omega,by omega,by omega,by omega,by omega,h7,hK,hS⟩

theorem query_bounds (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {A B C : Nat} (T U : RectTensor A B C K) (hv : validSize K u q)
    (ha : 0<A) (hb : 0<B) (hc : 0<C) :
    let x:=Lax51.BinaryWordEncoding.bitSize (Problem18RAMUniformRootRuntime20261001.queryWords F u q T U)
    let S:=capacity (coefficient cutoff) A B C
    S ≤ (slotPolynomial cutoff).eval x ∧
    exponent (32*(S+1)) (Problem18P34Assembly20261003Profiles.words cutoff 1+S+17) (bits (K:=K)) ≤
      (wordPolynomial (Problem18P34Assembly20261003Profiles.words cutoff 1) (slotPolynomial cutoff)).eval x := by
  dsimp only
  obtain ⟨hA,hB,hC,_,_,_,ht,_⟩:=bounds F u q T U hv ha hb hc
  have hS:=capacity_bound cutoff A B C _ hA hB hC
  exact ⟨hS,word_polynomial_bound _ _ _ _ _ hS ht⟩
theorem coordinate_cost (F : FieldPresentation K) (q : Nat) (hq : q≤Fintype.card K) :
    Problem18IMPFixedCoordinates20261001.coordinateCost F q ≤ 3000000*(bits (K:=K))^4 := by
  obtain ⟨ht,he,hp,_,_⟩:=field_bounds F
  have hqsize:=Nat.size_le_size hq
  have hqt:q.size+1≤bits (K:=K):=by unfold bits;omega
  let t:=bits (K:=K)
  have he2:(F.e+1)^2≤t^2:=Nat.pow_le_pow_left he 2
  have ht2:t≤t^2:=by nlinarith
  have ht4:t^2≤t^4:=Nat.pow_le_pow_right ht (by omega)
  have het:F.e≤t:=by dsimp [t];omega
  have hmult:=Nat.mul_le_mul het hp
  have hin:F.e*(F.p.size+1)+1≤2*t^2:=by nlinarith
  have hi:=Nat.mul_le_mul he2 hin
  have hf:=Nat.mul_le_mul he2 hqt
  have h3:t^2*t≤t^4:=by
    calc t^2*t≤t^2*t^2:=Nat.mul_le_mul_left _ ht2
         _=t^4:=by ring
  rw [Problem18IMPFixedCoordinates20261001.coordinateCost_formula]
  change _≤3000000*t^4
  nlinarith [show t^2*(2*t^2)=2*t^4 by ring]

def unitaryCostCoefficient (a b : Nat) : Nat :=
  Problem18P34Frontend20261003Load.coefficient
    (Problem18P34Frontend20261003UnitaryPacked.templates a b)
    (Problem18P34Frontend20261003Layout.params (Problem18P34Frontend20261003UnitaryPacked.templates a b))
    (Problem18P34Frontend20261003Layout.scratch (Problem18P34Frontend20261003UnitaryPacked.templates a b))*2012001+
  Problem18P34Subfield20261003All.coefficient (2*(a*a+b*b))
    (Problem18P34Frontend20261003Dense.degree (Problem18P34Frontend20261003UnitaryPacked.templates a b))+8

theorem unitary_cost [DecidableEq K]
    [Problem18P34Subfield20261003Semantics.SolverSize K]
    [Problem18P34Subfield20261003Descent.SolverBase K]
    (F : FieldPresentation K) (a b S : Nat)
    (hQ : Problem18P34Subfield20261003Semantics.SolverSize.card K=
      Fintype.card (Problem18P34Subfield20261003Descent.base K)) :
    Problem18P34Frontend20261003Unitary.cost F a b (memory F S) ≤
      unitaryCostCoefficient a b*(S+2012004)*(bits (K:=K))^5 := by
  have ht:1≤bits (K:=K):=(field_bounds F).1
  have hp:(bits (K:=K))^4≤(bits (K:=K))^5:=Nat.pow_le_pow_right ht (by omega)
  have hm:=macro_bound F
  have hs:=Problem18P34Frontend20261003SubfieldResources.scale_bound F S hQ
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
  unfold Problem18P34Frontend20261003Unitary.cost unitaryCostCoefficient
  dsimp only [D] at hload hd
  nlinarith

/-- The original root input stream actually initializes the complete selected
solver storage. Its numerical guards follow from the fixed cutoff reserve. -/
theorem query_storage [DecidableEq K]
    [Problem18P34Subfield20261003Semantics.SolverSize K]
    [Problem18P34Subfield20261003Descent.SolverBase K]
    (F : FieldPresentation K) {cutoff A B C : Nat} (i : Profile cutoff) (u : Bool) (q : Nat)
    (T U : RectTensor A B C K) (hv : validSize K u q)
    (ha : 0<A) (hb : 0<B) (hc : 0<C) (hmed : median A B C<cutoff)
    (hQ : Problem18P34Subfield20261003Semantics.SolverSize.card K=q) :
    let S:=capacity (coefficient cutoff) A B C
    let W:=Problem18P34Assembly20261003Profiles.bound F cutoff 1 S
    let M:=memory F S
    let σ:=Problem18P34Assembly20261003Prefix.state F S u q T U
    let τ:=finish σ M q
    Lax13Proofs.Reasoning.Run W
      (.seq Problem18P34Assembly20261003Prefix.program (program (coefficient cutoff)))
      (Lax13Proofs.Imp.initEnv (Problem18P34Assembly20261003Prefix.allocation F S)
        ((Problem18RAMUniformRootRuntime20261001.queryWords F u q T U).length::
          Problem18RAMUniformRootRuntime20261001.queryWords F u q T U)) τ
      (240*(Lax51.BinaryWordEncoding.bitSize (Problem18RAMUniformRootRuntime20261001.queryWords F u q T U)+1)+
        3+(memoryExpr (coefficient cutoff)).size) ∧
    Problem18P34Frontend20261003SubfieldSolve.Storage F (n i) (d i) S W M τ ∧
    (∀arr,τ.arrs arr=σ.arrs arr) ∧ τ.inp=[] ∧ τ.out=[] := by
  have hg:=guards (A:=A) (B:=B) (C:=C) F i
  exact Problem18P34Subfield20261003Storage.query_storage F (coefficient cutoff) cutoff 1 (n i) (d i) u q T U
    hv ha hb hc (positive cutoff) hQ
    ((prefix_le cutoff).trans (constant_le_capacity cutoff A B C))
    (data_capacity cutoff A B C (median_volume cutoff A B C hmed)) hg.2.2.2.2.1 hg.2.2.2.2.2.1

theorem ordinary_uniform {J : Type} [Field J] [Fintype J] [DecidableEq J] [DecidableEq K]
    (F : FieldPresentation K) (G : FieldPresentation J) (a b : Nat) :
    Problem18P34Frontend20261003Ordinary.program F a b=
      Problem18P34Frontend20261003Ordinary.program G a b := by
  simp only [Problem18P34Frontend20261003Ordinary.program,Problem18P34Frontend20261003Uniform.solve F G]

theorem unitary_uniform {J : Type} [Field J] [Fintype J] [DecidableEq J] [DecidableEq K]
    [Problem18P34Subfield20261003Semantics.SolverSize K]
    [Problem18P34Subfield20261003Descent.SolverBase K]
    [Problem18P34Subfield20261003Semantics.SolverSize J]
    [Problem18P34Subfield20261003Descent.SolverBase J]
    (F : FieldPresentation K) (G : FieldPresentation J) (a b : Nat) :
    Problem18P34Frontend20261003Unitary.program F a b=
      Problem18P34Frontend20261003Unitary.program G a b := by
  simp only [Problem18P34Frontend20261003Unitary.program,Problem18P34Frontend20261003SubfieldSolve.program,
    Problem18P34Frontend20261003Uniform.load F G,Problem18P34Subfield20261003Uniform.field_uniform F G]

end
end Mathproof.Problem18P34Subfield20261003QueryResources
end

-- Module 1412/1686: Mathproof.Meta.Problem18P34Subfield20261003Machine
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Mathproof.Problem18P34Subfield20261003Machine
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34Machine20261002 Problem18AllFormatRoot20260930
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
noncomputable section

def slots {cutoff : Nat} (x : Query cutoff) : Nat :=
  Problem18P34Subfield20261003Storage.capacity
    (Problem18P34Subfield20261003Profiles.coefficient cutoff) x.a x.b x.c

def bound {cutoff : Nat} (x : Query cutoff) : Nat :=
  Problem18P34Assembly20261003Profiles.bound x.fieldData.presentation cutoff 1 (slots x)

def prepared {cutoff : Nat} (x : Query cutoff) : Env :=
  Problem18P34Subfield20261003Storage.finish
    (Problem18P34Assembly20261003Prefix.state x.fieldData.presentation (slots x) x.unitary x.q x.source x.target)
    (Problem18P34Machine20261002Resources.memory x.fieldData.presentation (slots x)) x.q

def inputProgram (cutoff : Nat) : Com :=
  .seq Problem18P34Assembly20261003Prefix.program
    (Problem18P34Subfield20261003Storage.program (Problem18P34Subfield20261003Profiles.coefficient cutoff))

def prefixTime (cutoff : Nat) : Polynomial Nat :=
  240*(Polynomial.X+1)+Polynomial.C
    (3+(Problem18P34Subfield20261003Storage.memoryExpr (Problem18P34Subfield20261003Profiles.coefficient cutoff)).size)

def wordPolynomial (cutoff : Nat) : Polynomial Nat :=
  Problem18P34Assembly20261003QueryBounds.wordPolynomial
    (Problem18P34Assembly20261003Profiles.words cutoff 1)
    (Problem18P34Subfield20261003QueryResources.slotPolynomial cutoff)

theorem input_run {cutoff : Nat} (x : Query cutoff) :
    Run (bound x) (inputProgram cutoff)
      (initEnv (Problem18P34Assembly20261003Prefix.allocation x.fieldData.presentation (slots x))
        ((words x).length::words x)) (prepared x)
      ((prefixTime cutoff).eval (Lax51.BinaryWordEncoding.bitSize (words x))) := by
  classical
  letI : SolverSize x.fieldData.carrier:=⟨x.q⟩
  letI : SolverBase x.fieldData.carrier:=⟨⊤⟩
  let i : Problem18P34Subfield20261003Profiles.Profile cutoff:=(false,⟨0,by omega⟩,⟨0,by omega⟩)
  have hh:=Problem18P34Subfield20261003QueryResources.query_storage x.fieldData.presentation i
    x.unitary x.q x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl
  convert hh.1 using 1 <;> try rfl
  norm_num [prefixTime,words]
  omega

theorem word_bound {cutoff : Nat} (x : Query cutoff) :
    bound x ≤ 2^((wordPolynomial cutoff).eval (Lax51.BinaryWordEncoding.bitSize (words x))+
      Lax51.BinaryWordEncoding.bitSize (words x)+1) := by
  have hh:=Problem18P34Subfield20261003QueryResources.query_bounds x.fieldData.presentation cutoff
    x.unitary x.q x.source x.target x.valid x.positiveA x.positiveB x.positiveC
  apply Nat.pow_le_pow_right (by omega)
  exact hh.2.trans (by unfold wordPolynomial words;omega)

/-- This structural composition does not assert a tensor solver: it compiles a
supplied actual dispatched execution after joining it to the concrete query
initializer. The final P34 theorem must instantiate its `hrun` with that producer. -/
theorem executes (cutoff : Nat) (tail : Com) (T : Polynomial Nat)
    (hrun : ∀x : Query cutoff,∃τ,
      Run (bound x) tail (prepared x) τ (T.eval (Lax51.BinaryWordEncoding.bitSize (words x))) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (answer x)) :
    Executes cutoff (.seq (inputProgram cutoff) tail) (wordPolynomial cutoff) (prefixTime cutoff+T) := by
  intro x
  obtain ⟨τ,ht,ho⟩:=hrun x
  refine ⟨Problem18P34Assembly20261003Prefix.allocation x.fieldData.presentation (slots x),τ,?_,ho⟩
  have hr:=(input_run x).seq ht
  have hl:=Problem18P34Assembly20261003BoundMono.run (word_bound x) hr
  simpa only [Polynomial.eval_add] using hl
end
end Mathproof.Problem18P34Subfield20261003Machine
end

-- Module 1414/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAddresses20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixAddresses20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001

structure Affine where
  offset : Nat
  slope : Nat
  deriving DecidableEq
namespace Affine
def value (p : Affine) (c : Nat) :=p.offset+p.slope*c
def add (p q : Affine) : Affine :=⟨p.offset+q.offset,p.slope+q.slope⟩
def bump (p : Affine) (v : Nat) : Affine :=⟨p.offset+v,p.slope⟩
def expr (p : Affine) (cv : String) : Expr :=
  .bin .add (.lit p.offset) (.bin .mul (.lit p.slope) (.var cv))
theorem eval {B c : Nat} (p : Affine) (cv : String) (σ : Env)
    (hc : σ.vars cv=c) (hpos : 0 < c) (hcb : c < B) (hb : p.value c < B) :
    (p.expr cv).evalB B σ=some (p.value c) := by
  have hv:p.offset+p.slope*c < B:=hb
  have hp:p.slope < B:=(Nat.le_mul_of_pos_right _ hpos).trans_lt (by omega : p.slope*c < B)
  have he:(Expr.var cv).evalB B σ=some c:=by
    simpa only [hc] using evalB_var (σ:=σ) (x:=cv) (by rw [hc];exact hcb)
  exact evalB_bin (op:=Bop.add) (evalB_lit (by omega))
    (evalB_bin (op:=Bop.mul) (evalB_lit hp) he (by change p.slope*c < B;omega)) hb

theorem noVar (p : Affine) (cv x : String) (hx : x≠cv) : NoVar x (p.expr cv) := by
  simp [expr,NoVar,Ne.symm hx]
end Affine

/-- All long-dimension workspace addresses are affine. They are compiled from
static profile coefficients, never by embedding the runtime dimension in code. -/
def address (R m : Nat) (k : Fin 11) : Affine :=
  let b : Affine:=⟨R+inStart m 0+5+m+m*m,m+(1+m)⟩
  let v : Affine:=⟨R+inStart m 0+(m+1)*(5+m+m*m),m+(m+1)*(1+m)⟩
  let t:=v.bump (m*m)
  let a:=t.add ⟨0,m⟩
  let g:=a.add ⟨0,m⟩
  let w:=g.bump (m*m)
  let t':=w.bump 3
  let a':=t'.add ⟨0,m⟩
  let g':=a'.add ⟨0,m⟩
  let w':=g'.bump (m*m)
  ![b,v,t,a,g,w,t',a',g',w',w'.bump 3] k

def location (r c m : Nat) : Fin 11 → Nat
  | 0=>banks r c m | 1=>kernel r c m | 2=>transpose r c m
  | 3=>target r c m | 4=>targetGram r c m | 5=>targetWork r c m
  | 6=>sourceTranspose r c m | 7=>source r c m | 8=>sourceGram r c m
  | 9=>sourceWork r c m | 10=>Problem18P34AssemblyMatrixLayout20261003.capacity r c m

theorem correct (R m c : Nat) (k : Fin 11) :
    (address R m k).value c=location (base R c m) c m k := by
  fin_cases k <;> simp [address,location,Affine.value,Affine.add,Affine.bump,
    banks,kernel,transpose,target,targetGram,targetWork,sourceTranspose,source,sourceGram,sourceWork,
    Problem18P34AssemblyMatrixLayout20261003.capacity,base,inStart,rowStart] <;> ring

def raw (R m : Nat) (cv : String) (k : Fin 11) : Expr :=
  .bin .add (.var Problem18P34AssemblyMatrixGramSetup20261003.ws)
    (.bin .mul ((address R m k).expr cv) (.var canonical.e))

end Mathproof.Problem18P34AssemblyMatrixAddresses20261003
end

-- Module 1416/1686: Mathproof.Meta.Problem18P34Assembly20261003KernelCost
section
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Assembly20261003KernelCost
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPCopy20261001 Problem18ClaudeIMPConst20261001
open Problem18ClaudeIMPZero20261001 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPPivot20261001 Problem18P34MachineFrontend20261002
open Problem18IMPIntertwinerScan20261001 Problem18ClaudeIMPAxpy20261001
open Lax13Proofs.Imp
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def coefficient (n m : Nat) : Nat :=
  m*(263+80*rowStart (n+m) m+81*n+110*m+38*n*m+1200*(n+m+1)*(m+1)^2)+2

theorem materialize_bound (m : Nat) : materializeCost F m ≤ (87+42*m)*macroBudget F := by
  have h1:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have he:F.e ≤ macroBudget F:=by unfold macroBudget;omega
  have hp: (fieldMacros F).costPoint ≤ macroBudget F:=(concrete_costBound F).point
  have hh:41+(fieldMacros F).costPoint ≤ 42*macroBudget F:=by omega
  have hm:=Nat.mul_le_mul_right m hh
  simp only [materializeCost,constCost,copyCost,copyStep,source,plus,Expr.size]
  nlinarith

theorem step_bound (n m : Nat) : stepCost F n m ≤
    (119+38*rowStart (n+m) m+41*n+42*m+1200*(n+m+1)*(m+1)^2)*macroBudget F := by
  have h1:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have hp: (fieldMacros F).costPoint ≤ macroBudget F:=(concrete_costBound F).point
  have he: (fieldMacros F).costEq ≤ macroBudget F:=(concrete_costBound F).eq
  have hc:=Nat.mul_le_mul_right (rowStart (n+m) m)
    (show 37+(fieldMacros F).costPoint ≤ 38*macroBudget F by omega)
  have hz:=Nat.mul_le_mul_right n (show 40+(fieldMacros F).costEq ≤ 41*macroBudget F by omega)
  have hm:=materialize_bound F m
  have hr:=reduce_cost F q (n+m) n m (by omega)
  simp only [stepCost,copyCost,copyStep,zeroCost,Expr.size]
  nlinarith

theorem load_bound (n m : Nat) : loadCost (fieldMacros F).costPoint F.e n m ≤
    (34+42*rowStart (n+m) m+40*n+68*m+38*n*m)*macroBudget F := by
  have h1:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have he:F.e ≤ macroBudget F:=by unfold macroBudget;omega
  have hp: (fieldMacros F).costPoint ≤ macroBudget F:=(concrete_costBound F).point
  have hfill:=Problem18RecursiveWorkspaceCost20261002.fill_bound F.e (rowStart (n+m) m) (macroBudget F) he h1
  have hcn:=Nat.mul_le_mul_right n (show 37+(fieldMacros F).costPoint ≤ 38*macroBudget F by omega)
  have hn:=Nat.mul_le_mul_right n (show 39+(fieldMacros F).costPoint ≤ 40*macroBudget F by omega)
  have hs:47+21*F.e+(37+(fieldMacros F).costPoint)*n ≤ (68+38*n)*macroBudget F:=by nlinarith
  have hm:=Nat.mul_le_mul_right m hs
  unfold loadCost rowCost rowStep
  nlinarith

/-- The executed full-family cost is a displayed polynomial, including actual
bank initialization, copies, Gaussian reduction, residuals, and materialization. -/
theorem bound (n m : Nat) :
    m*(loadCost (fieldMacros F).costPoint F.e n m+stepCost F n m+110)+2 ≤
      coefficient n m*macroBudget F := by
  have h1:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have hs:=step_bound F n m
  have hl:=load_bound F n m
  have hh:loadCost (fieldMacros F).costPoint F.e n m+stepCost F n m+110 ≤
    (263+80*rowStart (n+m) m+81*n+110*m+38*n*m+1200*(n+m+1)*(m+1)^2)*macroBudget F:=by nlinarith
  have hm:=Nat.mul_le_mul_left m hh
  unfold coefficient
  nlinarith

end Mathproof.Problem18P34Assembly20261003KernelCost
end

-- Module 1417/1686: Mathproof.Meta.Problem18P34AssemblyMatrixKernel20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixKernel20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPReduce20261001 Problem18IMPIntertwinerScan20261001
open Problem18P34MachineFrontend20261002 Problem18P34MachineFrontendBanks20261002
open Problem18P34AssemblyMatrixMemory20261003
noncomputable section
abbrev ws:=Problem18P34AssemblyMatrixGramSetup20261003.ws
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem slots_alias {X Y : String} {S B : Nat} {σ : Env}
    (h : Slots F canonical X S B σ) (hY : Y∉regNames canonical)
    (hxy : σ.vars Y=σ.vars X) : Slots F canonical Y S B σ := by
  refine ⟨h.base,hY,?_,?_,?_,h.slots_word⟩
  · rw [hxy];exact h.fit
  · rw [hxy];exact h.modulus_apart
  · intro s hs;rw [hxy];exact h.canon s hs

def program (m : Nat) : Com := .seq (Problem18P34MachineFrontendBanks20261002.program m)
  Problem18IMPSlotsMemory20261001.program

theorem modulus_safe (m : Nat) : canonical.modBase∉scalarWrites (Problem18P34MachineFrontendBanks20261002.program m) := by
  -- The Gaussian macros preserve the field-modulus pointer syntactically.
  induction m with
  | zero=>simp [Problem18P34MachineFrontendBanks20261002.program,prepare,family,scalarWrites]
  | succ m ih=>
    simp only [Problem18P34MachineFrontendBanks20261002.program,scalarWrites,Finset.mem_union,not_or] at ih ⊢
    exact ⟨by simpa only [prepare,scalarWrites,Finset.mem_union,not_or] using And.intro ih.1 (by simp only [loadStep,select,scalarWrites];decide),
      by simpa only [family,scalarWrites,Finset.mem_union,not_or] using And.intro ih.2 (by simp only [select,step,materialize,Problem18ClaudeIMPAxpy20261001.mcall,Problem18ClaudeFieldMacros20261001.call,scalarWrites];decide)⟩

/-- Full target kernel materialization, including restoration of the native
whole-memory invariant and the solver workspace pointer. The supplied source
is the actual transposed dense matrix; Gaussian banks are built by the program. -/
theorem run {B S n m bs os vb : Nat} {σ : Env} (A : Matrix (Fin n) (Fin m) K)
    (hS : Slots F canonical ws S B σ) (hws : σ.vars ws=F.e+1)
    (hqws : σ.vars q.WS=σ.vars ws) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e)
    (hN : σ.vars q.N=n+m) (hn : σ.vars q.n=n) (hm : σ.vars q.c=m)
    (hb : σ.vars banksBase=bs) (ho : σ.vars outputBase=os) (hv : σ.vars matrixBase=vb)
    (hbs : rowStart (n+m) m ≤ bs) (hbo : bs+m*rowStart (n+m) m ≤ os)
    (hov : os+m*m ≤ vb) (hvf : vb+m*n ≤ S)
    (hdata : Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+vb*F.e) m n=A.transpose) :
    ∃τ,Run B (program m) σ τ
      (Problem18P34Assembly20261003KernelCost.coefficient n m *
        Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      (∀j i:Fin m,val F canonical ws τ (os+j.val*m+i.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily A j i) ∧
      (∀s < S,vb ≤ s → val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,Protected x → Preserved x → τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSQ:Slots F canonical q.WS S B σ:=slots_alias F hS (by decide) hqws
  have hdat:∀i:Fin m,∀t:Fin n,val F canonical q.WS σ (vb+i.val*n+t.val)=A t i:=by
    intro i t
    have hh:=transpose_data F σ ws A hdata i t
    simpa only [val,hqws] using hh
  obtain ⟨ξ,r0,hξ,hbanks,hmem,hregs,hNξ,hi0,ho0⟩:=
    prepare_run F A m le_rfl hSQ hN hn hm hb ho hv hbs hbo hov hvf hdat
  obtain ⟨τ,r1,hτ,hfamily,hframe,hvar,hNτ,hi1,ho1⟩:=
    family_run F A m le_rfl hξ hNξ
      ((hregs q.n (by unfold Protected;decide)).trans hn)
      ((hregs q.c (by unfold Protected;decide)).trans hm)
      ((hregs banksBase (by unfold Protected;decide)).trans hb)
      ((hregs outputBase (by unfold Protected;decide)).trans ho)
      hbs hbo (by omega) (fun j=>hbanks j j.isLt)
  have rr:Run B (Problem18P34MachineFrontendBanks20261002.program m) σ τ
      (m*(loadCost (fieldMacros F).costPoint F.e n m+stepCost F n m+110)+2):=
    (r0.seq r1).mono (by nlinarith)
  have reg (x : String) (hx : Protected x) (hy : Preserved x) : τ.vars x=σ.vars x:=
    (hvar x hy).trans (hregs x hx)
  have τq:τ.vars q.WS=σ.vars q.WS:=reg _ (by unfold Protected;decide) (by unfold Preserved;decide)
  have τw:τ.vars ws=σ.vars ws:=reg _ (by unfold Protected;decide) (by unfold Preserved;decide)
  have hwq:τ.vars ws=τ.vars q.WS:=by rw [τq,τw,hqws]
  have τmod:τ.vars canonical.modBase=0:=by
    have hh:=hτ.base.modulus_value
    have hf:=modulus_safe m
    exact ((run_frame rr).1 _ hf).trans hmod
  have hlenτ:(τ.arrs canonical.mem).length=F.e+1+S*F.e:=((run_frame rr).2.2.1 _).trans hlen
  obtain ⟨υ,r2,hvalid,hsυ,hvalues,hregsυ,hi2,ho2⟩:=
    Problem18IMPSlotsMemory20261001.reset_run F hτ τmod (by rw [τq,hqws,hws]) hlenτ
  have υq:υ.vars q.WS=τ.vars q.WS:=hregsυ _
  have υw:υ.vars ws=τ.vars ws:=hregsυ _
  have hslots:Slots F canonical ws S B υ:=slots_alias F hsυ (by decide) (by rw [υw,υq,hwq])
  refine ⟨υ,(rr.seq r2).mono (Nat.add_le_add_right (Problem18P34Assembly20261003KernelCost.bound F n m) 3),hvalid,hslots,?_,?_,?_,(run_frame (rr.seq r2)).2.2.1,hi2.trans (hi1.trans hi0),ho2.trans (ho1.trans ho0)⟩
  · intro j i
    have hij:os+j.val*m+i.val < S:=by
      have hh:=Nat.mul_le_mul_right m (show j.val+1 ≤ m by omega)
      have hi:=i.isLt;nlinarith
    change val F canonical ws υ _=_
    have same:val F canonical ws υ (os+j.val*m+i.val)=val F canonical q.WS υ (os+j.val*m+i.val):=by
      unfold val;rw [υw,υq,hwq]
    rw [same,hvalues _ hij]
    exact hfamily j j.isLt i
  · intro s hs hvb
    have sameυ:val F canonical ws υ s=val F canonical q.WS υ s:=by unfold val;rw [υw,υq,hwq]
    have sameσ:val F canonical q.WS σ s=val F canonical ws σ s:=by unfold val;rw [hqws]
    rw [sameυ,hvalues s hs,hframe s hs (by omega) (Or.inr (by omega)),
      hmem s hs (Or.inr (by omega)),sameσ]
  · intro x hx hy
    exact (hregsυ x).trans (reg x hx hy)

end
end Mathproof.Problem18P34AssemblyMatrixKernel20261003
end

-- Module 1418/1686: Mathproof.Meta.Problem18P34AssemblyMatrixKernelSetup20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixKernelSetup20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixSetup20261003 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18IMPIntertwinerScan20261001 Problem18P34MachineFrontend20261002
open Problem18P34MachineFrontendBanks20261002

def savedBanks : String := "P34.kernel.banks"
def savedOutput : String := "P34.kernel.output"
def savedTranspose : String := "P34.kernel.transpose"
def bindings : List (String×String) :=
  [(q.WS,ws),(q.n,height),(q.c,width),(banksBase,savedBanks),
    (outputBase,savedOutput),(matrixBase,savedTranspose)]
def program : Com := .seq (copies bindings) (.assign q.N (.bin .add (.var height) (.var width)))
def state (c m : Nat) (σ : Env) := (copied bindings σ).setVar q.N (c+m)

macro "ksimp" : tactic => `(tactic| simp [state,bindings,copied,q,canonical,ws,
  Problem18ConcreteSolverNames20261002.names,height,width,banksBase,outputBase,matrixBase,
  savedBanks,savedOutput,savedTranspose])

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
theorem run {B S c m : Nat} (σ : Env) (hS : Slots F canonical ws S B σ)
    (hc : σ.vars height=c) (hm : σ.vars width=m) (hcm : c+m < B)
    (hb : σ.vars savedBanks < B) (ho : σ.vars savedOutput < B) (hv : σ.vars savedTranspose < B) :
    Run B program σ (state c m σ) 17 ∧ Slots F canonical ws S B (state c m σ) ∧
      (state c m σ).vars q.N=c+m ∧ (state c m σ).vars q.n=c ∧
      (state c m σ).vars q.c=m ∧ (state c m σ).vars q.WS=σ.vars ws ∧
      (state c m σ).vars banksBase=σ.vars savedBanks ∧
      (state c m σ).vars outputBase=σ.vars savedOutput ∧
      (state c m σ).vars matrixBase=σ.vars savedTranspose := by
  have hwsB:σ.vars ws < B:=by have hf:=hS.fit;have hh:=hS.base.memory_word;omega
  have hbounds:∀p∈bindings,σ.vars p.2 < B:=by
    intro p hp
    simp only [bindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hwsB
    · rw [hc];omega
    · rw [hm];omega
    · exact hb
    · exact ho
    · exact hv
  have hd:∀p∈bindings,∀r∈bindings,p.1≠r.2:=by
    simp [bindings,q,canonical,ws,Problem18ConcreteSolverNames20261002.names,height,width,
      banksBase,outputBase,matrixBase,savedBanks,savedOutput,savedTranspose]
  have hr:=copies_run bindings σ hbounds hd
  let η:=copied bindings σ
  have hη:Slots F canonical ws S B η:=copied_slots F bindings σ hS (by
    simp [bindings,q,canonical,ws,Problem18ConcreteSolverNames20261002.names,
      banksBase,outputBase,matrixBase])
  have he:η.vars height=c:=by simpa [η,bindings,copied,q,canonical,ws,
    Problem18ConcreteSolverNames20261002.names,height,width,banksBase,outputBase,matrixBase,
    savedBanks,savedOutput,savedTranspose] using hc
  have hm':η.vars width=m:=by simpa [η,bindings,copied,q,canonical,ws,
    Problem18ConcreteSolverNames20261002.names,height,width,banksBase,outputBase,matrixBase,
    savedBanks,savedOutput,savedTranspose] using hm
  have ec:(Expr.var height).evalB B η=some c:=by rw [evalB_var_iff,he];exact ⟨rfl,by omega⟩
  have em:(Expr.var width).evalB B η=some m:=by rw [evalB_var_iff,hm'];exact ⟨rfl,by omega⟩
  refine ⟨(hr.seq (Run.assign (x:=q.N) (evalB_bin (op:=Bop.add) ec em hcm))).mono (by simp [bindings,Expr.size]),
    slots_set F hη q.N _ (by decide) (by decide) (by decide) (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · ksimp
  · simpa [state,bindings,copied,q,canonical,ws,Problem18ConcreteSolverNames20261002.names,
      height,width,banksBase,outputBase,matrixBase,savedBanks,savedOutput,savedTranspose] using hc
  · simpa [state,bindings,copied,q,canonical,ws,Problem18ConcreteSolverNames20261002.names,
      height,width,banksBase,outputBase,matrixBase,savedBanks,savedOutput,savedTranspose] using hm
  all_goals ksimp

end Mathproof.Problem18P34AssemblyMatrixKernelSetup20261003
end

-- Module 1427/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAddressLoad20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixAddressLoad20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixGatherSetup20261003
open Problem18P34AssemblyMatrixGramSetup20261003

def rows : String :="P34.rows"
structure Binding where
  name : String
  position : Affine
  physical : Bool :=false
namespace Binding
def value (p : Binding) (c e w : Nat) :=if p.physical then w+p.position.value c*e else p.position.value c
def expression (p : Binding) : Expr :=if p.physical then
  .bin .add (.var ws) (.bin .mul (p.position.expr rows) (.var canonical.e)) else p.position.expr rows

theorem eval {B c e w : Nat} (p : Binding) (σ : Env)
    (hc : σ.vars rows=c) (he : σ.vars canonical.e=e) (hw : σ.vars ws=w)
    (hc0 : 0 < c) (he0 : 0 < e) (hcB : c < B) (heB : e < B)
    (hb : p.value c e w < B) : p.expression.evalB B σ=some (p.value c e w) := by
  unfold expression value at *
  split_ifs at * with hp
  · have hv:p.position.value c < B:=
      (Nat.le_mul_of_pos_right _ he0).trans_lt (by omega)
    have ha:=Affine.eval p.position rows σ hc hc0 hcB hv
    have he':(Expr.var canonical.e).evalB B σ=some e:=by
      simpa only [he] using evalB_var (σ:=σ) (x:=canonical.e) (by rw [he];exact heB)
    have hw':(Expr.var ws).evalB B σ=some w:=by
      simpa only [hw] using evalB_var (σ:=σ) (x:=ws) (by rw [hw];omega)
    exact evalB_bin (op:=Bop.add) hw' (evalB_bin (op:=Bop.mul) ha he'
      (by change p.position.value c*e < B;omega)) hb
  · exact Affine.eval _ _ _ hc hc0 hcB hb

theorem noVar (p : Binding) (x : String) (hr : x≠rows) (he : x≠canonical.e) (hw : x≠ws) :
    NoVar x p.expression := by
  unfold expression
  split <;> simp [NoVar,Affine.expr,Ne.symm hr,Ne.symm he,Ne.symm hw]
end Binding

def commandsOf (ps : List Binding) : Com :=commands (ps.map fun p=>(p.name,p.expression))
def state (ps : List Binding) (c e w : Nat) (σ : Env) : Env :=
  install (ps.map fun p=>(p.name,p.value c e w)) σ

theorem run {B c e w : Nat} (ps : List Binding) (σ : Env)
    (hc : σ.vars rows=c) (he : σ.vars canonical.e=e) (hw : σ.vars ws=w)
    (hc0 : 0 < c) (he0 : 0 < e) (hcB : c < B) (heB : e < B)
    (hb : ∀p∈ps,p.value c e w < B)
    (hf : ∀p∈ps,p.name≠rows ∧ p.name≠canonical.e ∧ p.name≠ws) :
    Run B (commandsOf ps) σ (state ps c e w σ)
      ((ps.map (fun p=>p.expression.size+1)).sum+1) := by
  have hl:List.Forall₂ (fun p v=>p.2.evalB B σ=some v)
      (ps.map fun p=>(p.name,p.expression)) (ps.map fun p=>p.value c e w):=by
    have aux : ∀qs : List Binding,(∀p∈qs,p.value c e w < B) →
        List.Forall₂ (fun p v=>p.2.evalB B σ=some v)
          (qs.map fun p=>(p.name,p.expression)) (qs.map fun p=>p.value c e w) := by
      intro qs hqs
      induction qs with
      | nil=>exact .nil
      | cons p qs ih=>
        simp only [List.map_cons]
        apply List.Forall₂.cons
        · exact Binding.eval p σ hc he hw hc0 he0 hcB heB (hqs p (by simp))
        · exact ih (fun p hp=>hqs p (by simp [hp]))
    exact aux ps hb

  have hr:=commands_run (ps.map fun p=>(p.name,p.expression)) (ps.map fun p=>p.value c e w) σ
    (by simp) hl (by
      intro p hp q hq
      obtain ⟨pp,hpp,rfl⟩:=List.mem_map.mp hp
      obtain ⟨qq,hqq,rfl⟩:=List.mem_map.mp hq
      exact qq.noVar pp.name (hf pp hpp).1 (hf pp hpp).2.1 (hf pp hpp).2.2)
  have hzaux : ∀qs : List Binding,List.zip ((qs.map fun p=>(p.name,p.expression)).map Prod.fst)
      (qs.map fun p=>p.value c e w)=qs.map (fun p=>(p.name,p.value c e w)) := by
    intro qs
    induction qs with
    | nil=>rfl
    | cons p qs ih=>simpa using congrArg (List.cons (p.name,p.value c e w)) ih
  rw [hzaux] at hr
  simpa only [commandsOf,state,List.map_map,Function.comp_def] using hr

/-- The four physical stages use the same format-only address expressions. -/
def gather (R m : Nat) (target : Bool) : List Binding :=
  [⟨Problem18P34AssemblyMatrixAugment20261003.q.N,⟨m-1,0⟩,false⟩,
   ⟨Problem18P34AssemblyMatrixAugment20261003.count,⟨0,1⟩,false⟩,
   ⟨Problem18P34AssemblyMatrixAugment20261003.src,address R m 10,false⟩,
   ⟨Problem18P34AssemblyMatrixAugment20261003.dst,address R m (if target then 3 else 7),false⟩,
   ⟨Problem18P34AssemblyMatrixGatherHeader20261003.savedDest,address R m 10,true⟩]
def compress (R m : Nat) (target : Bool) : List Binding :=
  [⟨Problem18P34AssemblyMatrixCompress20261003.count,⟨0,1⟩,false⟩,
   ⟨Problem18P34AssemblyMatrixCompress20261003.src,address R m (if target then 3 else 7),false⟩]
def gram (R m : Nat) (target : Bool) : List Binding :=
  [⟨height,⟨0,1⟩,false⟩,⟨width,⟨m,0⟩,false⟩,
   ⟨adj,address R m (if target then 2 else 6),true⟩,
   ⟨src,address R m (if target then 3 else 7),true⟩,
   ⟨dst,address R m (if target then 4 else 8),true⟩,
   ⟨work,address R m (if target then 5 else 9),true⟩,
   ⟨Problem18P34AssemblyMatrixKernelSetup20261003.savedBanks,address R m 0,false⟩,
   ⟨Problem18P34AssemblyMatrixKernelSetup20261003.savedOutput,address R m 1,false⟩,
   ⟨Problem18P34AssemblyMatrixKernelSetup20261003.savedTranspose,address R m 2,false⟩]
def pack (R m : Nat) : List Binding :=
  [⟨Problem18P34AssemblyMatrixAugment20261003.q.N,⟨m*m,0⟩,false⟩,
   ⟨"P34.pack.source",⟨5,0⟩,false⟩,⟨"P34.pack.kernel",address R m 1,false⟩,
   ⟨"P34.pack.sourceGram",address R m 8,false⟩,⟨"P34.pack.targetGram",address R m 4,false⟩]

end Mathproof.Problem18P34AssemblyMatrixAddressLoad20261003
end

-- Module 1428/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAddressBounds20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixAddressBounds20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressLoad20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixGatherSetup20261003 Problem18P34AssemblyMatrixGramSetup20261003

theorem location_le (r c m : Nat) (k : Fin 11) :
    location r c m k ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m := by
  fin_cases k <;> simp [location,banks,kernel,transpose,target,targetGram,targetWork,
    sourceTranspose,source,sourceGram,sourceWork,Problem18P34AssemblyMatrixLayout20261003.capacity] <;>
    nlinarith

theorem base_le (r c m : Nat) (k : Fin 11) : r ≤ location r c m k := by
  fin_cases k <;> simp [location,banks,kernel,transpose,target,targetGram,targetWork,
    sourceTranspose,source,sourceGram,sourceWork,Problem18P34AssemblyMatrixLayout20261003.capacity] <;>
    omega

theorem small_le (r c m : Nat) : c ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m ∧
    m ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m ∧
    m*m ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m ∧
    5 ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m := by
  unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source sourceTranspose
    targetWork targetGram target transpose kernel Problem18ClaudeIMPPivot20261001.rowStart
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

variable {K : Type} [Field K] [Fintype K] (F : Problem18AllFormatRoot20260930.FieldPresentation K)

theorem value_bound {B S c R m : Nat} (σ : Env) (hS : Slots F canonical ws S B σ)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S)
    (k : Fin 11) (physical : Bool) (name : String) :
    (Binding.mk name (address R m k) physical).value c F.e (σ.vars ws) < B := by
  have hk:location (base R c m) c m k ≤ S:=(location_le _ _ _ k).trans hcap
  have hs:=hS.slots_word
  have hf:=hS.fit
  have hm:=hS.base.memory_word
  have hv:=Nat.mul_le_mul_right F.e hk
  cases physical <;> simp only [Binding.value,Bool.false_eq_true,if_false,if_true,correct]
  · omega
  · omega

theorem stage_bounds {B S c R m : Nat} (σ : Env) (hS : Slots F canonical ws S B σ)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S)
    (target : Bool) :
    (∀p∈gather R m target,p.value c F.e (σ.vars ws) < B) ∧
    (∀p∈Problem18P34AssemblyMatrixAddressLoad20261003.compress R m target,p.value c F.e (σ.vars ws) < B) ∧
    (∀p∈gram R m target,p.value c F.e (σ.vars ws) < B) ∧
    (∀p∈pack R m,p.value c F.e (σ.vars ws) < B) := by
  have hb:=small_le (base R c m) c m
  have hS':=hS.slots_word
  have hconst (v : Nat) (name : String) (hv : v ≤ S) :
      (Binding.mk name ⟨v,0⟩ false).value c F.e (σ.vars ws) < B:=by
    simp only [Binding.value,Bool.false_eq_true,if_false,Affine.value,Nat.zero_mul,Nat.add_zero]
    omega
  have hc (name : String) : (Binding.mk name ⟨0,1⟩ false).value c F.e (σ.vars ws) < B:=by
    simp only [Binding.value,Bool.false_eq_true,if_false,Affine.value,Nat.one_mul,Nat.zero_add]
    omega
  constructor
  · intro p hp
    simp only [gather,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact hconst _ _ (by omega)
    · exact hc _
    all_goals exact value_bound F σ hS hcap _ _ _
  constructor
  · intro p hp
    simp only [Problem18P34AssemblyMatrixAddressLoad20261003.compress,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact hc _
    · exact value_bound F σ hS hcap _ _ _
  constructor
  · intro p hp
    simp only [gram,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hc _
    · exact hconst _ _ (by omega)
    all_goals exact value_bound F σ hS hcap _ _ _
  · intro p hp
    simp only [pack,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact hconst _ _ (by omega)
    · exact hconst _ _ (by omega)
    all_goals exact value_bound F σ hS hcap _ _ _

end Mathproof.Problem18P34AssemblyMatrixAddressBounds20261003
end

-- Module 1429/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAddressState20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34AssemblyMatrixAddressState20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressLoad20261003
open Problem18P34AssemblyMatrixGatherSetup20261003 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18IMPFieldPrimitives20261001

def Safe (ps : List Binding) :=∀p∈ps,p.name≠rows ∧ p.name≠canonical.e ∧ p.name≠canonical.p ∧
  p.name≠canonical.modBase ∧ p.name≠canonical.exp ∧ p.name≠ws

theorem stages_safe (R m : Nat) (t : Bool) : Safe (gather R m t) ∧
    Safe (Problem18P34AssemblyMatrixAddressLoad20261003.compress R m t) ∧ Safe (gram R m t) ∧ Safe (pack R m) := by
  simp [Safe,gather,Problem18P34AssemblyMatrixAddressLoad20261003.compress,gram,pack,
    rows,canonical,ws,Problem18ConcreteSolverNames20261002.names,
    Problem18P34AssemblyMatrixAugment20261003.q,Problem18P34AssemblyMatrixAugment20261003.count,
    Problem18P34AssemblyMatrixAugment20261003.src,Problem18P34AssemblyMatrixAugment20261003.dst,
    Problem18P34AssemblyMatrixGatherHeader20261003.savedDest,
    Problem18P34AssemblyMatrixCompress20261003.count,Problem18P34AssemblyMatrixCompress20261003.src,
    height,width,adj,src,dst,work,Problem18P34AssemblyMatrixKernelSetup20261003.savedBanks,
    Problem18P34AssemblyMatrixKernelSetup20261003.savedOutput,Problem18P34AssemblyMatrixKernelSetup20261003.savedTranspose]

theorem state_arrays (ps : List Binding) (c e w : Nat) (σ : Env) :
    (state ps c e w σ).arrs=σ.arrs ∧ (state ps c e w σ).inp=σ.inp ∧ (state ps c e w σ).out=σ.out :=
  installed_arrays _ _

theorem state_scalar (ps : List Binding) (c e w : Nat) (σ : Env) (x : String)
    (hx : ∀p∈ps,x≠p.name) : (state ps c e w σ).vars x=σ.vars x := by
  apply installed_scalar
  intro p hp
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
  exact hx z hz

variable {K : Type} [Field K] [Fintype K] (F : Problem18AllFormatRoot20260930.FieldPresentation K)
theorem state_slots {B S : Nat} (ps : List Binding) (c e w : Nat) (σ : Env)
    (hS : Slots F canonical ws S B σ) (hf : Safe ps) : Slots F canonical ws S B (state ps c e w σ) := by
  apply installed_slots F _ σ hS
  intro p hp
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
  exact ⟨Ne.symm (hf z hz).2.1,Ne.symm (hf z hz).2.2.1,Ne.symm (hf z hz).2.2.2.1,
    Ne.symm (hf z hz).2.2.2.2.1,Ne.symm (hf z hz).2.2.2.2.2⟩

theorem state_valid {B : Nat} (ps : List Binding) (c e w : Nat) (σ : Env)
    (hv : ValidMemory F B σ) (hf : Safe ps) : ValidMemory F B (state ps c e w σ) := by
  apply installed_valid F _ σ hv
  intro p hp
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
  exact ⟨Ne.symm (hf z hz).2.1,Ne.symm (hf z hz).2.2.1,Ne.symm (hf z hz).2.2.2.1⟩

theorem state_val (ps : List Binding) (c e w : Nat) (σ : Env) (hf : Safe ps) (s : Nat) :
    val F canonical ws (state ps c e w σ) s=val F canonical ws σ s := by
  unfold val
  rw [state_scalar ps c e w σ ws (fun p hp=>Ne.symm (hf p hp).2.2.2.2.2)]
  unfold Problem18IMPFieldPresentation20261001.slice
  rw [(state_arrays ps c e w σ).1]

end Mathproof.Problem18P34AssemblyMatrixAddressState20261003
end

-- Module 1435/1686: Mathproof.Meta.Problem18P34AssemblyMatrixContext20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixContext20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002

/-- Literal caller data retained between preprocessing stages. This is a
physical-memory invariant, with no semantic algorithm or execution oracle. -/
structure Context {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (S B a b c : Nat) (o : Order) (A G : RectTensor a b c K) (σ : Env) : Prop where
  slots : Slots F canonical ws S B σ
  workspace : σ.vars ws=F.e+1
  modulus : σ.vars canonical.modBase=0
  length : (σ.arrs canonical.mem).length=F.e+1+S*F.e
  rows : σ.vars Problem18P34AssemblyMatrixAddressLoad20261003.rows=(shape o a b c).2.2
  first : σ.vars "a"=a
  second : σ.vars "b"=b
  third : σ.vars "c"=c
  input_fit : 2*(a*b*c*F.e) ≤ (σ.arrs memory).length
  input_word : (σ.arrs memory).length < B
  input_values : ∀x < (σ.arrs memory).length,(σ.arrs memory).getD x 0 < F.p
  data : ∀t : Bool,∀x < a*b*c*F.e,
    (σ.arrs memory).getD ((if t then a*b*c*F.e else 0)+x) 0=
      (tensorCoordinates F (if t then G else A)).getD x 0

def frozen : List String :=[ws,canonical.modBase,Problem18P34AssemblyMatrixAddressLoad20261003.rows,"a","b","c"]

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
theorem transport {S B a b c t : Nat} {o : Order} {A G : RectTensor a b c K}
    {σ τ : Env} {p : Com} (h : Context F S B a b c o A G σ) (hr : Run B p σ τ t)
    (hs : Slots F canonical ws S B τ)
    (hv : ∀x∈frozen,τ.vars x=σ.vars x) (ha : τ.arrs memory=σ.arrs memory) :
    Context F S B a b c o A G τ := by
  refine ⟨hs,(hv _ (by simp [frozen])).trans h.workspace,
    (hv _ (by simp [frozen])).trans h.modulus,
    ((run_frame hr).2.2.1 canonical.mem).trans h.length,
    (hv _ (by simp [frozen])).trans h.rows,
    (hv _ (by simp [frozen])).trans h.first,
    (hv _ (by simp [frozen])).trans h.second,
    (hv _ (by simp [frozen])).trans h.third,?_,?_,?_,?_⟩
  · rw [ha];exact h.input_fit
  · rw [ha];exact h.input_word
  · rw [ha];exact h.input_values
  · rw [ha];exact h.data

end Mathproof.Problem18P34AssemblyMatrixContext20261003
end

-- Module 1436/1686: Mathproof.Meta.Problem18P34AssemblyMatrixTarget20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixTarget20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18P34AssemblyMatrixSetup20261003
open Problem18P34AssemblyMatrixKernelSetup20261003
open Problem18P34MachineFrontend20261002 Problem18P34MachineFrontendBanks20261002
open Problem18IMPIntertwinerScan20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPMatrixMemory20261001
noncomputable section

def program (m : Nat) : Com := .seq Problem18P34AssemblyMatrixGram20261003.program
  (.seq Problem18P34AssemblyMatrixKernelSetup20261003.program
    (Problem18P34AssemblyMatrixKernel20261003.program m))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem run {B S c m bs os vb gs : Nat} (σ : Env)
    (h : Problem18P34AssemblyMatrixGram20261003.Input F B S c m σ)
    (hw : σ.vars ws=F.e+1) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e)
    (hb : σ.vars savedBanks=bs) (ho : σ.vars savedOutput=os) (hv : σ.vars savedTranspose=vb)
    (hbs : rowStart (c+m) m ≤ bs) (hbo : bs+m*rowStart (c+m) m ≤ os)
    (hov : os+m*m ≤ vb) (hvf : vb+m*c ≤ S)
    (ha : σ.vars adj=σ.vars ws+vb*F.e)
    (hg : σ.vars dst=σ.vars ws+gs*F.e) (hvg : vb ≤ gs) (hgf : gs+m*m ≤ S) :
    ∃τ,Run B (program m) σ τ
      (Problem18P34AssemblyMatrixGram20261003.cost F.e c m+17+
        (Problem18P34Assembly20261003KernelCost.coefficient c m*
          Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3)) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      (∀j i:Fin m,val F canonical ws τ (os+j.val*m+i.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily
          (matrix F σ (σ.vars src) c m) j i) ∧
      matrix F τ (σ.vars dst) m m=(matrix F σ (σ.vars src) c m).transpose *
        matrix F σ (σ.vars src) c m ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨η,hr0,hv0,hs0,hgram,htrans,hmem,hln,hi,ho0⟩:=Problem18P34AssemblyMatrixGram20261003.run F σ h
  have keep (x : String) (hx : x∉scalarWrites Problem18P34AssemblyMatrixGram20261003.program) : η.vars x=σ.vars x:=
    (run_frame hr0).1 x hx
  have ηws:η.vars ws=σ.vars ws:=keep _ (by decide)
  have ηmod:η.vars canonical.modBase=σ.vars canonical.modBase:=keep _ (by decide)
  have ηheight:η.vars height=c:=(keep _ (by decide)).trans h.height_eq
  have ηwidth:η.vars width=m:=(keep _ (by decide)).trans h.width_eq
  have ηb:η.vars savedBanks=bs:=(keep _ (by decide)).trans hb
  have ηo:η.vars savedOutput=os:=(keep _ (by decide)).trans ho
  have ηv:η.vars savedTranspose=vb:=(keep _ (by decide)).trans hv
  have hSB:=h.slots.slots_word
  have hcm:c+m < B:=by
    have hh:5+(c+m) ≤ rowStart (c+m) m:=by unfold rowStart;omega
    omega
  obtain ⟨hr1,hs1,hN1,hn1,hm1,hws1,hb1,ho1,hv1⟩:=
    Problem18P34AssemblyMatrixKernelSetup20261003.run F η hs0 ηheight ηwidth hcm
      (by rw [ηb];omega) (by rw [ηo];omega) (by rw [ηv];omega)
  let ρ:=Problem18P34AssemblyMatrixKernelSetup20261003.state c m η
  have ρws:ρ.vars ws=η.vars ws:=by dsimp only [ρ];ksimp
  have ρmod:ρ.vars canonical.modBase=η.vars canonical.modBase:=by dsimp only [ρ];ksimp
  have ρarr:ρ.arrs=η.arrs:=rfl
  have ρdata:matrix F ρ (ρ.vars ws+vb*F.e) m c=(matrix F σ (σ.vars src) c m).transpose:=by
    rw [ρws,ηws,←ha]
    exact htrans
  obtain ⟨τ,hr2,hv2,hs2,hkernel,hhigh,hregs,hlen2,hi2,ho2⟩:=
    Problem18P34AssemblyMatrixKernel20261003.run F (matrix F σ (σ.vars src) c m) hs1
      (by rw [ρws,ηws];exact hw) (by rw [ρws];exact hws1)
      (by rw [ρmod,ηmod];exact hmod) (by rw [ρarr,hln];exact hlen)
      hN1 hn1 hm1 (hb1.trans ηb) (ho1.trans ηo) (hv1.trans ηv) hbs hbo hov hvf ρdata
  have τws:τ.vars ws=ρ.vars ws:=hregs _ (by unfold Protected;decide) (by unfold Preserved;decide)
  refine ⟨τ,(hr0.seq (hr1.seq hr2)).mono (by omega),hv2,hs2,hkernel,?_,?_,hi2.trans hi,ho2.trans ho0⟩
  · rw [←hgram]
    funext i j
    have haddrτ:σ.vars dst=τ.vars ws+gs*F.e:=by rw [τws,ρws,ηws];exact hg
    have haddrη:σ.vars dst=η.vars ws+gs*F.e:=by rw [ηws];exact hg
    have hij:gs+i.val*m+j.val < S:=by
      have hh:=Nat.mul_le_mul_right m (show i.val+1 ≤ m by omega)
      have hj:=j.isLt;nlinarith
    calc
      _=val F canonical ws τ (gs+i.val*m+j.val):=by rw [haddrτ,Problem18P34AssemblyMatrixMemory20261003.matrix_slot]
      _=val F canonical ws ρ (gs+i.val*m+j.val):=hhigh _ hij (by omega)
      _=val F canonical ws η (gs+i.val*m+j.val):=by unfold val;rw [ρws];rfl
      _=_:=by rw [haddrη,Problem18P34AssemblyMatrixMemory20261003.matrix_slot]
  · intro arr
    exact (hlen2 arr).trans (hln arr)

end
end Mathproof.Problem18P34AssemblyMatrixTarget20261003
end

-- Module 1437/1686: Mathproof.Meta.Problem18P34AssemblyMatrixScope20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Mathproof.Problem18P34AssemblyMatrixScope20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
noncomputable section

@[simp] theorem scope_compress {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K) (d : Nat) :
    Scoped canonical (Problem18P34Frontend20261003Compress.program F d) := by
  simp [Problem18P34Frontend20261003Compress.program,
    Problem18ClaudeIMPCompress20261001.compressCom,Problem18ClaudeIMPCompress20261001.candBody,
    Problem18ClaudeIMPLoad20261001.loadChosen,Problem18ClaudeIMPLoad20261001.loadBody,
    Problem18ConcreteFixedDataLoader20261002.program,Problem18ConcreteFixedDataLoader20261002.setupFill,
    Problem18ConcreteFixedDataLoader20261002.setupGather,
    Problem18ClaudeIMPBankLoad20261001.fillCom,Problem18ClaudeIMPBankLoad20261001.fillBody,
    Problem18ClaudeIMPChosenPrefix20261002.chosenCom,Problem18ClaudeIMPChosenPrefix20261002.chosenBody,
    field_scoped]

@[simp] theorem scope_compressAny (m : Nat) :
    Scoped canonical (Problem18P34AssemblyMatrixCompressAny20261003.program m) := by
  simp [Problem18P34AssemblyMatrixCompressAny20261003.program,
    Problem18P34AssemblyMatrixCompress20261003.program,field_scoped]

@[simp] theorem scope_gram : Scoped canonical Problem18P34AssemblyMatrixGram20261003.program := by
  unfold Scoped
  decide

@[simp] theorem scope_loadStep (j : Nat) :
    Scoped canonical (Problem18P34MachineFrontendBanks20261002.loadStep j) := by
  simp [Problem18P34MachineFrontendBanks20261002.loadStep,
    Problem18P34MachineFrontend20261002.select,
    Problem18ClaudeIMPBankLoad20261001.loadCom,
    Problem18ClaudeIMPBankLoad20261001.fillCom,Problem18ClaudeIMPBankLoad20261001.fillBody,
    Problem18ClaudeIMPBankLoad20261001.rowLoop,Problem18ClaudeIMPBankLoad20261001.rowBody,
    field_scoped]

@[simp] theorem scope_prepare (m : Nat) :
    Scoped canonical (Problem18P34MachineFrontendBanks20261002.prepare m) := by
  induction m with
  | zero=>simp [Problem18P34MachineFrontendBanks20261002.prepare]
  | succ m ih=>simp [Problem18P34MachineFrontendBanks20261002.prepare,ih]

@[simp] theorem scope_step (j : Nat) :
    Scoped canonical (Problem18P34MachineFrontend20261002.step j) := by
  simp [Problem18P34MachineFrontend20261002.step,Problem18P34MachineFrontend20261002.materialize,
    Problem18IMPIntertwinerTrialBank20261001.program,
    Problem18IMPIntertwinerController20261001.trialProgram,
    Problem18IMPConcreteElimination20261001.reduceProgram,
    Problem18IMPSpanMembership20261001.zeroProgram,field_scoped,(field_scoped _).add]

@[simp] theorem scope_family (m : Nat) :
    Scoped canonical (Problem18P34MachineFrontend20261002.family m) := by
  induction m with
  | zero=>simp [Problem18P34MachineFrontend20261002.family]
  | succ m ih=>simp [Problem18P34MachineFrontend20261002.family,
      Problem18P34MachineFrontend20261002.select,ih]

@[simp] theorem scope_kernel (m : Nat) :
    Scoped canonical (Problem18P34AssemblyMatrixKernel20261003.program m) := by
  simp [Problem18P34AssemblyMatrixKernel20261003.program,
    Problem18P34MachineFrontendBanks20261002.program,Problem18IMPSlotsMemory20261001.program]

@[simp] theorem scope_kernelSetup : Scoped canonical Problem18P34AssemblyMatrixKernelSetup20261003.program := by
  unfold Scoped
  decide

end
end Mathproof.Problem18P34AssemblyMatrixScope20261003
end

-- Module 1438/1686: Mathproof.Meta.Problem18P34Subfield20261003Context
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Subfield20261003Context
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18IMPRoutedPayloadLoader20261002
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixContext20261003 Problem18P34Subfield20261003Machine
noncomputable section

def thirdName : Order → String
  | .abc | .bac => "c"
  | .acb | .cab => "b"
  | .bca | .cba => "a"
def program (o : Order) : Com :=
  .seq (.assign Problem18P34AssemblyMatrixAddressLoad20261003.rows (.var (thirdName o)))
    Problem18IMPSlotsMemory20261001.program

theorem payload_values {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (ext : String → Nat)
    (hfit : 2*(a*b*c*F.e) ≤ ext memory) :
    ∀i < ((Problem18P34Input20261002Payload.result F u q A T ext).arrs memory).length,
      ((Problem18P34Input20261002Payload.result F u q A T ext).arrs memory).getD i 0 < F.p := by
  have hlen : (tensorCoordinates F A++tensorCoordinates F T).length=2*(a*b*c*F.e) := by
    simp [Problem18TensorGatherRefinement20261002.tensorCoordinates_length];omega
  have hh:=Problem18IMPFieldLoadedMemory20261001.readState_canonical loadNames
    (Problem18P34Input20261002Payload.prepared F u q A T ext)
    (tensorCoordinates F A++tensorCoordinates F T) [] F.p
    (by simp only [loadNames];rw [Problem18P34Input20261002PayloadFacts.prepared_source];
        simpa [Problem18P34Input20261002Payload.prepared,loadNames,hlen,base,total] using hfit)
    (by simp only [loadNames];rw [Problem18P34Input20261002PayloadFacts.prepared_source];
        intro i hi;simp [List.getD_replicate];exact F.prime.pos)
    (by intro v hv;rcases List.mem_append.mp hv with hv|hv
        all_goals
          simp only [tensorCoordinates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hv
          obtain ⟨k,i,j,t,rfl⟩:=hv
          exact (F.coordinate _ t).isLt)
  simpa only [Problem18P34Input20261002Payload.result,hlen,loadNames] using hh

variable {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff)

theorem prepared_slots :
    Slots x.fieldData.presentation canonical ws (slots x) (bound x) (prepared x) := by
  classical
  letI : Problem18P34Subfield20261003Semantics.SolverSize x.fieldData.carrier:=⟨x.q⟩
  letI : Problem18P34Subfield20261003Descent.SolverBase x.fieldData.carrier:=⟨⊤⟩
  let i : Problem18P34Subfield20261003Profiles.Profile cutoff:=(false,⟨0,by omega⟩,⟨0,by omega⟩)
  exact (Problem18P34Subfield20261003QueryResources.query_storage x.fieldData.presentation i
    x.unitary x.q x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl).2.1.slots

theorem prepared_fields :
    (prepared x).vars ws=x.fieldData.presentation.e+1 ∧
    (prepared x).vars canonical.modBase=0 ∧
    (prepared x).vars "a"=x.a ∧ (prepared x).vars "b"=x.b ∧ (prepared x).vars "c"=x.c := by
  have hf:=Problem18P34Input20261002Ready.fields x.fieldData.presentation x.unitary x.q x.source x.target
    (Problem18P34Assembly20261003Prefix.allocation x.fieldData.presentation (slots x))
  have hh:=Problem18P34Assembly20261003Prefix.headers x.fieldData.presentation (slots x)
    x.unitary x.q x.source x.target
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [prepared,Problem18P34Subfield20261003Storage.finish,Problem18P34Assembly20261003Prefix.state,
      Problem18P34Input20261002Ready.ready,vars_setVar,Problem18P34Subfield20261003Storage.count,
      Problem18ConcreteSolverNames20261002.names,ws,canonical]
  · simpa [prepared,Problem18P34Subfield20261003Storage.finish,Problem18P34Assembly20261003Prefix.state,
      Problem18P34Input20261002Ready.ready,vars_setVar,Problem18P34Subfield20261003Storage.count,
      Problem18ConcreteSolverNames20261002.names,canonical] using hf.2.2.1
  · simpa [prepared,Problem18P34Subfield20261003Storage.finish,vars_setVar,
      Problem18P34Subfield20261003Storage.count,Problem18ConcreteSolverNames20261002.names] using hh.1
  · simpa [prepared,Problem18P34Subfield20261003Storage.finish,vars_setVar,
      Problem18P34Subfield20261003Storage.count,Problem18ConcreteSolverNames20261002.names] using hh.2.1
  · simpa [prepared,Problem18P34Subfield20261003Storage.finish,vars_setVar,
      Problem18P34Subfield20261003Storage.count,Problem18ConcreteSolverNames20261002.names] using hh.2.2.1

theorem prepared_data :
    ((prepared x).arrs canonical.mem).length=x.fieldData.presentation.e+1+(slots x)*x.fieldData.presentation.e ∧
    2*(x.a*x.b*x.c*x.fieldData.presentation.e) ≤ ((prepared x).arrs memory).length ∧
    ((prepared x).arrs memory).length < bound x ∧
    (∀i < ((prepared x).arrs memory).length,((prepared x).arrs memory).getD i 0 < x.fieldData.presentation.p) ∧
    (∀t : Bool,∀i < x.a*x.b*x.c*x.fieldData.presentation.e,
      ((prepared x).arrs memory).getD ((if t then x.a*x.b*x.c*x.fieldData.presentation.e else 0)+i) 0=
      (tensorCoordinates x.fieldData.presentation (if t then x.target else x.source)).getD i 0) := by
  let F:=x.fieldData.presentation
  let S:=slots x
  let E:=Problem18P34Assembly20261003Prefix.allocation F S
  have ha:=Problem18P34Assembly20261003Prefix.allocation_facts F S 0 0
  have hl (a:String):((prepared x).arrs a).length=E a:=
    Problem18P34Input20261002PayloadFacts.lengths F x.unitary x.q x.source x.target E a
  have hp:Problem18P34Assembly20261003Profiles.reserve cutoff 1 ≤ S:=
    (Problem18P34Subfield20261003Profiles.prefix_le cutoff).trans
      (Problem18P34Subfield20261003Profiles.constant_le_capacity cutoff x.a x.b x.c)
  have hg:=Problem18P34Assembly20261003Profiles.resources F cutoff 1 S (n:=0)
    (by unfold Problem18P34Assembly20261003Profiles.maxVariables;omega) hp
  have hd:2*(x.a*x.b*x.c) ≤ S:=Problem18P34Subfield20261003QueryResources.data_capacity cutoff x.a x.b x.c
    (Problem18P34Subfield20261003QueryResources.median_volume cutoff x.a x.b x.c x.bounded)
  have hfit:2*(x.a*x.b*x.c*F.e) ≤ E memory:=by
    dsimp only [E]
    rw [ha.2.2.1]
    have hh:=Nat.mul_le_mul_right F.e hd
    unfold Problem18P34Machine20261002Resources.memory
    nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hl];exact ha.1
  · rw [hl];exact hfit
  · rw [hl];dsimp only [E];rw [ha.2.2.1];exact hg.1
  · exact payload_values F x.unitary x.q x.source x.target E hfit
  · intro t i hi
    have hcell:=Problem18P34Input20261002PayloadFacts.payload_cells F x.unitary x.q x.source x.target E hfit
    have hlength:(tensorCoordinates F x.source).length=x.a*x.b*x.c*F.e:=
      Problem18TensorGatherRefinement20261002.tensorCoordinates_length F x.source
    change i < x.a*x.b*x.c*F.e at hi
    have hcell' (j : Nat) (hj:j < 2*(x.a*x.b*x.c*F.e)) :
        ((prepared x).arrs memory).getD j 0=(tensorCoordinates F x.source++tensorCoordinates F x.target).getD j 0:=hcell j hj
    cases t
    · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add]
      exact (hcell' i (by omega)).trans (List.getD_append _ _ _ _ (by rwa [hlength]))
    · simp only [↓reduceIte]
      change ((prepared x).arrs memory).getD (x.a*x.b*x.c*F.e+i) 0=(tensorCoordinates F x.target).getD i 0
      rw [hcell' _ (by omega),List.getD_append_right _ _ _ _ (by omega),hlength]
      simp

theorem row_bound (o : Order) : (shape o x.a x.b x.c).2.2 < bound x := by
  have hd:=prepared_data x
  have hh : (shape o x.a x.b x.c).2.2 ≤ x.a*x.b*x.c := by
    have ha:=x.positiveA
    have hb:=x.positiveB
    have hc:=x.positiveC
    have h1: x.a ≤ x.a*x.b*x.c := (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hc)
    have h2: x.b ≤ x.a*x.b*x.c := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hc)
    have h3: x.c ≤ x.a*x.b*x.c := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
    cases o <;> simp only [shape] <;> omega
  have he:=Nat.le_mul_of_pos_right (x.a*x.b*x.c) x.fieldData.presentation.degree_pos
  omega

/-- Real root-query state to the native matrix controller invariant, in five steps. -/
theorem run (o : Order) :
    ∃τ, Run (bound x) (program o) (prepared x) τ 5 ∧
      Context x.fieldData.presentation (slots x) (bound x) x.a x.b x.c o x.source x.target τ ∧
      Problem18IMPFieldPrimitives20261001.ValidMemory x.fieldData.presentation (bound x) τ ∧
      (∀s < slots x,val x.fieldData.presentation canonical ws τ s=
        val x.fieldData.presentation canonical ws (prepared x) s) ∧
      (∀z,z≠Problem18P34AssemblyMatrixAddressLoad20261003.rows→τ.vars z=(prepared x).vars z) ∧
      τ.inp=(prepared x).inp ∧ τ.out=(prepared x).out := by
  classical
  let F:=x.fieldData.presentation
  let N:=(shape o x.a x.b x.c).2.2
  let σ:=(prepared x).setVar Problem18P34AssemblyMatrixAddressLoad20261003.rows N
  obtain ⟨hw,hm,ha,hb,hc⟩:=prepared_fields x
  obtain ⟨hl,hfit,hword,hvalues,hdata⟩:=prepared_data x
  have hthird:(prepared x).vars (thirdName o)=N:=by cases o <;> simp_all [thirdName,N,shape]
  have he:(Expr.var (thirdName o)).evalB (bound x) (prepared x)=some N:=by
    simpa only [hthird] using evalB_var (B:=bound x) (σ:=prepared x) (x:=thirdName o) (hthird ▸ row_bound x o)
  have hr:Run (bound x) (.assign Problem18P34AssemblyMatrixAddressLoad20261003.rows (.var (thirdName o)))
      (prepared x) σ 2:=Run.assign he
  have hs:Slots F canonical ws (slots x) (bound x) σ:=by
    apply Problem18ConcreteSlotTransport20261002.Slots.transport (prepared_slots x)
    all_goals simp [σ,vars_setVar,Problem18P34AssemblyMatrixAddressLoad20261003.rows,canonical,ws,
      Problem18ConcreteSolverNames20261002.names]
  have hwm:σ.vars ws=F.e+1:=by simpa [σ,vars_setVar,Problem18P34AssemblyMatrixAddressLoad20261003.rows,ws,
    Problem18ConcreteSolverNames20261002.names] using hw
  have hmm:σ.vars canonical.modBase=0:=by
    simpa [σ,vars_setVar,canonical,Problem18P34AssemblyMatrixAddressLoad20261003.rows] using hm
  obtain ⟨τ,ht,hv,hs',hvals,hvars,hi,ho⟩:=Problem18IMPSlotsMemory20261001.reset_run F hs hmm hwm hl
  have harray:τ.arrs memory=σ.arrs memory:=Problem18ConcreteSolverScopeAssembly20261002.caller_array_preserved (r:=canonical)
    (by simp [Problem18IMPSlotsMemory20261001.program,Problem18ConcreteSolverArrayScope20261002.Scoped,arrayWrites]) ht memory (by decide) (by decide)
  refine ⟨τ,hr.seq ht,?_,hv,?_,?_,hi,ho⟩
  · refine ⟨hs',(hvars _).trans hwm,(hvars _).trans hmm,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact ((run_frame ht).2.2.1 canonical.mem).trans hl
    · rw [hvars];simp [σ,vars_setVar,N]
    · rw [hvars];simpa [σ,vars_setVar,Problem18P34AssemblyMatrixAddressLoad20261003.rows] using ha
    · rw [hvars];simpa [σ,vars_setVar,Problem18P34AssemblyMatrixAddressLoad20261003.rows] using hb
    · rw [hvars];simpa [σ,vars_setVar,Problem18P34AssemblyMatrixAddressLoad20261003.rows] using hc
    · rw [harray];exact hfit
    · rw [harray];exact hword
    · rw [harray];exact hvalues
    · rw [harray];exact hdata
  · intro s hss
    rw [hvals s hss]
    unfold val Problem18IMPFieldPresentation20261001.slice
    simp [σ,vars_setVar,Problem18P34AssemblyMatrixAddressLoad20261003.rows,ws,Problem18ConcreteSolverNames20261002.names,F]
  · intro z hz;rw [hvars];simp [σ,vars_setVar,hz]
end
end Mathproof.Problem18P34Subfield20261003Context
end

-- Module 1439/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherStart20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixGatherStart20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressLoad20261003
open Problem18P34AssemblyMatrixAddressState20261003 Problem18P34AssemblyMatrixAddressBounds20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixGramSetup20261003
noncomputable section

def program (R w : Nat) (o : Order) (target : Bool) : Com :=
  .seq (commandsOf (gather R (w+1) target))
    (Problem18P34AssemblyMatrixGatherReady20261003.program o target w)

def compact (R c m : Nat) :=Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m
def destination (R c m : Nat) (target : Bool) :=location (base R c m) c m (if target then 3 else 7)

theorem destination_fit (R c m : Nat) (target : Bool) :
    destination R c m target+c*m ≤ compact R c m := by
  cases target <;> simp [destination,compact,location,target,source,sourceTranspose,sourceGram,
    sourceWork,targetWork,targetGram,Problem18P34AssemblyMatrixLayout20261003.capacity] <;> omega

def Stable (R w : Nat) (t : Bool) (x : String) :=
  (∀p∈gather R (w+1) t,x≠p.name) ∧ x∉Problem18P34AssemblyMatrixGatherHeader20261003.keys ∧
    Problem18P34AssemblyMatrixAugmentLoop20261003.Stable x ∧ x≠Problem18IMPTensorGather20261002.index

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem run {B S R a b c : Nat} (σ : Env) (o : Order) (t : Bool)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : RectTensor a b c K)
    (hva : σ.vars "a"=a) (hvb : σ.vars "b"=b) (hvc : σ.vars "c"=c)
    (hrows : σ.vars Problem18P34AssemblyMatrixAddressLoad20261003.rows=(shape o a b c).2.2)
    (hws : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hn : 2*(a*b*c*F.e) < B)
    (hS : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hfit : (if t then a*b*c*F.e else 0)+a*b*c*F.e ≤ (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length < B)
    (hsourceValues : ∀x < (σ.arrs memory).length,(σ.arrs memory).getD x 0 < F.p)
    (hmem : ∀x < a*b*c*F.e,
      (σ.arrs memory).getD ((if t then a*b*c*F.e else 0)+x) 0=(tensorCoordinates F A).getD x 0)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+
      (shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1) ≤ S) :
    ∃τ,Run B (program R ((shape o a b c).1*(shape o a b c).2.1) o t) σ τ
      (135+(210*(a*b*c*F.e+1)+
       (Problem18P34AssemblyMatrixAugment20261003.rowCost F ((shape o a b c).1*(shape o a b c).2.1)+8)*
       (shape o a b c).2.2+10)) ∧
      Slots F canonical ws S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ
        (τ.vars ws+destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t*F.e)
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)=
      (Problem18BoundedKernelGramBridge20260930.augmentedConstantMatrix (tensorEquiv o A)
        (Problem18BoundedComputedPreprocessing20261001.marker (shape o a b c).2.2)).submatrix id
        (Problem18BoundedComputedPreprocessing20261001.augmentedIndex (shape o a b c).1 (shape o a b c).2.1) ∧
      (∀s < S,(s < compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) ∨
          compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ s) →
        (s < destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t ∨
          destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t+
          (shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ s) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,Stable R ((shape o a b c).1*(shape o a b c).2.1) t x →τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem →arr≠canonical.scratch →τ.arrs arr=σ.arrs arr) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let n:=(shape o a b c).2.2
  let w:=(shape o a b c).1*(shape o a b c).2.1
  let ps:=gather R (w+1) t
  let s:=compact R n (w+1)
  let d:=destination R n (w+1) t
  let ξ:=state ps n F.e (σ.vars ws) σ
  change compact R n (w+1)+n*w ≤ S at hcap
  have hn0:0 < n:=by cases o <;> simp [n,shape] <;> assumption
  have hnB:n < B:=by
    have hh: n ≤ compact R n (w+1):=(small_le (base R n (w+1)) n (w+1)).1
    have hs:=hS.slots_word
    omega
  have hwB:w+1 < B:=by
    have hh:w+1 ≤ compact R n (w+1):= (small_le (base R n (w+1)) n (w+1)).2.1
    have hs:=hS.slots_word
    omega
  have hsafe:Safe ps:=(stages_safe R (w+1) t).1
  have hcap':Problem18P34AssemblyMatrixLayout20261003.capacity (base R n (w+1)) n (w+1) ≤ S:=by
    change compact R n (w+1) ≤ S
    omega
  have hr:=Problem18P34AssemblyMatrixAddressLoad20261003.run ps σ hrows hS.base.degree rfl hn0
    F.degree_pos hnB (Problem18ClaudeIMPSlots20261001.e_lt F canonical hS.base)
    (stage_bounds F σ hS hcap' t).1 (fun p hp=>⟨(hsafe p hp).1,(hsafe p hp).2.1,(hsafe p hp).2.2.2.2.2⟩)
  have hξS:Slots F canonical ws S B ξ:=state_slots F ps n F.e (σ.vars ws) σ hS hsafe
  have hξV:ValidMemory F B ξ:=state_valid F ps n F.e (σ.vars ws) σ hv hsafe
  have hh (x : String) (hx : ∀p∈ps,x≠p.name):ξ.vars x=σ.vars x:=state_scalar ps n F.e _ σ x hx
  have harr:ξ.arrs=σ.arrs:=(state_arrays ps n F.e _ σ).1
  have hval:∀x, val F canonical ws ξ x=val F canonical ws σ x:=state_val F ps n F.e _ σ hsafe
  have hloc (k : Fin 11) : (address R (w+1) k).offset+(address R (w+1) k).slope*n=
      location (base R n (w+1)) n (w+1) k:=correct R (w+1) n k
  have hptr:ξ.vars Problem18P34AssemblyMatrixGatherHeader20261003.savedDest=ξ.vars ws+s*F.e:=by
    simp [ξ,Problem18P34AssemblyMatrixAddressLoad20261003.state,ps,gather,Problem18P34AssemblyMatrixGatherSetup20261003.install,Binding.value,
      Problem18P34AssemblyMatrixGatherHeader20261003.savedDest,ws,Problem18ConcreteSolverNames20261002.names,
      Problem18P34AssemblyMatrixAugment20261003.q,Problem18P34AssemblyMatrixAugment20261003.count,
      Problem18P34AssemblyMatrixAugment20261003.src,Problem18P34AssemblyMatrixAugment20261003.dst,
      Affine.value,hloc,s,compact,location]
  have hsetup : ξ.vars Problem18P34AssemblyMatrixAugment20261003.q.N=w ∧
      ξ.vars Problem18P34AssemblyMatrixAugment20261003.count=n ∧
      ξ.vars Problem18P34AssemblyMatrixAugment20261003.src=s ∧
      ξ.vars Problem18P34AssemblyMatrixAugment20261003.dst=d := by
    simp [ξ,Problem18P34AssemblyMatrixAddressLoad20261003.state,ps,gather,Problem18P34AssemblyMatrixGatherSetup20261003.install,Binding.value,Affine.value,
      Problem18P34AssemblyMatrixAugment20261003.q,Problem18ConcreteSolverNames20261002.names,
      Problem18P34AssemblyMatrixAugment20261003.count,Problem18P34AssemblyMatrixAugment20261003.src,
      Problem18P34AssemblyMatrixAugment20261003.dst,Problem18P34AssemblyMatrixGatherHeader20261003.savedDest,
      hloc,s,d,compact,destination,location]
  have hvol:n*w=a*b*c:=by cases o <;> simp [n,w,shape] <;> ring
  have hdf:d+n*(w+1) ≤ S:=(destination_fit R n (w+1) t).trans (by exact hcap')
  have hsf:s+n*w ≤ S:=hcap
  obtain ⟨τ,ht,hτ,hdata,hframe,hscalar,harrays,hi,ho⟩:=Problem18P34AssemblyMatrixGatherReady20261003.run F ξ o t ha hb hc A
    ((hh _ (by simp [ps,gather] <;> decide)).trans hva) ((hh _ (by simp [ps,gather] <;> decide)).trans hvb)
    ((hh _ (by simp [ps,gather] <;> decide)).trans hvc) hn hptr
    (by
      change ξ.vars ws+s*F.e+a*b*c*F.e ≤ (ξ.arrs canonical.mem).length
      have hf:=hξS.fit
      have hm:=Nat.mul_le_mul_right F.e hsf
      rw [←hvol]
      nlinarith)
    (by rw [harr];exact hfit) (by rw [harr];exact hsourceWord)
    (by rw [harr];exact hsourceValues) (by rw [harr];exact hmem) hξV hξS
    (by change ξ.vars canonical.modBase+F.e ≤ ξ.vars ws+s*F.e;rw [hh canonical.modBase (by simp [ps,gather] <;> decide),hh ws (by simp [ps,gather] <;> decide),hz,hws];omega)
    hsetup.1 hsetup.2.1 hsetup.2.2.1 hsetup.2.2.2 hnB hwB hdf hsf
    (Or.inl (destination_fit R n (w+1) t))
  refine ⟨τ,(hr.seq ht).mono ?_,hτ,hdata,?_,?_,?_,
    hi.trans (state_arrays ps n F.e _ σ).2.1,ho.trans (state_arrays ps n F.e _ σ).2.2⟩
  · cases t <;> simp [ps,gather,Binding.expression,Affine.expr,Expr.size] <;> omega
  · intro s hs hg hd
    exact (hframe s hs hg hd).trans (hval s)
  · intro x hx
    exact (hscalar x hx.2.1 hx.2.2.1 hx.2.2.2).trans (hh x hx.1)
  · intro arr hm hs
    exact (harrays arr hm hs).trans (congrFun harr arr)

end
end Mathproof.Problem18P34AssemblyMatrixGatherStart20261003
end

-- Module 1440/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherScalars20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34AssemblyMatrixGatherScalars20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18TensorSorting20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeFieldMacros20261001
noncomputable section

theorem marker_modulus (w : Nat) : canonical.modBase∉scalarWrites
    (Problem18P34AssemblyMatrixMarker20261003.program w) := by
  simp only [Problem18P34AssemblyMatrixMarker20261003.program,
    Problem18P34AssemblyMatrixAugmentLoop20261003.program,Problem18P34AssemblyMatrixAugmentLoop20261003.body,
    Problem18P34AssemblyMatrixAugment20261003.row,
    Problem18ClaudeIMPCopy20261001.copyLoop,Problem18ClaudeIMPCopy20261001.copyBody,
    Problem18ClaudeIMPConst20261001.constLoad,Problem18ClaudeIMPConst20261001.constBody,
    mcall,call,scalarWrites,Finset.mem_union,not_or]
  dsimp only [fieldMacros]
  decide

theorem header_modulus (o : Order) (t : Bool) : canonical.modBase∉scalarWrites
    (Problem18P34AssemblyMatrixGatherSetup20261003.commands
      (Problem18P34AssemblyMatrixGatherHeader20261003.bindings o t)) := by
  cases o <;> cases t <;>
    simp only [Problem18P34AssemblyMatrixGatherHeader20261003.bindings,
      Problem18P34AssemblyMatrixGatherSetup20261003.commands,scalarWrites,Finset.mem_union,not_or] <;> decide

theorem ready_modulus (o : Order) (t : Bool) (w : Nat) : canonical.modBase∉scalarWrites
    (Problem18P34AssemblyMatrixGatherReady20261003.program o t w) := by
  simp only [Problem18P34AssemblyMatrixGatherReady20261003.program,
    Problem18P34AssemblyMatrixGatherAugment20261003.program,scalarWrites,Finset.mem_union,not_or,
    header_modulus,marker_modulus,true_and,and_true]
  decide

theorem modulus_safe (R w : Nat) (o : Order) (t : Bool) : canonical.modBase∉scalarWrites
    (Problem18P34AssemblyMatrixGatherStart20261003.program R w o t) := by
  simp only [Problem18P34AssemblyMatrixGatherStart20261003.program,scalarWrites,Finset.mem_union,not_or,
    ready_modulus,and_true]
  simp only [Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf,
    Problem18P34AssemblyMatrixAddressLoad20261003.gather,List.map_cons,List.map_nil,
    Problem18P34AssemblyMatrixGatherSetup20261003.commands,scalarWrites,Finset.mem_union,not_or]
  decide
end
end Mathproof.Problem18P34AssemblyMatrixGatherScalars20261003
end

-- Module 1441/1686: Mathproof.Meta.Problem18P34AssemblyMatrixResults20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixResults20261003
open Matrix Problem18BoundedComputedPreprocessing20261001
open Problem18P34Frontend20261003OrdinaryTemplates
open Problem18BoundedKernelGramBridge20260930 Problem18EliminationKernelFamily20261001
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {a b c : Nat}

abbrev augmented (A : Matrix (Fin c) (Fin a×Fin b) K) :=
  Problem18P34Frontend20261003FiniteSystem.matrix A (marker c)

@[simp] theorem block0 (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b+1)) :
    data A G (0,i,j)=Problem18P34Frontend20261003Padding.padded (augmented A) i j :=rfl

@[simp] theorem block1 (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b+1)) :
    data A G (1,i,j)=matrixKernelFamily (augmented G) i j :=by
  simp [data,augmentedKernel,computedKernel,unencode,augmented,
    Problem18P34Frontend20261003FiniteSystem.matrix,Function.comp_def]

@[simp] theorem block2 (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b+1)) :
    data A G (2,i,j)=((augmented A).transpose*augmented A) i j :=by
  simp [data,augmented,Problem18P34Frontend20261003FiniteSystem.matrix,
    Matrix.mul_apply,Matrix.transpose_apply]

@[simp] theorem block3 (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b+1)) :
    data A G (3,i,j)=((augmented G).transpose*augmented G) i j :=by
  simp [data,augmented,Problem18P34Frontend20261003FiniteSystem.matrix,
    Matrix.mul_apply,Matrix.transpose_apply]

end
end Mathproof.Problem18P34AssemblyMatrixResults20261003
end

-- Module 1442/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherContext20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34AssemblyMatrixGatherContext20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixContext20261003 Problem18P34AssemblyMatrixGatherStart20261003
open Problem18P34AssemblyMatrixGramSetup20261003
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (t : Bool) (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ S) :
    ∃τ,Run B (program R ((shape o a b c).1*(shape o a b c).2.1) o t) σ τ
      (135+(210*(a*b*c*F.e+1)+
       (Problem18P34AssemblyMatrixAugment20261003.rowCost F ((shape o a b c).1*(shape o a b c).2.1)+8)*
       (shape o a b c).2.2+10)) ∧
      Context F S B a b c o A G τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ
        (τ.vars ws+destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t*F.e)
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)=
      Problem18P34AssemblyMatrixResults20261003.augmented (tensorEquiv o (if t then G else A)) ∧
      (∀s < S,(s < compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) ∨
          compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ s) →
        (s < destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t ∨
          destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t+
          (shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ s) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,Stable R ((shape o a b c).1*(shape o a b c).2.1) t x →τ.vars x=σ.vars x) := by
  have hvol:(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1)=a*b*c:=by
    cases o <;> simp [shape] <;> ring
  obtain ⟨τ,hr,hs,hm,hframe,hvars,harr,hi,ho⟩:=Problem18P34AssemblyMatrixGatherStart20261003.run F σ o t ha hb hc
    (if t then G else A) h.first h.second h.third h.rows h.workspace h.modulus hn h.slots hv
    (by cases t <;> simp <;> have hh:=h.input_fit <;> omega) h.input_word h.input_values (h.data t)
    (by rw [hvol];exact hcap)
  refine ⟨τ,hr,?_,hm,hframe,hvars⟩
  apply transport F h hr hs
  · intro x hx
    simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · apply hvars
      simp [Stable,Problem18P34AssemblyMatrixAddressLoad20261003.gather,
        Problem18P34AssemblyMatrixAugmentLoop20261003.Stable,
        Problem18P34AssemblyMatrixGatherHeader20261003.keys] <;> decide
    · exact (run_frame hr).1 _ (Problem18P34AssemblyMatrixGatherScalars20261003.modulus_safe R _ o t)
    all_goals
      apply hvars
      simp [Stable,Problem18P34AssemblyMatrixAddressLoad20261003.gather,
        Problem18P34AssemblyMatrixAugmentLoop20261003.Stable,
        Problem18P34AssemblyMatrixGatherHeader20261003.keys] <;> decide
  · exact harr memory (by decide) (by decide)
end
end Mathproof.Problem18P34AssemblyMatrixGatherContext20261003
end

-- Module 1443/1686: Mathproof.Meta.Problem18P34AssemblyMatrixScalarScope20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace Mathproof.Problem18P34AssemblyMatrixScalarScope20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPGather20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteFixedDataLoader20261002
noncomputable section
private def anchor_m1442 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

@[simp] theorem gather_modulus (F : FieldPresentation K) (q : RNames) (src dst : Expr)
    (tbl : List (Option Nat)) (i : Nat) :
    canonical.modBase∉scalarWrites (gatherCom (fieldMacros F) q src dst tbl i) := by
  induction tbl generalizing i with
  | nil=>simp [gatherCom,scalarWrites]
  | cons o os ih=>
    simp only [gatherCom,mcall,call,scalarWrites,Finset.mem_union,not_or,ih]
    dsimp only [fieldMacros]
    decide

@[simp] theorem rowGather_modulus (F : FieldPresentation K) (Ls : Nat) (tbl : List (Option Nat)) :
    canonical.modBase∉scalarWrites (Problem18ClaudeIMPRowGather20261001.rgLoop (fieldMacros F) names.q gatherNames Ls tbl) := by
  simp only [Problem18ClaudeIMPRowGather20261001.rgLoop,Problem18ClaudeIMPRowGather20261001.rgBody,
    scalarWrites,Finset.mem_union,not_or,gather_modulus]
  decide

@[simp] theorem loader_modulus (F : FieldPresentation K) (n d : Nat) :
    canonical.modBase∉scalarWrites (Problem18ConcreteFixedDataLoader20261002.program F n d) := by
  simp only [Problem18ConcreteFixedDataLoader20261002.program,scalarWrites,Finset.mem_union,not_or,rowGather_modulus,and_true]
  dsimp only [setupFill,setupGather,Problem18ClaudeIMPBankLoad20261001.fillCom,
    Problem18ClaudeIMPBankLoad20261001.fillBody,
    Problem18ClaudeIMPChosenPrefix20261002.chosenCom,Problem18ClaudeIMPChosenPrefix20261002.chosenBody,
    Problem18ClaudeIMPCopy20261001.copyLoop,Problem18ClaudeIMPCopy20261001.copyBody,
    mcall,call,fieldMacros]
  simp only [scalarWrites,Finset.mem_union,not_or]
  decide

@[simp] theorem compress_modulus (F : FieldPresentation K) (d : Nat) :
    canonical.modBase∉scalarWrites (Problem18P34Frontend20261003Compress.program F d) := by
  simp only [Problem18P34Frontend20261003Compress.program,scalarWrites,Finset.mem_union,not_or,loader_modulus,and_true]
  change (canonical.modBase∉scalarWrites
    (Problem18ClaudeIMPCompress20261001.compressCom (fieldMacros anchor_m1442) names.q cn)) ∧ ¬False
  decide

@[simp] theorem modulus_safe (m : Nat) :
    canonical.modBase∉scalarWrites (Problem18P34AssemblyMatrixCompressAny20261003.program m) := by
  simp only [Problem18P34AssemblyMatrixCompressAny20261003.program,
    Problem18P34AssemblyMatrixCompress20261003.program,scalarWrites,Finset.mem_union,not_or,compress_modulus,and_true]
  dsimp only [Problem18ClaudeIMPCopy20261001.copyLoop,Problem18ClaudeIMPCopy20261001.copyBody,
    mcall,call,fieldMacros]
  simp only [scalarWrites,Finset.mem_union,not_or]
  decide
end
end Mathproof.Problem18P34AssemblyMatrixScalarScope20261003
end

-- Module 1444/1686: Mathproof.Meta.Problem18P34AssemblyMatrixCompressStart20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Mathproof.Problem18P34AssemblyMatrixCompressStart20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPFieldPrimitives20261001
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressLoad20261003
open Problem18P34AssemblyMatrixAddressState20261003 Problem18P34AssemblyMatrixAddressBounds20261003
open Problem18P34AssemblyMatrixGatherStart20261003 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18ClaudeIMPLoad20261001
open Problem18P34Frontend20261003Padding Problem18P34Input20261002Compression
open Problem18PolynomialCompression20261001 Problem18ConcreteFixedDataLoader20261002
noncomputable section

def saved (t : Bool) : String :=if t then "P34.rank.target" else "P34.rank.source"
def program (R m : Nat) (t : Bool) : Com :=
  .seq (commandsOf (Problem18P34AssemblyMatrixAddressLoad20261003.compress R m t))
  (.seq (Problem18P34AssemblyMatrixCompressAny20261003.program m)
  (.seq (.assign (saved t) (.var cn.cc)) Problem18IMPSlotsMemory20261001.program))

def Stable (R m : Nat) (t : Bool) (x : String) :=x∉regNames canonical ∧
  x∉Problem18P34AssemblyMatrixCompressAny20261003.clobbers ∧ x≠saved t ∧
  ∀p∈Problem18P34AssemblyMatrixAddressLoad20261003.compress R m t,x≠p.name

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem run {B S R c m : Nat} (σ : Env) (t : Bool) (A : Matrix (Fin c) (Fin m) K)
    (hS : Slots F canonical ws S B σ) (hws : σ.vars ws=F.e+1)
    (hmod : σ.vars canonical.modBase=0) (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e)
    (hrows : σ.vars Problem18P34AssemblyMatrixAddressLoad20261003.rows=c)
    (hc0 : 0 < c) (hm0 : 0 < m)
    (hcap : compact R c m ≤ S) (hreserve : max (inStart m m) (5+m*m) ≤ R)
    (hdata : Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+destination R c m t*F.e) c m=A) :
    ∃τ,Run B (program R m t) σ τ
      (18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
        Problem18P34AssemblyMatrixCompress20261003.cost F (m-1) c) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      (∀i j:Fin m,val F canonical ws τ (5+i.val*m+j.val)=padded A i j) ∧
      τ.vars (saved t)=(compress (rowFamily A)).1.length ∧ val F canonical ws τ 0=0 ∧
      (∀s < S,max (inStart m c) (inStart m m) ≤ s →val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,Stable R m t x →τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ps:=Problem18P34AssemblyMatrixAddressLoad20261003.compress R m t
  let ξ:=state ps c F.e (σ.vars ws) σ
  have hsafe:Safe ps:=(stages_safe R m t).2.1
  have hcapacity:Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S:=hcap
  have hsmall:=small_le (base R c m) c m
  have hSB:=hS.slots_word
  have hcB:c < B:=by omega
  have hmB:m < B:=by omega
  have hr:=Problem18P34AssemblyMatrixAddressLoad20261003.run ps σ hrows hS.base.degree rfl hc0
    F.degree_pos hcB (e_lt F canonical hS.base)
    (stage_bounds F σ hS hcap t).2.1
    (fun p hp=>⟨(hsafe p hp).1,(hsafe p hp).2.1,(hsafe p hp).2.2.2.2.2⟩)
  have hξS:Slots F canonical ws S B ξ:=state_slots F ps c F.e (σ.vars ws) σ hS hsafe
  have hh (x : String) (hx : ∀p∈ps,x≠p.name):ξ.vars x=σ.vars x:=state_scalar ps c F.e _ σ x hx
  have hval:∀s,val F canonical ws ξ s=val F canonical ws σ s:=state_val F ps c F.e _ σ hsafe
  have hloc (k : Fin 11) : (address R m k).offset+(address R m k).slope*c=location (base R c m) c m k:=correct R m c k
  have heq:ξ.vars Problem18P34AssemblyMatrixCompress20261003.src=destination R c m t ∧
      ξ.vars Problem18P34AssemblyMatrixCompress20261003.count=c:=by
    simp [ξ,state,ps,Problem18P34AssemblyMatrixAddressLoad20261003.compress,
      Problem18P34AssemblyMatrixGatherSetup20261003.install,Binding.value,Affine.value,
      Problem18P34AssemblyMatrixCompress20261003.src,Problem18P34AssemblyMatrixCompress20261003.count,
      destination,hloc]
  have hlow:inStart m c ≤ destination R c m t:=
    (base_lower R c m).2.trans (base_le _ _ _ _)
  have hfit:inStart m c ≤ S:=hlow.trans ((Nat.le_add_right _ _).trans ((destination_fit R c m t).trans hcap))
  have hfull:inStart m m ≤ S:=by
    have hb: R ≤ compact R c m:=(base_lower R c m).1.trans (base_le _ _ _ 10)
    omega
  have hsq:5+m*m ≤ S:=by
    have hb: R ≤ compact R c m:=(base_lower R c m).1.trans (base_le _ _ _ 10)
    omega
  obtain ⟨η,ht,hη,hpad,hrank,hzero,hframe,hregs,hi,ho⟩:=Problem18P34AssemblyMatrixCompressAny20261003.run F A ξ hm0 hξS
    heq.1 heq.2 hcB hmB (by have h:=destination_fit R c m t;omega)
    hfit hfull hsq ((destination_fit R c m t).trans hcap) hlow (by
      intro i j
      change val F canonical ws ξ (destination R c m t+i.val*m+j.val)=_
      rw [hval,←Problem18P34AssemblyMatrixMemory20261003.matrix_slot F σ ws i j,hdata])
  have hkeep (x : String) (hx : x∉regNames canonical)
      (hc : x∉Problem18P34AssemblyMatrixCompressAny20261003.clobbers)
      (hp : ∀p∈ps,x≠p.name):η.vars x=σ.vars x:=(hregs x hx hc).trans (hh x hp)
  have hrankBound:η.vars cn.cc < B:=by
    rw [hrank]
    have hl:=compress_length (rowFamily A)
    simpa only [Problem18P34Input20261002Compression.rowFamily] using hl.trans_lt hmB
  let ρ:=η.setVar (saved t) (η.vars cn.cc)
  have hρS:Slots F canonical ws S B ρ:=hη.setVar F canonical (by cases t <;> decide) (by cases t <;> decide) _
  have hρval (s : Nat):val F canonical ws ρ s=val F canonical ws η s:=
    val_setVar F canonical (by cases t <;> decide) η _ s
  have hρmod:ρ.vars canonical.modBase=0:=by
    rw [show ρ.vars canonical.modBase=η.vars canonical.modBase by cases t <;> simp [ρ,saved,canonical]]
    have hmη:η.vars canonical.modBase=ξ.vars canonical.modBase:=
      (run_frame ht).1 _ (Problem18P34AssemblyMatrixScalarScope20261003.modulus_safe m)
    exact hmη.trans ((hh _ (by simp [ps,Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide)).trans hmod)
  have hρws:ρ.vars ws=F.e+1:=by
    rw [show ρ.vars ws=η.vars ws by cases t <;> simp [ρ,saved,ws,Problem18ConcreteSolverNames20261002.names]]
    exact (hkeep _ (by decide) (by decide) (by simp [ps,Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide)).trans hws
  have hηlen:(η.arrs canonical.mem).length=(σ.arrs canonical.mem).length:=
    ((run_frame ht).2.2.1 canonical.mem).trans (congrArg (fun z=>(z canonical.mem).length) (state_arrays ps c F.e _ σ).1)
  obtain ⟨τ,hrt,hvτ,hsτ,hvals,hvars,hti,hto⟩:=Problem18IMPSlotsMemory20261001.reset_run F hρS hρmod hρws
    (by change (η.arrs canonical.mem).length=_;rw [hηlen,hlen])
  have hrs:Run B (.assign (saved t) (.var cn.cc)) η ρ 2:=Run.assign (evalB_var hrankBound)
  refine ⟨τ,(hr.seq (ht.seq (hrs.seq hrt))).mono ?_,hvτ,hsτ,?_,?_,?_,?_,?_,
    hti.trans (hi.trans (state_arrays ps c F.e _ σ).2.1),hto.trans (ho.trans (state_arrays ps c F.e _ σ).2.2)⟩
  · simp [ps,Problem18P34AssemblyMatrixAddressLoad20261003.compress,Binding.expression,Affine.expr,Expr.size]
    omega
  · intro i j
    exact (hvals _ (by nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt),j.isLt])).trans
      ((hρval _).trans (hpad i j))
  · rw [hvars]
    simp only [ρ,vars_setVar,ite_true]
    exact hrank
  · exact (hvals 0 (by omega)).trans ((hρval 0).trans hzero)
  · intro s hs hh
    exact (hvals s hs).trans ((hρval s).trans ((hframe s hs hh).trans (hval s)))
  · intro x hx
    rw [hvars]
    have hρx:ρ.vars x=η.vars x:=by simp [ρ,vars_setVar,hx.2.2.1]
    rw [hρx]
    exact hkeep x hx.1 hx.2.1 hx.2.2.2
end
end Mathproof.Problem18P34AssemblyMatrixCompressStart20261003
end

-- Module 1445/1686: Mathproof.Meta.Problem18P34AssemblyMatrixCompressContext20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34AssemblyMatrixCompressContext20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixContext20261003 Problem18P34AssemblyMatrixCompressStart20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18ClaudeIMPLoad20261001
open Problem18P34AssemblyMatrixResults20261003 Problem18P34Frontend20261003Padding
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
noncomputable section

theorem modulus_safe (R m : Nat) (t : Bool) : canonical.modBase∉scalarWrites (program R m t) := by
  simp only [program,scalarWrites,Finset.mem_union,not_or,Problem18P34AssemblyMatrixScalarScope20261003.modulus_safe,true_and,
    Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf,Problem18P34AssemblyMatrixAddressLoad20261003.compress,
    List.map_cons,List.map_nil,Problem18P34AssemblyMatrixGatherSetup20261003.commands,scalarWrites,
    Finset.mem_union,not_or]
  cases t <;> decide

theorem scope_program (R m : Nat) (t : Bool) : Scoped canonical (program R m t) := by
  simp [program,Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf,
    Problem18P34AssemblyMatrixAddressLoad20261003.compress,Problem18P34AssemblyMatrixGatherSetup20261003.commands,
    Problem18IMPSlotsMemory20261001.program,Problem18P34AssemblyMatrixScope20261003.scope_compressAny]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (t : Bool) (h : Context F S B a b c o A G σ)
    (hc : 0 < (shape o a b c).2.2)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1+1)
      ((shape o a b c).1*(shape o a b c).2.1+1)) (5+((shape o a b c).1*(shape o a b c).2.1+1)^2) ≤ R)
    (hmat : Problem18IMPMatrixMemory20261001.matrix F σ
      (σ.vars ws+destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1) t*F.e)
      (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)=
      augmented (tensorEquiv o (if t then G else A))) :
    ∃τ,Run B (program R ((shape o a b c).1*(shape o a b c).2.1+1) t) σ τ
      (18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
        Problem18P34AssemblyMatrixCompress20261003.cost F ((shape o a b c).1*(shape o a b c).2.1)
          (shape o a b c).2.2) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      (∀i j:Fin ((shape o a b c).1*(shape o a b c).2.1+1),
        val F canonical ws τ (5+i.val*((shape o a b c).1*(shape o a b c).2.1+1)+j.val)=
          padded (augmented (tensorEquiv o (if t then G else A))) i j) ∧
      τ.vars (saved t)=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o (if t then G else A)) ∧
      val F canonical ws τ 0=0 ∧
      (∀s < S,max (inStart ((shape o a b c).1*(shape o a b c).2.1+1) (shape o a b c).2.2)
        (inStart ((shape o a b c).1*(shape o a b c).2.1+1) ((shape o a b c).1*(shape o a b c).2.1+1)) ≤ s →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,Stable R ((shape o a b c).1*(shape o a b c).2.1+1) t x →τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hv,hs,hpad,hrank,hzero,hframe,hvars,hi,ho⟩:=Problem18P34AssemblyMatrixCompressStart20261003.run F σ t
    (augmented (tensorEquiv o (if t then G else A))) h.slots h.workspace h.modulus h.length h.rows
    hc (by omega) hcap (by simpa only [pow_two] using hreserve) hmat
  refine ⟨τ,by simpa only [Nat.add_sub_cancel] using hr,?_,hv,hpad,hrank,hzero,hframe,hvars⟩
  apply transport F h hr hs
  · intro x hx
    simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · apply hvars
      cases t <;> simp [Stable,saved,Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide
    · exact (run_frame hr).1 _ (modulus_safe R _ t)
    all_goals
      apply hvars
      cases t <;> simp [Stable,saved,Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide
  · exact caller_array_preserved (scope_program R _ t) hr memory (by decide) (by decide)
end
end Mathproof.Problem18P34AssemblyMatrixCompressContext20261003
end

-- Module 1447/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGramStartTarget20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixGramStartTarget20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18P34AssemblyMatrixSetup20261003
open Problem18P34AssemblyMatrixKernelSetup20261003
open Problem18P34MachineFrontend20261002 Problem18P34MachineFrontendBanks20261002
open Problem18IMPIntertwinerScan20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPMatrixMemory20261001
noncomputable section

def program (m : Nat) : Com := .seq Problem18P34AssemblyMatrixGram20261003.program
  (.seq Problem18P34AssemblyMatrixKernelSetup20261003.program
    (Problem18P34AssemblyMatrixKernel20261003.program m))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem run {B S c m bs os vb gs : Nat} (σ : Env)
    (h : Problem18P34AssemblyMatrixGram20261003.Input F B S c m σ)
    (hw : σ.vars ws=F.e+1) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e)
    (hb : σ.vars savedBanks=bs) (ho : σ.vars savedOutput=os) (hv : σ.vars savedTranspose=vb)
    (hbs : rowStart (c+m) m ≤ bs) (hbo : bs+m*rowStart (c+m) m ≤ os)
    (hov : os+m*m ≤ vb) (hvf : vb+m*c ≤ S)
    (ha : σ.vars adj=σ.vars ws+vb*F.e)
    (hg : σ.vars dst=σ.vars ws+gs*F.e) (hvg : vb ≤ gs) (hgf : gs+m*m ≤ S) :
    ∃τ,Run B (program m) σ τ
      (Problem18P34AssemblyMatrixGram20261003.cost F.e c m+17+
        (Problem18P34Assembly20261003KernelCost.coefficient c m*
          Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3)) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      (∀j i:Fin m,val F canonical ws τ (os+j.val*m+i.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily
          (matrix F σ (σ.vars src) c m) j i) ∧
      matrix F τ (σ.vars dst) m m=(matrix F σ (σ.vars src) c m).transpose *
        matrix F σ (σ.vars src) c m ∧
      matrix F τ (σ.vars adj) m c=(matrix F σ (σ.vars src) c m).transpose ∧
      (∀s < S,σ.vars work+3*F.e ≤ σ.vars ws+s*F.e →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨η,hr0,hv0,hs0,hgram,htrans,hmem,hln,hi,ho0⟩:=Problem18P34AssemblyMatrixGram20261003.run F σ h
  have keep (x : String) (hx : x∉scalarWrites Problem18P34AssemblyMatrixGram20261003.program) : η.vars x=σ.vars x:=
    (run_frame hr0).1 x hx
  have ηws:η.vars ws=σ.vars ws:=keep _ (by decide)
  have ηmod:η.vars canonical.modBase=σ.vars canonical.modBase:=keep _ (by decide)
  have ηheight:η.vars height=c:=(keep _ (by decide)).trans h.height_eq
  have ηwidth:η.vars width=m:=(keep _ (by decide)).trans h.width_eq
  have ηb:η.vars savedBanks=bs:=(keep _ (by decide)).trans hb
  have ηo:η.vars savedOutput=os:=(keep _ (by decide)).trans ho
  have ηv:η.vars savedTranspose=vb:=(keep _ (by decide)).trans hv
  have hSB:=h.slots.slots_word
  have hcm:c+m < B:=by
    have hh:5+(c+m) ≤ rowStart (c+m) m:=by unfold rowStart;omega
    omega
  obtain ⟨hr1,hs1,hN1,hn1,hm1,hws1,hb1,ho1,hv1⟩:=
    Problem18P34AssemblyMatrixKernelSetup20261003.run F η hs0 ηheight ηwidth hcm
      (by rw [ηb];omega) (by rw [ηo];omega) (by rw [ηv];omega)
  let ρ:=Problem18P34AssemblyMatrixKernelSetup20261003.state c m η
  have ρws:ρ.vars ws=η.vars ws:=by dsimp only [ρ];ksimp
  have ρmod:ρ.vars canonical.modBase=η.vars canonical.modBase:=by dsimp only [ρ];ksimp
  have ρarr:ρ.arrs=η.arrs:=rfl
  have ρdata:matrix F ρ (ρ.vars ws+vb*F.e) m c=(matrix F σ (σ.vars src) c m).transpose:=by
    rw [ρws,ηws,←ha]
    exact htrans
  obtain ⟨τ,hr2,hv2,hs2,hkernel,hhigh,hregs,hlen2,hi2,ho2⟩:=
    Problem18P34AssemblyMatrixKernel20261003.run F (matrix F σ (σ.vars src) c m) hs1
      (by rw [ρws,ηws];exact hw) (by rw [ρws];exact hws1)
      (by rw [ρmod,ηmod];exact hmod) (by rw [ρarr,hln];exact hlen)
      hN1 hn1 hm1 (hb1.trans ηb) (ho1.trans ηo) (hv1.trans ηv) hbs hbo hov hvf ρdata
  have τws:τ.vars ws=ρ.vars ws:=hregs _ (by unfold Protected;decide) (by unfold Preserved;decide)
  refine ⟨τ,(hr0.seq (hr1.seq hr2)).mono (by omega),hv2,hs2,hkernel,?_,?_,?_,?_,hi2.trans hi,ho2.trans ho0⟩
  · rw [←hgram]
    funext i j
    have haddrτ:σ.vars dst=τ.vars ws+gs*F.e:=by rw [τws,ρws,ηws];exact hg
    have haddrη:σ.vars dst=η.vars ws+gs*F.e:=by rw [ηws];exact hg
    have hij:gs+i.val*m+j.val < S:=by
      have hh:=Nat.mul_le_mul_right m (show i.val+1 ≤ m by omega)
      have hj:=j.isLt;nlinarith
    calc
      _=val F canonical ws τ (gs+i.val*m+j.val):=by rw [haddrτ,Problem18P34AssemblyMatrixMemory20261003.matrix_slot]
      _=val F canonical ws ρ (gs+i.val*m+j.val):=hhigh _ hij (by omega)
      _=val F canonical ws η (gs+i.val*m+j.val):=by unfold val;rw [ρws];rfl
      _=_:=by rw [haddrη,Problem18P34AssemblyMatrixMemory20261003.matrix_slot]
  · rw [←htrans]
    funext i j
    have haddrτ:σ.vars adj=τ.vars ws+vb*F.e:=by rw [τws,ρws,ηws];exact ha
    have haddrη:σ.vars adj=η.vars ws+vb*F.e:=by rw [ηws];exact ha
    have hij:vb+i.val*c+j.val < S:=by
      have hh:=Nat.mul_le_mul_right c (show i.val+1 ≤ m by omega)
      have hj:=j.isLt;nlinarith
    calc
      _=val F canonical ws τ (vb+i.val*c+j.val):=by rw [haddrτ,Problem18P34AssemblyMatrixMemory20261003.matrix_slot]
      _=val F canonical ws ρ (vb+i.val*c+j.val):=hhigh _ hij (by omega)
      _=val F canonical ws η (vb+i.val*c+j.val):=by unfold val;rw [ρws];rfl
      _=_:=by rw [haddrη,Problem18P34AssemblyMatrixMemory20261003.matrix_slot]
  · intro s hs hafter
    have hsv:vb ≤ s:=by
      have hadj:=h.adj_before
      have hsrc:=h.source_before
      have hout:=h.output_before
      rw [ha] at hadj
      have he:=F.degree_pos
      nlinarith
    rw [hhigh s hs hsv]
    unfold val
    rw [ρws,ηws]
    apply congrArg (Problem18IMPFieldPresentation20261001.decode F)
    funext i
    change (η.arrs canonical.mem).getD (σ.vars ws+s*F.e+i.val) 0=
      (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+i.val) 0
    apply hmem
    · have hh:=h.slots.fit
      have hm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs)
      have hi:=i.isLt;nlinarith
    · right
      have hh:=h.adj_before
      have hh':=h.source_before
      have hh'':=h.output_before
      omega
    · right
      have hh:=h.output_before
      omega
    · right;omega
  · intro arr
    exact (hlen2 arr).trans (hln arr)

end
end Mathproof.Problem18P34AssemblyMatrixGramStartTarget20261003
end

-- Module 1448/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGramStart20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mathproof.Problem18P34AssemblyMatrixGramStart20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAddressLoad20261003 Problem18P34AssemblyMatrixAddressState20261003
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressBounds20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18IMPMatrixMemory20261001
open Problem18P34AssemblyMatrixGatherSetup20261003
open Problem18P34AssemblyMatrixKernelSetup20261003 (savedBanks savedOutput savedTranspose)
noncomputable section

def loadCost (R m : Nat) (t : Bool) : Nat :=((gram R m t).map (fun p=>p.expression.size+1)).sum+1

def program (R m : Nat) (t : Bool) : Com :=.seq (commandsOf (gram R m t))
  (if t then Problem18P34AssemblyMatrixGramStartTarget20261003.program m
   else Problem18P34AssemblyMatrixGram20261003.program)

theorem fields (R c m e w : Nat) (t : Bool) (σ : Env) :
    let ξ:=state (gram R m t) c e w σ
    let r:=base R c m
    ξ.vars height=c ∧ ξ.vars width=m ∧
    ξ.vars adj=w+(if t then transpose r c m else sourceTranspose r c m)*e ∧
    ξ.vars src=w+(if t then target r c m else source r c m)*e ∧
    ξ.vars dst=w+(if t then targetGram r c m else sourceGram r c m)*e ∧
    ξ.vars work=w+(if t then targetWork r c m else sourceWork r c m)*e ∧
    ξ.vars savedBanks=banks r c m ∧ ξ.vars savedOutput=kernel r c m ∧ ξ.vars savedTranspose=transpose r c m := by
  have hloc (k : Fin 11) : (address R m k).offset+(address R m k).slope*c=
      location (base R c m) c m k :=correct R m c k
  cases t <;>
    simp [state,gram,List.map_cons,List.map_nil,install,vars_setVar,Binding.value,
      hloc,location,Affine.value,height,width,adj,src,dst,work,savedBanks,savedOutput,savedTranspose]

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem load {B S R c m : Nat} (t : Bool) (σ : Env)
    (hs : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars rows=c) (hc0 : 0 < c) (hm0 : 0 < m)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S) :
    let ξ:=state (gram R m t) c F.e (σ.vars ws) σ
    Run B (commandsOf (gram R m t)) σ ξ (loadCost R m t) ∧
      Problem18P34AssemblyMatrixGram20261003.Input F B S c m ξ ∧
      ξ.vars ws=σ.vars ws ∧ ξ.vars canonical.modBase=σ.vars canonical.modBase := by
  dsimp only
  have safe:Safe (gram R m t):=(stages_safe R m t).2.2.1
  have hcS: c ≤ S:=((small_le (base R c m) c m).1).trans hcap
  have hmS:m ≤ S:=((small_le (base R c m) c m).2.1).trans hcap
  have hmmS:m*m ≤ S:=((small_le (base R c m) c m).2.2.1).trans hcap
  have heB:F.e < B:=by have h:=hs.base.modulus_fit;have h':=hs.base.memory_word;omega
  have hr:=Problem18P34AssemblyMatrixAddressLoad20261003.run (gram R m t) σ hc hs.base.degree rfl
    hc0 F.degree_pos (hcS.trans_lt hs.slots_word) heB
    (stage_bounds F σ hs hcap t).2.2.1
    (fun p hp=>⟨(safe p hp).1,(safe p hp).2.1,(safe p hp).2.2.2.2.2⟩)
  let ξ:=state (gram R m t) c F.e (σ.vars ws) σ
  have hwξ:ξ.vars ws=σ.vars ws:=state_scalar _ _ _ _ _ _ (fun p hp=>Ne.symm (safe p hp).2.2.2.2.2)
  have hzξ:ξ.vars canonical.modBase=σ.vars canonical.modBase:=
    state_scalar _ _ _ _ _ _ (fun p hp=>Ne.symm (safe p hp).2.2.2.1)
  have hsξ:=state_slots F (gram R m t) c F.e (σ.vars ws) σ hs safe
  have hvξ:=state_valid F (gram R m t) c F.e (σ.vars ws) σ hv safe
  obtain ⟨hheight,hwidth,hadj,hsrc,hdst,hwork,hbanks,hkernel,htranspose⟩:=fields R c m F.e (σ.vars ws) t σ
  have hcells:F.e*(c*m) < B:=by
    have hcm:c*m ≤ Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m:=by
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source sourceTranspose
      omega
    have hh:=Nat.mul_le_mul_left F.e (hcm.trans hcap)
    have hf:=hs.fit;have hmem:=hs.base.memory_word;nlinarith
  refine ⟨hr,?_,hwξ,hzξ⟩
  cases t
  · exact source_input F ξ hvξ hsξ (hwξ.trans hw) (hzξ.trans hz) hheight hwidth hc0 hm0
      (hcS.trans_lt hs.slots_word) (hmS.trans_lt hs.slots_word) hcells (hmmS.trans_lt hs.slots_word)
      (by simpa only [ξ,Bool.false_eq_true,ite_false,hw] using hadj)
      (by simpa only [ξ,Bool.false_eq_true,ite_false,hw] using hsrc)
      (by simpa only [ξ,Bool.false_eq_true,ite_false,hw] using hdst)
      (by simpa only [ξ,Bool.false_eq_true,ite_false,hw] using hwork) hcap
  · exact target_input F ξ hvξ hsξ (hwξ.trans hw) (hzξ.trans hz) hheight hwidth hc0 hm0
      (hcS.trans_lt hs.slots_word) (hmS.trans_lt hs.slots_word) hcells (hmmS.trans_lt hs.slots_word)
      (by simpa only [ξ,ite_true,hw] using hadj) (by simpa only [ξ,ite_true,hw] using hsrc)
      (by simpa only [ξ,ite_true,hw] using hdst) (by simpa only [ξ,ite_true,hw] using hwork) hcap
theorem slot_separated (w e s lo len : Nat) (h : s+1 ≤ lo ∨ lo+len ≤ s) :
    w+(s+1)*e ≤ w+lo*e ∨ w+lo*e+e*len ≤ w+s*e := by
  rcases h with h|h
  · left;exact Nat.add_le_add_left (Nat.mul_le_mul_right e h) w
  · right;have hh:=Nat.mul_le_mul_right e h;nlinarith

theorem source_run {B S R c m : Nat} (σ : Env)
    (hs : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars rows=c) (hc0 : 0 < c) (hm0 : 0 < m)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S) :
    let r:=base R c m
    ∃τ,Run B (program R m false) σ τ
      (loadCost R m false+Problem18P34AssemblyMatrixGram20261003.cost F.e c m) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      matrix F τ (σ.vars ws+sourceGram r c m*F.e) m m=
        (matrix F σ (σ.vars ws+source r c m*F.e) c m).transpose *
          matrix F σ (σ.vars ws+source r c m*F.e) c m ∧
      matrix F τ (σ.vars ws+sourceTranspose r c m*F.e) m c=
        (matrix F σ (σ.vars ws+source r c m*F.e) c m).transpose ∧
      (∀s < S,(s+1 ≤ sourceTranspose r c m ∨ sourceTranspose r c m+c*m ≤ s) →
        (s+1 ≤ sourceGram r c m ∨ sourceGram r c m+m*m ≤ s) →
        (s+1 ≤ sourceWork r c m ∨ sourceWork r c m+3 ≤ s) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,x∉scalarWrites (program R m false) → τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  dsimp only
  obtain ⟨hl,hI,hws,hmod⟩:=load F false σ hs hv hw hz hc hc0 hm0 hcap
  let ξ:=state (gram R m false) c F.e (σ.vars ws) σ
  obtain ⟨τ,hr,hvalid,hslots,hgram,htrans,hframe,hvars,hlens,hin,hout⟩:=
    Problem18P34AssemblyMatrixGramSlots20261003.run F ξ hI
  obtain ⟨_,_,hadj,hsrc,hdst,hwork,_,_,_⟩:=fields R c m F.e (σ.vars ws) false σ
  simp only [Bool.false_eq_true,ite_false] at hadj hsrc hdst hwork
  have mat:matrix F ξ (ξ.vars src) c m=matrix F σ (σ.vars ws+source (base R c m) c m*F.e) c m:=by
    rw [hsrc];rfl
  rw [hdst,mat] at hgram
  rw [hadj,mat] at htrans
  have rr:Run B (program R m false) σ τ
      (loadCost R m false+Problem18P34AssemblyMatrixGram20261003.cost F.e c m):=hl.seq hr
  refine ⟨τ,rr,hvalid,hslots,hgram,htrans,?_,(run_frame rr).1,(run_frame rr).2.2.1,hin,hout⟩
  intro s hss ha hd ht
  have hh:=hframe s hss
    (by rw [hws,hadj];exact slot_separated _ _ _ _ _ ha)
    (by rw [hws,hdst];exact slot_separated _ _ _ _ _ hd)
    (by rw [hws,hwork];simpa only [Nat.mul_comm] using slot_separated (σ.vars ws) F.e s _ _ ht)
  exact hh.trans (state_val F _ _ _ _ _ (stages_safe R m false).2.2.1 s)

variable [DecidableEq K]

theorem target_run {B S R c m : Nat} (σ : Env)
    (hs : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars rows=c) (hc0 : 0 < c) (hm0 : 0 < m)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S) :
    let r:=base R c m
    ∃τ,Run B (program R m true) σ τ
      (loadCost R m true+Problem18P34AssemblyMatrixGram20261003.cost F.e c m+17+
        (Problem18P34Assembly20261003KernelCost.coefficient c m*
          Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3)) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      (∀j i:Fin m,val F canonical ws τ (kernel r c m+j.val*m+i.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily
          (matrix F σ (σ.vars ws+target r c m*F.e) c m) j i) ∧
      matrix F τ (σ.vars ws+targetGram r c m*F.e) m m=
        (matrix F σ (σ.vars ws+target r c m*F.e) c m).transpose *
          matrix F σ (σ.vars ws+target r c m*F.e) c m ∧
      matrix F τ (σ.vars ws+transpose r c m*F.e) m c=
        (matrix F σ (σ.vars ws+target r c m*F.e) c m).transpose ∧
      (∀s < S,targetWork r c m+3 ≤ s →val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,x∉scalarWrites (program R m true) → τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  dsimp only
  obtain ⟨hl,hI,hws,hmod⟩:=load F true σ hs hv hw hz hc hc0 hm0 hcap
  let ξ:=state (gram R m true) c F.e (σ.vars ws) σ
  let r:=base R c m
  obtain ⟨_,_,hadj,hsrc,hdst,hwork,hbanks,hkernel,htranspose⟩:=fields R c m F.e (σ.vars ws) true σ
  simp only [ite_true] at hadj hsrc hdst hwork
  obtain ⟨hbs,hbo,hov,hvf⟩:=kernel_layout r c m
  have hvg:transpose r c m ≤ targetGram r c m:=by unfold targetGram target;omega
  have hgf:targetGram r c m+m*m ≤ S:=by
    have hh:targetGram r c m+m*m ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m:=by
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source sourceTranspose targetWork
      omega
    exact hh.trans hcap
  obtain ⟨τ,hr,hvalid,hslots,hfamily,hgram,htrans,hframe,hlens,hin,hout⟩:=
    Problem18P34AssemblyMatrixGramStartTarget20261003.run F ξ hI (hws.trans hw) (hmod.trans hz)
      hlen hbanks hkernel htranspose hbs hbo hov (hvf.trans hcap)
      (by rw [hws];exact hadj) (by rw [hws];exact hdst) hvg hgf
  have mat:matrix F ξ (ξ.vars src) c m=matrix F σ (σ.vars ws+target r c m*F.e) c m:=by
    rw [hsrc];rfl
  rw [mat] at hfamily
  rw [hdst,mat] at hgram
  rw [hadj,mat] at htrans
  have rr:Run B (program R m true) σ τ
      (loadCost R m true+Problem18P34AssemblyMatrixGram20261003.cost F.e c m+17+
        (Problem18P34Assembly20261003KernelCost.coefficient c m*
          Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3)):=
    (hl.seq hr).mono (by omega)
  refine ⟨τ,rr,hvalid,hslots,hfamily,hgram,htrans,?_,(run_frame rr).1,(run_frame rr).2.2.1,hin,hout⟩
  intro s hss ht
  have hh:=hframe s hss (by
    rw [hwork,hws]
    have hmul:=Nat.mul_le_mul_right F.e ht
    nlinarith)
  exact hh.trans (state_val F _ _ _ _ _ (stages_safe R m true).2.2.1 s)

open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002

theorem scope_program (R m : Nat) (t : Bool) : Scoped canonical (program R m t) := by
  have hc:∀ps : List Binding,Scoped canonical (commandsOf ps):=by
    intro ps
    induction ps with
    | nil=>simp [commandsOf,commands]
    | cons p ps ih=>simpa only [commandsOf,List.map_cons,commands,scope_seq,scope_assign,true_and] using ih
  cases t <;> simp [program,hc,Problem18P34AssemblyMatrixGramStartTarget20261003.program]

theorem foreign {B R m cost : Nat} {t : Bool} {σ τ : Env}
    (hr : Run B (program R m t) σ τ cost) (arr : String)
    (hm : arr≠canonical.mem) (hs : arr≠canonical.scratch) : τ.arrs arr=σ.arrs arr :=
  caller_array_preserved (scope_program R m t) hr arr hm hs

end
end Mathproof.Problem18P34AssemblyMatrixGramStart20261003
end

-- Module 1449/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGramStartScalars20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
namespace Mathproof.Problem18P34AssemblyMatrixGramStartScalars20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18P34MachineFrontend20261002 Problem18P34MachineFrontendBanks20261002
open Problem18P34AssemblyMatrixAddressLoad20261003

def fixed : List String :=[ws,canonical.modBase,rows,"a","b","c",
  "P34.rank.source","P34.rank.target","P34.fixed.memory.count","P34.Q"]

theorem select_safe (j : Nat) (x : String) (hx : x∈fixed) : x∉scalarWrites (select j) := by
  change x∉scalarWrites (select 0)
  (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem loadStep_safe (j : Nat) (x : String) (hx : x∈fixed) : x∉scalarWrites (loadStep j) := by
  change x∉scalarWrites (loadStep 0)
  (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem step_safe (j : Nat) (x : String) (hx : x∈fixed) : x∉scalarWrites (step j) := by
  change x∉scalarWrites (step 0)
  (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem prepare_safe (m : Nat) (x : String) (hx : x∈fixed) : x∉scalarWrites (prepare m) := by
  induction m with
  | zero=>simp [prepare,scalarWrites]
  | succ m ih=>simpa only [prepare,scalarWrites,Finset.mem_union,not_or] using And.intro ih (loadStep_safe m x hx)

theorem family_safe (m : Nat) (x : String) (hx : x∈fixed) : x∉scalarWrites (family m) := by
  induction m with
  | zero=>simp [family,scalarWrites]
  | succ m ih=>simpa only [family,scalarWrites,Finset.mem_union,not_or] using
      And.intro ih (And.intro (select_safe m x hx) (step_safe m x hx))

theorem reset_safe (x : String) (hx : x∈fixed) :
    x∉scalarWrites Problem18IMPSlotsMemory20261001.program := by (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem kernel_safe (m : Nat) (x : String) (hx : x∈fixed) :
    x∉scalarWrites (Problem18P34AssemblyMatrixKernel20261003.program m) := by
  simp only [Problem18P34AssemblyMatrixKernel20261003.program,
    Problem18P34MachineFrontendBanks20261002.program,scalarWrites,Finset.mem_union,not_or]
  exact ⟨⟨prepare_safe m x hx,family_safe m x hx⟩,reset_safe x hx⟩

theorem gram_safe (x : String) (hx : x∈fixed) :
    x∉scalarWrites Problem18P34AssemblyMatrixGram20261003.program := by (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem kernelSetup_safe (x : String) (hx : x∈fixed) :
    x∉scalarWrites Problem18P34AssemblyMatrixKernelSetup20261003.program := by (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem target_safe (m : Nat) (x : String) (hx : x∈fixed) :
    x∉scalarWrites (Problem18P34AssemblyMatrixGramStartTarget20261003.program m) := by
  simp only [Problem18P34AssemblyMatrixGramStartTarget20261003.program,scalarWrites,Finset.mem_union,not_or]
  exact ⟨gram_safe x hx,kernelSetup_safe x hx,kernel_safe m x hx⟩

theorem load_safe (R m : Nat) (t : Bool) (x : String) (hx : x∈fixed) :
    x∉scalarWrites (commandsOf (gram R m t)) := by
  change x∉scalarWrites (commandsOf (gram 0 0 false))
  (simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem program_safe (R m : Nat) (t : Bool) (x : String) (hx : x∈fixed) :
    x∉scalarWrites (Problem18P34AssemblyMatrixGramStart20261003.program R m t) := by
  cases t <;> simp only [Problem18P34AssemblyMatrixGramStart20261003.program,
    Bool.false_eq_true,ite_false,ite_true,scalarWrites,Finset.mem_union,not_or]
  · exact ⟨load_safe R m false x hx,gram_safe x hx⟩
  · exact ⟨load_safe R m true x hx,target_safe m x hx⟩

theorem preserved {B R m time : Nat} {t : Bool} {σ τ : Env}
    (hr : Run B (Problem18P34AssemblyMatrixGramStart20261003.program R m t) σ τ time) :
    ∀x∈fixed,τ.vars x=σ.vars x := fun x hx=>(run_frame hr).1 x (program_safe R m t x hx)
end Mathproof.Problem18P34AssemblyMatrixGramStartScalars20261003
end

-- Module 1450/1686: Mathproof.Meta.Problem18P34AssemblyMatrixStageContext20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixStageContext20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixContext20261003 Problem18P34AssemblyMatrixGramSetup20261003

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
theorem gram {B S R m a b c time : Nat} {o : Order} {t : Bool} {A G : RectTensor a b c K}
    {σ τ : Env} (h : Context F S B a b c o A G σ)
    (hr : Run B (Problem18P34AssemblyMatrixGramStart20261003.program R m t) σ τ time)
    (hs : Slots F canonical ws S B τ) : Context F S B a b c o A G τ := by
  apply transport F h hr hs
  · intro x hx
    apply Problem18P34AssemblyMatrixGramStartScalars20261003.preserved hr x
    simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  · exact Problem18P34AssemblyMatrixGramStart20261003.foreign hr memory (by decide) (by decide)

end Mathproof.Problem18P34AssemblyMatrixStageContext20261003
end

-- Module 1451/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPreservation20261003
section
namespace Mathproof.Problem18P34AssemblyMatrixPreservation20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18ClaudeIMPLoad20261001

theorem index_lt {m c : Nat} (i : Fin c) (j : Fin m) : i.val*m+j.val < c*m := by
  have hi:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  have hj:=j.isLt
  nlinarith

theorem old_before_source (r c m : Nat) : kernel r c m+m*m ≤ sourceTranspose r c m ∧
    targetGram r c m+m*m ≤ sourceTranspose r c m := by
  unfold sourceTranspose targetWork targetGram target transpose
  omega

theorem low_before_source (r c m : Nat) : r ≤ sourceTranspose r c m := by
  unfold sourceTranspose targetWork targetGram target transpose kernel
  omega

theorem low_before_kernel (r c m : Nat) : r ≤ kernel r c m := by unfold kernel;omega

theorem compression_lower {R c m : Nat} (h : inStart m m ≤ R) :
    max (inStart m c) (inStart m m) ≤ base R c m := by unfold base;omega

theorem source_before_compact (r c m : Nat) : source r c m+c*m ≤
    Problem18P34AssemblyMatrixLayout20261003.capacity r c m := by
  unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram
  omega

theorem saved_slots {R c m S : Nat}
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S)
    (i j : Fin m) :
    kernel (base R c m) c m+i.val*m+j.val < S ∧
    targetGram (base R c m) c m+i.val*m+j.val < S ∧
    sourceGram (base R c m) c m+i.val*m+j.val < S := by
  have hij:=index_lt i j
  have h:=old_before_source (base R c m) c m
  unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source at hcap
  constructor
  · omega
  constructor
  · omega
  · unfold sourceGram source;omega

end Mathproof.Problem18P34AssemblyMatrixPreservation20261003
end

-- Module 1452/1686: Mathproof.Meta.Problem18P34AssemblyMatrixTargetPrepare20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixTargetPrepare20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixGatherStart20261003.program R (u*v) o true)
  (.seq (Problem18P34AssemblyMatrixCompressStart20261003.program R (u*v+1) true)
    (Problem18P34AssemblyMatrixGramStart20261003.program R (u*v+1) true))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume : Nat) :=
  (135+(210*(volume*F.e+1)+(Problem18P34AssemblyMatrixAugment20261003.rowCost F (u*v)+8)*n+10))+
  ((18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
    Problem18P34AssemblyMatrixCompress20261003.cost F (u*v) n)+
   (Problem18P34AssemblyMatrixGramStart20261003.loadCost R (u*v+1) true+
    Problem18P34AssemblyMatrixGram20261003.cost F.e n (u*v+1)+17+
    (Problem18P34Assembly20261003KernelCost.coefficient n (u*v+1)*
      Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3)))

/-- The complete target-side preprocessing trace: tensor gathering, exact rank,
full kernel-family materialization, and Gram computation with retained tensor input. -/
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1+1)
      ((shape o a b c).1*(shape o a b c).2.1+1)) (5+((shape o a b c).1*(shape o a b c).2.1+1)^2) ≤ R) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1+1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c)) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o G) ∧
      (∀i j:Fin m,val F canonical ws τ (kernel r n m+i.val*m+j.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily (augmented (tensorEquiv o G)) i j) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+targetGram r n m*F.e) m m=
        (augmented (tensorEquiv o G)).transpose*augmented (tensorEquiv o G) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+transpose r n m*F.e) m n=
        (augmented (tensorEquiv o G)).transpose ∧
      (∀x∈["P34.rank.source","P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) := by
  dsimp only
  let u:=(shape o a b c).1
  let v:=(shape o a b c).2.1
  let n:=(shape o a b c).2.2
  let m:=u*v+1
  let r:=base R n m
  have hn0:0 < n:=by cases o <;> simp [n,shape] <;> assumption
  have hcap':compact R n m ≤ S:=by change compact R n m+a*b*c ≤ S at hcap;omega
  have hres:inStart m m ≤ R:=by change max (inStart m m) (5+m^2) ≤ R at hreserve;omega
  obtain ⟨σ1,h1,c1,mat1,_,vars1⟩:=Problem18P34AssemblyMatrixGatherContext20261003.run F true h hv ha hb hc hn hcap
  obtain ⟨σ2,h2,c2,v2,_,rank2,_,frame2,vars2⟩:=Problem18P34AssemblyMatrixCompressContext20261003.run F true c1
    hn0 hcap' hreserve mat1
  have wseq:σ2.vars ws=σ1.vars ws:=c2.workspace.trans c1.workspace.symm
  have targetMat : Problem18IMPMatrixMemory20261001.matrix F σ2 (σ2.vars ws+target r n m*F.e) n m=
      augmented (tensorEquiv o G) := by
    have hm:Problem18IMPMatrixMemory20261001.matrix F σ2 (σ1.vars ws+target r n m*F.e) n m=
        Problem18IMPMatrixMemory20261001.matrix F σ1 (σ1.vars ws+target r n m*F.e) n m:=by
      apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr_slots F σ1 σ2 ws wseq
      intro i j
      apply frame2
      · have hi:=index_lt i j
        have hf:=Problem18P34AssemblyMatrixGatherStart20261003.destination_fit R n m true
        change target r n m+n*m ≤ compact R n m at hf
        omega
      · change max (inStart m n) (inStart m m) ≤ _
        have hh:=compression_lower (c:=n) hres
        change max (inStart m n) (inStart m m) ≤ r at hh
        have hl:r ≤ target r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 3
        omega
    rw [wseq,hm]
    exact mat1
  obtain ⟨τ,h3,v3,s3,kernel3,gram3,trans3,_,vars3,_,_,_⟩:=Problem18P34AssemblyMatrixGramStart20261003.target_run F σ2
    c2.slots v2 c2.workspace c2.modulus c2.rows hn0 (by dsimp [m];omega) c2.length hcap'
  have c3:Context F S B a b c o A G τ:=Problem18P34AssemblyMatrixStageContext20261003.gram F c2 h3 s3
  rw [targetMat] at kernel3 gram3 trans3
  have wseq3:τ.vars ws=σ2.vars ws:=c3.workspace.trans c2.workspace.symm
  refine ⟨τ,h1.seq (h2.seq h3),c3,v3,?_,kernel3,?_,?_,?_⟩
  · have hv:=Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 "P34.rank.target"
      (by simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])
    exact hv.trans rank2
  · rw [wseq3];exact gram3
  · rw [wseq3];exact trans3
  · intro x hx
    have hg:=Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])
    have hc':σ2.vars x=σ1.vars x:=vars2 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixCompressStart20261003.Stable,
          Problem18P34AssemblyMatrixCompressStart20261003.saved,
          Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide)
    have hf':σ1.vars x=σ.vars x:=vars1 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixGatherStart20261003.Stable,
          Problem18P34AssemblyMatrixAddressLoad20261003.gather,
          Problem18P34AssemblyMatrixAugmentLoop20261003.Stable,
          Problem18P34AssemblyMatrixGatherHeader20261003.keys] <;> decide)
    exact hg.trans (hc'.trans hf')
end
end Mathproof.Problem18P34AssemblyMatrixTargetPrepare20261003
end

-- Module 1453/1686: Mathproof.Meta.Problem18P34AssemblyMatrixSourcePrepare20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixSourcePrepare20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixGatherStart20261003.program R (u*v) o false)
  (.seq (Problem18P34AssemblyMatrixCompressStart20261003.program R (u*v+1) false)
    (Problem18P34AssemblyMatrixGramStart20261003.program R (u*v+1) false))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume : Nat) :=
  (135+(210*(volume*F.e+1)+(Problem18P34AssemblyMatrixAugment20261003.rowCost F (u*v)+8)*n+10))+
  ((18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
    Problem18P34AssemblyMatrixCompress20261003.cost F (u*v) n)+
   (Problem18P34AssemblyMatrixGramStart20261003.loadCost R (u*v+1) false+
    Problem18P34AssemblyMatrixGram20261003.cost F.e n (u*v+1)))

theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1+1)
      ((shape o a b c).1*(shape o a b c).2.1+1)) (5+((shape o a b c).1*(shape o a b c).2.1+1)^2) ≤ R) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1+1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c)) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o A) ∧
      (∀i j:Fin m,val F canonical ws τ (5+i.val*m+j.val)=padded (augmented (tensorEquiv o A)) i j) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+sourceGram r n m*F.e) m m=
        (augmented (tensorEquiv o A)).transpose*augmented (tensorEquiv o A) ∧
      val F canonical ws τ 0=0 ∧
      (∀s < S,r ≤ s → s < sourceTranspose r n m → val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x∈["P34.rank.target","P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) := by
  dsimp only
  let u:=(shape o a b c).1
  let v:=(shape o a b c).2.1
  let n:=(shape o a b c).2.2
  let m:=u*v+1
  let r:=base R n m
  have hn0:0 < n:=by cases o <;> simp [n,shape] <;> assumption
  have hcap':compact R n m ≤ S:=by change compact R n m+a*b*c ≤ S at hcap;omega
  have hres:inStart m m ≤ R:=by change max (inStart m m) (5+m^2) ≤ R at hreserve;omega
  have hlow:5+m*m ≤ r:=by
    change max (inStart m m) (5+m^2) ≤ R at hreserve
    rw [pow_two] at hreserve
    have hh:(5+m*m) ≤ R:=(le_max_right _ _).trans hreserve
    dsimp [r,base];omega
  obtain ⟨σ1,h1,c1,mat1,frame1,vars1⟩:=Problem18P34AssemblyMatrixGatherContext20261003.run F false h hv ha hb hc hn hcap
  obtain ⟨σ2,h2,c2,v2,pad2,rank2,zero2,frame2,vars2⟩:=Problem18P34AssemblyMatrixCompressContext20261003.run F false c1
    hn0 hcap' hreserve mat1
  have wseq:σ2.vars ws=σ1.vars ws:=c2.workspace.trans c1.workspace.symm
  have sourceMat : Problem18IMPMatrixMemory20261001.matrix F σ2 (σ2.vars ws+source r n m*F.e) n m=
      augmented (tensorEquiv o A) := by
    have hm:Problem18IMPMatrixMemory20261001.matrix F σ2 (σ1.vars ws+source r n m*F.e) n m=
        Problem18IMPMatrixMemory20261001.matrix F σ1 (σ1.vars ws+source r n m*F.e) n m:=by
      apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr_slots F σ1 σ2 ws wseq
      intro i j
      apply frame2
      · have hi:=index_lt i j
        have hf:=source_before_compact r n m
        change Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S at hcap'
        omega
      · change max (inStart m n) (inStart m m) ≤ _
        have hh:=compression_lower (c:=n) hres
        change max (inStart m n) (inStart m m) ≤ r at hh
        have hl:r ≤ source r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 7
        omega
    rw [wseq,hm]
    exact mat1
  obtain ⟨τ,h3,v3,s3,gram3,trans3,frame3,vars3,_,_,_⟩:=Problem18P34AssemblyMatrixGramStart20261003.source_run F σ2
    c2.slots v2 c2.workspace c2.modulus c2.rows hn0 (by dsimp [m];omega) hcap'
  have c3:Context F S B a b c o A G τ:=Problem18P34AssemblyMatrixStageContext20261003.gram F c2 h3 s3
  rw [sourceMat] at gram3
  have wseq3:τ.vars ws=σ2.vars ws:=c3.workspace.trans c2.workspace.symm
  have lowframe (s : Nat) (hs : s < sourceTranspose r n m) (hsS : s < S) :
      val F canonical ws τ s=val F canonical ws σ2 s:=by
    apply frame3 s hsS
    · change s+1 ≤ sourceTranspose r n m ∨ _
      exact Or.inl (by omega)
    · left;change s+1 ≤ sourceGram r n m
      unfold sourceGram source;omega
    · left;change s+1 ≤ sourceWork r n m
      unfold sourceWork sourceGram source;omega
  refine ⟨τ,h1.seq (h2.seq h3),c3,v3,?_,?_,?_,?_,?_,?_⟩
  · exact (Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 "P34.rank.source"
      (by simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])).trans rank2
  · intro i j
    have hi:=index_lt i j
    change i.val*m+j.val < m*m at hi
    have hl:=low_before_source r n m
    have hs:5+i.val*m+j.val < sourceTranspose r n m:=by omega
    have hsS:5+i.val*m+j.val < S:=by
      change Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S at hcap'
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source at hcap';omega
    exact (lowframe _ hs hsS).trans (pad2 i j)
  · rw [wseq3];exact gram3
  · have hl:=low_before_source r n m
    have hs:0 < sourceTranspose r n m:=by omega
    have hsS:0 < S:=by have hh:=s3.slots_word;have hh':=hcap';unfold compact Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork at hh';omega
    exact (lowframe 0 hs hsS).trans zero2
  · intro s hs hrs hbefore
    change r ≤ s at hrs
    change s < sourceTranspose r n m at hbefore
    apply (lowframe s hbefore hs).trans
    apply (frame2 s hs ?_).trans
    · apply frame1 s hs
      · left
        change s < compact R n m
        change s < Problem18P34AssemblyMatrixLayout20261003.capacity r n m
        unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source
        omega
      · left
        change s < source r n m
        unfold source;omega
    · exact (compression_lower (c:=n) hres).trans hrs
  · intro x hx
    have hg:=Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])
    have hc':σ2.vars x=σ1.vars x:=vars2 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixCompressStart20261003.Stable,
          Problem18P34AssemblyMatrixCompressStart20261003.saved,
          Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide)
    have hf':σ1.vars x=σ.vars x:=vars1 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixGatherStart20261003.Stable,
          Problem18P34AssemblyMatrixAddressLoad20261003.gather,
          Problem18P34AssemblyMatrixAugmentLoop20261003.Stable,
          Problem18P34AssemblyMatrixGatherHeader20261003.keys] <;> decide)
    exact hg.trans (hc'.trans hf')
end
end Mathproof.Problem18P34AssemblyMatrixSourcePrepare20261003
end

-- Module 1454/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPairPrepare20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixPairPrepare20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixTargetPrepare20261003.program R u v o)
    (Problem18P34AssemblyMatrixSourcePrepare20261003.program R u v o)

def block (r c m : Nat) (t : Fin 4) : Nat := match t.val with
  | 0=>5
  | 1=>kernel r c m
  | 2=>sourceGram r c m
  | _=>targetGram r c m

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume : Nat) :=
  Problem18P34AssemblyMatrixTargetPrepare20261003.cost F R u v n volume+
  Problem18P34AssemblyMatrixSourcePrepare20261003.cost F R u v n volume

/-- Executed complete matrix-parameter producer from the two actual tensor buffers.
The four output blocks are precisely the integer-template parameter ABI. -/
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1+1)
      ((shape o a b c).1*(shape o a b c).2.1+1)) (5+((shape o a b c).1*(shape o a b c).2.1+1)^2) ≤ R) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1+1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c)) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o A) ∧
      τ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o G) ∧
      (∀t:Fin 4,∀i j:Fin m,val F canonical ws τ (block r n m t+i.val*m+j.val)=
        Problem18P34Frontend20261003OrdinaryTemplates.data (tensorEquiv o A) (tensorEquiv o G) (t,i,j)) ∧
      val F canonical ws τ 0=0 ∧
      (∀x∈["P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) := by
  dsimp only
  let n:=(shape o a b c).2.2
  let m:=(shape o a b c).1*(shape o a b c).2.1+1
  let r:=base R n m
  have hcap':Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S:=by
    change compact R n m+a*b*c ≤ S at hcap
    change compact R n m ≤ S
    omega
  obtain ⟨ξ,ht,c1,v1,rank1,kern1,gram1,trans1,vars1⟩:=
    Problem18P34AssemblyMatrixTargetPrepare20261003.run F h hv ha hb hc hn hcap hreserve
  obtain ⟨τ,hs,c2,v2,rank2,pad2,gram2,zero2,frame2,vars2⟩:=
    Problem18P34AssemblyMatrixSourcePrepare20261003.run F c1 v1 ha hb hc hn hcap hreserve
  refine ⟨τ,ht.seq hs,c2,v2,rank2,(vars2 _ (by simp)).trans rank1,?_,zero2,?_⟩
  · intro t i j
    have hi:=index_lt i j
    change i.val*m+j.val < m*m at hi
    obtain ⟨hks,hgs,hss⟩:=saved_slots hcap' i j
    have ho:=old_before_source r n m
    have hk:r ≤ kernel r n m:=low_before_kernel r n m
    have hg:r ≤ targetGram r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 4
    fin_cases t
    · exact (pad2 i j).trans (block0 (tensorEquiv o A) (tensorEquiv o G) i j).symm
    · change val F canonical ws τ (kernel r n m+i.val*m+j.val)=_
      exact ((frame2 _ hks (by change r ≤ kernel r n m+i.val*m+j.val;omega) (by change kernel r n m+i.val*m+j.val < sourceTranspose r n m;omega)).trans (kern1 i j)).trans
        (block1 (tensorEquiv o A) (tensorEquiv o G) i j).symm
    · change val F canonical ws τ (sourceGram r n m+i.val*m+j.val)=_
      exact ((Problem18P34AssemblyMatrixMemory20261003.matrix_slot F τ ws i j).symm.trans
        (congrFun (congrFun gram2 i) j)).trans (block2 (tensorEquiv o A) (tensorEquiv o G) i j).symm
    · change val F canonical ws τ (targetGram r n m+i.val*m+j.val)=_
      exact ((frame2 _ hgs (by change r ≤ targetGram r n m+i.val*m+j.val;omega) (by change targetGram r n m+i.val*m+j.val < sourceTranspose r n m;omega)).trans
        ((Problem18P34AssemblyMatrixMemory20261003.matrix_slot F ξ ws i j).symm.trans
          (congrFun (congrFun gram1 i) j))).trans (block3 (tensorEquiv o A) (tensorEquiv o G) i j).symm
  · intro x hx
    exact (vars2 x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢;tauto)).trans
      (vars1 x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢;tauto))
end
end Mathproof.Problem18P34AssemblyMatrixPairPrepare20261003
end

-- Module 1455/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPackStart20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace Mathproof.Problem18P34AssemblyMatrixPackStart20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixGramSetup20261003
open Problem18P34AssemblyMatrixAddressLoad20261003 Problem18P34AssemblyMatrixAddressState20261003
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressBounds20261003
open Problem18P34AssemblyMatrixGatherSetup20261003 Problem18P34AssemblyMatrixContext20261003
open Problem18TensorSorting20261001

def cost (R m : Nat) := ((pack R m).map (fun p=>p.expression.size+1)).sum+1

theorem fields (R c m e w : Nat) (σ : Env) :
    let τ:=state (pack R m) c e w σ
    let r:=Problem18P34AssemblyMatrixReserve20261003.base R c m
    τ.vars Problem18P34AssemblyMatrixAugment20261003.q.N=m*m ∧
    τ.vars "P34.pack.source"=5 ∧
    τ.vars "P34.pack.kernel"=Problem18P34AssemblyMatrixLayout20261003.kernel r c m ∧
    τ.vars "P34.pack.sourceGram"=Problem18P34AssemblyMatrixLayout20261003.sourceGram r c m ∧
    τ.vars "P34.pack.targetGram"=Problem18P34AssemblyMatrixLayout20261003.targetGram r c m := by
  have hl (k:Fin 11):(address R m k).offset+(address R m k).slope*c=
      location (Problem18P34AssemblyMatrixReserve20261003.base R c m) c m k:=correct R m c k
  simp [state,pack,install,List.map_cons,List.map_nil,vars_setVar,Binding.value,Affine.value,hl,
    location,Problem18P34AssemblyMatrixAugment20261003.q,Problem18ConcreteSolverNames20261002.names]

def fixed : List String := [ws,canonical.modBase,rows,"a","b","c","P34.rank.source","P34.rank.target",
  "P34.fixed.memory.count","P34.Q"]

theorem fixed_scalar (R c m e w : Nat) (σ : Env) (x : String) (hx:x∈fixed) :
    (state (pack R m) c e w σ).vars x=σ.vars x := by
  apply state_scalar
  intro p hp
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [pack,Problem18P34AssemblyMatrixAugment20261003.q,ws,rows,canonical,
    Problem18ConcreteSolverNames20261002.names] at hp ⊢
  all_goals rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem run {B S R m a b c : Nat} {σ : Env} {o:Order} {A G:RectTensor a b c K}
    (h:Context F S B a b c o A G σ) (hv:ValidMemory F B σ)
    (hn:0 < (shape o a b c).2.2)
    (hcap:Problem18P34AssemblyMatrixLayout20261003.capacity
      (Problem18P34AssemblyMatrixReserve20261003.base R (shape o a b c).2.2 m) (shape o a b c).2.2 m ≤ S) :
    let τ:=state (pack R m) (shape o a b c).2.2 F.e (σ.vars ws) σ
    Run B (commandsOf (pack R m)) σ τ (cost R m) ∧
    Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
    (∀s,val F canonical ws τ s=val F canonical ws σ s) ∧
    (∀x∈fixed,τ.vars x=σ.vars x) ∧
    (∀arr,τ.arrs arr=σ.arrs arr) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  dsimp only
  let n:=(shape o a b c).2.2
  have hf:Safe (pack R m):=(stages_safe R m false).2.2.2
  have hnB:n < B:=((small_le (Problem18P34AssemblyMatrixReserve20261003.base R n m) n m).1.trans hcap).trans_lt h.slots.slots_word
  have heB:F.e < B:=by have hh:=h.slots.base.memory_word;rw [h.length] at hh;omega
  have hr:=Problem18P34AssemblyMatrixAddressLoad20261003.run (pack R m) σ h.rows h.slots.base.degree rfl
    hn F.degree_pos hnB heB ((stage_bounds F σ h.slots hcap false).2.2.2)
    (fun p hp=>⟨(hf p hp).1,(hf p hp).2.1,(hf p hp).2.2.2.2.2⟩)
  have hs:=state_slots F (pack R m) n F.e (σ.vars ws) σ h.slots hf
  have ha:=state_arrays (pack R m) n F.e (σ.vars ws) σ
  refine ⟨hr,?_,state_valid F _ _ _ _ _ hv hf,?_,fixed_scalar R n m F.e (σ.vars ws) σ,fun _=>congrFun ha.1 _,ha.2⟩
  · apply transport F h hr hs
    · intro x hx;apply fixed_scalar;simp only [Problem18P34AssemblyMatrixContext20261003.frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [fixed]
    · exact congrFun ha.1 _
  · exact state_val F _ _ _ _ _ hf
end Mathproof.Problem18P34AssemblyMatrixPackStart20261003
end

-- Module 1456/1686: Mathproof.Meta.Problem18P34AssemblyMatrixIO20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Mathproof.Problem18P34AssemblyMatrixIO20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18P34Machine20261002IO
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
noncomputable section
local instance noReadDec (c : Com) : Decidable (noRead c) := by
  induction c <;> dsimp [noRead] <;> infer_instance
local instance noWriteDec (c : Com) : Decidable (c.NoWrite) := by
  induction c <;> dsimp [Com.NoWrite] <;> infer_instance

@[simp] theorem io_compress {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K) (d : Nat) :
    TapeSafe canonical (Problem18P34Frontend20261003Compress.program F d) := by
  simp [Problem18P34Frontend20261003Compress.program,
    Problem18ClaudeIMPCompress20261001.compressCom,Problem18ClaudeIMPCompress20261001.candBody,
    Problem18ClaudeIMPLoad20261001.loadChosen,Problem18ClaudeIMPLoad20261001.loadBody,
    Problem18ConcreteFixedDataLoader20261002.program,Problem18ConcreteFixedDataLoader20261002.setupFill,
    Problem18ConcreteFixedDataLoader20261002.setupGather,
    Problem18ClaudeIMPBankLoad20261001.fillCom,Problem18ClaudeIMPBankLoad20261001.fillBody,
    Problem18ClaudeIMPChosenPrefix20261002.chosenCom,Problem18ClaudeIMPChosenPrefix20261002.chosenBody,
    field_tapeSafe]

@[simp] theorem io_compressAny (m : Nat) :
    TapeSafe canonical (Problem18P34AssemblyMatrixCompressAny20261003.program m) := by
  simp [Problem18P34AssemblyMatrixCompressAny20261003.program,
    Problem18P34AssemblyMatrixCompress20261003.program,field_tapeSafe]

@[simp] theorem io_gram : TapeSafe canonical Problem18P34AssemblyMatrixGram20261003.program := by
  unfold TapeSafe
  decide

@[simp] theorem io_loadStep (j : Nat) :
    TapeSafe canonical (Problem18P34MachineFrontendBanks20261002.loadStep j) := by
  simp [Problem18P34MachineFrontendBanks20261002.loadStep,
    Problem18P34MachineFrontend20261002.select,
    Problem18ClaudeIMPBankLoad20261001.loadCom,
    Problem18ClaudeIMPBankLoad20261001.fillCom,Problem18ClaudeIMPBankLoad20261001.fillBody,
    Problem18ClaudeIMPBankLoad20261001.rowLoop,Problem18ClaudeIMPBankLoad20261001.rowBody,
    field_tapeSafe]

@[simp] theorem io_prepare (m : Nat) :
    TapeSafe canonical (Problem18P34MachineFrontendBanks20261002.prepare m) := by
  induction m with
  | zero=>simp [Problem18P34MachineFrontendBanks20261002.prepare]
  | succ m ih=>simp [Problem18P34MachineFrontendBanks20261002.prepare,ih]

@[simp] theorem io_step (j : Nat) :
    TapeSafe canonical (Problem18P34MachineFrontend20261002.step j) := by
  simp [Problem18P34MachineFrontend20261002.step,Problem18P34MachineFrontend20261002.materialize,
    Problem18IMPIntertwinerTrialBank20261001.program,
    Problem18IMPIntertwinerController20261001.trialProgram,
    Problem18IMPConcreteElimination20261001.reduceProgram,
    Problem18IMPSpanMembership20261001.zeroProgram,field_tapeSafe,(field_tapeSafe _).add]

@[simp] theorem io_family (m : Nat) :
    TapeSafe canonical (Problem18P34MachineFrontend20261002.family m) := by
  induction m with
  | zero=>simp [Problem18P34MachineFrontend20261002.family]
  | succ m ih=>simp [Problem18P34MachineFrontend20261002.family,
      Problem18P34MachineFrontend20261002.select,ih]

@[simp] theorem io_kernel (m : Nat) :
    TapeSafe canonical (Problem18P34AssemblyMatrixKernel20261003.program m) := by
  simp [Problem18P34AssemblyMatrixKernel20261003.program,
    Problem18P34MachineFrontendBanks20261002.program,Problem18IMPSlotsMemory20261001.program]

@[simp] theorem io_kernelSetup : TapeSafe canonical Problem18P34AssemblyMatrixKernelSetup20261003.program := by
  unfold TapeSafe
  decide

@[simp] theorem io_commands (ps : List (String × Expr)) :
    TapeSafe canonical (Problem18P34AssemblyMatrixGatherSetup20261003.commands ps) := by
  induction ps with
  | nil=>simp [Problem18P34AssemblyMatrixGatherSetup20261003.commands]
  | cons p ps ih=>simp [Problem18P34AssemblyMatrixGatherSetup20261003.commands,ih]

@[simp] theorem io_commandsOf (ps : List Problem18P34AssemblyMatrixAddressLoad20261003.Binding) :
    TapeSafe canonical (Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf ps) :=by
  simp [Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf]

@[simp] theorem io_gather (R w : Nat) (o : Problem18TensorSorting20261001.Order) (t : Bool) :
    TapeSafe canonical (Problem18P34AssemblyMatrixGatherStart20261003.program R w o t) := by
  simp [Problem18P34AssemblyMatrixGatherStart20261003.program,
    Problem18P34AssemblyMatrixGatherReady20261003.program,
    Problem18P34AssemblyMatrixGatherAugment20261003.program,
    Problem18P34AssemblyMatrixMarker20261003.program,
    Problem18P34AssemblyMatrixAugmentLoop20261003.program,
    Problem18P34AssemblyMatrixAugmentLoop20261003.body,
    Problem18P34AssemblyMatrixAugment20261003.row,field_tapeSafe]
  unfold TapeSafe
  decide

@[simp] theorem io_compressStart (R m : Nat) (t : Bool) :
    TapeSafe canonical (Problem18P34AssemblyMatrixCompressStart20261003.program R m t) :=by
  simp [Problem18P34AssemblyMatrixCompressStart20261003.program,
    Problem18IMPSlotsMemory20261001.program]

@[simp] theorem io_gramStart (R m : Nat) (t : Bool) :
    TapeSafe canonical (Problem18P34AssemblyMatrixGramStart20261003.program R m t) :=by
  cases t <;> simp [Problem18P34AssemblyMatrixGramStart20261003.program,
    Problem18P34AssemblyMatrixGramStartTarget20261003.program]

 theorem pair_noWrite (R a b : Nat) (o : Problem18TensorSorting20261001.Order) :
    (Problem18P34AssemblyMatrixPairPrepare20261003.program R a b o).NoWrite := by
  have h:TapeSafe canonical (Problem18P34AssemblyMatrixPairPrepare20261003.program R a b o):=by
    simp [Problem18P34AssemblyMatrixPairPrepare20261003.program,
      Problem18P34AssemblyMatrixTargetPrepare20261003.program,
      Problem18P34AssemblyMatrixSourcePrepare20261003.program]
  exact h.2

end
end Mathproof.Problem18P34AssemblyMatrixIO20261003
end

-- Module 1458/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPacked20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixPacked20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixPack20261003
open Problem18P34Frontend20261003OrdinaryTemplates Problem18P34Frontend20261003Packed
open Problem18P34Frontend20261003Solve Problem18RecursiveMemoryWords20261002
noncomputable section

def pointers : List String :=
  ["P34.pack.source","P34.pack.kernel","P34.pack.sourceGram","P34.pack.targetGram"]
def pointer (t : Fin 4) : String :=pointers[t]
def program (a b : Nat) : Com :=
  Problem18P34AssemblyMatrixPack20261003.program ((a*b+1)*(a*b+1))
    (Problem18P34Frontend20261003Layout.params (templates a b)) pointers

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem run {B S M a b c : Nat} (A G : Matrix (Fin c) (Fin a × Fin b) K) (σ : Env)
    (h : Storage F (a*a+b*b) (Problem18P34Frontend20261003Dense.degree (templates a b)) S B M σ)
    (hN : σ.vars q.N=(a*b+1)*(a*b+1))
    (hx : 0 < Problem18P34Frontend20261003Layout.params (templates a b))
    (hfit : Problem18P34Frontend20261003Layout.params (templates a b)+4*((a*b+1)*(a*b+1)) ≤ S)
    (hp : ∀t:Fin 4,σ.vars (pointer t) < B ∧ σ.vars (pointer t)+(a*b+1)*(a*b+1) ≤ S)
    (hsep : ∀t:Fin 4,σ.vars (pointer t)+(a*b+1)*(a*b+1) ≤
        Problem18P34Frontend20261003Layout.params (templates a b) ∨
      Problem18P34Frontend20261003Layout.params (templates a b)+4*((a*b+1)*(a*b+1)) ≤ σ.vars (pointer t))
    (hdata : ∀t:Fin 4,∀i j:Fin (a*b+1),
      val F canonical q.WS σ (σ.vars (pointer t)+i.val*(a*b+1)+j.val)=data A G (t,i,j)) :
    ∃τ,Run B (program a b) σ τ (4*stepCost F ((a*b+1)*(a*b+1))+1) ∧
      Storage F (a*a+b*b) (Problem18P34Frontend20261003Dense.degree (templates a b)) S B M τ ∧
      (∀i,val F canonical q.WS τ (Problem18P34Frontend20261003Layout.params (templates a b)+i.val)=Problem18P34Frontend20261003Packed.values A G i) ∧
      (∀r,r∉regNames canonical → r≠q.j → τ.vars r=σ.vars r) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=h.slots.slots_word
  have hregs:∀r∈pointers,r∉regNames canonical ∧ r≠q.j:=by
    intro r hr;simp only [pointers,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> constructor <;> decide
  have hptr (r : String) (hr : r∈pointers) : ∃t:Fin 4,pointer t=r:=by
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hr
    exact ⟨⟨i,by simpa [pointers] using hi⟩,he⟩
  obtain ⟨τ,hr,hS,hpacked,hframe,hv,ha,hi,ho⟩:=Problem18P34AssemblyMatrixPack20261003.run F (x:=Problem18P34Frontend20261003Layout.params (templates a b)) pointers σ
    h.slots hN (by omega) (by simpa [pointers] using hfit) hregs
    (fun r hr=>by obtain ⟨t,rfl⟩:=hptr r hr;exact hp t)
    (fun r hr=>by obtain ⟨t,rfl⟩:=hptr r hr;simpa [pointers] using hsep t)
  have hlen (arr : String):(τ.arrs arr).length=(σ.arrs arr).length:=(run_frame hr).2.2.1 arr
  have hstorage:Storage F (a*a+b*b) (Problem18P34Frontend20261003Dense.degree (templates a b)) S B M τ:=by
    refine ⟨hS,?_,?_,?_,?_,run_words hr canonical.mem h.words,h.reserve,h.wordBound,?_,?_,?_,?_,?_,h.seven,h.cardBound,?_⟩
    · rw [hframe 0 (by omega) (Or.inl hx)];exact h.zero
    · rw [hv _ (by dsimp [Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config];decide) (by dsimp [Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config];decide)];exact h.count
    · rw [hlen];exact h.memoryLength
    · rw [hv _ (by decide) (by decide)];exact h.cardinal
    · rw [hlen];exact h.memory
    · rw [hlen];exact h.layout
    · rw [hlen];exact h.rawMemory
    · rw [hlen];exact h.rawLayout
    · rw [hlen];exact h.stage
    · simpa [Env.InpBounded,hi] using h.tape
  refine ⟨τ,by simpa [program,pointers] using hr,hstorage,?_,hv,hi,ho⟩
  intro z
  obtain ⟨⟨t,i,j⟩,rfl⟩:=(paramEquiv a b).surjective z
  rw [address,values_at]
  have hij:i.val*(a*b+1)+j.val < (a*b+1)*(a*b+1):=by
    have hh:=Nat.mul_le_mul_right (a*b+1) (Nat.succ_le_of_lt i.isLt)
    have hj:=j.isLt;nlinarith
  have hh:=hpacked t (i.val*(a*b+1)+j.val) hij
  have he:val F canonical q.WS σ (σ.vars pointers[t]+(i.val*(a*b+1)+j.val))=data A G (t,i,j):=by
    simpa only [pointer,Nat.add_assoc] using hdata t i j
  exact (by simpa only [Nat.add_assoc] using hh.trans he)

end
end Mathproof.Problem18P34AssemblyMatrixPacked20261003
end

-- Module 1459/1686: Mathproof.Meta.Problem18P34AssemblyMatrixSolve20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixSolve20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixPack20261003
open Problem18P34AssemblyMatrixPacked20261003 Problem18P34Frontend20261003Solve
open Problem18P34Frontend20261003Packed Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Ordinary
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c : Nat}

def program (F : FieldPresentation K) (a b : Nat) : Com :=
  .seq (Problem18P34AssemblyMatrixPacked20261003.program a b)
    (Problem18P34Frontend20261003Ordinary.program F a b)

/-- The concrete final producer segment: four saved matrix blocks are copied
into the fixed parameter ABI, then the native rank test and full solver execute. -/
theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (A T : Matrix (Fin c) (Fin a×Fin b) K)
    (S B M : Nat) (σ : Env)
    (h : Storage F (a*a+b*b) (degree (templates a b)) S B M σ)
    (hN : σ.vars q.N=(a*b+1)*(a*b+1))
    (hnpos : 0 < a*a+b*b) (hspace : space (templates a b) ≤ S) (hconst : constant (templates a b) ≤ B)
    (hd : degree (templates a b) < B) (hn : a*a+b*b < B)
    (hth : Problem18P34Control20261002Certificate.threshold (a*a+b*b) (degree (templates a b)) < B)
    (hbox : Problem18ComponentParameters20261001.boxSize (a*a+b*b) (degree (templates a b))+1 < B)
    (hpow : (Problem18P34Control20261002Certificate.threshold (a*a+b*b) (degree (templates a b)))^(a*a+b*b) < B)
    (hp : ∀t:Fin 4,σ.vars (pointer t) < B ∧ σ.vars (pointer t)+(a*b+1)*(a*b+1) ≤ S)
    (hsep : ∀t:Fin 4,σ.vars (pointer t)+(a*b+1)*(a*b+1) ≤ params (templates a b) ∨
      params (templates a b)+4*((a*b+1)*(a*b+1)) ≤ σ.vars (pointer t))
    (hdata : ∀t:Fin 4,∀i j:Fin (a*b+1),
      val F canonical q.WS σ (σ.vars (pointer t)+i.val*(a*b+1)+j.val)=
        Problem18P34Frontend20261003OrdinaryTemplates.data A T (t,i,j))
    (hsource : σ.vars sourceRank=Problem18P34Frontend20261003Rank.ordinary A)
    (htarget : σ.vars targetRank=Problem18P34Frontend20261003Rank.ordinary T)
    (hsB : σ.vars sourceRank < B) (htB : σ.vars targetRank < B) (hout : σ.out=[]) :
    ∃τ,Run B (program F a b) σ τ
      (4*stepCost F ((a*b+1)*(a*b+1))+1+Problem18P34Frontend20261003Ordinary.cost F a b M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18OrthogonalAssembly.RectOrthogonalEquivalent A T))) := by
  obtain ⟨ξ,hr,hξ,hpacked,hv,hi,ho⟩:=Problem18P34AssemblyMatrixPacked20261003.run F A T σ h hN
    (by unfold params;omega)
    (by unfold space scratch at hspace;omega) hp hsep hdata
  obtain ⟨τ,ht,hanswer⟩:=Problem18P34Frontend20261003Ordinary.run L F A T S B M ξ hξ
    hnpos hspace hconst hd hn hth hbox hpow hpacked
    ((hv _ (by decide) (by decide)).trans hsource)
    ((hv _ (by decide) (by decide)).trans htarget)
    (by rw [hv _ (by decide) (by decide)];exact hsB)
    (by rw [hv _ (by decide) (by decide)];exact htB) (ho.trans hout)
  exact ⟨τ,hr.seq ht,hanswer⟩

end
end Mathproof.Problem18P34AssemblyMatrixSolve20261003
end

-- Module 1460/1686: Mathproof.Meta.Problem18P34AssemblyMatrixOrdinary20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Mathproof.Problem18P34AssemblyMatrixOrdinary20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
open Problem18P34Frontend20261003Packed Problem18P34Frontend20261003Dense
open Problem18P34Frontend20261003Layout Problem18P34Frontend20261003Solve
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def program (R a b : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixPairPrepare20261003.program R a b o)
  (.seq (Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf
    (Problem18P34AssemblyMatrixAddressLoad20261003.pack R (a*b+1)))
    (Problem18P34AssemblyMatrixSolve20261003.program F a b))

def cost (R a b c volume M : Nat) :=
  Problem18P34AssemblyMatrixPairPrepare20261003.cost F R a b c volume+
  (Problem18P34AssemblyMatrixPackStart20261003.cost R (a*b+1)+
    (4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b+1)*(a*b+1))+1+
      Problem18P34Frontend20261003Ordinary.cost F a b M))

/-- Complete actual ordinary tensor algorithm from the decoded query context:
all matrix preprocessing, parameter construction, rank dispatch, native solver,
and answer emission execute in this single fixed-format program. -/
theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    {B S R M a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hnative : 2*(a*b*c*F.e)<B)
    (hstorage : Storage F ((shape o a b c).1^2+(shape o a b c).2.1^2)
      (degree (templates (shape o a b c).1 (shape o a b c).2.1)) S B M σ)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1+1)+a*b*c ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1+1)
      ((shape o a b c).1*(shape o a b c).2.1+1)) (5+((shape o a b c).1*(shape o a b c).2.1+1)^2) ≤ R)
    (hlow : 5+((shape o a b c).1*(shape o a b c).2.1+1)^2 ≤ params (templates (shape o a b c).1 (shape o a b c).2.1))
    (hR : space (templates (shape o a b c).1 (shape o a b c).2.1) ≤ R)
    (hspace : space (templates (shape o a b c).1 (shape o a b c).2.1) ≤ S)
    (hconst : constant (templates (shape o a b c).1 (shape o a b c).2.1) ≤ B)
    (hd : degree (templates (shape o a b c).1 (shape o a b c).2.1)<B)
    (hvars : (shape o a b c).1^2+(shape o a b c).2.1^2<B)
    (hth : Problem18P34Control20261002Certificate.threshold
      ((shape o a b c).1^2+(shape o a b c).2.1^2) (degree (templates (shape o a b c).1 (shape o a b c).2.1))<B)
    (hbox : Problem18ComponentParameters20261001.boxSize
      ((shape o a b c).1^2+(shape o a b c).2.1^2) (degree (templates (shape o a b c).1 (shape o a b c).2.1))+1<B)
    (hpow : (Problem18P34Control20261002Certificate.threshold
      ((shape o a b c).1^2+(shape o a b c).2.1^2) (degree (templates (shape o a b c).1 (shape o a b c).2.1)))^
      ((shape o a b c).1^2+(shape o a b c).2.1^2)<B)
    (hout : σ.out=[]) :
    ∃τ,Run B (program F R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 (shape o a b c).2.2 (a*b*c) M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (RectOrthogonalEquivalent (tensorEquiv o A) (tensorEquiv o G)))) := by
  let u:=(shape o a b c).1
  let v:=(shape o a b c).2.1
  let n:=(shape o a b c).2.2
  let m:=u*v+1
  let r:=base R n m
  have hn0:0<n:=by cases o <;> simp [n,shape] <;> assumption
  have hu:0<u:=by cases o <;> simp [u,shape] <;> assumption
  have hcap':Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S:=by
    change compact R n m+a*b*c ≤ S at hcap
    change compact R n m ≤ S;omega
  have hlowR:5+m*m ≤ R:=by change max _ (5+m^2) ≤ R at hreserve;rw [pow_two] at hreserve;omega
  obtain ⟨ξ,hp,cp,vp,ranks,rankt,data,zero,vars⟩:=Problem18P34AssemblyMatrixPairPrepare20261003.run F
    h hv ha hb hc hnative hcap hreserve
  obtain ⟨hl,cl,vl,values,lvars,arrays,hin,houtl⟩:=Problem18P34AssemblyMatrixPackStart20261003.run F cp vp hn0 hcap'
  let ζ:=Problem18P34AssemblyMatrixAddressLoad20261003.state
    (Problem18P34AssemblyMatrixAddressLoad20261003.pack R m) n F.e (ξ.vars ws) ξ
  obtain ⟨hN,hp0,hp1,hp2,hp3⟩:=Problem18P34AssemblyMatrixPackStart20261003.fields R n m F.e (ξ.vars ws) ξ
  have ptr (t:Fin 4) : ζ.vars (Problem18P34AssemblyMatrixPacked20261003.pointer t)=
      Problem18P34AssemblyMatrixPairPrepare20261003.block r n m t:=by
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
  have hzstorage:Storage F (u*u+v*v) (degree (templates u v)) S B M ζ:=by
    apply Problem18P34Subfield20261003StorageOrdinary.run_storage F
      (by simpa only [pow_two] using hstorage) (hp.seq hl) cl.slots hz hcount hcard
  have hsr:ζ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o A):=
    (lvars _ (by simp [Problem18P34AssemblyMatrixPackStart20261003.fixed])).trans ranks
  have htr:ζ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o G):=
    (lvars _ (by simp [Problem18P34AssemblyMatrixPackStart20261003.fixed])).trans rankt
  have hsrB:ζ.vars "P34.rank.source"<B:=by
    rw [hsr]
    have hle:=Problem18P34Input20261002Compression.compressed_length (augmented (tensorEquiv o A))
    change Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o A) ≤  m at hle
    have hm: m ≤ S:=((Problem18P34AssemblyMatrixAddressBounds20261003.small_le r n m).2.1).trans hcap'
    exact hle.trans_lt (hm.trans_lt cl.slots.slots_word)
  have htrB:ζ.vars "P34.rank.target"<B:=by
    rw [htr]
    have hle:=Problem18P34Input20261002Compression.compressed_length (augmented (tensorEquiv o G))
    change Problem18P34Frontend20261003Rank.ordinary (tensorEquiv o G) ≤  m at hle
    have hm: m ≤ S:=((Problem18P34AssemblyMatrixAddressBounds20261003.small_le r n m).2.1).trans hcap'
    exact hle.trans_lt (hm.trans_lt cl.slots.slots_word)
  obtain ⟨τ,hr,answer⟩:=Problem18P34AssemblyMatrixSolve20261003.run L F (tensorEquiv o A) (tensorEquiv o G)
    S B M ζ hzstorage hN (by dsimp [u] at hu;change 0<u*u+v*v;have huu:0<u*u:=Nat.mul_pos hu hu;omega)
    hspace hconst hd (by simpa only [pow_two] using hvars) (by simpa only [pow_two] using hth)
    (by simpa only [pow_two] using hbox) (by simpa only [pow_two] using hpow)
    (fun t=>⟨by have ht:=hbks t;exact (Nat.le_add_right _ _).trans_lt (ht.trans_lt cl.slots.slots_word),hbks t⟩)
    (by
      intro t;rw [ptr]
      have hR':params (templates u v)+4*(m*m) ≤ R:=by
        change space (templates u v) ≤ R at hR
        unfold space scratch at hR
        change params (templates u v)+4*(m*m)+1+depth (templates u v)+1 ≤ R at hR
        omega
      have hb:r ≤ kernel r n m:=low_before_kernel r n m
      have hs:r ≤ sourceGram r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 8
      have ht:r ≤ targetGram r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 4
      have hRr:R ≤ r:=by dsimp [r,base];omega
      fin_cases t
      · left;change 5+m*m ≤ params (templates u v)
        simpa only [pow_two] using hlow
      · right;change params (templates u v)+4*(m*m) ≤ kernel r n m;omega
      · right;change params (templates u v)+4*(m*m) ≤ sourceGram r n m;omega
      · right;change params (templates u v)+4*(m*m) ≤ targetGram r n m;omega)
    (by intro t i j;rw [ptr];exact (values _).trans (data t i j)) hsr htr hsrB htrB
    (houtl.trans (((run_frame hp).2.2.2.2 (Problem18P34AssemblyMatrixIO20261003.pair_noWrite R u v o)).trans hout))
  exact ⟨τ,hp.seq (hl.seq hr),answer⟩
end
end Mathproof.Problem18P34AssemblyMatrixOrdinary20261003
end

-- Module 1461/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPackBounds20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Mathproof.Problem18P34AssemblyMatrixPackBounds20261003
open Problem18P34Frontend20261003Layout Problem18P34Frontend20261003Packed
open Problem18ComponentParameters20261001 Problem18P34Frontend20261003Dense

theorem length (a b : Nat) : (a*b+1)^2 ≤ (templates a b).length := by
  simp [templates,Problem18P34Frontend20261003OrdinaryTemplates.templates,List.length_flatMap,pow_two]
  omega

theorem low_separated (a b : Nat) : 5+(a*b+1)^2 ≤ params (templates a b) := by
  have hl:=length a b
  have hp:0 < boxSize (a*a+b*b) (degree (templates a b)):=by simp [boxSize,Problem18DenseMonomialEnumeration20260930.boundedExponents_length]
  have hm:=Nat.le_mul_of_pos_right (templates a b).length hp
  unfold params Problem18ClaudeIMPLoad20261001.inStart Problem18ClaudeIMPPivot20261001.rowStart
  omega
end Mathproof.Problem18P34AssemblyMatrixPackBounds20261003
end

-- Module 1462/1686: Mathproof.Meta.Problem18P34Subfield20261003Ordinary
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003Ordinary
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34Subfield20261003Machine Problem18P34Subfield20261003Profiles
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003Packed
noncomputable section
attribute [local instance] Classical.propDecidable

def profile {cutoff a b c : Nat} (o : Order)
    (ha:(shape o a b c).1 ≤ cutoff) (hb:(shape o a b c).2.1 ≤ cutoff) : Profile cutoff :=
  (false,⟨(shape o a b c).1,by omega⟩,⟨(shape o a b c).2.1,by omega⟩)

theorem run {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) (o : Order)
    (ha:(shape o x.a x.b x.c).1 ≤ cutoff) (hb:(shape o x.a x.b x.c).2.1 ≤ cutoff)
    (hu:x.unitary=false) :
    let i:=profile o ha hb
    let F:=x.fieldData.presentation
    let u:=(shape o x.a x.b x.c).1
    let v:=(shape o x.a x.b x.c).2.1
    let n:=(shape o x.a x.b x.c).2.2
    let M:=Problem18P34Machine20261002Resources.memory F (slots x)
    ∃τ,Run (bound x)
      (.seq (Problem18P34Subfield20261003Context.program o)
        (Problem18P34AssemblyMatrixOrdinary20261003.program F (base i) u v o))
      (prepared x) τ (5+Problem18P34AssemblyMatrixOrdinary20261003.cost F (base i) u v n (x.a*x.b*x.c) M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (Problem18P34Machine20261002.answer x) := by
  classical
  dsimp only
  let K:=x.fieldData.carrier
  let F:=x.fieldData.presentation
  let i:=profile o ha hb
  let u:=(shape o x.a x.b x.c).1
  let v:=(shape o x.a x.b x.c).2.1
  let n:=(shape o x.a x.b x.c).2.2
  let R:=base i
  let M:=Problem18P34Machine20261002Resources.memory F (slots x)
  letI : Problem18P34Subfield20261003Semantics.SolverSize K:=⟨x.q⟩
  letI : Problem18P34Subfield20261003Descent.SolverBase K:=⟨⊤⟩
  have hq:x.q=Fintype.card K:=by simpa [validSize,hu,K] using x.valid
  have hg:=Problem18P34Subfield20261003QueryResources.guards (A:=x.a) (B:=x.b) (C:=x.c) F i
  simp only [layoutSpace,layoutConstant,oldSlots,oldWords,subSlots,subWords,smallSlots,smallWords,
    threshold,box,Problem18P34Subfield20261003Profiles.n,Problem18P34Assembly20261003Profiles.variableCount,d,mode,a,b,profile,i,
    Bool.false_eq_true,↓reduceIte] at hg
  obtain ⟨hspace,hconst,hslot,hword,_,_,_,_,hvars,hdegree,hth,hbox,hpow,_⟩:=hg
  have hstorage:= (Problem18P34Subfield20261003QueryResources.query_storage F i x.unitary x.q
    x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl).2.1
  have hstor0:Problem18P34Frontend20261003Solve.Storage F (u*u+v*v) (degree (templates u v))
      (slots x) (bound x) M (prepared x):=Problem18P34Subfield20261003StorageOrdinary.convertStorage F
        hstorage hq hslot hword
  obtain ⟨σ,hs,hctx,hvalid,hvals,hsc,hin,hout⟩:=Problem18P34Subfield20261003Context.run x o
  have hSpos:0 < slots x:=Nat.mul_pos (positive cutoff) (pow_pos (by omega) 2)
  have hstor:Problem18P34Frontend20261003Solve.Storage F (u*u+v*v) (degree (templates u v))
      (slots x) (bound x) M σ:=by
    apply Problem18P34Subfield20261003StorageOrdinary.run_storage F hstor0 hs hctx.slots
    · exact (hvals 0 hSpos).trans hstor0.zero
    · exact hsc _ (by simp [Problem18RecursiveBankRebuild20261002.config,Problem18ConcreteFixedNames20261002.config,
        Problem18P34AssemblyMatrixAddressLoad20261003.rows])
    · exact hsc _ (by decide)
  have hlast:n ≤ x.a+x.b+x.c:=by cases o <;> simp [n,shape] <;> omega
  have hcap:=matrix_capacity i x.a x.b x.c n hlast
  have hvol:n*(u*v)=x.a*x.b*x.c:=by
    have hh:=shape_product o x.a x.b x.c
    change u*v*n=x.a*x.b*x.c at hh
    simpa only [Nat.mul_comm] using hh
  have hcapacity:Problem18P34AssemblyMatrixGatherStart20261003.compact R n (u*v+1)+x.a*x.b*x.c ≤ slots x:=by
    change Problem18P34AssemblyMatrixGatherStart20261003.compact R n (u*v+1)+n*(u*v)+coordinateSlots i ≤ slots x at hcap
    rw [hvol] at hcap;omega
  have hreserve:max (Problem18ClaudeIMPLoad20261001.inStart (u*v+1) (u*v+1)) (5+(u*v+1)^2) ≤ R:=by
    dsimp only [R,base,columns,width,a,b,i,profile,u,v]
    omega
  have hR:space (templates u v) ≤ R:=by
    dsimp only [R,base,layoutSpace,mode,a,b,i,profile,u,v]
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  have hdata:=Problem18P34Subfield20261003Context.prepared_data x
  have hnative:2*(x.a*x.b*x.c*F.e) < bound x:=hdata.2.1.trans_lt hdata.2.2.1
  have hout0:(prepared x).out=[]:=by
    exact (Problem18P34Subfield20261003QueryResources.query_storage F i x.unitary x.q
      x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl).2.2.2.2
  obtain ⟨τ,ht,hans⟩:=Problem18P34AssemblyMatrixOrdinary20261003.run F (AlgebraicClosure K) hctx hvalid
    x.positiveA x.positiveB x.positiveC hnative (by simpa only [pow_two] using hstor)
    hcapacity hreserve (Problem18P34AssemblyMatrixPackBounds20261003.low_separated u v)
    hR hspace hconst.le hdegree (by simpa only [pow_two,bound,slots,F] using hvars)
    (by simpa only [pow_two] using (show Problem18P34Control20261002Certificate.threshold (u*u+v*v) (degree (templates u v)) < bound x from Nat.lt_of_succ_lt hth))
    (by simpa only [pow_two,bound,slots,F] using hbox)
    (by simpa only [pow_two,bound,slots,F] using hpow) (hout.trans hout0)
  refine ⟨τ,hs.seq ht,?_⟩
  rw [hans]
  have heq:equivalent false x.q x.source x.target ↔
      RectOrthogonalEquivalent (tensorEquiv o x.source) (tensorEquiv o x.target):=
    (tensorEquiv_equivalent o false x.q x.source x.target).trans
      (equivalent_orthogonal x.q (tensorEquiv o x.source) (tensorEquiv o x.target))
  simp only [Problem18P34Machine20261002.answer,hu,propext heq]
end
end Mathproof.Problem18P34Subfield20261003Ordinary
end

-- Module 1464/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGramStartCost20261003
section
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace Mathproof.Problem18P34AssemblyMatrixGramStartCost20261003
open Problem18P34AssemblyMatrixGramStart20261003
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001

theorem kernel_linear (c m : Nat) :
    Problem18P34Assembly20261003KernelCost.coefficient c m ≤
      Problem18P34Assembly20261003KernelCost.coefficient 1 m*(c+1) := by
  unfold Problem18P34Assembly20261003KernelCost.coefficient Problem18ClaudeIMPPivot20261001.rowStart
  ring_nf
  omega

def coefficient (R m : Nat) : Nat := loadCost R m false+loadCost R m true+
  Problem18P34AssemblyMatrixCost20261003.gramCoefficient m+
  Problem18P34Assembly20261003KernelCost.coefficient 1 m+20

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem source (R c m : Nat) :
    loadCost R m false+Problem18P34AssemblyMatrixGram20261003.cost F.e c m ≤
      coefficient R m*(c+1)*macroBudget F := by
  have hg:=Problem18P34AssemblyMatrixCost20261003.gram F c m
  have hm:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have hh:1 ≤ (c+1)*macroBudget F:=by nlinarith
  have hl:=Nat.mul_le_mul_left (loadCost R m false) hh
  unfold coefficient
  nlinarith [Nat.zero_le ((loadCost R m true+Problem18P34Assembly20261003KernelCost.coefficient 1 m+20)*(c+1)*macroBudget F)]

theorem target (R c m : Nat) :
    loadCost R m true+Problem18P34AssemblyMatrixGram20261003.cost F.e c m+17+
      (Problem18P34Assembly20261003KernelCost.coefficient c m*macroBudget F+3) ≤
      coefficient R m*(c+1)*macroBudget F := by
  have hg:=Problem18P34AssemblyMatrixCost20261003.gram F c m
  have hm:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have hh:1 ≤ (c+1)*macroBudget F:=by nlinarith
  have hl:=Nat.mul_le_mul_left (loadCost R m true) hh
  have hk:=Nat.mul_le_mul_right (macroBudget F) (kernel_linear c m)
  unfold coefficient
  nlinarith [Nat.zero_le (loadCost R m false*(c+1)*macroBudget F)]
end Mathproof.Problem18P34AssemblyMatrixGramStartCost20261003
end

-- Module 1465/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPrepareCost20261003
section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Mathproof.Problem18P34AssemblyMatrixPrepareCost20261003
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18P34AssemblyMatrixCost20261003 Problem18P34Machine20261002Resources

def coefficient (R w : Nat) : Nat :=
  415+260*w+48+14+38*Problem18ComponentParameters20261001.boxSize 1 w+
  Problem18P34Frontend20261003Compress.coefficient w+
  Problem18P34AssemblyMatrixGramStartCost20261003.coefficient R (w+1)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem gather (w n : Nat) :
    135+(210*(w*n*F.e+1)+(Problem18P34AssemblyMatrixAugment20261003.rowCost F w+8)*n+10) ≤
      (415+260*w)*(n+1)*macroBudget F := by
  have hm:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have he:F.e ≤ macroBudget F:=by unfold macroBudget;omega
  have hv:=Nat.mul_le_mul_left (w*n) he
  have ha:=augmentation F w n
  nlinarith [Nat.zero_le ((210+210*w)*macroBudget F)]

theorem compressed (w n : Nat) :
    18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
      Problem18P34AssemblyMatrixCompress20261003.cost F w n ≤
      (48+14+38*Problem18ComponentParameters20261001.boxSize 1 w+
        Problem18P34Frontend20261003Compress.coefficient w)*(n+1)*macroBudget F := by
  have hm:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have he:F.e ≤ macroBudget F:=by unfold macroBudget;omega
  have hc:=compression F w n
  simp only [Problem18ClaudeIMPConst20261001.constCost,Lax13Proofs.Imp.Expr.size]
  nlinarith [Nat.zero_le (48*n*macroBudget F)]

theorem target (R u v n : Nat) :
    Problem18P34AssemblyMatrixTargetPrepare20261003.cost F R u v n (u*v*n) ≤
      coefficient R (u*v)*(n+1)*macroBudget F := by
  have h1:=gather F (u*v) n
  have h2:=compressed F (u*v) n
  have h3:=Problem18P34AssemblyMatrixGramStartCost20261003.target F R n (u*v+1)
  unfold Problem18P34AssemblyMatrixTargetPrepare20261003.cost coefficient
  nlinarith only [h1,h2,h3]

theorem source (R u v n : Nat) :
    Problem18P34AssemblyMatrixSourcePrepare20261003.cost F R u v n (u*v*n) ≤
      coefficient R (u*v)*(n+1)*macroBudget F := by
  have h1:=gather F (u*v) n
  have h2:=compressed F (u*v) n
  have h3:=Problem18P34AssemblyMatrixGramStartCost20261003.source F R n (u*v+1)
  unfold Problem18P34AssemblyMatrixSourcePrepare20261003.cost coefficient
  nlinarith only [h1,h2,h3]

theorem pair (R u v n : Nat) :
    Problem18P34AssemblyMatrixPairPrepare20261003.cost F R u v n (u*v*n) ≤
      (2*coefficient R (u*v))*(n+1)*macroBudget F := by
  have h1:=source F R u v n
  have h2:=target F R u v n
  unfold Problem18P34AssemblyMatrixPairPrepare20261003.cost
  nlinarith only [h1,h2]

def ordinaryCoefficient (R u v : Nat) : Nat :=
  (2*coefficient R (u*v)+4*(6+38*((u*v+1)*(u*v+1)))+1)*2012001+
  Problem18P34AssemblyMatrixPackStart20261003.cost R (u*v+1)+
  Problem18P34Frontend20261003OrdinaryCost.coefficient u v+5

theorem ordinary (R u v n S : Nat) (hn:n+1 ≤ S+2012004) :
    5+Problem18P34AssemblyMatrixOrdinary20261003.cost F R u v n (u*v*n) (memory F S) ≤
      ordinaryCoefficient R u v*(S+2012004)*(bits (K:=K))^5 := by
  let D:=(S+2012004)*(bits (K:=K))^5
  have ht:1 ≤ bits (K:=K):=(field_bounds F).1
  have hp:(bits (K:=K))^4 ≤ (bits (K:=K))^5:=Nat.pow_le_pow_right ht (by omega)
  have hd:1 ≤ D:=by have hh:=one_le_pow₀ ht (n:=5);dsimp [D];nlinarith
  have hmacro:(n+1)*macroBudget F ≤ 2012001*D:=by
    have hh:=Nat.mul_le_mul hn (macro_bound F)
    have hh':=(Nat.mul_le_mul_left (2012001*(S+2012004)) hp)
    dsimp [D];nlinarith only [hh,hh']
  have hm:macroBudget F ≤ 2012001*D:=by nlinarith [Nat.zero_le (n*macroBudget F)]
  have hpair:Problem18P34AssemblyMatrixPairPrepare20261003.cost F R u v n (u*v*n) ≤
      (2*coefficient R (u*v))*2012001*D:=
    (pair F R u v n).trans (by nlinarith [Nat.mul_le_mul_left (2*coefficient R (u*v)) hmacro])
  have hpack:4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((u*v+1)*(u*v+1))+1 ≤
      (4*(6+38*((u*v+1)*(u*v+1)))+1)*2012001*D:=
    (packing F ((u*v+1)*(u*v+1)) 4).trans (by
      nlinarith [Nat.mul_le_mul_left (4*(6+38*((u*v+1)*(u*v+1)))+1) hm])
  have hsolve:=Problem18P34Frontend20261003OrdinaryCost.bound F u v S
  have hsetup:=Nat.mul_le_mul_left (Problem18P34AssemblyMatrixPackStart20261003.cost R (u*v+1)) hd
  unfold Problem18P34AssemblyMatrixOrdinary20261003.cost ordinaryCoefficient
  dsimp only [D] at hpair hpack hsetup hd
  nlinarith only [hpair,hpack,hsolve,hsetup,hd]
end Mathproof.Problem18P34AssemblyMatrixPrepareCost20261003
end

-- Module 1466/1686: Mathproof.Meta.Problem18P34AssemblyOrdinaryDispatch20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyOrdinaryDispatch20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
noncomputable section
def anchor_m1465 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def profile (cutoff a b : Nat) : Problem18P34Subfield20261003Profiles.Profile cutoff :=
  (false,⟨a%(cutoff+1),Nat.mod_lt _ (by omega)⟩,⟨b%(cutoff+1),Nat.mod_lt _ (by omega)⟩)

def reserve (cutoff a b : Nat) :=Problem18P34Subfield20261003Profiles.base (profile cutoff a b)

def leaf (cutoff : Nat) (o : Order) (a b : Nat) : Com :=
  .seq (Problem18P34Subfield20261003Context.program o)
    (Problem18P34AssemblyMatrixOrdinary20261003.program anchor_m1465 (reserve cutoff a b) a b o)

def program (cutoff : Nat) : Com :=Problem18P34Assembly20261003Dispatch.program cutoff (leaf cutoff)

variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Field J] [Fintype J] [DecidableEq J]
theorem field_uniform (F : FieldPresentation K) (G : FieldPresentation J) (R a b : Nat) (o : Order) :
    Problem18P34AssemblyMatrixOrdinary20261003.program F R a b o=
      Problem18P34AssemblyMatrixOrdinary20261003.program G R a b o :=by
  simp only [Problem18P34AssemblyMatrixOrdinary20261003.program,
    Problem18P34AssemblyMatrixSolve20261003.program,
    Problem18P34Subfield20261003QueryResources.ordinary_uniform F G]

theorem leaf_uniform (F : FieldPresentation K) (cutoff a b : Nat) (o : Order) :
    leaf cutoff o a b=.seq (Problem18P34Subfield20261003Context.program o)
      (Problem18P34AssemblyMatrixOrdinary20261003.program F (reserve cutoff a b) a b o) :=by
  unfold leaf
  rw [field_uniform anchor_m1465 F]

/-- Every branch of the finite dispatcher is literal code; the field-dependent
presentation changes only the interpreted data, never the program syntax. -/
theorem dispatch_run (F : FieldPresentation K) {B cutoff a b c t : Nat} {σ τ : Env}
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c)
    (haB : a<B) (hbB : b<B) (hcB : c<B) (hmed : median a b c<cutoff) (hC : cutoff<B)
    (hr : Run B (.seq (Problem18P34Subfield20261003Context.program (sortOrder a b c))
      (Problem18P34AssemblyMatrixOrdinary20261003.program F
        (reserve cutoff (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1)
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1 (sortOrder a b c))) σ τ t) :
    Run B (program cutoff) σ τ (t+8*cutoff+12) :=by
  apply Problem18P34Assembly20261003Dispatch.run (leaf cutoff) ha hb hc haB hbB hcB hmed hC
  rw [leaf_uniform F]
  exact hr
end
end Mathproof.Problem18P34AssemblyOrdinaryDispatch20261003
end

-- Module 1467/1686: Mathproof.Meta.Problem18P34Subfield20261003OrdinaryMachine
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mathproof.Problem18P34Subfield20261003OrdinaryMachine
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
open Problem18P34Subfield20261003Machine Problem18P34Subfield20261003Profiles
open Problem18P34Machine20261002Resources
noncomputable section

def coefficient (cutoff : Nat) : Nat :=8*cutoff+13+
  Finset.univ.sup (fun i:Profile cutoff=>
    Problem18P34AssemblyMatrixPrepareCost20261003.ordinaryCoefficient (base i) (a i) (b i))

def polynomial (cutoff : Nat) : Polynomial Nat :=
  Problem18P34Assembly20261003QueryBounds.timePolynomial (coefficient cutoff)
    (Problem18P34Subfield20261003QueryResources.slotPolynomial cutoff)

theorem cutoff_bound (cutoff : Nat) : cutoff ≤ Problem18P34Subfield20261003Profiles.coefficient cutoff := by
  have hh:=Problem18P34Subfield20261003QueryResources.volume_coefficient cutoff
  by_cases h:cutoff=0
  · omega
  · have h1:1 ≤ cutoff:=by omega
    have hs:=Nat.mul_le_mul_left cutoff h1
    nlinarith

theorem run {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) (hu:x.unitary=false) :
    ∃τ,Run (bound x) (Problem18P34AssemblyOrdinaryDispatch20261003.program cutoff) (prepared x) τ
      ((polynomial cutoff).eval (Lax51.BinaryWordEncoding.bitSize (Problem18P34Machine20261002.words x))) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (Problem18P34Machine20261002.answer x) := by
  classical
  let o:=sortOrder x.a x.b x.c
  let u:=(shape o x.a x.b x.c).1
  let v:=(shape o x.a x.b x.c).2.1
  let n:=(shape o x.a x.b x.c).2.2
  have hv:v < cutoff:=by simpa only [v,o,sorted_middle_median] using x.bounded
  have huv:u ≤ v:=(sorted_shape x.a x.b x.c).1
  have hu':u < cutoff:=lt_of_le_of_lt huv hv
  let i:=Problem18P34Subfield20261003Ordinary.profile o hu'.le hv.le
  have hip:Problem18P34AssemblyOrdinaryDispatch20261003.profile cutoff u v=i:=by
    dsimp only [Problem18P34AssemblyOrdinaryDispatch20261003.profile,i,Problem18P34Subfield20261003Ordinary.profile]
    refine Prod.ext rfl ?_
    apply Prod.ext <;> apply Fin.ext
    · exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨τ,hr,ho⟩:=Problem18P34Subfield20261003Ordinary.run x o hu'.le hv.le hu
  have hw:=Problem18P34Subfield20261003Context.prepared_fields x
  have haB:x.a < bound x:=by simpa only [shape] using Problem18P34Subfield20261003Context.row_bound x Order.bca
  have hbB:x.b < bound x:=by simpa only [shape] using Problem18P34Subfield20261003Context.row_bound x Order.acb
  have hcB:x.c < bound x:=by simpa only [shape] using Problem18P34Subfield20261003Context.row_bound x Order.abc
  have hSB:(slots x) < bound x:=(Problem18P34Subfield20261003Context.prepared_slots x).slots_word
  have hCB:cutoff < bound x:=((cutoff_bound cutoff).trans (constant_le_capacity cutoff x.a x.b x.c)).trans_lt hSB
  have hreserve:Problem18P34AssemblyOrdinaryDispatch20261003.reserve cutoff u v=base i:=congrArg base hip
  have hcode:
      (Com.seq (Problem18P34Subfield20261003Context.program o)
        (Problem18P34AssemblyMatrixOrdinary20261003.program x.fieldData.presentation
          (Problem18P34AssemblyOrdinaryDispatch20261003.reserve cutoff u v) u v o))=
      (Com.seq (Problem18P34Subfield20261003Context.program o)
        (Problem18P34AssemblyMatrixOrdinary20261003.program x.fieldData.presentation (base i) u v o)):=by rw [hreserve]
  have hr':=Problem18P34AssemblyOrdinaryDispatch20261003.dispatch_run x.fieldData.presentation
    (t:=5+Problem18P34AssemblyMatrixOrdinary20261003.cost x.fieldData.presentation (base i) u v n
      (x.a*x.b*x.c) (memory x.fieldData.presentation (slots x)))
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
  have htime:=Problem18P34AssemblyMatrixPrepareCost20261003.ordinary x.fieldData.presentation
    (base i) u v n (slots x) (by omega)
  have hvol:u*v*n=x.a*x.b*x.c:=shape_product o x.a x.b x.c
  rw [hvol] at htime
  have hco:Problem18P34AssemblyMatrixPrepareCost20261003.ordinaryCoefficient (base i) u v+8*cutoff+12 ≤ coefficient cutoff:=by
    have hh:=Finset.le_sup (f:=fun j:Profile cutoff=>
      Problem18P34AssemblyMatrixPrepareCost20261003.ordinaryCoefficient (base j) (a j) (b j)) (Finset.mem_univ i)
    change Problem18P34AssemblyMatrixPrepareCost20261003.ordinaryCoefficient (base i) u v ≤ _ at hh
    unfold coefficient;omega
  have ht:1 ≤ (bits (K:=x.fieldData.carrier)):=(field_bounds x.fieldData.presentation).1
  have hd:1 ≤ (slots x+2012004)*(bits (K:=x.fieldData.carrier))^5:=by
    exact Nat.mul_pos (by omega) (pow_pos (by omega) 5)
  have hadd:=Nat.mul_le_mul_left (8*cutoff+12) hd
  have hmul:=Nat.mul_le_mul_right ((slots x+2012004)*(bits (K:=x.fieldData.carrier))^5) hco
  have htotal:5+Problem18P34AssemblyMatrixOrdinary20261003.cost x.fieldData.presentation
      (base i) u v n (x.a*x.b*x.c) (memory x.fieldData.presentation (slots x))+8*cutoff+12 ≤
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
end Mathproof.Problem18P34Subfield20261003OrdinaryMachine
end

-- Module 1469/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitGatherStart20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixUnitGatherStart20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressLoad20261003
open Problem18P34AssemblyMatrixAddressState20261003 Problem18P34AssemblyMatrixAddressBounds20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixGramSetup20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination destination_fit)
open Problem18P34AssemblyMatrixGatherHeader20261003 (savedDest keys)
noncomputable section

def bindings (R m : Nat) (t : Bool) : List Binding :=
  [⟨savedDest,address R m (if t then 3 else 7),true⟩]
def program (R m : Nat) (o : Order) (t : Bool) : Com :=
  .seq (commandsOf (bindings R m t)) (Problem18P34AssemblyMatrixUnitGatherReady20261003.program o t)
def Stable (x : String) := x≠savedDest ∧ x∉keys ∧ x≠index

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem run {B S R a b c : Nat} (σ : Env) (o : Order) (t : Bool)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K)
    (hva : σ.vars "a"=a) (hvb : σ.vars "b"=b) (hvc : σ.vars "c"=c)
    (hrows : σ.vars Problem18P34AssemblyMatrixAddressLoad20261003.rows=(shape o a b c).2.2)
    (hws : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hn : 2*(a*b*c*F.e)<B) (hS : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hfit : (if t then a*b*c*F.e else 0)+a*b*c*F.e ≤ (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length<B)
    (hsourceValues : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<F.p)
    (hmem : ∀x<a*b*c*F.e,(σ.arrs memory).getD ((if t then a*b*c*F.e else 0)+x) 0=
      (tensorCoordinates F A).getD x 0)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) ≤ S) :
    ∃τ,Run B (program R ((shape o a b c).1*(shape o a b c).2.1) o t) σ τ
        (150+210*(a*b*c*F.e+1)) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ
        (τ.vars ws+destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t*F.e)
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)=
          (tensorEquiv o A).submatrix id finProdFinEquiv.symm ∧
      (∀j<S,(j<destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t ∨
        destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t+a*b*c ≤ j) →
        val F canonical ws τ j=val F canonical ws σ j) ∧
      (∀x,Stable x → τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → τ.arrs arr=σ.arrs arr) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let n:=(shape o a b c).2.2
  let m:=(shape o a b c).1*(shape o a b c).2.1
  let ps:=bindings R m t
  let dv:=destination R n m t
  let ξ:=state ps n F.e (σ.vars ws) σ
  have hn0:0<n:=by cases o <;> simp [n,shape] <;> assumption
  change compact R n m ≤ S at hcap
  have hnB:n<B:=by
    have hh:n ≤ compact R n m:=(small_le (base R n m) n m).1
    have hs:=hS.slots_word
    omega
  have hsafe:Safe ps:=by
    simp only [Safe,ps,bindings,List.mem_singleton,forall_eq]
    decide
  have hr:=Problem18P34AssemblyMatrixAddressLoad20261003.run ps σ hrows hS.base.degree rfl hn0
    F.degree_pos hnB (Problem18ClaudeIMPSlots20261001.e_lt F canonical hS.base)
    (by intro p hp;have he:p=⟨savedDest,address R m (if t then 3 else 7),true⟩:=by simpa [ps,bindings] using hp
        subst p;exact value_bound F σ hS hcap _ _ _)
    (fun p hp=>⟨(hsafe p hp).1,(hsafe p hp).2.1,(hsafe p hp).2.2.2.2.2⟩)
  have hsξ:Slots F canonical ws S B ξ:=state_slots F ps n F.e _ σ hS hsafe
  have hvξ:ValidMemory F B ξ:=state_valid F ps n F.e _ σ hv hsafe
  have hvars (x:String) (hx:x≠savedDest):ξ.vars x=σ.vars x:=
    state_scalar ps n F.e _ σ x (by simpa [ps,bindings] using hx)
  have harr:ξ.arrs=σ.arrs:=(state_arrays ps n F.e _ σ).1
  have hval:∀j,val F canonical ws ξ j=val F canonical ws σ j:=state_val F ps n F.e _ σ hsafe
  have hloc (k : Fin 11) : (address R m k).offset+(address R m k).slope*n=
      location (base R n m) n m k:=correct R m n k
  have hptr:ξ.vars savedDest=ξ.vars ws+dv*F.e:=by
    rw [hvars ws (by decide)]
    simp [ξ,Problem18P34AssemblyMatrixAddressLoad20261003.state,ps,bindings,
      Problem18P34AssemblyMatrixGatherSetup20261003.install,Binding.value,Affine.value,
      hloc,dv,destination]
  have hvol:n*m=a*b*c:=by cases o <;> simp [n,m,shape] <;> ring
  have hdf:dv+a*b*c ≤ S:=by rw [←hvol];exact (destination_fit R n m t).trans hcap
  obtain ⟨τ,ht,hvτ,hsτ,hdata,hframe,hscalar,harrays,hi,ho⟩:=Problem18P34AssemblyMatrixUnitGatherReady20261003.run
    F ξ o t ha hb hc A ((hvars _ (by decide)).trans hva) ((hvars _ (by decide)).trans hvb)
    ((hvars _ (by decide)).trans hvc) hn hptr hdf
    (by rw [harr];exact hfit) (by rw [harr];exact hsourceWord)
    (by rw [harr];exact hsourceValues) (by rw [harr];exact hmem) hvξ hsξ
    (by change ξ.vars canonical.modBase+F.e ≤ ξ.vars ws+dv*F.e
        rw [hvars canonical.modBase (by decide),hvars ws (by decide),hz,hws];omega)
  refine ⟨τ,(hr.seq ht).mono ?_,hvτ,hsτ,hdata,?_,?_,?_,
    hi.trans (state_arrays ps n F.e _ σ).2.1,ho.trans (state_arrays ps n F.e _ σ).2.2⟩
  · cases t <;> simp [ps,bindings,Binding.expression,Affine.expr,Expr.size] <;> omega
  · intro j hj he;exact (hframe j hj he).trans (hval j)
  · intro x hx;exact (hscalar x hx.2.1 hx.2.2).trans (hvars x hx.1)
  · intro arr hm;exact (harrays arr hm).trans (congrFun harr arr)
end
end Mathproof.Problem18P34AssemblyMatrixUnitGatherStart20261003
end

-- Module 1470/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitGatherContext20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace Mathproof.Problem18P34AssemblyMatrixUnitGatherContext20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixContext20261003 Problem18P34AssemblyMatrixUnitGatherStart20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003
noncomputable section

theorem modulus_safe (R m : Nat) (o : Order) (t : Bool) : canonical.modBase∉scalarWrites (program R m o t) := by
  simp only [program,Problem18P34AssemblyMatrixUnitGatherReady20261003.program,
    scalarWrites,Finset.mem_union,not_or,Problem18P34AssemblyMatrixGatherScalars20261003.header_modulus,true_and]
  constructor
  · change canonical.modBase∉scalarWrites (Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf (bindings 0 0 false))
    decide
  · decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (t : Bool) (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hn : 2*(a*b*c*F.e)<B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)≤S) :
    ∃τ,Run B (program R ((shape o a b c).1*(shape o a b c).2.1) o t) σ τ
      (150+210*(a*b*c*F.e+1)) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ
        (τ.vars ws+destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t*F.e)
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)=
        Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A)) ∧
      (∀j<S,(j<destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t ∨
        destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t+a*b*c≤j) →
        val F canonical ws τ j=val F canonical ws σ j) ∧
      (∀x,Stable x →τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hvτ,hs,hm,hframe,hvars,harr,hi,ho⟩:=Problem18P34AssemblyMatrixUnitGatherStart20261003.run
    F σ o t ha hb hc (if t then G else A) h.first h.second h.third h.rows h.workspace h.modulus hn h.slots hv
    (by cases t <;> simp <;> have hh:=h.input_fit <;> omega) h.input_word h.input_values (h.data t) hcap
  refine ⟨τ,hr,?_,hvτ,hm,hframe,hvars⟩
  apply transport F h hr hs
  · intro x hx
    simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · apply hvars;unfold Stable;decide
    · exact (run_frame hr).1 _ (modulus_safe R _ o t)
    all_goals apply hvars;unfold Stable;decide
  · exact harr memory (by decide)
end
end Mathproof.Problem18P34AssemblyMatrixUnitGatherContext20261003
end

-- Module 1471/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitCompressContext20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34AssemblyMatrixUnitCompressContext20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18IMPTensorGather20261002
open Problem18P34AssemblyMatrixContext20261003 Problem18P34AssemblyMatrixCompressStart20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18ClaudeIMPLoad20261001
open Problem18P34AssemblyMatrixResults20261003 Problem18P34Frontend20261003Padding
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
noncomputable section

theorem modulus_safe (R m : Nat) (t : Bool) : canonical.modBase∉scalarWrites (program R m t) := by
  simp only [program,scalarWrites,Finset.mem_union,not_or,Problem18P34AssemblyMatrixScalarScope20261003.modulus_safe,true_and,
    Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf,Problem18P34AssemblyMatrixAddressLoad20261003.compress,
    List.map_cons,List.map_nil,Problem18P34AssemblyMatrixGatherSetup20261003.commands,scalarWrites,
    Finset.mem_union,not_or]
  cases t <;> decide

theorem scope_program (R m : Nat) (t : Bool) : Scoped canonical (program R m t) := by
  simp [program,Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf,
    Problem18P34AssemblyMatrixAddressLoad20261003.compress,Problem18P34AssemblyMatrixGatherSetup20261003.commands,
    Problem18IMPSlotsMemory20261001.program,Problem18P34AssemblyMatrixScope20261003.scope_compressAny]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (t : Bool) (h : Context F S B a b c o A G σ)
    (hc : 0 < (shape o a b c).2.2)
    (hm : 0 < (shape o a b c).1*(shape o a b c).2.1)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1)
      ((shape o a b c).1*(shape o a b c).2.1)) (5+((shape o a b c).1*(shape o a b c).2.1)^2) ≤ R)
    (hmat : Problem18IMPMatrixMemory20261001.matrix F σ
      (σ.vars ws+destination R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) t*F.e)
      (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)=
      Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))) :
    ∃τ,Run B (program R ((shape o a b c).1*(shape o a b c).2.1) t) σ τ
      (18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
        Problem18P34AssemblyMatrixCompress20261003.cost F ((shape o a b c).1*(shape o a b c).2.1-1)
          (shape o a b c).2.2) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      (∀i j:Fin ((shape o a b c).1*(shape o a b c).2.1),
        val F canonical ws τ (5+i.val*((shape o a b c).1*(shape o a b c).2.1)+j.val)=
          padded (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))) i j) ∧
      τ.vars (saved t)=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o (if t then G else A)) ∧
      val F canonical ws τ 0=0 ∧
      (∀s < S,max (inStart ((shape o a b c).1*(shape o a b c).2.1) (shape o a b c).2.2)
        (inStart ((shape o a b c).1*(shape o a b c).2.1) ((shape o a b c).1*(shape o a b c).2.1)) ≤ s →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,Stable R ((shape o a b c).1*(shape o a b c).2.1) t x →τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hv,hs,hpad,hrank,hzero,hframe,hvars,hi,ho⟩:=Problem18P34AssemblyMatrixCompressStart20261003.run F σ t
    (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))) h.slots h.workspace h.modulus h.length h.rows
    hc hm hcap (by simpa only [pow_two] using hreserve) hmat
  refine ⟨τ,hr,?_,hv,hpad,hrank,hzero,hframe,hvars⟩
  apply transport F h hr hs
  · intro x hx
    simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · apply hvars
      cases t <;> simp [Stable,saved,Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide
    · exact (run_frame hr).1 _ (modulus_safe R _ t)
    all_goals
      apply hvars
      cases t <;> simp [Stable,saved,Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide
  · exact caller_array_preserved (scope_program R _ t) hr memory (by decide) (by decide)
end
end Mathproof.Problem18P34AssemblyMatrixUnitCompressContext20261003
end

-- Module 1472/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitTargetBase20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixUnitTargetBase20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitGatherStart20261003.program R (u*v) o true)
  (.seq (Problem18P34AssemblyMatrixCompressStart20261003.program R (u*v) true)
    (Problem18P34AssemblyMatrixGramStart20261003.program R (u*v) true))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume : Nat) :=
  (150+210*(volume*F.e+1))+
  ((18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
    Problem18P34AssemblyMatrixCompress20261003.cost F (u*v-1) n)+
   (Problem18P34AssemblyMatrixGramStart20261003.loadCost R (u*v) true+
    Problem18P34AssemblyMatrixGram20261003.cost F.e n (u*v)+17+
    (Problem18P34Assembly20261003KernelCost.coefficient n (u*v)*
      Problem18IMPConcreteEliminationBounds20261001.macroBudget F+3)))

/-- The complete target-side preprocessing trace: tensor gathering, exact rank,
full kernel-family materialization, and Gram computation with retained tensor input. -/
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)  ≤  S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1)
      ((shape o a b c).1*(shape o a b c).2.1)) (5+((shape o a b c).1*(shape o a b c).2.1)^2)  ≤  R) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c)) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o G) ∧
      (∀i j:Fin m,val F canonical ws τ (kernel r n m+i.val*m+j.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o G)) i j) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+targetGram r n m*F.e) m m=
        (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o G)).transpose*Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o G) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+transpose r n m*F.e) m n=
        (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o G)).transpose ∧
      (∀x∈["P34.rank.source","P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) := by
  dsimp only
  let u:=(shape o a b c).1
  let v:=(shape o a b c).2.1
  let n:=(shape o a b c).2.2
  let m:=u*v
  let r:=base R n m
  have hn0:0 < n:=by cases o <;> simp [n,shape] <;> assumption
  have hcap':compact R n m  ≤  S:=hcap
  have hm0:0 < m:=by cases o <;> simp_all [m,u,v,shape]
  have hres:inStart m m  ≤  R:=by change max (inStart m m) (5+m^2)  ≤  R at hreserve;omega
  obtain ⟨σ1,h1,c1,v1,mat1,_,vars1⟩:=Problem18P34AssemblyMatrixUnitGatherContext20261003.run F true h hv ha hb hc hn hcap
  obtain ⟨σ2,h2,c2,v2,_,rank2,_,frame2,vars2⟩:=Problem18P34AssemblyMatrixUnitCompressContext20261003.run F true c1
    hn0 hm0 hcap' hreserve mat1
  have wseq:σ2.vars ws=σ1.vars ws:=c2.workspace.trans c1.workspace.symm
  have targetMat : Problem18IMPMatrixMemory20261001.matrix F σ2 (σ2.vars ws+target r n m*F.e) n m=
      Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o G) := by
    have hm:Problem18IMPMatrixMemory20261001.matrix F σ2 (σ1.vars ws+target r n m*F.e) n m=
        Problem18IMPMatrixMemory20261001.matrix F σ1 (σ1.vars ws+target r n m*F.e) n m:=by
      apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr_slots F σ1 σ2 ws wseq
      intro i j
      apply frame2
      · have hi:=index_lt i j
        have hf:=Problem18P34AssemblyMatrixGatherStart20261003.destination_fit R n m true
        change target r n m+n*m  ≤  compact R n m at hf
        omega
      · change max (inStart m n) (inStart m m)  ≤  _
        have hh:=compression_lower (c:=n) hres
        change max (inStart m n) (inStart m m)  ≤  r at hh
        have hl:r  ≤  target r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 3
        omega
    rw [wseq,hm]
    exact mat1
  obtain ⟨τ,h3,v3,s3,kernel3,gram3,trans3,_,vars3,_,_,_⟩:=Problem18P34AssemblyMatrixGramStart20261003.target_run F σ2
    c2.slots v2 c2.workspace c2.modulus c2.rows hn0 hm0 c2.length hcap'
  have c3:Context F S B a b c o A G τ:=Problem18P34AssemblyMatrixStageContext20261003.gram F c2 h3 s3
  rw [targetMat] at kernel3 gram3 trans3
  have wseq3:τ.vars ws=σ2.vars ws:=c3.workspace.trans c2.workspace.symm
  refine ⟨τ,h1.seq (h2.seq h3),c3,v3,?_,kernel3,?_,?_,?_⟩
  · have hv:=Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 "P34.rank.target"
      (by simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])
    exact hv.trans rank2
  · rw [wseq3];exact gram3
  · rw [wseq3];exact trans3
  · intro x hx
    have hg:=Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])
    have hc':σ2.vars x=σ1.vars x:=vars2 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixCompressStart20261003.Stable,
          Problem18P34AssemblyMatrixCompressStart20261003.saved,
          Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide)
    have hf':σ1.vars x=σ.vars x:=vars1 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixUnitGatherStart20261003.Stable,
          Problem18P34AssemblyMatrixGatherHeader20261003.keys] <;> decide)
    exact hg.trans (hc'.trans hf')
end
end Mathproof.Problem18P34AssemblyMatrixUnitTargetBase20261003
end

-- Module 1473/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitSourceBase20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixUnitSourceBase20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitGatherStart20261003.program R (u*v) o false)
  (.seq (Problem18P34AssemblyMatrixCompressStart20261003.program R (u*v) false)
    (Problem18P34AssemblyMatrixGramStart20261003.program R (u*v) false))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume : Nat) :=
  (150+210*(volume*F.e+1))+
  ((18+Problem18ClaudeIMPConst20261001.constCost (.lit 0) F.e+
    Problem18P34AssemblyMatrixCompress20261003.cost F (u*v-1) n)+
   (Problem18P34AssemblyMatrixGramStart20261003.loadCost R (u*v) false+
    Problem18P34AssemblyMatrixGram20261003.cost F.e n (u*v)))

theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)  ≤  S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1)
      ((shape o a b c).1*(shape o a b c).2.1)) (5+((shape o a b c).1*(shape o a b c).2.1)^2)  ≤  R) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c)) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o A) ∧
      (∀i j:Fin m,val F canonical ws τ (5+i.val*m+j.val)=padded (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o A)) i j) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+sourceGram r n m*F.e) m m=
        (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o A)).transpose*Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o A) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+sourceTranspose r n m*F.e) m n=
        (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o A)).transpose ∧
      val F canonical ws τ 0=0 ∧
      (∀s < S,r  ≤  s → s < sourceTranspose r n m → val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x∈["P34.rank.target","P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) := by
  dsimp only
  let u:=(shape o a b c).1
  let v:=(shape o a b c).2.1
  let n:=(shape o a b c).2.2
  let m:=u*v
  let r:=base R n m
  have hn0:0 < n:=by cases o <;> simp [n,shape] <;> assumption
  have hcap':compact R n m  ≤  S:=hcap
  have hm0:0 < m:=by cases o <;> simp_all [m,u,v,shape]
  have hres:inStart m m  ≤  R:=by change max (inStart m m) (5+m^2)  ≤  R at hreserve;omega
  have hlow:5+m*m  ≤  r:=by
    change max (inStart m m) (5+m^2)  ≤  R at hreserve
    rw [pow_two] at hreserve
    have hh:(5+m*m)  ≤  R:=(le_max_right _ _).trans hreserve
    dsimp [r,base];omega
  obtain ⟨σ1,h1,c1,v1,mat1,frame1,vars1⟩:=Problem18P34AssemblyMatrixUnitGatherContext20261003.run F false h hv ha hb hc hn hcap
  obtain ⟨σ2,h2,c2,v2,pad2,rank2,zero2,frame2,vars2⟩:=Problem18P34AssemblyMatrixUnitCompressContext20261003.run F false c1
    hn0 hm0 hcap' hreserve mat1
  have wseq:σ2.vars ws=σ1.vars ws:=c2.workspace.trans c1.workspace.symm
  have sourceMat : Problem18IMPMatrixMemory20261001.matrix F σ2 (σ2.vars ws+source r n m*F.e) n m=
      Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o A) := by
    have hm:Problem18IMPMatrixMemory20261001.matrix F σ2 (σ1.vars ws+source r n m*F.e) n m=
        Problem18IMPMatrixMemory20261001.matrix F σ1 (σ1.vars ws+source r n m*F.e) n m:=by
      apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr_slots F σ1 σ2 ws wseq
      intro i j
      apply frame2
      · have hi:=index_lt i j
        have hf:=source_before_compact r n m
        change Problem18P34AssemblyMatrixLayout20261003.capacity r n m  ≤  S at hcap'
        omega
      · change max (inStart m n) (inStart m m)  ≤  _
        have hh:=compression_lower (c:=n) hres
        change max (inStart m n) (inStart m m)  ≤  r at hh
        have hl:r  ≤  source r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 7
        omega
    rw [wseq,hm]
    exact mat1
  obtain ⟨τ,h3,v3,s3,gram3,trans3,frame3,vars3,_,_,_⟩:=Problem18P34AssemblyMatrixGramStart20261003.source_run F σ2
    c2.slots v2 c2.workspace c2.modulus c2.rows hn0 hm0 hcap'
  have c3:Context F S B a b c o A G τ:=Problem18P34AssemblyMatrixStageContext20261003.gram F c2 h3 s3
  rw [sourceMat] at gram3 trans3
  have wseq3:τ.vars ws=σ2.vars ws:=c3.workspace.trans c2.workspace.symm
  have lowframe (s : Nat) (hs : s < sourceTranspose r n m) (hsS : s < S) :
      val F canonical ws τ s=val F canonical ws σ2 s:=by
    apply frame3 s hsS
    · change s+1  ≤  sourceTranspose r n m ∨ _
      exact Or.inl (by omega)
    · left;change s+1  ≤  sourceGram r n m
      unfold sourceGram source;omega
    · left;change s+1  ≤  sourceWork r n m
      unfold sourceWork sourceGram source;omega
  refine ⟨τ,h1.seq (h2.seq h3),c3,v3,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 "P34.rank.source"
      (by simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])).trans rank2
  · intro i j
    have hi:=index_lt i j
    change i.val*m+j.val < m*m at hi
    have hl:=low_before_source r n m
    have hs:5+i.val*m+j.val < sourceTranspose r n m:=by omega
    have hsS:5+i.val*m+j.val < S:=by
      change Problem18P34AssemblyMatrixLayout20261003.capacity r n m  ≤  S at hcap'
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source at hcap';omega
    exact (lowframe _ hs hsS).trans (pad2 i j)
  · rw [wseq3];exact gram3
  · rw [wseq3];exact trans3
  · have hl:=low_before_source r n m
    have hs:0 < sourceTranspose r n m:=by omega
    have hsS:0 < S:=by have hh:=s3.slots_word;have hh':=hcap';unfold compact Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork at hh';omega
    exact (lowframe 0 hs hsS).trans zero2
  · intro s hs hrs hbefore
    change r  ≤  s at hrs
    change s < sourceTranspose r n m at hbefore
    apply (lowframe s hbefore hs).trans
    apply (frame2 s hs ?_).trans
    · apply frame1 s hs
      · left
        change s < source r n m
        unfold source;omega
    · exact (compression_lower (c:=n) hres).trans hrs
  · intro x hx
    have hg:=Problem18P34AssemblyMatrixGramStartScalars20261003.preserved h3 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])
    have hc':σ2.vars x=σ1.vars x:=vars2 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixCompressStart20261003.Stable,
          Problem18P34AssemblyMatrixCompressStart20261003.saved,
          Problem18P34AssemblyMatrixAddressLoad20261003.compress] <;> decide)
    have hf':σ1.vars x=σ.vars x:=vars1 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [Problem18P34AssemblyMatrixUnitGatherStart20261003.Stable,
          Problem18P34AssemblyMatrixGatherHeader20261003.keys] <;> decide)
    exact hg.trans (hc'.trans hf')
end
end Mathproof.Problem18P34AssemblyMatrixUnitSourceBase20261003
end

-- Module 1474/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitaryGramStart20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
namespace Mathproof.Problem18P34AssemblyMatrixUnitaryGramStart20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAddressLoad20261003 Problem18P34AssemblyMatrixAddressState20261003
open Problem18P34AssemblyMatrixAddresses20261003 Problem18P34AssemblyMatrixAddressBounds20261003
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18IMPMatrixMemory20261001
open Problem18P34AssemblyMatrixGatherSetup20261003
open Problem18IMPMatrixPowerMap20261001 (inputBase outputBase count)
noncomputable section

def bindings (R m : Nat) (t : Bool) : List Binding :=
  [⟨height,⟨0,1⟩,false⟩,⟨width,⟨m,0⟩,false⟩,
   ⟨adj,address R m 0,true⟩,
   ⟨src,address R m (if t then 3 else 7),true⟩,
   ⟨dst,address R m (if t then 4 else 8),true⟩,
   ⟨work,address R m (if t then 5 else 9),true⟩,
   ⟨inputBase,address R m (if t then 2 else 6),true⟩,
   ⟨outputBase,address R m 0,true⟩,⟨count,⟨0,m⟩,false⟩]

def program (R m : Nat) (t : Bool) : Com :=.seq (commandsOf (bindings R m t))
  Problem18P34AssemblyMatrixUnitaryGram20261003.program

def loadCost (R m : Nat) (t : Bool) :=((bindings R m t).map (fun p=>p.expression.size+1)).sum+1

theorem safe (R m : Nat) (t : Bool) : Safe (bindings R m t) := by
  simp [Safe,bindings,rows,canonical,ws,Problem18ConcreteSolverNames20261002.names,
    height,width,adj,src,dst,work,inputBase,outputBase,count]

theorem fields (R c m e w : Nat) (t : Bool) (σ : Env) :
    let ξ:=state (bindings R m t) c e w σ
    let r:=base R c m
    ξ.vars height=c ∧ ξ.vars width=m ∧ ξ.vars adj=w+banks r c m*e ∧
    ξ.vars src=w+(if t then target r c m else source r c m)*e ∧
    ξ.vars dst=w+(if t then targetGram r c m else sourceGram r c m)*e ∧
    ξ.vars work=w+(if t then targetWork r c m else sourceWork r c m)*e ∧
    ξ.vars inputBase=w+(if t then transpose r c m else sourceTranspose r c m)*e ∧
    ξ.vars outputBase=w+banks r c m*e ∧ ξ.vars count=m*c := by
  have hloc (k : Fin 11) : (address R m k).offset+(address R m k).slope*c=
      location (base R c m) c m k:=correct R m c k
  cases t <;> simp [state,bindings,install,vars_setVar,Binding.value,hloc,location,
    Affine.value,height,width,adj,src,dst,work,inputBase,outputBase,count]

/-- The obsolete elimination banks hold the powered transpose without touching
any kernel entry or either original matrix. -/
theorem bank_before (r c m : Nat) : banks r c m+m*c ≤ kernel r c m := by
  unfold banks kernel Problem18ClaudeIMPPivot20261001.rowStart
  nlinarith [Nat.zero_le (m*m*c),Nat.zero_le (m*m*m)]

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem load {B S R c m : Nat} (t : Bool) (σ : Env)
    (hs : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars rows=c) (hc0 : 0 < c) (hm0 : 0 < m)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S) :
    let ξ:=state (bindings R m t) c F.e (σ.vars ws) σ
    Run B (commandsOf (bindings R m t)) σ ξ (loadCost R m t) ∧
      Problem18P34AssemblyMatrixMultiply20261003.Input F B S c m ξ ∧
      Problem18IMPMatrixPowerMap20261001.Input F B ξ ∧
      ξ.vars ws=σ.vars ws ∧ ξ.vars canonical.modBase=σ.vars canonical.modBase ∧
      ξ.vars canonical.exp=σ.vars canonical.exp := by
  dsimp only
  let r:=base R c m
  have hcapr:Problem18P34AssemblyMatrixLayout20261003.capacity r c m ≤ S:=hcap
  let ps:=bindings R m t
  let ξ:=state ps c F.e (σ.vars ws) σ
  have hcS:c ≤ S:=((small_le r c m).1).trans hcap
  have hmS:m ≤ S:=((small_le r c m).2.1).trans hcap
  have hmmS:m*m ≤ S:=((small_le r c m).2.2.1).trans hcap
  have hcm:m*c ≤ S:=by
    have hh:=bank_before r c m
    have hk:=location_le r c m 1
    change kernel r c m ≤ _ at hk
    omega
  have hbs:=hs.slots_word
  have hf:=hs.fit
  have hb:=hs.base.memory_word
  have hvb:∀p∈ps,p.value c F.e (σ.vars ws) < B:=by
    intro p hp
    simp only [ps,bindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [Binding.value,Affine.value] using hcS.trans_lt hbs
    · simpa [Binding.value,Affine.value] using hmS.trans_lt hbs
    · exact value_bound F σ hs hcap _ _ _
    · exact value_bound F σ hs hcap _ _ _
    · exact value_bound F σ hs hcap _ _ _
    · exact value_bound F σ hs hcap _ _ _
    · exact value_bound F σ hs hcap _ _ _
    · exact value_bound F σ hs hcap _ _ _
    · simpa [Binding.value,Affine.value] using hcm.trans_lt hbs
  have hsafe:=safe R m t
  have hr:=Problem18P34AssemblyMatrixAddressLoad20261003.run ps σ hc hs.base.degree rfl
    hc0 F.degree_pos (hcS.trans_lt hbs) (Problem18ClaudeIMPSlots20261001.e_lt F canonical hs.base)
    hvb (fun p hp=>⟨(hsafe p hp).1,(hsafe p hp).2.1,(hsafe p hp).2.2.2.2.2⟩)
  have hsξ:=state_slots F ps c F.e (σ.vars ws) σ hs hsafe
  have hvξ:=state_valid F ps c F.e (σ.vars ws) σ hv hsafe
  have hwξ:ξ.vars ws=σ.vars ws:=state_scalar ps c F.e _ σ ws (fun p hp=>Ne.symm (hsafe p hp).2.2.2.2.2)
  have hzξ:ξ.vars canonical.modBase=σ.vars canonical.modBase:=
    state_scalar ps c F.e _ σ _ (fun p hp=>Ne.symm (hsafe p hp).2.2.2.1)
  have heξ:ξ.vars canonical.exp=σ.vars canonical.exp:=
    state_scalar ps c F.e _ σ _ (fun p hp=>Ne.symm (hsafe p hp).2.2.2.2.1)
  obtain ⟨hheight,hwidth,hadj,hsrc,hdst,hwork,hin,hout,hcount⟩:=fields R c m F.e (σ.vars ws) t σ
  have hbank:=bank_before r c m
  have hbk:kernel r c m ≤ transpose r c m:=by unfold transpose;omega
  have hdstfit:(if t then targetWork r c m else sourceWork r c m)+3 ≤ S:=by
    cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact hcap
    · have hh:targetWork r c m+3 ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r c m:=by
        unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source sourceTranspose;omega
      exact hh.trans hcap
  have hsep: banks r c m+m*c ≤ (if t then transpose r c m else sourceTranspose r c m):=by
    cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · unfold sourceTranspose targetWork targetGram target;omega
    · omega
  have hsource:(if t then transpose r c m else sourceTranspose r c m)+m*c ≤ S:=by
    cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
    · unfold sourceWork sourceGram source at hdstfit;nlinarith
    · unfold targetWork targetGram target at hdstfit;nlinarith
  have hmultip:Problem18P34AssemblyMatrixMultiply20261003.Input F B S c m ξ:=by
    refine ⟨hvξ,hsξ,hheight,hwidth,hc0,hm0,hcS.trans_lt hbs,hmS.trans_lt hbs,hmmS.trans_lt hbs,?_,?_,?_,?_,?_⟩
    · rw [hzξ,hz,hadj,hw];omega
    · rw [hadj,hsrc]
      have hh:=Nat.mul_le_mul_right F.e hsep
      cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;>
        simp only [target,source] <;> nlinarith
    · rw [hsrc,hdst];cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        simp only [targetGram,sourceGram] <;> nlinarith
    · rw [hdst,hwork];cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        simp only [targetWork,sourceWork] <;> nlinarith
    · rw [hwork,(state_arrays ps c F.e (σ.vars ws) σ).1]
      have hh:=Nat.mul_le_mul_right F.e hdstfit;nlinarith
  have hpower:Problem18IMPMatrixPowerMap20261001.Input F B ξ:=by
    refine ⟨hvξ,?_,?_,?_,?_,?_,?_⟩
    · rw [hcount];exact hcm.trans_lt hbs
    · rw [heξ];exact hs.base.exp_word
    · rw [hin,hcount,(state_arrays ps c F.e (σ.vars ws) σ).1]
      have hh:=Nat.mul_le_mul_right F.e hsource;nlinarith
    · rw [hout,hcount,(state_arrays ps c F.e (σ.vars ws) σ).1]
      have hh:=Nat.mul_le_mul_right F.e (hsep.trans (Nat.le_add_right _ (m*c)) |>.trans hsource)
      nlinarith
    · left;rw [hout,hin,hcount]
      have hh:=Nat.mul_le_mul_right F.e hsep;nlinarith
    · right;rw [hzξ,hz,hout,hw];omega
  exact ⟨hr,hmultip,hpower,hwξ,hzξ,heξ⟩

def fixed : List String :=Problem18P34AssemblyMatrixGramStartScalars20261003.fixed++[canonical.exp]

theorem program_safe (R m : Nat) (t : Bool) (x : String) (hx:x∈fixed) :
    x∉scalarWrites (program R m t) := by
  change x∉scalarWrites (program 0 0 false)
  simp only [fixed,Problem18P34AssemblyMatrixGramStartScalars20261003.fixed,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> decide

theorem run {B S R c m : Nat} (t : Bool) (σ : Env)
    (hs : Slots F canonical ws S B σ) (hv : ValidMemory F B σ)
    (hw : σ.vars ws=F.e+1) (hz : σ.vars canonical.modBase=0)
    (hc : σ.vars rows=c) (hc0 : 0 < c) (hm0 : 0 < m)
    (hcap : Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤ S)
    (htrans : matrix F σ (σ.vars ws+(if t then transpose (base R c m) c m else sourceTranspose (base R c m) c m)*F.e) m c=
      (matrix F σ (σ.vars ws+(if t then target (base R c m) c m else source (base R c m) c m)*F.e) c m).transpose) :
    let r:=base R c m
    ∃τ,Run B (program R m t) σ τ
      (loadCost R m t+(((Problem18IMPMatrixPowerMap20261001.stepCost F.e (σ.vars canonical.exp)+4)*(m*c)+6)+
        (15+Problem18IMPMatrixProductLoop20261001.cost F.e m c m))) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      matrix F τ (σ.vars ws+(if t then targetGram r c m else sourceGram r c m)*F.e) m m=
        ((matrix F σ (σ.vars ws+(if t then target r c m else source r c m)*F.e) c m).transpose.map
          (fun x=>x^σ.vars canonical.exp))*
          matrix F σ (σ.vars ws+(if t then target r c m else source r c m)*F.e) c m ∧
      (∀s < S,(s+1 ≤ banks r c m ∨ banks r c m+m*c ≤ s) →
        (s+1 ≤ (if t then targetGram r c m else sourceGram r c m) ∨
          (if t then targetGram r c m else sourceGram r c m)+m*m ≤ s) →
        (s+1 ≤ (if t then targetWork r c m else sourceWork r c m) ∨
          (if t then targetWork r c m else sourceWork r c m)+3 ≤ s) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x∈fixed,τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  dsimp only
  let ps:=bindings R m t
  let ξ:=state ps c F.e (σ.vars ws) σ
  obtain ⟨hl,hI,hP,hws,hmod,hexp⟩:=load F t σ hs hv hw hz hc hc0 hm0 hcap
  obtain ⟨_,_,hadj,hsrc,hdst,hwork,hin,hout,hcount⟩:=fields R c m F.e (σ.vars ws) t σ
  have hxe:ξ.vars canonical.exp=σ.vars canonical.exp:=hexp
  have ht:matrix F ξ (ξ.vars inputBase) m c=(matrix F ξ (ξ.vars src) c m).transpose:=by
    rw [hin,hsrc];exact htrans
  obtain ⟨τ,hr,hvτ,hsτ,hgram,hframe,hlen,hi,ho⟩:=Problem18P34AssemblyMatrixUnitaryGram20261003.run
    F ξ hI hP hcount (hout.trans hadj.symm) ht
  rw [hdst,hsrc,hexp] at hgram
  have mat:matrix F ξ (σ.vars ws+(if t then target (base R c m) c m else source (base R c m) c m)*F.e) c m=
      matrix F σ (σ.vars ws+(if t then target (base R c m) c m else source (base R c m) c m)*F.e) c m:=rfl
  rw [mat] at hgram
  have rr:Run B (program R m t) σ τ
      (loadCost R m t+(((Problem18IMPMatrixPowerMap20261001.stepCost F.e (σ.vars canonical.exp)+4)*(m*c)+6)+
        (15+Problem18IMPMatrixProductLoop20261001.cost F.e m c m))):=by
    rw [hxe] at hr
    exact hl.seq hr
  refine ⟨τ,rr,hvτ,hsτ,hgram,?_,fun x hx=>(run_frame rr).1 x (program_safe R m t x hx),
    hlen,hi,ho⟩
  intro s hss hb hd ht
  apply Problem18P34AssemblyMatrixMemory20261003.val_congr F σ τ ws
    ((run_frame rr).1 _ (program_safe R m t _ (by simp [fixed,Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])))
  intro i hi
  apply hframe
  · change _ < (σ.arrs canonical.mem).length
    have hf:=hs.fit
    have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hss)
    nlinarith
  · rw [hadj]
    rcases Problem18P34AssemblyMatrixGramStart20261003.slot_separated (σ.vars ws) F.e s _ _ hb with hh|hh
    · left;nlinarith
    · right;omega
  · rw [hdst]
    rcases Problem18P34AssemblyMatrixGramStart20261003.slot_separated (σ.vars ws) F.e s _ _ hd with hh|hh
    · left;nlinarith
    · right;omega
  · rw [hwork]
    rcases Problem18P34AssemblyMatrixGramStart20261003.slot_separated (σ.vars ws) F.e s _ _ ht with hh|hh
    · left;nlinarith
    · right;nlinarith
end
end Mathproof.Problem18P34AssemblyMatrixUnitaryGramStart20261003
end

