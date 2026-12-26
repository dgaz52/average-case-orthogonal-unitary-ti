/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0898
public import TI.M0919

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1063/1686: Mathproof.Meta.Problem18ConcreteSolverSetup20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverSetup20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverNames20261002 Problem18IMPAssignments20261002
noncomputable section

def staticBindings (n d count reserve : Nat) : List (String × Nat) :=
  [(names.mn.R,count),(names.mn.inB,original n d count reserve),
   (names.mn.oB,source n d count reserve),(names.an.c,lenL n d (eliminantShift n d)),
   (names.an.m,certificateRows n d count),(names.an.sB,source n d count reserve),
   (names.an.xB,query n d count reserve),(names.an.oB,coefficients n d count reserve),
   (names.an.z,0)]

def expressions (bs : List (String × Nat)) : List (String × Expr) :=
  bs.map fun p=>(p.1,.lit p.2)
def literalValue : Expr → Nat | .lit v=>v | _=>0

def program (n d count reserve : Nat) : Com :=
  Problem18IMPAssignments20261002.program (expressions (staticBindings n d count reserve))

theorem literals_run {B : Nat} (bs : List (String × Nat)) (σ : Env)
    (hb : ∀ p∈bs,p.2<B) :
    Run B (Problem18IMPAssignments20261002.program (expressions bs)) σ
      (applyValues (expressions bs) literalValue σ) (2*bs.length+1) := by
  have hh := run_assignments (expressions bs) literalValue σ
    (by intro p hp; obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp; exact evalB_lit (hb q hq))
    (by intro p hp q hq; obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
        obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hq; trivial)
  have hc : ∀ ys, Problem18IMPAssignments20261002.cost (expressions ys)=2*ys.length+1 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons p bs ih => simp only [expressions,List.map_cons,Problem18IMPAssignments20261002.cost,Expr.size,List.length_cons] at *; omega
  simpa only [hc] using hh

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem slots_assignments {B Sn : Nat} (xs : List (String × Expr)) (σ : Env)
    (h : Slots F canonical names.q.WS Sn B σ)
    (hf : ∀ p∈xs,p.1∉regNames canonical ∧ p.1≠names.q.WS) :
    Slots F canonical names.q.WS Sn B (applyValues xs literalValue σ) := by
  induction xs generalizing σ with
  | nil => exact h
  | cons p xs ih =>
    exact ih _ (h.setVar F canonical (hf p (by simp)).1 (hf p (by simp)).2 _)
      (fun q hq=>hf q (by simp [hq]))

theorem value_assignments (xs : List (String × Expr)) (σ : Env)
    (hf : ∀ p∈xs,p.1≠names.q.WS) (s : Nat) :
    val F canonical names.q.WS (applyValues xs literalValue σ) s=val F canonical names.q.WS σ s := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih =>
    rw [applyValues_cons,ih _ (fun q hq=>hf q (by simp [hq]))]
    exact val_setVar F canonical (hf p (by simp)) σ _ s

/-- Initializes every solver control register from static format data; Q remains
in its run-time input register. No supplied Loaded or Run premise. -/
theorem setup_run (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (hS : Slots F canonical names.q.WS (slots n d vs.length reserve) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hin : ∀ u (hu : u<vs.length) k (hk : k<lenD n d),
      val F canonical names.q.WS σ (original n d vs.length reserve+u*lenD n d+k)=read vs[u] ⟨k,hk⟩)
    (hQ : σ.vars names.qr=Q) (hQB : Q<B)
    (hcount : vs.length<B) (hm : lenM n (eliminantShift n d)<B) (hd : lenD n d<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program n d vs.length reserve) σ τ 19 ∧
      Loaded F names n d reserve Q B vs τ ∧
      (∀ s,val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let bs := staticBindings n d vs.length reserve
  let xs := expressions bs
  let τ := applyValues xs literalValue σ
  have hSB := hS.slots_word
  have hB : 0<B := by omega
  have hb : ∀p∈bs,p.2<B := by
    have hh:=hSB
    dsimp only [slots,original,system,temp2,temp1,residueBase,coefficients,query] at hh
    intro p hp
    simp only [bs,staticBindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      dsimp only [Prod.snd,original,system,temp2,temp1,residueBase,coefficients,query] <;> omega
  have hf : ∀p∈xs,p.1∉regNames canonical ∧ p.1≠names.q.WS := by
    simp [xs,expressions,bs,staticBindings,names,regNames,scalarNames,canonical,extraNames] <;> decide
  have hv := value_assignments F xs σ (fun p hp=>(hf p hp).2)
  refine ⟨τ,?_,?_,hv,applyValues_inp xs literalValue σ,applyValues_out xs literalValue σ⟩
  · simpa only [program,τ,xs,bs,staticBindings,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceMul] using literals_run bs σ hb
  · refine ⟨slots_assignments F xs σ hS hf,(hv 0).trans hz,?_,?_,hcount,hm,hd,hQB,?_,?_⟩
    · intro p hp
      simp only [bindings,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [τ,xs,expressions,bs,staticBindings,applyValues,literalValue,names,Env.setVar,hQ] <;> exact hQ
    · intro u hu k hk; rw [hv]; exact hin u hu k hk
    · simpa [τ,xs,expressions,bs,staticBindings,applyValues,literalValue,names,Env.setVar] using hB
    · simpa only [τ,Env.InpBounded,applyValues_inp] using htape

end
end Mathproof.Problem18ConcreteSolverSetup20261002
end

-- Module 1064/1686: Mathproof.Meta.Problem18ConcretePointStep20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcretePointStep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ArrayElimination20260929
open Problem18MacaulayAlgorithm20260930 Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteSolverSetup20261002
open Problem18IMPAssignments20261002 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18EffectiveEliminationBackend20261001
open Problem18UniformMembershipCertificate20260930 Problem18PointExtraction20261001
open Problem18ClaudeIMPPivot20261001
noncomputable section
def anchor_m1063 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def E (n d : Nat) := certificateDegree n d 1
def L (n d : Nat) := lenL n d (E n d)
def R (n d count : Nat) := count*lenM n (E n d)+1
def src (n d count : Nat) := rowStart (L n d+R n d count) (R n d count)
def qry (n d count : Nat) := src n d count+R n d count*L n d
def coef (n d count : Nat) := qry n d count+L n d
def outBase (n d count : Nat) := coef n d count+R n d count
def inBase (n d count : Nat) := outBase n d count+n
def size (n d count : Nat) := inBase n d count+count*lenD n d+1

def bindings (n d count : Nat) : List (String × Nat) :=
  [(names.mn.R,count),(names.mn.inB,inBase n d count),(names.mn.oB,src n d count),
   (names.an.c,L n d),(names.an.m,R n d count),(names.an.sB,src n d count),
   (names.an.xB,qry n d count),(names.an.oB,coef n d count),(names.an.z,0)]

def setup (n d count : Nat) : Com :=
  Problem18IMPAssignments20261002.program (expressions (bindings n d count))

def program (n d count : Nat) (i : Fin n) : Com :=
  .seq (setup n d count)
    (.seq (Problem18ConcreteSolverCoordinateValue20261002.program names.q names.mn names.an n d i)
      (mcall canonical names.q (fieldMacros anchor_m1063).copy
        (.lit (coef n d count+count*lenM n (E n d)))
        (.lit (coef n d count+count*lenM n (E n d)))
        (.lit (outBase n d count+i.val))))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def cost (n d count : Nat) : Nat :=
  19+(Problem18ConcreteSolverCertificate20261001.cost F names.q names.mn names.an n d (E n d) 1 count+
    (18+(fieldMacros F).costPoint))

structure Input (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS (size n d vs.length) B σ
  zero : val F canonical names.q.WS σ 0=0
  rows : ∀u (hu:u<vs.length) k (hk:k<lenD n d),
    val F canonical names.q.WS σ (inBase n d vs.length+u*lenD n d+k)=read vs[u] ⟨k,hk⟩
  count_word : vs.length<B
  multiplier_word : lenM n (E n d)<B
  row_word : lenD n d<B

/-- An executed coordinate certificate, copied into the protected output vector.
All input rows and other output entries survive for the next coordinate. -/
theorem run (n d B : Nat) (vs : List (DenseInput n d K)) (i : Fin n) (σ : Env)
    (h : Input F n d B vs σ) :
    ∃ τ, Run B (program n d vs.length i) σ τ (cost F n d vs.length) ∧
      Input F n d B vs τ ∧
      val F canonical names.q.WS τ (outBase n d vs.length+i.val)=coordValue d vs i ∧
      (∀ s<size n d vs.length,(s=0 ∨ outBase n d vs.length ≤ s) →
        s ≠ outBase n d vs.length+i.val → val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let bs:=bindings n d vs.length
  let xs:=expressions bs
  let σ0:=applyValues xs literalValue σ
  have hSB:=h.slots.slots_word
  have hp:=i.isLt
  have hb : ∀p∈bs,p.2<B := by
    have hh:=hSB
    dsimp only [size,inBase,outBase,coef,qry,src,rowStart,R] at hh
    intro p hp
    simp only [bs,bindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      dsimp only [Prod.snd,inBase,outBase,coef,qry,src,rowStart,R] <;>
      have hc:=h.count_word <;> omega
  have hf : ∀p∈xs,p.1∉regNames canonical ∧ p.1≠names.q.WS := by
    simp [xs,expressions,bs,bindings,names,regNames,scalarNames,canonical,
      Problem18ClaudeFieldMacros20261001.extraNames] <;> decide
  have hS0:=slots_assignments F xs σ h.slots hf
  have hv:=value_assignments F xs σ (fun p hp=>(hf p hp).2)
  have hr0 : Run B (setup n d vs.length) σ σ0 19 := by
    simpa only [setup,σ0,xs,bs,bindings,List.length_cons,List.length_nil,Nat.reduceMul,Nat.reduceAdd] using literals_run bs σ hb
  have hregs : ∀p∈bs,σ0.vars p.1=p.2 := by
    intro p hp
    simp only [bs,bindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [σ0,xs,expressions,bs,bindings,applyValues,literalValue,names,Env.setVar]
  obtain ⟨σ1,hr1,hS1,hflag,hvalue,hframe,hreg,hi1,ho1⟩ :=
    Problem18ConcreteSolverCoordinateValue20261002.coordinate_value_run F names.q names_valid.q names.mn
      names_valid.mn names.an names_valid.an names_valid.ant n d vs i
      (B:=B) (Sn:=size n d vs.length) (iv:=inBase n d vs.length)
      (sv:=src n d vs.length) (xv:=qry n d vs.length) (ov:=coef n d vs.length)
      hS0 ((hv 0).trans h.zero)
      (hregs (names.mn.R,vs.length) (by simp [bs,bindings])) (hregs (names.mn.inB,inBase n d vs.length) (by simp [bs,bindings]))
      (hregs (names.mn.oB,src n d vs.length) (by simp [bs,bindings])) (hregs (names.an.c,L n d) (by simp [bs,bindings]))
      (hregs (names.an.m,R n d vs.length) (by simp [bs,bindings])) (hregs (names.an.sB,src n d vs.length) (by simp [bs,bindings]))
      (hregs (names.an.xB,qry n d vs.length) (by simp [bs,bindings])) (hregs (names.an.oB,coef n d vs.length) (by simp [bs,bindings]))
      le_rfl le_rfl le_rfl (by dsimp [inBase,outBase,R,E]; omega)
      (by dsimp [size]; omega) h.count_word h.multiplier_word h.row_word
      (by intro u hu k hk; rw [hv]; exact h.rows u hu k hk)
  have hsource : coef n d vs.length+vs.length*lenM n (E n d)<size n d vs.length := by
    unfold size inBase outBase R; omega
  have hout : outBase n d vs.length+i.val<size n d vs.length := by unfold size inBase; omega
  have hne : outBase n d vs.length+i.val ≠ coef n d vs.length+vs.length*lenM n (E n d) := by
    unfold outBase R; omega
  obtain ⟨τ,hr2,hcopy,hres⟩:=slot_call F canonical (fieldMacros F).copy_spec hS1
    (.lit (coef n d vs.length+vs.length*lenM n (E n d)))
    (.lit (coef n d vs.length+vs.length*lenM n (E n d))) (.lit (outBase n d vs.length+i.val))
    (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega))
    trivial trivial trivial hsource hsource hout hne hne
  have hfout : ∀s<size n d vs.length,(s=0 ∨ outBase n d vs.length ≤ s) →
      s ≠ outBase n d vs.length+i.val → val F canonical names.q.WS τ s=val F canonical names.q.WS σ s := by
    intro s hs hc hn
    have hval : val F canonical names.q.WS τ s=val F canonical names.q.WS σ1 s :=
      congrArg (Problem18IMPFieldPresentation20261001.decode F) (hres.others s hs hn)
    exact hval.trans ((hframe s hs hc).trans (hv s))
  refine ⟨τ,?_,?_,hcopy.trans hvalue,hfout,
    hres.inp.trans (hi1.trans (applyValues_inp xs literalValue σ)),
    hres.out.trans (ho1.trans (applyValues_out xs literalValue σ))⟩
  · have hc : (fieldMacros anchor_m1063).copy=(fieldMacros F).copy := rfl
    simpa only [program,setup,cost,mcall,Expr.size,Nat.reduceAdd,hc,E] using hr0.seq (hr1.seq hr2)
  · refine ⟨hres.slots,?_,?_,h.count_word,h.multiplier_word,h.row_word⟩
    · exact (hfout 0 (by unfold size; omega) (Or.inl rfl) (by unfold outBase coef qry src rowStart; omega)).trans h.zero
    · intro u hu k hk
      have hfit:=Nat.mul_le_mul_right (lenD n d) (Nat.succ_le_of_lt hu)
      simp only [Nat.succ_mul] at hfit
      exact (hfout _ (by unfold size; omega) (Or.inr (by unfold inBase; omega))
        (by unfold inBase; omega)).trans (h.rows u hu k hk)

end
end Mathproof.Problem18ConcretePointStep20261002
end

-- Module 1065/1686: Mathproof.Meta.Problem18ConcretePointInputLoader20261002
section
/-! Copy a contiguous concrete polynomial system into the point extractor ABI. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcretePointInputLoader20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcretePointStep20261002
open Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929

noncomputable section

def anchor_m1064 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- Number of encoded field elements in a dense row list. -/
def words (n d R : Nat) : Nat := R * lenD n d

/-- The point extractor has a fixed destination region determined by the format. -/
def destination (n d R : Nat) : Nat := inBase n d R

/-- Set the copy length and copy the complete row block. -/
def program (n d R src : Nat) : Com :=
  .seq (.assign names.q.N (.lit (words n d R)))
    (copyLoop (fieldMacros anchor_m1064) names.q
      (.lit (destination n d R)) (.lit src))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- Exact cost of the ABI materialization. -/
def cost (n d R src : Nat) : Nat :=
  2 + copyCost (fieldMacros F)
    (.lit (destination n d R)) (.lit src) (words n d R)

/-- Actual IMP materialization of `Problem18ConcretePointStep.Input` from any
contiguous source block containing the same dense rows. -/
theorem run (n d B Sn src : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hz : val F canonical names.q.WS σ 0 = 0)
    (hsrc : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical names.q.WS σ (src + u * lenD n d + k) =
        read vs[u] ⟨k, hk⟩)
    (hword : words n d vs.length < B)
    (hdst : Problem18ConcretePointStep20261002.size n d vs.length ≤ Sn)
    (hsource : src + words n d vs.length ≤ Sn)
    (hdisjoint : destination n d vs.length + words n d vs.length ≤ src ∨
      src + words n d vs.length ≤ destination n d vs.length)
    (hcount : vs.length < B)
    (hmult : lenM n (E n d) < B)
    (hrow : lenD n d < B) :
    ∃ τ, Run B (program n d vs.length src) σ τ (cost F n d vs.length src) ∧
      Input F n d B vs τ ∧
      (∀ x, x ∉ regNames canonical → x ≠ names.q.j → x ≠ names.q.N →
        τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hq := names_valid.q
  have hNreg : names.q.N ∉ regNames canonical := by decide
  have hNws : names.q.N ≠ names.q.WS := by decide
  let σ₀ := σ.setVar names.q.N (words n d vs.length)
  have hr₀ : Run B (.assign names.q.N (.lit (words n d vs.length))) σ σ₀ 2 :=
    Run.assign (evalB_lit hword)
  have hS₀ : Slots F canonical names.q.WS Sn B σ₀ :=
    hS.setVar F canonical hNreg hNws _
  have hz₀ : val F canonical names.q.WS σ₀ 0 = 0 := by
    rw [val_setVar F canonical hNws]
    exact hz
  have hsrc₀ : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical names.q.WS σ₀ (src + u * lenD n d + k) =
        read vs[u] ⟨k, hk⟩ := by
    intro u hu k hk
    rw [val_setVar F canonical hNws]
    exact hsrc u hu k hk
  have hN₀ : σ₀.vars names.q.N = words n d vs.length := by
    simp [σ₀, vars_setVar]
  have hcopyfit : destination n d vs.length + words n d vs.length ≤ Sn := by
    change destination n d vs.length + words n d vs.length + 1 ≤ Sn at hdst
    omega
  have hdestPos : 0 < destination n d vs.length := by
    unfold destination inBase outBase coef qry Problem18ConcretePointStep20261002.src rowStart R
    omega
  have hdestB : destination n d vs.length < B := by
    have := hS.slots_word
    omega
  have hsrcB : src < B := by
    have := hS.slots_word
    omega
  obtain ⟨τ, hr₁, hSτ, hcopy, hframe, hvars, -, -, hi, ho⟩ :=
    copy_run (fieldMacros F) names.q hq [] (by simp)
      (.lit (destination n d vs.length)) (.lit src) trivial trivial hS₀
      (evalB_lit hdestB)
      (evalB_lit hsrcB)
      hN₀ hcopyfit hsource hdisjoint
  have hzeroτ : val F canonical names.q.WS τ 0 = 0 := by
    rw [hframe 0 (by have := hS.slots_word; omega) (Or.inl hdestPos)]
    exact hz₀
  have hrowsτ : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical names.q.WS τ
        (destination n d vs.length + u * lenD n d + k) =
          read vs[u] ⟨k, hk⟩ := by
    intro u hu k hk
    have hidx : u * lenD n d + k < words n d vs.length := by
      unfold words
      have hu' := Nat.mul_le_mul_right (lenD n d) (Nat.succ_le_of_lt hu)
      rw [Nat.succ_mul] at hu'
      omega
    rw [show destination n d vs.length + u * lenD n d + k =
      destination n d vs.length + (u * lenD n d + k) by omega,
      hcopy _ hidx]
    simpa only [Nat.add_assoc] using hsrc₀ u hu k hk
  refine ⟨τ, ?_, ?_, ?_, hi, ho⟩
  · have hc : (fieldMacros anchor_m1064).copy = (fieldMacros F).copy := rfl
    simpa [program, cost, copyLoop, copyBody, hc] using hr₀.seq hr₁
  · refine ⟨?_, hzeroτ, ?_, hcount, hmult, hrow⟩
    · refine ⟨hSτ.base, hSτ.ws_reg, ?_, ?_, ?_, ?_⟩
      · have hm := Nat.mul_le_mul_right F.e hdst
        exact (Nat.add_le_add_left hm _).trans hSτ.fit
      · rcases hSτ.modulus_apart with hm | hm
        · exact Or.inl hm
        · right
          have hmul := Nat.mul_le_mul_right F.e hdst
          exact (Nat.add_le_add_left hmul _).trans hm
      · intro s hs
        exact hSτ.canon s (lt_of_lt_of_le hs hdst)
      · exact lt_of_le_of_lt hdst hSτ.slots_word
    · intro u hu k hk
      simpa only [destination] using hrowsτ u hu k hk
  · intro x hx hxj hxN
    rw [hvars x hx hxj]
    simp only [σ₀, vars_setVar, if_neg hxN]

end
end Mathproof.Problem18ConcretePointInputLoader20261002
end

-- Module 1069/1686: Mathproof.Meta.Problem18ConcreteFiniteParameterSolver20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteFiniteParameterSolver20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteSolverDecisionCost20261002 Problem18IMPConcreteEliminationBounds20261001
noncomputable section

def geoNames : GNames := ⟨"P34.geo.t","P34.geo.R","P34.geo.in","P34.geo.out","P34.answer","P34.geo.k"⟩
theorem geoNames_valid : geoNames.Valid canonical names.q := by
  constructor
  · decide
  · simp [geoNames,GNames.list,regNames,scalarNames,canonical,extraNames] <;> decide

def reserve (n d count : Nat) : Nat :=
  rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
    ((count+n)*lenM n (geoE n (frobeniusDegree n d)))

def wordConstant (n d count : Nat) : Nat :=
  slots n d count (reserve n d count)+count+n+lenM n (eliminantShift n d)+lenD n d+
    lenM n (geoE n (frobeniusDegree n d))+rowLength n d+1

def program (n d count : Nat) : Com :=
  .seq (Problem18ConcreteSolverSetup20261002.program n d count (reserve n d count))
    (Problem18ConcreteSolverDecision20261002.program names geoNames n d count (reserve n d count))

def coefficient (n d count : Nat) : Nat := decisionCoeff n d count+19

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- A physical dense input layout and word bounds, with no solver, oracle,
certificate, mathematical decision, or execution supplied as a hypothesis. -/
structure Input (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS (slots n d vs.length (reserve n d vs.length)) B σ
  zero : val F canonical names.q.WS σ 0=0
  rows : ∀ u (hu : u<vs.length) k (hk : k<lenD n d),
    val F canonical names.q.WS σ
      (original n d vs.length (reserve n d vs.length)+u*lenD n d+k)=read vs[u] ⟨k,hk⟩
  cardinal : σ.vars names.qr=Fintype.card K
  cardinal_word : Fintype.card K<B
  format_word : wordConstant n d vs.length<B
  tape : σ.InpBounded B

/-- One fixed native program for each format, with complete automatic setup,
correctness, and an explicit bound on its native instruction cost. -/
theorem run (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Input F n d B vs σ) :
    ∃ τ, Run B (program n d vs.length) σ τ
        (macroBudget F*coefficient n d vs.length*((Fintype.card K).size+1)) ∧
      (τ.vars geoNames.z=1 ↔ (finiteRationalDecide (Fintype.card K) d vs).1=true) ∧
      τ.vars geoNames.z≤1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hb:=h.format_word
  unfold wordConstant at hb
  obtain ⟨σ1,hr1,hL1,hframe1,hi1,ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F n d (reserve n d vs.length) (Fintype.card K) B vs σ
      h.slots h.zero h.rows h.cardinal h.cardinal_word (by omega) (by omega) (by omega) h.tape
  obtain ⟨τ,hr2,hans,hansB,hi2,ho2⟩ :=
    Problem18ConcreteSolverDecision20261002.decision_run F names names_valid geoNames geoNames_valid
      n d (reserve n d vs.length) (Fintype.card K) B vs σ1 hL1 le_rfl (by omega) (by omega) (by omega)
  refine ⟨τ,(hr1.seq hr2).mono ?_,hans,hansB,hi2.trans hi1,ho2.trans ho1⟩
  have hc:=decision_cost F names geoNames n d vs.length (reserve n d vs.length) (Fintype.card K)
  have h1 : 1 ≤ macroBudget F := (concrete_costBound F).one
  unfold coefficient
  nlinarith

/-- Exact rational-point decision on every finite geometric locus, including
singular/nonreduced systems and the empty locus, using the actual native program. -/
theorem run_correct (n d B : Nat) (vs : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hfin : (MvPolynomial.zeroLocus (AlgebraicClosure K)
      (Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
        (fs.toFinset : Set (MvPolynomial (Fin n) K)))).Finite)
    (σ : Env) (h : Input F n d B vs σ) :
    ∃ τ, Run B (program n d vs.length) σ τ
        (macroBudget F*coefficient n d vs.length*((Fintype.card K).size+1)) ∧
      (τ.vars geoNames.z=1 ↔ ∃ y : Fin n→K,∀ f∈fs,MvPolynomial.eval y f=0) ∧
      τ.vars geoNames.z≤1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,ha,hb,hi,ho⟩:=run F n d B vs σ h
  exact ⟨τ,hr,ha.trans (finiteRationalDecide_correct (Fintype.card K) d rfl vs fs hv hfin),hb,hi,ho⟩

end
end Mathproof.Problem18ConcreteFiniteParameterSolver20261002
end

-- Module 1070/1686: Mathproof.Meta.Problem18ConcreteDecisionPointBridge20261002
section
/-! Concrete finite-field decision followed by point-extractor ABI loading. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteDecisionPointBridge20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPPivot20261001 Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPGeometric20261001
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverCoordinates20261002
open Problem18ConcreteSolverSystem20261002
open Problem18ConcreteSolverDecision20261002
open Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteFiniteParameterSolver20261002 (geoNames geoNames_valid)
open Mathproof.Problem18ConcretePointStep20261002
open Mathproof.Problem18ConcretePointInputLoader20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- Decide the system with actual IMP code, retain its concrete Frobenius rows,
and copy those rows into the exact point-extractor layout. -/
def program (n d reserve R Q : Nat) : Com :=
  .seq (Problem18ConcreteSolverDecision20261002.program
      names geoNames n d R reserve)
    (Problem18ConcretePointInputLoader20261002.program n
      (frobeniusDegree n d) (R + n) (system n d R reserve))

def cost (n d reserve R Q : Nat) : Nat :=
  Problem18ConcreteSolverDecision20261002.cost
      F names geoNames n d R reserve Q +
    Problem18ConcretePointInputLoader20261002.cost F n
      (frobeniusDegree n d) (R + n) (system n d R reserve)

theorem run (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F names n d reserve Q B vs σ)
    (hreserve : rowStart
      (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
      ((vs.length + n) * lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length + n < B)
    (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B)
    (hpointSize : Problem18ConcretePointStep20261002.size n
      (frobeniusDegree n d) (vs.length + n) ≤ slots n d vs.length reserve)
    (hpointMult : lenM n
      (Problem18ConcretePointStep20261002.E n (frobeniusDegree n d)) < B)
    (hdisjoint :
      Problem18ConcretePointInputLoader20261002.destination n
          (frobeniusDegree n d) (vs.length + n) +
          Problem18ConcretePointInputLoader20261002.words n
            (frobeniusDegree n d) (vs.length + n) ≤
        system n d vs.length reserve ∨
      system n d vs.length reserve +
          Problem18ConcretePointInputLoader20261002.words n
            (frobeniusDegree n d) (vs.length + n) ≤
        Problem18ConcretePointInputLoader20261002.destination n
          (frobeniusDegree n d) (vs.length + n)) :
    ∃ τ, Run B (program n d reserve vs.length Q) σ τ
        (cost F n d reserve vs.length Q) ∧
      Problem18ConcretePointStep20261002.Input F n (frobeniusDegree n d) B
        (frobeniusSystem Q d vs) τ ∧
      (τ.vars geoNames.z = 1 ↔ (finiteRationalDecide Q d vs).1 = true) ∧
      τ.vars geoNames.z ≤ 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ, hr₁, hans, hansB, hSξ, hzξ, hrowsξ, hi₁, ho₁⟩ :=
    Mathproof.Problem18ConcreteSolverSystemFrame20261002.decision_run_system
      F names names_valid geoNames geoNames_valid n d reserve Q B vs σ h
      hreserve hRB hmB hLoB
  let fs := frobeniusSystem Q d vs
  have hlen : fs.length = vs.length + n := by
    simp [fs, frobeniusSystem, coordinateSteps]
  have hsource : system n d vs.length reserve +
      Problem18ConcretePointInputLoader20261002.words n
        (frobeniusDegree n d) fs.length ≤ slots n d vs.length reserve := by
    rw [hlen]
    unfold Problem18ConcretePointInputLoader20261002.words
    rw [show lenD n (frobeniusDegree n d) = rowLength n d by rfl]
    unfold slots original
    omega
  have hword : Problem18ConcretePointInputLoader20261002.words n
      (frobeniusDegree n d) fs.length < B := by
    have hs := hSξ.slots_word
    omega
  have hcount : fs.length < B := by rw [hlen]; exact hRB
  have hrow : lenD n (frobeniusDegree n d) < B := by
    simpa [lenD, rowLength] using hLoB
  obtain ⟨τ, hr₂, hInput, hvars, hi₂, ho₂⟩ :=
    Problem18ConcretePointInputLoader20261002.run F n (frobeniusDegree n d) B
      (slots n d vs.length reserve) (system n d vs.length reserve) fs ξ hSξ
      hzξ
      (by
        intro u hu k hk
        simpa [fs, lenD, rowLength] using hrowsξ u hu ⟨k, hk⟩)
      hword (by simpa only [hlen] using hpointSize) hsource
      (by simpa only [hlen] using hdisjoint) hcount hpointMult hrow
  have hz : τ.vars geoNames.z = ξ.vars geoNames.z :=
    hvars geoNames.z (by decide) (by decide) (by decide)
  refine ⟨τ, ?_, hInput, ?_, ?_, hi₂.trans hi₁, ho₂.trans ho₁⟩
  · simpa only [program, cost, hlen] using hr₁.seq hr₂
  · rw [hz]
    exact hans
  · rw [hz]
    exact hansB

end
end Mathproof.Problem18ConcreteDecisionPointBridge20261002
end

-- Module 1072/1686: Mathproof.Meta.Problem18ConcreteClauseDecision20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteClauseDecision20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFiniteParameterSolver20261002 (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
noncomputable section
def anchor_m1071 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def reserve {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  max (Problem18ConcreteFiniteParameterSolver20261002.reserve (m+1) (clauseDeg cl) (sysExprs cl).length)
    (5+c0+D)

def inputBase {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  original (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D)

def size {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  slots (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D)

def program {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Com :=
  .seq (clauseLoadCom (fieldMacros anchor_m1071) names.q names.fn.ci (.lit 5) (.lit (5+c0))
    (.lit (inputBase cl D)) (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0)
    (.seq (Problem18ConcreteSolverSetup20261002.program (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D))
      (Problem18ConcreteSolverDecision20261002.program names geoNames (m+1) (clauseDeg cl)
        (sysExprs cl).length (reserve cl D)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def cost {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  clauseLoadCost (fieldMacros F) (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
    (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0+
  (19+Problem18ConcreteSolverDecision20261002.cost F names geoNames (m+1) (clauseDeg cl)
    (sysExprs cl).length (reserve cl D) (Fintype.card K))

/-- Evaluate the actual coefficient expressions and then run the concrete
finite-parameter solver. The input is the coefficient data, not pre-evaluated equations. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D B : Nat) (a : Fin c0→K) (σ : Env)
    (hS : Slots F canonical names.q.WS (size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hQ : σ.vars names.qr=Fintype.card K) (hQB : Fintype.card K<B)
    (hb : ∀ p∈sysExprs cl,∀ e∈rowExprs p (clauseDeg cl),polyDepth e ≤ D ∧ constBound e<B)
    (ha : ∀i:Fin c0,val F canonical names.q.WS σ (5+i.val)=a i)
    (hwords : (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
      lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (frobeniusDegree (m+1) (clauseDeg cl)))+
      rowLength (m+1) (clauseDeg cl)<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program cl D) σ τ (cost F cl D) ∧
      (τ.vars geoNames.z=1 ↔ (clauseRun cl a).1=true) ∧ τ.vars geoNames.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have hres : 5+c0+D ≤ reserve cl D:=le_max_right _ _
  have hrs : reserve cl D ≤ source (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D):=le_max_left _ _
  have hprefix : 5+c0+D ≤ inputBase cl D := by
    unfold inputBase original system temp2 temp1 residueBase coefficients query
    omega
  have hfit : inputBase cl D+(sysExprs cl).length*lenD (m+1) (clauseDeg cl)<size cl D := by
    unfold size slots inputBase; omega
  have hciS : names.fn.ci ∉ regNames canonical := by decide
  have hciW : names.fn.ci ≠ names.q.WS := by decide
  obtain ⟨σ0,hr0,hS0,hrows0,hframe0,hreg0,harr0,hi0,ho0⟩ :=
    clauseRows_run (fieldMacros F) names.q names.fn.ci hciS hciW (.lit 5) (.lit (5+c0))
      (.lit (inputBase cl D)) [] (by simp) trivial trivial trivial cl a (D:=D)
      le_rfl hprefix hS (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega))
      (by exact Nat.le_of_lt hfit) hb ha
  let vs := (clauseRows cl a).map Prod.fst
  have hvs : vs.length=(sysExprs cl).length := by simp [vs,clauseRows]
  have hz0 : val F canonical names.q.WS σ0 0=0 :=
    (hframe0 0 (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hz
  have hQ0 : σ0.vars names.qr=Fintype.card K :=
    (hreg0 names.qr names_valid.qr.1 (by decide)).trans hQ
  obtain ⟨σ1,hr1,hL1,hv1,hi1,ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F (m+1) (clauseDeg cl) (reserve cl D) (Fintype.card K) B vs σ0
      (by simpa only [hvs,size] using hS0) hz0
      (by intro u hu k hk; simpa only [vs,List.getElem_map,hvs,inputBase,lenD] using hrows0 u
            (by simpa only [vs,List.length_map] using hu) ⟨k,hk⟩)
      hQ0 hQB (by rw [hvs]; omega) (by omega) (by omega)
      (by simpa only [Env.InpBounded,hi0] using htape)
  have hreserve : Problem18ConcreteFiniteParameterSolver20261002.reserve (m+1) (clauseDeg cl) vs.length ≤ reserve cl D := by
    rw [hvs]; exact le_max_left _ _
  obtain ⟨τ,hr2,hans,hansB,hi2,ho2⟩ :=
    Problem18ConcreteSolverDecision20261002.decision_run F names names_valid geoNames geoNames_valid
      (m+1) (clauseDeg cl) (reserve cl D) (Fintype.card K) B vs σ1 hL1 hreserve
      (by rw [hvs]; omega) (by omega) (by omega)
  refine ⟨τ,?_,hans,hansB,hi2.trans (hi1.trans hi0),ho2.trans (ho1.trans ho0)⟩
  simpa only [program,cost,clauseLoadCom_uniform anchor_m1071 F,hvs,lenD] using hr0.seq (hr1.seq hr2)

end
end Mathproof.Problem18ConcreteClauseDecision20261002
end

-- Module 1073/1686: Mathproof.Meta.Problem18ConcreteClausePointBridge20261002
section
/-! Actual coefficient evaluation followed by decision and point-extractor loading. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteClausePointBridge20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFiniteParameterSolver20261002 (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18ConcreteClauseDecision20261002
open Problem18ConcretePointStep20261002

noncomputable section

def anchor_m1072 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- Evaluate one eliminated clause, decide it, and retain its concrete Frobenius
system in the exact point-extractor ABI. -/
def program {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D Q : Nat) : Com :=
  .seq (clauseLoadCom (fieldMacros anchor_m1072) names.q names.fn.ci (.lit 5) (.lit (5 + c0))
      (.lit (inputBase cl D)) (lenD (m + 1) (clauseDeg cl))
      (clauseDeg cl) (sysExprs cl) 0)
    (.seq (Problem18ConcreteSolverSetup20261002.program
        (m + 1) (clauseDeg cl) (sysExprs cl).length (reserve cl D))
      (Problem18ConcreteDecisionPointBridge20261002.program
        (m + 1) (clauseDeg cl) (reserve cl D) (sysExprs cl).length Q))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

def cost {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D : Nat) : Nat :=
  clauseLoadCost (fieldMacros F) (.lit 5) (.lit (5 + c0)) (.lit (inputBase cl D))
      (lenD (m + 1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0 +
    19 + Problem18ConcreteDecisionPointBridge20261002.cost F
      (m + 1) (clauseDeg cl) (reserve cl D) (sysExprs cl).length (Fintype.card K)

/-- Kernel-checked end-to-end bridge from runtime coefficient data to the
point-system consumed by the collision-child extractor. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (σ : Env)
    (hS : Slots F canonical names.q.WS (Problem18ConcreteClauseDecision20261002.size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0 = 0)
    (hQ : σ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS σ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : σ.InpBounded B)
    (hpointSize : Problem18ConcretePointStep20261002.size (m + 1)
      (frobeniusDegree (m + 1) (clauseDeg cl))
      (frobeniusSystem (Fintype.card K) (clauseDeg cl)
        ((clauseRows cl a).map Prod.fst)).length ≤
        Problem18ConcreteClauseDecision20261002.size cl D)
    (hpointMult : lenM (m + 1)
      (Problem18ConcretePointStep20261002.E (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) < B)
    (hdisjoint :
      Problem18ConcretePointInputLoader20261002.destination (m + 1)
          (frobeniusDegree (m + 1) (clauseDeg cl))
          (frobeniusSystem (Fintype.card K) (clauseDeg cl)
            ((clauseRows cl a).map Prod.fst)).length +
          Problem18ConcretePointInputLoader20261002.words (m + 1)
            (frobeniusDegree (m + 1) (clauseDeg cl))
            (frobeniusSystem (Fintype.card K) (clauseDeg cl)
              ((clauseRows cl a).map Prod.fst)).length ≤
        system (m + 1) (clauseDeg cl) (sysExprs cl).length (reserve cl D) ∨
      system (m + 1) (clauseDeg cl) (sysExprs cl).length (reserve cl D) +
          Problem18ConcretePointInputLoader20261002.words (m + 1)
            (frobeniusDegree (m + 1) (clauseDeg cl))
            (frobeniusSystem (Fintype.card K) (clauseDeg cl)
              ((clauseRows cl a).map Prod.fst)).length ≤
        Problem18ConcretePointInputLoader20261002.destination (m + 1)
          (frobeniusDegree (m + 1) (clauseDeg cl))
          (frobeniusSystem (Fintype.card K) (clauseDeg cl)
            ((clauseRows cl a).map Prod.fst)).length) :
    ∃ τ, Run B (program cl D (Fintype.card K)) σ τ (cost F cl D) ∧
      Problem18ConcretePointStep20261002.Input F (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl)) B
        (frobeniusSystem (Fintype.card K) (clauseDeg cl)
          ((clauseRows cl a).map Prod.fst)) τ ∧
      (τ.vars geoNames.z = 1 ↔ (clauseRun cl a).1 = true) ∧
      τ.vars geoNames.z ≤ 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hprefix : 5 + c0 + D ≤ inputBase cl D := by
    unfold inputBase original system temp2 temp1 residueBase coefficients query
    have hres : 5 + c0 + D ≤ reserve cl D := le_max_right _ _
    have hrs : reserve cl D ≤ source (m + 1) (clauseDeg cl)
        (sysExprs cl).length (reserve cl D) := le_max_left _ _
    omega
  have hfit : inputBase cl D + (sysExprs cl).length *
      lenD (m + 1) (clauseDeg cl) <
        Problem18ConcreteClauseDecision20261002.size cl D := by
    simpa only [Problem18ConcreteClauseDecision20261002.size, slots, inputBase] using
      Nat.lt_succ_self (inputBase cl D +
        (sysExprs cl).length * lenD (m + 1) (clauseDeg cl))
  have hciS : names.fn.ci ∉ regNames canonical := by decide
  have hciW : names.fn.ci ≠ names.q.WS := by decide
  obtain ⟨σ0, hr0, hS0, hrows0, hframe0, hreg0, -, hi0, ho0⟩ :=
    clauseRows_run (fieldMacros F) names.q names.fn.ci hciS hciW
      (.lit 5) (.lit (5 + c0)) (.lit (inputBase cl D)) [] (by simp)
      trivial trivial trivial cl a (D := D) le_rfl hprefix hS
      (evalB_lit (by omega)) (evalB_lit (by omega))
      (evalB_lit (by omega)) (by exact Nat.le_of_lt hfit) hb ha
  let vs := (clauseRows cl a).map Prod.fst
  have hvs : vs.length = (sysExprs cl).length := by
    simp [vs, clauseRows]
  have hz0 : val F canonical names.q.WS σ0 0 = 0 :=
    (hframe0 0 (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hz
  have hQ0 : σ0.vars names.qr = Fintype.card K :=
    (hreg0 names.qr names_valid.qr.1 (by decide)).trans hQ
  obtain ⟨σ1, hr1, hL1, -, hi1, ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F (m + 1) (clauseDeg cl)
      (reserve cl D) (Fintype.card K) B vs σ0
      (by simpa only [hvs, Problem18ConcreteClauseDecision20261002.size] using hS0) hz0
      (by
        intro u hu k hk
        simpa only [vs, List.getElem_map, hvs, inputBase, lenD] using
          hrows0 u (by simpa only [vs, List.length_map] using hu) ⟨k, hk⟩)
      hQ0 hQB (by rw [hvs]; omega) (by omega) (by omega)
      (by simpa only [Env.InpBounded, hi0] using htape)
  have hreserve : Problem18ConcreteFiniteParameterSolver20261002.reserve
      (m + 1) (clauseDeg cl) vs.length ≤ reserve cl D := by
    rw [hvs]
    exact le_max_left _ _
  obtain ⟨τ, hr2, hInput, hans, hansB, hi2, ho2⟩ :=
    Problem18ConcreteDecisionPointBridge20261002.run F
      (m + 1) (clauseDeg cl) (reserve cl D) (Fintype.card K) B vs σ1 hL1
      hreserve (by rw [hvs]; omega) (by omega) (by omega)
      (by
        simpa [vs, hvs, Problem18ConcreteClauseDecision20261002.size,
          frobeniusSystem, coordinateSteps, clauseRows] using hpointSize) hpointMult
      (by
        simpa [vs, hvs, frobeniusSystem, coordinateSteps, clauseRows] using
          hdisjoint)
  refine ⟨τ, ?_, ?_, ?_, hansB, hi2.trans (hi1.trans hi0),
    ho2.trans (ho1.trans ho0)⟩
  · simp only [program, cost]
    rw [clauseLoadCom_uniform anchor_m1072 F]
    simpa only [hvs, lenD, Nat.add_assoc] using hr0.seq (hr1.seq hr2)
  · simpa only [vs] using hInput
  · simpa only [clauseRun, vs] using hans

end
end Mathproof.Problem18ConcreteClausePointBridge20261002
end

-- Module 1076/1686: Mathproof.Meta.Problem18ConcreteClausePolynomial20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcreteClausePolynomial20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFiniteParameterSolver20261002 (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001 Problem18ConcreteClauseDecision20261002
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ConcreteClauseCost20261002 Problem18ConcreteSolverDecisionCost20261002
noncomputable section

def coefficient {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) : Nat :=
  clauseCoefficient (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
    (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0+
  19+decisionCoeff (m+1) (clauseDeg cl) (sysExprs cl).length

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem cost_bound {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D : Nat) :
    cost F cl D ≤ macroBudget F*coefficient cl D*((Fintype.card K).size+1) := by
  have hl:=clause_cost F (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
    (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0
  have hd:=decision_cost F names geoNames (m+1) (clauseDeg cl) (sysExprs cl).length
    (Problem18ConcreteClauseDecision20261002.reserve cl D) (Fintype.card K)
  have h1: 1 ≤ macroBudget F := (concrete_costBound F).one
  have hs:=Nat.le_mul_of_pos_right
    (macroBudget F*clauseCoefficient (.lit 5) (.lit (5+c0)) (.lit (inputBase cl D))
      (lenD (m+1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0)
    (show 0<(Fintype.card K).size+1 by omega)
  unfold cost coefficient
  nlinarith

theorem run_bounded {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D B : Nat) (a : Fin c0→K) (σ : Env)
    (hS : Slots F canonical names.q.WS (size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hQ : σ.vars names.qr=Fintype.card K) (hQB : Fintype.card K<B)
    (hb : ∀ p∈sysExprs cl,∀ e∈rowExprs p (clauseDeg cl),polyDepth e ≤ D ∧ constBound e<B)
    (ha : ∀i:Fin c0,val F canonical names.q.WS σ (5+i.val)=a i)
    (hwords : (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
      lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (frobeniusDegree (m+1) (clauseDeg cl)))+
      rowLength (m+1) (clauseDeg cl)<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program cl D) σ τ (macroBudget F*coefficient cl D*((Fintype.card K).size+1)) ∧
      (τ.vars geoNames.z=1 ↔ (clauseRun cl a).1=true) ∧ τ.vars geoNames.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,ha,hz,hi,ho⟩:=Problem18ConcreteClauseDecision20261002.run F cl D B a σ hS hz hQ hQB hb ha hwords htape
  exact ⟨τ,hr.mono (cost_bound F cl D),ha,hz,hi,ho⟩

end
end Mathproof.Problem18ConcreteClausePolynomial20261002
end

-- Module 1077/1686: Mathproof.Meta.Problem18ConcreteSolverArrayScope20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverArrayScope20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPElim20261001
open Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPConst20261001
open Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPCertRows20261001
open Problem18ClaudeIMPCert20261001
open Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPMulX20261001
open Problem18ClaudeIMPResidue20261001
open Problem18ClaudeIMPFrobenius20261001
open Problem18ClaudeIMPFrobRow20261001
open Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeIMPGeometric20261001
open Problem18ClaudeIMPGather20261001
open Problem18ClaudeIMPConsts20261001
open Problem18ClaudePolyExprCom20261001
noncomputable section

def Scoped (r : FieldNames) (c : Com) : Prop := arrayWrites c ⊆ {r.mem,r.scratch}
@[simp] theorem scope_skip (r : FieldNames) : Scoped r .skip := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_assign (r : FieldNames) (x : String) (e : Expr) : Scoped r (.assign x e) := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_store (r : FieldNames) (a b : Expr) : Scoped r (.store r.mem a b) := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_seq (r : FieldNames) (c d : Com) : Scoped r (.seq c d) ↔ Scoped r c ∧ Scoped r d := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_ite (r : FieldNames) (b : Cond) (c d : Com) : Scoped r (.ite b c d) ↔ Scoped r c ∧ Scoped r d := by simp [Scoped,arrayWrites,Finset.union_subset_iff]
@[simp] theorem scope_while (r : FieldNames) (b : Cond) (c : Com) : Scoped r (.while b c) ↔ Scoped r c := Iff.rfl
@[simp] theorem scope_call (r : FieldNames) (a b o : Expr) (c : Com) : Scoped r (call r a b o c) ↔ Scoped r c := by simp [call]
@[simp] theorem scope_mcall (r : FieldNames) (q : RNames) (c : Com) (a b o : Expr) : Scoped r (mcall r q c a b o) ↔ Scoped r c := by simp [mcall]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}
structure ScopedMacros (M : FieldMacros F r) : Prop where
  copy : Scoped r M.copy
  add : Scoped r M.add
  neg : Scoped r M.neg
  sub : Scoped r M.sub
  mul : Scoped r M.mul
  inv : Scoped r M.inv
  pow : Scoped r M.pow
  eq : Scoped r M.eq

theorem field_scoped (F : FieldPresentation K) : ScopedMacros (fieldMacros F) := by
  constructor <;> dsimp only [fieldMacros] <;> unfold Scoped <;> decide

@[simp] theorem scope_gather (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (S O : Expr) (tbl : List (Option Nat)) (j : Nat) : Scoped r (gatherCom M q S O tbl j) := by
  induction tbl generalizing j with
  | nil => simp [gatherCom]
  | cons a as ih => simp [gatherCom,hM.copy,ih]

@[simp] theorem scope_IMPAxpy_axpyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPAxpy20261001.axpyBody M q D S) := by
  simp [Problem18ClaudeIMPAxpy20261001.axpyBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPAxpy_axpyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPAxpy20261001.axpyLoop M q D S) := by
  simp [Problem18ClaudeIMPAxpy20261001.axpyLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCopy_copyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCopy20261001.copyBody M q D S) := by
  simp [Problem18ClaudeIMPCopy20261001.copyBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCopy_copyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCopy20261001.copyLoop M q D S) := by
  simp [Problem18ClaudeIMPCopy20261001.copyLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPPivot_pivotBody (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPPivot20261001.pivotBody M q) := by
  simp [Problem18ClaudeIMPPivot20261001.pivotBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPPivot_pivotLoop (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPPivot20261001.pivotLoop M q) := by
  simp [Problem18ClaudeIMPPivot20261001.pivotLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPElim_rowElimBody (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPElim20261001.rowElimBody M q) := by
  simp [Problem18ClaudeIMPElim20261001.rowElimBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPElim_elimPhase (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPElim20261001.elimPhase M q) := by
  simp [Problem18ClaudeIMPElim20261001.elimPhase,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPReduce_stepBody (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPReduce20261001.stepBody M q) := by
  simp [Problem18ClaudeIMPReduce20261001.stepBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPReduce_reduceLoop (M : FieldMacros F r) (q : RNames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPReduce20261001.reduceLoop M q) := by
  simp [Problem18ClaudeIMPReduce20261001.reduceLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPZero_zeroBody (M : FieldMacros F r) (q : RNames) (z k : String) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPZero20261001.zeroBody M q z k) := by
  simp [Problem18ClaudeIMPZero20261001.zeroBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPZero_zeroTest (M : FieldMacros F r) (q : RNames) (z k : String) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPZero20261001.zeroTest M q z k) := by
  simp [Problem18ClaudeIMPZero20261001.zeroTest,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPConst_constBody (r : FieldNames) (q : RNames) (ci : String) (S : Expr) :
    Scoped r (Problem18ClaudeIMPConst20261001.constBody r q ci S) := by
  simp [Problem18ClaudeIMPConst20261001.constBody]

@[simp] theorem scope_IMPConst_constLoad (r : FieldNames) (q : RNames) (ci : String) (S : Expr) (v : ℕ) :
    Scoped r (Problem18ClaudeIMPConst20261001.constLoad r q ci S v) := by
  simp [Problem18ClaudeIMPConst20261001.constLoad]

@[simp] theorem scope_constE (r : FieldNames) (q : RNames) (ci : String) (S V : Expr) :
    Scoped r (constLoadE r q ci S V) := by simp [constLoadE]
@[simp] theorem scope_consts (r : FieldNames) (q : RNames) (ci : String) (S : Expr)
    (vs : List Nat) (j : Nat) : Scoped r (constsCom r q ci S vs j) := by
  induction vs generalizing j with
  | nil => simp [constsCom]
  | cons a as ih => simp [constsCom,ih]

@[simp] theorem scope_IMPCertBuild_fillBody (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.fillBody r q an base) := by
  simp [Problem18ClaudeIMPCertBuild20261001.fillBody]

@[simp] theorem scope_IMPCertBuild_fillLoop (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.fillLoop r q an base) := by
  simp [Problem18ClaudeIMPCertBuild20261001.fillLoop]

@[simp] theorem scope_IMPCertBuild_mapBody (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) (hc : Scoped r c) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.mapBody r q c D S) := by
  simp [Problem18ClaudeIMPCertBuild20261001.mapBody,hc]

@[simp] theorem scope_IMPCertBuild_mapLoop (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) (hc : Scoped r c) :
    Scoped r (Problem18ClaudeIMPCertBuild20261001.mapLoop r q c D S) := by
  simp [Problem18ClaudeIMPCertBuild20261001.mapLoop,hc]

@[simp] theorem scope_IMPCertRows_buildBody (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCertRows20261001.buildBody M q an) := by
  simp [Problem18ClaudeIMPCertRows20261001.buildBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCertRows_buildLoop (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCertRows20261001.buildLoop M q an) := by
  simp [Problem18ClaudeIMPCertRows20261001.buildLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPCert_certCom (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPCert20261001.certCom M q an) := by
  simp [Problem18ClaudeIMPCert20261001.certCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_macGathers (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (mn : MNames) (n d E : Nat) (as : List (FinExponent n)) (j : Nat) :
    Scoped r (macGathers M q mn n d E as j) := by
  induction as generalizing j with
  | nil => simp [macGathers]
  | cons a as ih => simp [macGathers,hM,ih]

@[simp] theorem scope_IMPMacaulay_macBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : Nat) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMacaulay20261001.macBody M q mn n d E) := by
  simp [Problem18ClaudeIMPMacaulay20261001.macBody,hM]

@[simp] theorem scope_IMPMacaulay_macLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMacaulay20261001.macLoop M q mn n d E) := by
  simp [Problem18ClaudeIMPMacaulay20261001.macLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPMulX_mulXBody (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMulX20261001.mulXBody M q j C W O D T) := by
  simp [Problem18ClaudeIMPMulX20261001.mulXBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPMulX_mulXCom (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPMulX20261001.mulXCom M q j C W O D T) := by
  simp [Problem18ClaudeIMPMulX20261001.mulXCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPResidue_mulModBody (M : FieldMacros F r) (q : RNames) (mj xj : String) (C Qe A X1 X2 : Expr)
    (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPResidue20261001.mulModBody M q mj xj C Qe A X1 X2 D) := by
  simp [Problem18ClaudeIMPResidue20261001.mulModBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPResidue_mulModCom (M : FieldMacros F r) (q : RNames) (mj xj : String) (C P Qe A X1 X2 : Expr)
    (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPResidue20261001.mulModCom M q mj xj C P Qe A X1 X2 D) := by
  simp [Problem18ClaudeIMPResidue20261001.mulModCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_oneCom (M : FieldMacros F r) (q : RNames) (ci : String) (A : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.oneCom M q ci A D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.oneCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_sqmulCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.sqmulCom M q fn C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.sqmulCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_stepBody (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.stepBody M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.stepBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_loopCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.loopCom M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.loopCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobenius_frobCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobenius20261001.frobCom M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.frobCom,Problem18ClaudeIMPHalve20261001.halveCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_subOneAt (M : FieldMacros F r) (q : RNames) (ci : String) (O T1 T2 : Expr) (p : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.subOneAt M q ci O T1 T2 p) := by
  simp [Problem18ClaudeIMPFrobRow20261001.subOneAt,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_frobRowCom (M : FieldMacros F r) (q : RNames) (ci : String) (Rr O T1 T2 : Expr)
    {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.frobRowCom M q ci Rr O T1 T2 Bdeg D i) := by
  simp [Problem18ClaudeIMPFrobRow20261001.frobRowCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]
  split_ifs <;> simp [hM]

@[simp] theorem scope_IMPFrobRow_negBody (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.negBody M q ci Src C) := by
  simp [Problem18ClaudeIMPFrobRow20261001.negBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_negLoadCom (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (D : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.negLoadCom M q ci Src C D) := by
  simp [Problem18ClaudeIMPFrobRow20261001.negLoadCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPFrobRow_frobRowFullCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPFrobRow20261001.frobRowFullCom M q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i) := by
  simp [Problem18ClaudeIMPFrobRow20261001.frobRowFullCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPRowGather_rgBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPRowGather20261001.rgBody M q mn Ls tbl) := by
  simp [Problem18ClaudeIMPRowGather20261001.rgBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPRowGather_rgLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPRowGather20261001.rgLoop M q mn Ls tbl) := by
  simp [Problem18ClaudeIMPRowGather20261001.rgLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem scope_IMPGeometric_geoCom (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d : ℕ) (hM : ScopedMacros M) :
    Scoped r (Problem18ClaudeIMPGeometric20261001.geoCom M q gn n d) := by
  simp [Problem18ClaudeIMPGeometric20261001.geoCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

end
end Mathproof.Problem18ConcreteSolverArrayScope20261002
end

-- Module 1078/1686: Mathproof.Meta.Problem18ConcreteSolverScopeAssembly20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverScopeAssembly20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ConcreteSolverArrayScope20261002
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPGeometric20261001
open Problem18ClaudeIMPFrobenius20261001 Problem18ClaudePolyExprCom20261001
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFiniteParameterSolver20261002 (geoNames)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18BoundedEncoding20260930 (PolyExpr)
noncomputable section

@[simp] theorem scope_point (q : RNames) (an : ANames) :
    Scoped canonical (Problem18ConcreteSolverPoint20261001.coordinateProgram q an) := by
  simp [Problem18ConcreteSolverPoint20261001.coordinateProgram,field_scoped]

@[simp] theorem scope_certificate (q : RNames) (mn : MNames) (an : ANames) (n d E R : Nat)
    (v : Vector Nat (R*lenL n d E)) (query : Vector Nat (lenL n d E)) :
    Scoped canonical (Problem18ConcreteSolverCertificate20261001.program q mn an n d E R v query) := by
  simp [Problem18ConcreteSolverCertificate20261001.program,field_scoped]

@[simp] theorem scope_eliminant (q : RNames) (mn : MNames) (an : ANames) (n d : Nat) (i : Fin n) :
    Scoped canonical (Problem18ConcreteSolverEliminant20261002.program q mn an n d i) := by
  simp [Problem18ConcreteSolverEliminant20261002.program]

@[simp] theorem scope_frob (q : RNames) (mn : MNames) (an : ANames) (fn : FNames) (qr : String)
    (a : Problem18ConcreteSolverFrobenius20261002.Region) (n d count ov : Nat) (i : Fin n) :
    Scoped canonical (Problem18ConcreteSolverFrobenius20261002.program q mn an fn qr a n d count ov i) := by
  simp [Problem18ConcreteSolverFrobenius20261002.program,
    Problem18ConcreteSolverFrobenius20261002.frobProgram,field_scoped]

@[simp] theorem scope_step (a : Names) (n d count reserve : Nat) (i : Fin n) :
    Scoped canonical (step a n d count reserve i) := by
  simp [step,Problem18ConcreteSolverControl20261002.accumulate]

@[simp] theorem scope_loop (a : Names) (n d count reserve k : Nat) :
    Scoped canonical (Problem18ConcreteSolverCoordinateLoop20261002.program a n d count reserve k) := by
  induction k with
  | zero => simp [Problem18ConcreteSolverCoordinateLoop20261002.program]
  | succ k ih =>
    simp only [Problem18ConcreteSolverCoordinateLoop20261002.program]
    split_ifs <;> simp [ih]

@[simp] theorem scope_system (a : Names) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverSystem20261002.copyProgram a n d count reserve) := by
  simp [Problem18ConcreteSolverSystem20261002.copyProgram,field_scoped]

@[simp] theorem scope_build (a : Names) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverBuild20261002.program a n d count reserve) := by
  simp [Problem18ConcreteSolverBuild20261002.program]

@[simp] theorem scope_finish (a : Names) (gn : GNames) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverDecision20261002.finish a gn n d count reserve) := by
  simp [Problem18ConcreteSolverDecision20261002.finish,field_scoped]

@[simp] theorem scope_decision (a : Names) (gn : GNames) (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverDecision20261002.program a gn n d count reserve) := by
  simp [Problem18ConcreteSolverDecision20261002.program]

@[simp] theorem scope_assignments (r : FieldNames) (xs : List (String × Expr)) :
    Scoped r (Problem18IMPAssignments20261002.program xs) := by
  induction xs with
  | nil => simp [Problem18IMPAssignments20261002.program]
  | cons a xs ih => rcases a with ⟨x,e⟩; simp [Problem18IMPAssignments20261002.program,ih]

@[simp] theorem scope_setup (n d count reserve : Nat) :
    Scoped canonical (Problem18ConcreteSolverSetup20261002.program n d count reserve) := by
  simp [Problem18ConcreteSolverSetup20261002.program]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

@[simp] theorem scope_op {c : Nat} (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (ci : String) (X T : Expr) (e : PolyExpr (Fin c) Int) (k : Nat) :
    Scoped r (opCode M q ci X T e k) := by
  induction e generalizing k with
  | var i => simp [opCode]
  | const z => simp [opCode]
  | add a b ia ib => simp [opCode,ia,ib,hM.add]
  | mul a b ia ib => simp [opCode,ia,ib,hM.mul]

@[simp] theorem scope_expr {c : Nat} (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (ci : String) (X O T : Expr) (e : PolyExpr (Fin c) Int) :
    Scoped r (polyExprCom M q ci X O T e) := by simp [polyExprCom,hM,hM.copy]

@[simp] theorem scope_vec {c : Nat} (M : FieldMacros F r) (hM : ScopedMacros M) (q : RNames)
    (ci : String) (X T O : Expr) (es : List (PolyExpr (Fin c) Int)) :
    Scoped r (polyVecCom M q ci X T O es) := by
  induction es generalizing O with
  | nil => simp [polyVecCom]
  | cons e es ih => simp [polyVecCom,hM,ih]

@[simp] theorem scope_clauseLoad {c n : Nat} (M : FieldMacros F r) (hM : ScopedMacros M)
    (q : RNames) (ci : String) (X T O : Expr) (L d : Nat)
    (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (j : Nat) :
    Scoped r (Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom M q ci X T O L d ps j) := by
  induction ps generalizing j with
  | nil => simp [Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom]
  | cons p ps ih => simp [Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom,hM,ih]

@[simp] theorem scope_clause {c m : Nat} (cl : Clause (Fin (c+m)) Int) (D : Nat) :
    Scoped canonical (Problem18ConcreteClauseDecision20261002.program cl D) := by
  simp [Problem18ConcreteClauseDecision20261002.program,field_scoped]

/-- Actual runs of these programs preserve every separate caller array. -/
theorem caller_array_preserved {B cost : Nat} {c : Com} {σ τ : Env}
    (hc : Scoped r c) (hr : Run B c σ τ cost) (a : String)
    (hm : a ≠ r.mem) (hs : a ≠ r.scratch) : τ.arrs a=σ.arrs a := by
  apply (run_frame hr).2.1 a
  intro ha
  have := hc ha
  simpa [hm,hs] using this

theorem clause_caller_array_preserved {c m B cost D : Nat} (cl : Clause (Fin (c+m)) Int)
    {σ τ : Env} (hr : Run B (Problem18ConcreteClauseDecision20261002.program cl D) σ τ cost)
    (a : String) (hm : a ≠ canonical.mem) (hs : a ≠ canonical.scratch) :
    τ.arrs a=σ.arrs a :=
  caller_array_preserved (scope_clause cl D) hr a hm hs

end
end Mathproof.Problem18ConcreteSolverScopeAssembly20261002
end

-- Module 1079/1686: Mathproof.Meta.Problem18ConcreteClauseFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteClauseFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFiniteParameterSolver20261002 (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18ConcreteClauseDecision20261002
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem run_preserving {c0 m : Nat} (cl : Clause (Fin (c0+m)) Int) (D B : Nat) (a : Fin c0→K) (σ : Env)
    (hS : Slots F canonical names.q.WS (size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hQ : σ.vars names.qr=Fintype.card K) (hQB : Fintype.card K<B)
    (hb : ∀ p∈sysExprs cl,∀ e∈rowExprs p (clauseDeg cl),polyDepth e ≤ D ∧ constBound e<B)
    (ha : ∀i:Fin c0,val F canonical names.q.WS σ (5+i.val)=a i)
    (hwords : (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
      lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (frobeniusDegree (m+1) (clauseDeg cl)))+
      rowLength (m+1) (clauseDeg cl)<B)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (program cl D) σ τ (cost F cl D) ∧
      (τ.vars geoNames.z=1 ↔ (clauseRun cl a).1=true) ∧ τ.vars geoNames.z ≤ 1 ∧
      Slots F canonical names.q.WS (size cl D) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀ bank,bank ≠ canonical.mem → bank ≠ canonical.scratch → τ.arrs bank=σ.arrs bank) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have hres : 5+c0+D ≤ reserve cl D:=le_max_right _ _
  have hrs : reserve cl D ≤ source (m+1) (clauseDeg cl) (sysExprs cl).length (reserve cl D):=le_max_left _ _
  have hprefix : 5+c0+D ≤ inputBase cl D := by
    unfold inputBase original system temp2 temp1 residueBase coefficients query
    omega
  have hfit : inputBase cl D+(sysExprs cl).length*lenD (m+1) (clauseDeg cl)<size cl D := by
    unfold size slots inputBase; omega
  have hciS : names.fn.ci ∉ regNames canonical := by decide
  have hciW : names.fn.ci ≠ names.q.WS := by decide
  obtain ⟨σ0,hr0,hS0,hrows0,hframe0,hreg0,harr0,hi0,ho0⟩ :=
    clauseRows_run (fieldMacros F) names.q names.fn.ci hciS hciW (.lit 5) (.lit (5+c0))
      (.lit (inputBase cl D)) [] (by simp) trivial trivial trivial cl a (D:=D)
      le_rfl hprefix hS (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega))
      (by exact Nat.le_of_lt hfit) hb ha
  let vs := (clauseRows cl a).map Prod.fst
  have hvs : vs.length=(sysExprs cl).length := by simp [vs,clauseRows]
  have hz0 : val F canonical names.q.WS σ0 0=0 :=
    (hframe0 0 (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hz
  have hQ0 : σ0.vars names.qr=Fintype.card K :=
    (hreg0 names.qr names_valid.qr.1 (by decide)).trans hQ
  obtain ⟨σ1,hr1,hL1,hv1,hi1,ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F (m+1) (clauseDeg cl) (reserve cl D) (Fintype.card K) B vs σ0
      (by simpa only [hvs,size] using hS0) hz0
      (by intro u hu k hk; simpa only [vs,List.getElem_map,hvs,inputBase,lenD] using hrows0 u
            (by simpa only [vs,List.length_map] using hu) ⟨k,hk⟩)
      hQ0 hQB (by rw [hvs]; omega) (by omega) (by omega)
      (by simpa only [Env.InpBounded,hi0] using htape)
  have hreserve : Problem18ConcreteFiniteParameterSolver20261002.reserve (m+1) (clauseDeg cl) vs.length ≤ reserve cl D := by
    rw [hvs]; exact le_max_left _ _
  obtain ⟨τ,hr2,hans,hansB,hS2,hframe2,hi2,ho2⟩ :=
    Problem18ConcreteSolverDecisionFrame20261002.decision_run_preserving F names names_valid geoNames geoNames_valid
      (m+1) (clauseDeg cl) (reserve cl D) (Fintype.card K) B vs σ1 hL1 hreserve
      (by rw [hvs]; omega) (by omega) (by omega)
  have hr : Run B (program cl D) σ τ (cost F cl D) := by
    simp only [program,cost]
    rw [clauseLoadCom_uniform _ F]
    simpa only [hvs,lenD] using hr0.seq (hr1.seq hr2)
  have hs0 : 0 < slots (m+1) (clauseDeg cl) vs.length (reserve cl D) := by
    unfold slots; omega
  exact ⟨τ,hr,hans,hansB,by simpa only [hvs,size] using hS2,
    (hframe2 0 hs0 (Or.inl rfl)).trans hL1.zero,
    fun bank hm hs=>Problem18ConcreteSolverScopeAssembly20261002.clause_caller_array_preserved cl hr bank hm hs,
    hi2.trans (hi1.trans hi0),ho2.trans (ho1.trans ho0)⟩

end
end Mathproof.Problem18ConcreteClauseFrame20261002
end

-- Module 1080/1686: Mathproof.Meta.Problem18ConcreteClauseSandbox20261002
section
/-!
# Sandboxed execution of a concrete eliminated clause

A clause solver is destructive in the canonical field workspace.  The bounded
component test therefore keeps an immutable copy of its coefficient workspace
in a private array, reloads it before each static clause, and retains the
clause verdict in a register.  This file proves that one such reload-and-run
step is actual IMP execution and re-establishes the exact alignment needed by
the next clause.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteClauseSandbox20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18ConcreteArrayBank20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteClauseFrame20261002
open Mathproof.Problem18ConcreteSlotTransport20261002
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18FixedComponentTest20261001

noncomputable section

/-- Registers whose values identify the field layout, input cardinality and
private memory-bank extent across destructive clause calls. -/
def protectedNames (count : String) : List String :=
  [canonical.e, canonical.p, canonical.modBase, canonical.exp, names.q.WS, names.qr, count]

/-- Reload the canonical memory image, then execute the concrete clause. -/
def program {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D : Nat)
    (bank idx count : String) : Com :=
  .seq (Problem18ConcreteArrayCopy20261002.program bank canonical.mem idx count)
    (Problem18ConcreteClauseDecision20261002.program cl D)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- One destructive clause call can be sandboxed by an immutable array bank.
The only syntactic side condition is that the concrete clause does not assign
the seven protected layout registers. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (bank idx count : String) (ρ σ : Env)
    (href : Slots F canonical names.q.WS (size cl D) B ρ)
    (hbase : Base F canonical B σ)
    (halign : ∀ x ∈ protectedNames count, σ.vars x = ρ.vars x)
    (hbankMem : σ.arrs bank = ρ.arrs canonical.mem)
    (hmemLen : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length)
    (hcount : σ.vars count = (σ.arrs bank).length)
    (hword : ∀ k (hk : k < (σ.arrs bank).length), (σ.arrs bank)[k] < B)
    (hbankMemName : bank ≠ canonical.mem) (hbankScratch : bank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hprotected : ∀ x ∈ protectedNames count,
      x ∉ scalarWrites (Problem18ConcreteClauseDecision20261002.program cl D))
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1) (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B) (hinp : σ.inp = ρ.inp) :
    ∃ τ, Run B (program cl D bank idx count) σ τ
        (12 * (σ.arrs bank).length + 6 + cost F cl D) ∧
      (τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z = 1 ↔
        (clauseRun cl a).1 = true) ∧
      τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z ≤ 1 ∧
      Slots F canonical names.q.WS (size cl D) B τ ∧
      (∀ x ∈ protectedNames count, τ.vars x = ρ.vars x) ∧
      τ.arrs bank = ρ.arrs canonical.mem ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hbankSize : (σ.arrs bank).length < B := by
    rw [hbankMem]
    exact href.base.memory_word
  have hdstLen : (σ.arrs canonical.mem).length = (σ.arrs bank).length := by
    rw [hmemLen, hbankMem]
  obtain ⟨σ₁, hr₁, hmem₁, harr₁, hvar₁, hin₁, hout₁⟩ :=
    copy_all bank canonical.mem idx count hbankMemName hidxCount B σ hbankSize hcount
      hdstLen hword
  have hkey₁ : ∀ x ∈ protectedNames count, σ₁.vars x = ρ.vars x := by
    intro x hx
    rw [hvar₁ x (hidx x hx).symm]
    exact halign x hx
  have hscratch₁ : σ₁.arrs canonical.scratch = σ.arrs canonical.scratch :=
    harr₁ canonical.scratch (by decide)
  have hS₁ : Slots F canonical names.q.WS (size cl D) B σ₁ := by
    apply Slots.restoreMemoryFrom href hbase
    · exact hkey₁ canonical.e (by simp [protectedNames])
    · exact hkey₁ canonical.p (by simp [protectedNames])
    · exact hkey₁ canonical.modBase (by simp [protectedNames])
    · exact hkey₁ canonical.exp (by simp [protectedNames])
    · exact hkey₁ names.q.WS (by simp [protectedNames])
    · exact hmem₁.trans hbankMem
    · exact hscratch₁
  have hval₁ : ∀ s, val F canonical names.q.WS σ₁ s =
      val F canonical names.q.WS ρ s := by
    intro s
    unfold val slice
    rw [hmem₁, hbankMem, hkey₁ names.q.WS (by simp [protectedNames])]
  have hQ₁ : σ₁.vars names.qr = Fintype.card K := by
    rw [hkey₁ names.qr (by simp [protectedNames])]
    exact hQ
  have htape₁ : σ₁.InpBounded B := by
    simpa only [Env.InpBounded, hin₁, hinp] using htape
  obtain ⟨τ, hr₂, hans, hansB, hS₂, -, hbank₂, hin₂, hout₂⟩ :=
    run_preserving F cl D B a σ₁ hS₁ (by rw [hval₁]; exact hz) hQ₁ hQB hb
      (by intro i; rw [hval₁]; exact ha i) hwords htape₁
  have hkey₂ : ∀ x ∈ protectedNames count, τ.vars x = ρ.vars x := by
    intro x hx
    rw [(run_frame hr₂).1 x (hprotected x hx)]
    exact hkey₁ x hx
  refine ⟨τ, ?_, hans, hansB, hS₂, hkey₂, ?_, ?_, hin₂.trans hin₁, hout₂.trans hout₁⟩
  · simpa only [program, Nat.add_assoc] using hr₁.seq hr₂
  · rw [hbank₂ bank hbankMemName hbankScratch, harr₁ bank hbankMemName]
    exact hbankMem
  · exact ((run_frame hr₂).2.2.1 canonical.mem).trans
      (((run_frame hr₁).2.2.1 canonical.mem).trans hmemLen)

/-- Destructive-output variant used by a short-circuit controller.  It needs
the reference layout only on entry; after the clause it retains a valid field
base and the immutable memory bank, but deliberately imposes no scalar frame
on the clause program.  The next candidate may restore its entry layout from
its private saved scalars. -/
theorem run_unframed {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (bank idx count saved : String) (ρ σ ω : Env)
    (href : Slots F canonical names.q.WS (size cl D) B ρ)
    (hscratchBase : Base F canonical B ω)
    (hscratch : σ.arrs canonical.scratch = ω.arrs canonical.scratch)
    (halign : ∀ x ∈ protectedNames count, σ.vars x = ρ.vars x)
    (hbankMem : σ.arrs bank = ρ.arrs canonical.mem)
    (hmemLen : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length)
    (hcount : σ.vars count = (σ.arrs bank).length)
    (hword : ∀ k (hk : k < (σ.arrs bank).length), (σ.arrs bank)[k] < B)
    (hbankMemName : bank ≠ canonical.mem) (hbankScratch : bank ≠ canonical.scratch)
    (hsavedMem : saved ≠ canonical.mem) (hsavedScratch : saved ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B) (hinp : σ.inp = ρ.inp) :
    ∃ τ, Run B (program cl D bank idx count) σ τ
        (12 * (σ.arrs bank).length + 6 + cost F cl D) ∧
      (τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z = 1 ↔
        (clauseRun cl a).1 = true) ∧
      τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z ≤ 1 ∧
      Slots F canonical names.q.WS (size cl D) B τ ∧
      τ.arrs bank = ρ.arrs canonical.mem ∧
      τ.arrs saved = σ.arrs saved ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      τ.inp = ρ.inp ∧ τ.out = σ.out := by
  have hbankSize : (σ.arrs bank).length < B := by
    rw [hbankMem]
    exact href.base.memory_word
  have hdstLen : (σ.arrs canonical.mem).length = (σ.arrs bank).length := by
    rw [hmemLen, hbankMem]
  obtain ⟨σ₁, hr₁, hmem₁, harr₁, hvar₁, hin₁, hout₁⟩ :=
    copy_all bank canonical.mem idx count hbankMemName hidxCount B σ hbankSize hcount
      hdstLen hword
  have hkey₁ : ∀ x ∈ protectedNames count, σ₁.vars x = ρ.vars x := by
    intro x hx
    rw [hvar₁ x (hidx x hx).symm]
    exact halign x hx
  have hscratch₁ : σ₁.arrs canonical.scratch = σ.arrs canonical.scratch :=
    harr₁ canonical.scratch (by decide)
  have hS₁ : Slots F canonical names.q.WS (size cl D) B σ₁ := by
    apply Slots.restoreMemoryFrom href hscratchBase
    · exact hkey₁ canonical.e (by simp [protectedNames])
    · exact hkey₁ canonical.p (by simp [protectedNames])
    · exact hkey₁ canonical.modBase (by simp [protectedNames])
    · exact hkey₁ canonical.exp (by simp [protectedNames])
    · exact hkey₁ names.q.WS (by simp [protectedNames])
    · exact hmem₁.trans hbankMem
    · exact hscratch₁.trans hscratch
  have hval₁ : ∀ s, val F canonical names.q.WS σ₁ s =
      val F canonical names.q.WS ρ s := by
    intro s
    unfold val slice
    rw [hmem₁, hbankMem, hkey₁ names.q.WS (by simp [protectedNames])]
  have hQ₁ : σ₁.vars names.qr = Fintype.card K := by
    rw [hkey₁ names.qr (by simp [protectedNames])]
    exact hQ
  have htape₁ : σ₁.InpBounded B := by
    simpa only [Env.InpBounded, hin₁, hinp] using htape
  obtain ⟨τ, hr₂, hans, hansB, hS₂, -, hbank₂, hin₂, hout₂⟩ :=
    run_preserving F cl D B a σ₁ hS₁ (by rw [hval₁]; exact hz) hQ₁ hQB hb
      (by intro i; rw [hval₁]; exact ha i) hwords htape₁
  refine ⟨τ, ?_, hans, hansB, hS₂, ?_, ?_, ?_, ?_, hout₂.trans hout₁⟩
  · simpa only [program, Nat.add_assoc] using hr₁.seq hr₂
  · rw [hbank₂ bank hbankMemName hbankScratch, harr₁ bank hbankMemName]
    exact hbankMem
  · rw [hbank₂ saved hsavedMem hsavedScratch, harr₁ saved hsavedMem]
  · exact ((run_frame hr₂).2.2.1 canonical.mem).trans
      (((run_frame hr₁).2.2.1 canonical.mem).trans hmemLen)
  · exact hin₂.trans (hin₁.trans hinp)

end
end Mathproof.Problem18ConcreteClauseSandbox20261002
end

-- Module 1081/1686: Mathproof.Meta.Problem18ConcreteLayoutBank20261002
section
/-!
# Reloading a concrete solver layout from an immutable scalar bank

Destructive bounded subroutines may use every working scalar.  Seven layout
values are therefore saved once in a private array and reloaded before the
next subroutine.  This avoids a global syntactic write-set proof for each
generated clause program.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteLayoutBank20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18IMPAssignments20261002

/-- The saved scalar image of the canonical solver layout. -/
def image (count : String) (ρ : Env) : List Nat :=
  [ρ.vars canonical.e, ρ.vars canonical.p, ρ.vars canonical.modBase,
    ρ.vars canonical.exp, ρ.vars names.q.WS, ρ.vars names.qr, ρ.vars count]

def targets (count : String) : List String :=
  [canonical.e, canonical.p, canonical.modBase, canonical.exp,
    names.q.WS, names.qr, count]

def fixedTargets : List String :=
  [canonical.e, canonical.p, canonical.modBase, canonical.exp,
    names.q.WS, names.qr]

def assignments (bank count : String) : List (String × Expr) :=
  [
    (canonical.e, .get bank (.lit 0)),
    (canonical.p, .get bank (.lit 1)),
    (canonical.modBase, .get bank (.lit 2)),
    (canonical.exp, .get bank (.lit 3)),
    (names.q.WS, .get bank (.lit 4)),
    (names.qr, .get bank (.lit 5)),
    (count, .get bank (.lit 6))
  ]

def program (bank count : String) : Com :=
  Problem18IMPAssignments20261002.program (assignments bank count)

def restored (bank count : String) (ρ σ : Env) : Env :=
  applyValues (assignments bank count)
    (fun e => match e with
      | .get _ (.lit i) => (image count ρ).getD i 0
      | _ => 0) σ

theorem run (bank count : String) (B : Nat) (ρ σ : Env)
    (hbank : σ.arrs bank = image count ρ)
    (hbound : ∀ v ∈ image count ρ, v < B)
    (hindex : 7 < B) (hcountFresh : count ∉ fixedTargets) :
    Run B (program bank count) σ (restored bank count ρ σ) 22 ∧
      (∀ x ∈ targets count,
        (restored bank count ρ σ).vars x = ρ.vars x) ∧
      (restored bank count ρ σ).arrs = σ.arrs ∧
      (restored bank count ρ σ).inp = σ.inp ∧
      (restored bank count ρ σ).out = σ.out := by
  have heval : ∀ p ∈ assignments bank count,
      p.2.evalB B σ = some
        ((fun e => match e with
          | .get _ (.lit i) => (image count ρ).getD i 0
          | _ => 0) p.2) := by
    intro p hp
    simp only [assignments, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only <;>
      apply evalB_get (evalB_lit (by omega)) <;>
      simp [hbank, image] <;>
      first | exact hbound _ (by simp [image]) | omega
  have hfree : Independent (assignments bank count) := by
    intro p hp q hq
    simp only [assignments, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Problem18ClaudeIMPSlots20261001.NoVar]
  have hr := run_assignments (assignments bank count)
    (fun e => match e with
      | .get _ (.lit i) => (image count ρ).getD i 0
      | _ => 0) σ heval hfree
  refine ⟨?_, ?_, applyValues_arrs _ _ _, applyValues_inp _ _ _,
    applyValues_out _ _ _⟩
  · simpa [program, restored, Problem18IMPAssignments20261002.cost,
      assignments, Expr.size] using hr
  · intro x hx
    simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [restored, assignments, image, applyValues, Env.setVar,
        fixedTargets, canonical, names]

end Mathproof.Problem18ConcreteLayoutBank20261002
end

-- Module 1082/1686: Mathproof.Meta.Problem18ConcretePreparedClause20261002
section
/-!
# Self-preparing concrete clause candidates

Each generated clause first reloads the seven field-layout scalars from an
immutable private bank, then restores canonical field memory and executes the
native clause solver.  The resulting candidate contract is independent of the
clause program's scalar write footprint.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcretePreparedClause20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ConcreteSolverLayout20261002

noncomputable section

def program {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D : Nat)
    (memoryBank layoutBank idx count : String) : Com :=
  .seq (Problem18ConcreteLayoutBank20261002.program layoutBank count)
    (Problem18ConcreteClauseSandbox20261002.program cl D memoryBank idx count)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- Actual candidate execution from only a valid current base and the two
immutable saved banks.  No write-set premise on the generated clause remains. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (memoryBank layoutBank idx count : String) (ρ σ : Env)
    (href : Slots F canonical names.q.WS (size cl D) B ρ)
    (hbase : Base F canonical B σ)
    (hmemory : σ.arrs memoryBank = ρ.arrs canonical.mem)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hlayout : σ.arrs layoutBank = image count ρ)
    (hmemLen : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B) (hinp : σ.inp = ρ.inp) :
    ∃ τ, Run B (program cl D memoryBank layoutBank idx count) σ τ
        (22 + (12 * (σ.arrs memoryBank).length + 6 + cost F cl D)) ∧
      (τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z = 1 ↔
        (clauseRun cl a).1 = true) ∧
      τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z ≤ 1 ∧
      Base F canonical B τ ∧
      τ.arrs memoryBank = ρ.arrs canonical.mem ∧
      τ.arrs layoutBank = image count ρ ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      τ.inp = ρ.inp ∧ τ.out = σ.out := by
  let σ₀ := restored layoutBank count ρ σ
  obtain ⟨hr₀, halign₀, harr₀, hin₀, hout₀⟩ :=
    Problem18ConcreteLayoutBank20261002.run layoutBank count B ρ σ
      hlayout himageBound hseven hcountFresh
  have hmemory₀ : σ₀.arrs memoryBank = ρ.arrs canonical.mem := by
    rw [harr₀, hmemory]
  have hlayout₀ : σ₀.arrs layoutBank = image count ρ := by
    rw [harr₀, hlayout]
  have hmemLen₀ : (σ₀.arrs canonical.mem).length =
      (ρ.arrs canonical.mem).length := by rw [harr₀, hmemLen]
  have hcount₀ : σ₀.vars count = (σ₀.arrs memoryBank).length := by
    rw [halign₀ count (by simp [targets]), harr₀, hmemory, hrefCount]
  have hword₀ : ∀ k (hk : k < (σ₀.arrs memoryBank).length),
      (σ₀.arrs memoryBank)[k] < B := by
    intro k hk
    have heq : σ₀.arrs memoryBank = ρ.arrs canonical.mem := hmemory₀
    have hk' : k < (ρ.arrs canonical.mem).length := by simpa [heq] using hk
    simpa only [heq] using hmemoryWords k hk'
  have halign : ∀ x ∈ protectedNames count, σ₀.vars x = ρ.vars x := by
    intro x hx
    exact halign₀ x (by simpa [targets, protectedNames] using hx)
  have hscratch : σ₀.arrs canonical.scratch = σ.arrs canonical.scratch := by
    rw [harr₀]
  obtain ⟨τ, hr₁, hans, hansB, hslots, hmemoryτ, hlayoutτ,
      hmemLenτ, hinτ, houtτ⟩ :=
    Problem18ConcreteClauseSandbox20261002.run_unframed F cl D B a memoryBank idx
      count layoutBank ρ σ₀ σ href hbase hscratch halign hmemory₀ hmemLen₀
      hcount₀ hword₀ hmemName hmemScratch hlayoutMem hlayoutScratch hidxCount hidx
      hz hQ hQB hb ha hwords htape (hin₀.trans hinp)
  refine ⟨τ, ?_, hans, hansB, hslots.base, hmemoryτ, ?_, hmemLenτ, hinτ, ?_⟩
  · have hlen : (σ₀.arrs memoryBank).length = (σ.arrs memoryBank).length := by
      rw [harr₀]
    simpa only [program, Nat.add_assoc, hlen] using hr₀.seq hr₁
  · simpa [hlayout₀] using hlayoutτ
  · exact houtτ.trans hout₀

end
end Mathproof.Problem18ConcretePreparedClause20261002
end

-- Module 1084/1686: Mathproof.Meta.Problem18ConcreteClauseBatch20261002
section
/-!
# Actual static batch of eliminated clauses

This is the concrete controller for one quantifier-eliminated pattern.  Every
clause is compiled statically, reloads its private field layout, and is tested
until the first accepting clause.  The theorem executes actual IMP code and
returns exactly the disjunction used by `patternRun`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteClauseBatch20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcretePreparedClause20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- State shared between destructive clause candidates.  Scalar layout values
need not remain live because they are reloaded from `layoutBank` on entry. -/
structure Ready (F : FieldPresentation K) (B : Nat) (ρ : Env)
    (memoryBank layoutBank count : String) (σ : Env) : Prop where
  base : Base F canonical B σ
  memory : σ.arrs memoryBank = ρ.arrs canonical.mem
  layout : σ.arrs layoutBank = image count ρ
  memLength : (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length
  input : σ.inp = ρ.inp

theorem Ready.setVar (F : FieldPresentation K) {B : Nat} {ρ σ : Env}
    {memoryBank layoutBank count found : String}
    (h : Ready F B ρ memoryBank layoutBank count σ)
    (hfound : found ∉ regNames canonical) (v : Nat) :
    Ready F B ρ memoryBank layoutBank count (σ.setVar found v) := by
  have hne (x : String) (hx : x ∈ scalarNames canonical) : found ≠ x := by
    intro heq
    apply hfound
    rw [heq]
    exact List.mem_append_left _ hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Mathproof.Problem18ConcreteSlotTransport20261002.Base.transport h.base
    · rw [vars_setVar, if_neg (hne canonical.e (by simp [scalarNames])).symm]
    · rw [vars_setVar, if_neg (hne canonical.p (by simp [scalarNames])).symm]
    · rw [vars_setVar, if_neg (hne canonical.modBase (by simp [scalarNames])).symm]
    · rw [vars_setVar, if_neg (hne canonical.exp (by simp [scalarNames])).symm]
    · simp
    · simp
  · simpa using h.memory
  · simpa using h.layout
  · simpa using h.memLength
  · simpa using h.input

def compile {c0 m : Nat} (D : Nat) (memoryBank layoutBank idx count : String)
    (cl : Clause (Fin (c0 + m)) Int) : Com :=
  Problem18ConcretePreparedClause20261002.program cl D memoryBank layoutBank idx count

def program {c0 m : Nat} (D : Nat) (memoryBank layoutBank idx count flag found : String)
    (cls : List (Clause (Fin (c0 + m)) Int)) : Com :=
  existsMappedCom (compile D memoryBank layoutBank idx count) flag found cls

variable (F : FieldPresentation K)

theorem run {c0 m : Nat} (cls : List (Clause (Fin (c0 + m)) Int))
    (D B : Nat) (a : Fin c0 → K)
    (memoryBank layoutBank idx count flag found : String) (ρ σ : Env)
    (hready : Ready F B ρ memoryBank layoutBank count σ)
    (href : ∀ cl ∈ cls, Slots F canonical names.q.WS (size cl D) B ρ)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ cl ∈ cls, ∀ p ∈ sysExprs cl,
      ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : ∀ cl ∈ cls,
      (sysExprs cl).length + (m + 1) +
        lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
        lenD (m + 1) (clauseDeg cl) +
        lenM (m + 1) (geoE (m + 1)
          (frobeniusDegree (m + 1) (clauseDeg cl))) +
        rowLength (m + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B)
    (hflag : flag = Problem18ConcreteFiniteParameterSolver20261002.geoNames.z)
    (hflagFound : flag ≠ found) (hfoundReg : found ∉ regNames canonical)
    (hfound0 : σ.vars found = 0) :
    ∃ τ, Run B (program D memoryBank layoutBank idx count flag found cls) σ τ
        (existsMappedCost
          (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D)) cls) ∧
      Ready F B ρ memoryBank layoutBank count τ ∧
      τ.vars found = (if ∃ cl ∈ cls, (clauseRun cl a).1 = true then 1 else 0) := by
  let candidateCost : Clause (Fin (c0 + m)) Int → Nat := fun cl =>
    22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D)
  have hC : DestructiveCandidates B
      (compile D memoryBank layoutBank idx count) flag
      (Ready F B ρ memoryBank layoutBank count)
      (fun cl => (clauseRun cl a).1 = true) candidateCost cls := by
    intro cl hcl ξ hξ
    obtain ⟨υ, hr, hans, hansB, hbase, hmem, hlay, hlen, hin, -⟩ :=
      Problem18ConcretePreparedClause20261002.run F cl D B a memoryBank layoutBank
        idx count ρ ξ (href cl hcl) hξ.base hξ.memory hmemoryWords hξ.layout
        hξ.memLength hrefCount hmemName hmemScratch hlayoutMem hlayoutScratch
        hidxCount hidx hcountFresh hseven himageBound hz hQ hQB
        (hb cl hcl) ha (hwords cl hcl) htape hξ.input
    have hcost : 22 + (12 * (ξ.arrs memoryBank).length + 6 + cost F cl D) =
        candidateCost cl := by rw [hξ.memory]
    have hflagValue : υ.vars flag =
        (if (clauseRun cl a).1 = true then 1 else 0) := by
      rw [hflag]
      by_cases hyes : (clauseRun cl a).1 = true
      · rw [if_pos hyes]
        exact hans.mpr hyes
      · rw [if_neg hyes]
        have hn : υ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z ≠ 1 :=
          fun he => hyes (hans.mp he)
        omega
    exact ⟨υ, hcost ▸ hr, ⟨hbase, hmem, hlay, hlen, hin⟩, hflagValue⟩
  obtain ⟨τ, hr, hR, hfound⟩ := existsMappedCom_run (P := fun cl =>
      (clauseRun cl a).1 = true) (cost := candidateCost) (compile :=
      compile D memoryBank layoutBank idx count) (I :=
      Ready F B ρ memoryBank layoutBank count)
      (by omega) hflagFound
      (fun ξ hξ v => Ready.setVar F hξ hfoundReg v) cls hC σ hready hfound0
  exact ⟨τ, by simpa [program, candidateCost] using hr, hR, hfound⟩

end
end Mathproof.Problem18ConcreteClauseBatch20261002
end

-- Module 1085/1686: Mathproof.Meta.Problem18ConcretePatternProgram20261002
section
/-! # Actual IMP program for one fixed-component pattern -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcretePatternProgram20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001

noncomputable section

def program (n d : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) (D : Nat)
    (memoryBank layoutBank idx count clauseFlag patternFlag : String) : Com :=
  .seq (.assign patternFlag (.lit 0))
    (Problem18ConcreteClauseBatch20261002.program D memoryBank layoutBank idx count
      clauseFlag patternFlag (clauses (qe (template n d pat))))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

theorem run (n d : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) (D B : Nat)
    (a : Fin (boxSize n d * boxSize n d) → K)
    (memoryBank layoutBank idx count clauseFlag patternFlag : String)
    (ρ σ : Env)
    (hready : Ready F B ρ memoryBank layoutBank count σ)
    (href : ∀ cl ∈ clauses (qe (template n d pat)),
      Slots F canonical names.q.WS (size cl D) B ρ)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ cl ∈ clauses (qe (template n d pat)), ∀ p ∈ sysExprs cl,
      ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin (boxSize n d * boxSize n d),
      val F canonical names.q.WS ρ (5 + i.val) = a i)
    (hwords : ∀ cl ∈ clauses (qe (template n d pat)),
      (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
        lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (geoE (pat.1 * boxSize n (cpE n d) + 1)
            (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
        rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B)
    (hclauseFlag : clauseFlag =
      Problem18ConcreteFiniteParameterSolver20261002.geoNames.z)
    (hflags : clauseFlag ≠ patternFlag)
    (hpatternReg : patternFlag ∉ regNames canonical) :
    ∃ τ, Run B (program n d pat D memoryBank layoutBank idx count
        clauseFlag patternFlag) σ τ
        (2 + existsMappedCost
          (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D))
          (clauses (qe (template n d pat)))) ∧
      Ready F B ρ memoryBank layoutBank count τ ∧
      τ.vars patternFlag = (if (patternRun n d pat a).1 = true then 1 else 0) := by
  have hzero : 0 < B := by omega
  let σ₀ := σ.setVar patternFlag 0
  have hr₀ : Run B (.assign patternFlag (.lit 0)) σ σ₀ 2 :=
    Run.assign (evalB_lit hzero)
  have hR₀ : Ready F B ρ memoryBank layoutBank count σ₀ :=
    Ready.setVar F hready hpatternReg 0
  have hflag₀ : σ₀.vars patternFlag = 0 := by simp [σ₀, vars_setVar]
  obtain ⟨τ, hr₁, hRτ, hfound⟩ :=
    Problem18ConcreteClauseBatch20261002.run F
      (clauses (qe (template n d pat))) D B a memoryBank layoutBank idx count
      clauseFlag patternFlag ρ σ₀ hR₀ href hmemoryWords hrefCount hmemName
      hmemScratch hlayoutMem hlayoutScratch hidxCount hidx hcountFresh hseven
      himageBound hz hQ hQB hb ha hwords htape hclauseFlag hflags hpatternReg hflag₀
  have hex : (∃ cl ∈ clauses (qe (template n d pat)),
      (clauseRun cl a).1 = true) ↔ (patternRun n d pat a).1 = true := by
    simp only [patternRun, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨cl, hcl, hc⟩
      exact ⟨(clauseRun cl a), ⟨cl, hcl, rfl⟩, hc⟩
    · rintro ⟨r, ⟨cl, hcl, rfl⟩, hc⟩
      exact ⟨cl, hcl, hc⟩
  refine ⟨τ, ?_, hRτ, ?_⟩
  · simpa only [program, Nat.add_assoc] using hr₀.seq hr₁
  · rw [hfound]
    congr 1
    exact propext hex

end
end Mathproof.Problem18ConcretePatternProgram20261002
end

-- Module 1086/1686: Mathproof.Meta.Problem18ConcreteFixedTestProgram20261002
section
/-! # Actual IMP controller for the complete fixed-component test -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteFixedTestProgram20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
open Mathproof.Problem18ConcretePatternProgram20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def patternCost (F : FieldPresentation K) (ρ : Env) (n d D : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) : Nat :=
  2 + existsMappedCost
    (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 + cost F cl D))
    (clauses (qe (template n d pat)))

def patternProgram (n d D : Nat) (memoryBank layoutBank idx count
    clauseFlag patternFlag : String)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) : Com :=
  Problem18ConcretePatternProgram20261002.program n d pat D memoryBank layoutBank
    idx count clauseFlag patternFlag

def program (n d D : Nat) (memoryBank layoutBank idx count clauseFlag
    patternFlag fixedFlag : String) : Com :=
  .seq (.assign fixedFlag (.lit 0))
    (existsMappedCom
      (patternProgram n d D memoryBank layoutBank idx count clauseFlag patternFlag)
      patternFlag fixedFlag (patterns (boxSize n (cpE n d))))

variable (F : FieldPresentation K)

theorem run (n d D B : Nat) (rows : List (DenseInput n d K))
    (memoryBank layoutBank idx count clauseFlag patternFlag fixedFlag : String)
    (ρ σ : Env)
    (hready : Ready F B ρ memoryBank layoutBank count σ)
    (href : ∀ pat ∈ patterns (boxSize n (cpE n d)),
      ∀ cl ∈ clauses (qe (template n d pat)),
        Slots F canonical names.q.WS (size cl D) B ρ)
    (hmemoryWords : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
      (ρ.arrs canonical.mem)[k] < B)
    (hrefCount : ρ.vars count = (ρ.arrs canonical.mem).length)
    (hmemName : memoryBank ≠ canonical.mem)
    (hmemScratch : memoryBank ≠ canonical.scratch)
    (hlayoutMem : layoutBank ≠ canonical.mem)
    (hlayoutScratch : layoutBank ≠ canonical.scratch)
    (hidxCount : idx ≠ count)
    (hidx : ∀ x ∈ protectedNames count, idx ≠ x)
    (hcountFresh : count ∉ fixedTargets)
    (hseven : 7 < B)
    (himageBound : ∀ v ∈ image count ρ, v < B)
    (hz : val F canonical names.q.WS ρ 0 = 0)
    (hQ : ρ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hb : ∀ pat ∈ patterns (boxSize n (cpE n d)),
      ∀ cl ∈ clauses (qe (template n d pat)), ∀ p ∈ sysExprs cl,
        ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin (boxSize n d * boxSize n d),
      val F canonical names.q.WS ρ (5 + i.val) =
        flatData (rowData n d rows) i)
    (hwords : ∀ pat ∈ patterns (boxSize n (cpE n d)),
      ∀ cl ∈ clauses (qe (template n d pat)),
        (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
          lenM (pat.1 * boxSize n (cpE n d) + 1)
            (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
          lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
          lenM (pat.1 * boxSize n (cpE n d) + 1)
            (geoE (pat.1 * boxSize n (cpE n d) + 1)
              (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
          rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) < B)
    (htape : ρ.InpBounded B)
    (hclauseFlag : clauseFlag =
      Problem18ConcreteFiniteParameterSolver20261002.geoNames.z)
    (hclausePattern : clauseFlag ≠ patternFlag)
    (hpatternReg : patternFlag ∉ regNames canonical)
    (hpatternFixed : patternFlag ≠ fixedFlag)
    (hfixedReg : fixedFlag ∉ regNames canonical) :
    ∃ τ, Run B (program n d D memoryBank layoutBank idx count clauseFlag
        patternFlag fixedFlag) σ τ
        (2 + existsMappedCost (patternCost F ρ n d D)
          (patterns (boxSize n (cpE n d)))) ∧
      Ready F B ρ memoryBank layoutBank count τ ∧
      τ.vars fixedFlag = (if (fixedTest n d rows).1 = true then 1 else 0) := by
  have hzero : 0 < B := by omega
  let σ₀ := σ.setVar fixedFlag 0
  have hr₀ : Run B (.assign fixedFlag (.lit 0)) σ σ₀ 2 :=
    Run.assign (evalB_lit hzero)
  have hR₀ : Ready F B ρ memoryBank layoutBank count σ₀ :=
    Ready.setVar F hready hfixedReg 0
  have hfixed₀ : σ₀.vars fixedFlag = 0 := by simp [σ₀, vars_setVar]
  let a := flatData (rowData n d rows)
  have hC : DestructiveCandidates B
      (patternProgram n d D memoryBank layoutBank idx count clauseFlag patternFlag)
      patternFlag (Ready F B ρ memoryBank layoutBank count)
      (fun pat => (patternRun n d pat a).1 = true)
      (patternCost F ρ n d D) (patterns (boxSize n (cpE n d))) := by
    intro pat hpat ξ hξ
    obtain ⟨υ, hr, hRυ, hflag⟩ :=
      Problem18ConcretePatternProgram20261002.run F n d pat D B a memoryBank
        layoutBank idx count clauseFlag patternFlag ρ ξ hξ
        (href pat hpat) hmemoryWords hrefCount hmemName hmemScratch hlayoutMem
        hlayoutScratch hidxCount hidx hcountFresh hseven himageBound hz hQ hQB
        (hb pat hpat) ha (hwords pat hpat) htape hclauseFlag hclausePattern hpatternReg
    exact ⟨υ, by simpa [patternProgram, patternCost] using hr, hRυ, hflag⟩
  obtain ⟨τ, hr₁, hRτ, hfound⟩ := existsMappedCom_run
    (P := fun pat => (patternRun n d pat a).1 = true)
    (cost := patternCost F ρ n d D)
    (compile := patternProgram n d D memoryBank layoutBank idx count
      clauseFlag patternFlag)
    (I := Ready F B ρ memoryBank layoutBank count)
    (by omega) hpatternFixed
    (fun ξ hξ v => Ready.setVar F hξ hfixedReg v)
    (patterns (boxSize n (cpE n d))) hC σ₀ hR₀ hfixed₀
  have hex : (∃ pat ∈ patterns (boxSize n (cpE n d)),
      (patternRun n d pat a).1 = true) ↔ (fixedTest n d rows).1 = true := by
    simp only [fixedTest, a, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨pat, hpat, hp⟩
      exact ⟨patternRun n d pat (flatData (rowData n d rows)),
        ⟨pat, hpat, rfl⟩, hp⟩
    · rintro ⟨r, ⟨pat, hpat, rfl⟩, hp⟩
      exact ⟨pat, hpat, hp⟩
  refine ⟨τ, ?_, hRτ, ?_⟩
  · simpa only [program, Nat.add_assoc] using hr₀.seq hr₁
  · rw [hfound]
    congr 1
    exact propext hex

end
end Mathproof.Problem18ConcreteFixedTestProgram20261002
end

-- Module 1087/1686: Mathproof.Meta.Problem18ConcreteFixedStaticBounds20261002
section
/-! Computed maxima for every finite, generated obligation of the fixed test. -/

set_option autoImplicit false

namespace Mathproof.Problem18ConcreteFixedStaticBounds20261002

open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList_of_mem {x : Nat} :
    ∀ {xs : List Nat}, x ∈ xs → x ≤ maxList xs
  | [], h => by simp at h
  | y :: ys, h => by
      simp only [List.mem_cons] at h
      simp only [maxList]
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (le_maxList_of_mem h).trans (Nat.le_max_right _ _)

def depthValues (n d : Nat) : List Nat :=
  (patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).flatMap fun cl =>
      (sysExprs cl).flatMap fun p =>
        (rowExprs p (clauseDeg cl)).map polyDepth

def constValues (n d : Nat) : List Nat :=
  (patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).flatMap fun cl =>
      (sysExprs cl).flatMap fun p =>
        (rowExprs p (clauseDeg cl)).map constBound

def requiredDepth (n d : Nat) : Nat := maxList (depthValues n d)

def wordNeed {n d : Nat}
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int) : Nat :=
  (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
    lenM (pat.1 * boxSize n (cpE n d) + 1)
      (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
    lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
    lenM (pat.1 * boxSize n (cpE n d) + 1)
      (geoE (pat.1 * boxSize n (cpE n d) + 1)
        (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
    rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)

def wordValues (n d : Nat) : List Nat :=
  (patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).map fun cl => wordNeed pat cl

def requiredWord (n d : Nat) : Nat :=
  max (maxList (constValues n d)) (maxList (wordValues n d))

theorem depth_bound (n d : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat ∈ patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int)
    (hcl : cl ∈ clauses (qe (template n d pat)))
    (p : PolyExpr (Fin (boxSize n d * boxSize n d) ⊕
      Fin (pat.1 * boxSize n (cpE n d) + 1)) Int)
    (hp : p ∈ sysExprs cl)
    (e : PolyExpr (Fin (boxSize n d * boxSize n d)) Int)
    (he : e ∈ rowExprs p (clauseDeg cl)) :
    polyDepth e ≤ requiredDepth n d := by
  apply le_maxList_of_mem
  simp only [depthValues, List.mem_flatMap, List.mem_map]
  exact ⟨pat, hpat, cl, hcl, p, hp, e, he, rfl⟩

theorem const_bound_lt (n d B : Nat)
    (hB : requiredWord n d < B)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat ∈ patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int)
    (hcl : cl ∈ clauses (qe (template n d pat)))
    (p : PolyExpr (Fin (boxSize n d * boxSize n d) ⊕
      Fin (pat.1 * boxSize n (cpE n d) + 1)) Int)
    (hp : p ∈ sysExprs cl)
    (e : PolyExpr (Fin (boxSize n d * boxSize n d)) Int)
    (he : e ∈ rowExprs p (clauseDeg cl)) :
    constBound e < B := by
  have hm : constBound e ≤ maxList (constValues n d) := by
    apply le_maxList_of_mem
    simp only [constValues, List.mem_flatMap, List.mem_map]
    exact ⟨pat, hpat, cl, hcl, p, hp, e, he, rfl⟩
  have hmax := Nat.le_max_left (maxList (constValues n d)) (maxList (wordValues n d))
  exact lt_of_le_of_lt (hm.trans hmax) hB

theorem word_bound_lt (n d B : Nat)
    (hB : requiredWord n d < B)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat ∈ patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int)
    (hcl : cl ∈ clauses (qe (template n d pat))) :
    wordNeed pat cl < B := by
  have hm : wordNeed pat cl ≤ maxList (wordValues n d) := by
    apply le_maxList_of_mem
    simp only [wordValues, List.mem_flatMap, List.mem_map]
    exact ⟨pat, hpat, cl, hcl, rfl⟩
  have hmax := Nat.le_max_right (maxList (constValues n d)) (maxList (wordValues n d))
  exact lt_of_le_of_lt (hm.trans hmax) hB

end Mathproof.Problem18ConcreteFixedStaticBounds20261002
end

-- Module 1089/1686: Mathproof.Meta.Problem18ConcretePointLoop20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcretePointLoop20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18ClaudeIMPPivot20261001
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ArrayElimination20260929
open Problem18MacaulayAlgorithm20260930 Problem18PointExtraction20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcretePointStep20261002
open Problem18IMPConcreteEliminationBounds20261001 Problem18ConcreteSolverCertificateCost20261002
noncomputable section

def program (n d count : Nat) : Nat → Com
  | 0 => .skip
  | k+1 => if h:k<n then
      .seq (Problem18ConcretePointStep20261002.program n d count ⟨k,h⟩) (program n d count k)
    else .skip

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem loop_run (n d B : Nat) (vs : List (DenseInput n d K)) :
    ∀ k,k ≤ n → ∀σ,Input F n d B vs σ →
    ∃τ,Run B (program n d vs.length k) σ τ (k*cost F n d vs.length+1) ∧
      Input F n d B vs τ ∧
      (∀i:Fin n,i.val<k → val F canonical names.q.WS τ (outBase n d vs.length+i.val)=coordValue d vs i) ∧
      (∀s<size n d vs.length,(s=0 ∨ outBase n d vs.length+k ≤ s) →
        val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  intro k
  induction k with
  | zero =>
    intro hk σ h
    exact ⟨σ,by simpa only [program,Nat.zero_mul,Nat.zero_add] using (Run.skip (B:=B) (σ:=σ)),h,by simp,fun _ _ _=>rfl,rfl,rfl⟩
  | succ k ih =>
    intro hk σ h
    have hkn:k<n:=by omega
    let i:Fin n:=⟨k,hkn⟩
    obtain ⟨σ1,hr1,h1,hv1,hf1,hi1,ho1⟩:=Problem18ConcretePointStep20261002.run F n d B vs i σ h
    obtain ⟨τ,hr2,h2,hv2,hf2,hi2,ho2⟩:=ih (by omega) σ1 h1
    refine ⟨τ,?_,h2,?_,?_,hi2.trans hi1,ho2.trans ho1⟩
    · simpa only [program,dif_pos hkn,i,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr1.seq hr2
    · intro j hj
      by_cases hjk:j.val=k
      · have he:j=i:=Fin.ext hjk
        subst j
        rw [hf2 _ (by dsimp [i]; unfold size inBase; omega) (Or.inr (by dsimp [i]; omega))]
        exact hv1
      · exact hv2 j (by omega)
    · intro s hs hc
      rw [hf2 s hs (by rcases hc with hc|hc; exact Or.inl hc; exact Or.inr (by omega))]
      apply hf1 s hs
      · rcases hc with hc|hc
        · exact Or.inl hc
        · exact Or.inr (by omega)
      · dsimp [i]
        rcases hc with hc|hc
        · subst s; unfold outBase coef qry src rowStart; omega
        · omega

/-- All coordinates are obtained by actual executed certificate calls; no
coordinate-value oracle or assumed execution is supplied. -/
theorem run (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h:Input F n d B vs σ) :
    ∃τ,Run B (program n d vs.length n) σ τ (n*cost F n d vs.length+1) ∧
      Input F n d B vs τ ∧
      (∀i:Fin n,val F canonical names.q.WS τ (outBase n d vs.length+i.val)=coordValue d vs i) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hv,hf,hi,ho⟩:=loop_run F n d B vs n le_rfl σ h
  exact ⟨τ,hr,hτ,fun i=>hv i i.isLt,hi,ho⟩

def coefficient (n d count : Nat) : Nat := n*(formatCoeff n d (E n d) 1 count+38)+1

theorem cost_bound (n d count : Nat) :
    n*cost F n d count+1 ≤ macroBudget F*coefficient n d count := by
  have hcert:=pipeline_cost F names.q names.mn names.an n d (E n d) 1 count
  have hpoint:=(concrete_costBound F).point
  have hone:=(concrete_costBound F).one
  have hs:cost F n d count ≤ macroBudget F*(formatCoeff n d (E n d) 1 count+38) := by
    unfold cost
    nlinarith
  calc n*cost F n d count+1
      ≤ n*(macroBudget F*(formatCoeff n d (E n d) 1 count+38))+macroBudget F :=
        Nat.add_le_add (Nat.mul_le_mul_left n hs) hone
    _ = macroBudget F*coefficient n d count := by unfold coefficient; ring

theorem run_bounded (n d B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h:Input F n d B vs σ) :
    ∃τ,Run B (program n d vs.length n) σ τ (macroBudget F*coefficient n d vs.length) ∧
      Input F n d B vs τ ∧
      (∀i:Fin n,val F canonical names.q.WS τ (outBase n d vs.length+i.val)=coordValue d vs i) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hv,hi,ho⟩:=run F n d B vs σ h
  exact ⟨τ,hr.mono (cost_bound F n d vs.length),hτ,hv,hi,ho⟩

end
end Mathproof.Problem18ConcretePointLoop20261002
end

-- Module 1094/1686: Mathproof.Meta.Problem18ConcreteFixedLevelRoutine20261002
section
/-!
# Fixed-component routine package for the geometric level controller

The checked fixed-test program has an exact cost containing the reference
memory length.  This module replaces that state-dependent quantity by a
static, row-monotone memory cap and packages all remaining finite-profile
obligations in one honest certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteFixedLevelRoutine20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
open Mathproof.Problem18ConcreteFixedTestProgram20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Static code and resource data.  memoryCap d R is chosen before execution
and is monotone in the number of input rows. -/
structure Config where
  depth : Nat → Nat
  memoryCap : Nat → Nat → Nat
  memoryCap_mono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R'
  memoryBank : String
  layoutBank : String
  idx : String
  count : String
  clauseFlag : String
  patternFlag : String
  fixedFlag : String

structure Config.Valid (P : Config) : Prop where
  memory_name : P.memoryBank ≠ canonical.mem
  memory_scratch : P.memoryBank ≠ canonical.scratch
  layout_name : P.layoutBank ≠ canonical.mem
  layout_scratch : P.layoutBank ≠ canonical.scratch
  idx_count : P.idx ≠ P.count
  idx_protected : ∀ x ∈ protectedNames P.count, P.idx ≠ x
  count_fresh : P.count ∉ fixedTargets
  clause_flag :
    P.clauseFlag = Problem18ConcreteFiniteParameterSolver20261002.geoNames.z
  clause_pattern : P.clauseFlag ≠ P.patternFlag
  pattern_reg : P.patternFlag ∉ regNames canonical
  pattern_fixed : P.patternFlag ≠ P.fixedFlag
  fixed_reg : P.fixedFlag ∉ regNames canonical

def Config.program (P : Config) (n d : Nat) : Com :=
  Problem18ConcreteFixedTestProgram20261002.program n d (P.depth d)
    P.memoryBank P.layoutBank P.idx P.count P.clauseFlag P.patternFlag P.fixedFlag

/-- Monotonicity of the static indexed-sequencer cost. -/
theorem existsMappedCost_mono {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) →
      existsMappedCost f xs ≤ existsMappedCost g xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      have hx := h x List.mem_cons_self
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [existsMappedCost]
      omega

def clauseCostBound (F : FieldPresentation K) (D M : Nat)
    {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) : Nat :=
  22 + (12 * M + 6 + Problem18ConcreteClauseDecision20261002.cost F cl D)

def patternCostBound (F : FieldPresentation K) (n d D M : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) : Nat :=
  2 + existsMappedCost (clauseCostBound F D M)
    (clauses (qe (template n d pat)))

def fixedCostBound (F : FieldPresentation K) (n d D M : Nat) : Nat :=
  2 + existsMappedCost (patternCostBound F n d D M)
    (patterns (boxSize n (cpE n d)))

theorem clauseCostBound_mono (F : FieldPresentation K) (D : Nat) {M M' : Nat}
    (hM : M ≤ M') {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) :
    clauseCostBound F D M cl ≤ clauseCostBound F D M' cl := by
  unfold clauseCostBound
  omega

theorem patternCostBound_mono (F : FieldPresentation K) (n d D : Nat)
    {M M' : Nat} (hM : M ≤ M')
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) :
    patternCostBound F n d D M pat ≤ patternCostBound F n d D M' pat := by
  unfold patternCostBound
  have h := existsMappedCost_mono
    (clauseCostBound F D M) (clauseCostBound F D M')
    (clauses (qe (template n d pat)))
    (fun cl _ => clauseCostBound_mono F D hM cl)
  omega

theorem fixedCostBound_mono (F : FieldPresentation K) (n d D : Nat)
    {M M' : Nat} (hM : M ≤ M') :
    fixedCostBound F n d D M ≤ fixedCostBound F n d D M' := by
  unfold fixedCostBound
  have h := existsMappedCost_mono
    (patternCostBound F n d D M) (patternCostBound F n d D M')
    (patterns (boxSize n (cpE n d)))
    (fun pat _ => patternCostBound_mono F n d D hM pat)
  omega

def Config.fixedCost (P : Config) (F : FieldPresentation K)
    (n d R : Nat) : Nat :=
  fixedCostBound F n d (P.depth d) (P.memoryCap d R)

theorem Config.fixedCost_mono (P : Config) (F : FieldPresentation K)
    (n d R R' : Nat) (hR : R ≤ R') :
    P.fixedCost F n d R ≤ P.fixedCost F n d R' :=
  fixedCostBound_mono F n d (P.depth d) (P.memoryCap_mono d R R' hR)

/-- All obligations that depend on the immutable reference state.  This is the
smallest direct certificate consumed by the checked fixed-test theorem after
register-name validity is moved to Config.Valid. -/
structure Reference (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)),
      Slots F canonical names.q.WS (size cl (P.depth d)) B ρ
  memory_words : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
    (ρ.arrs canonical.mem)[k] < B
  memory_length : (ρ.arrs canonical.mem).length ≤ P.memoryCap d rows.length
  count_value : ρ.vars P.count = (ρ.arrs canonical.mem).length
  seven : 7 < B
  image_bound : ∀ v ∈ image P.count ρ, v < B
  zero : val F canonical names.q.WS ρ 0 = 0
  cardinal : ρ.vars names.qr = Fintype.card K
  cardinal_word : Fintype.card K < B
  expressions : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)), ∀ p ∈ sysExprs cl,
      ∀ e ∈ rowExprs p (clauseDeg cl),
        polyDepth e ≤ P.depth d ∧ constBound e < B
  data : ∀ i : Fin (boxSize n d * boxSize n d),
    val F canonical names.q.WS ρ (5 + i.val) =
      flatData (rowData n d rows) i
  words : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)),
      (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
        lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (geoE (pat.1 * boxSize n (cpE n d) + 1)
            (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
        rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) < B
  tape : ρ.InpBounded B

/-- Current mutable state: the reference certificate is existentially hidden,
while Ready is exactly the invariant preserved by the concrete program. -/
def Loaded (P : Config) (F : FieldPresentation K) (n l d B : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  ∃ ρ, Reference P F n d B rows ρ ∧
    Ready F B ρ P.memoryBank P.layoutBank P.count σ

theorem patternCost_le_bound (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env)
    (href : Reference P F n d B rows ρ)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) :
    Problem18ConcreteFixedTestProgram20261002.patternCost F ρ n d (P.depth d) pat ≤
      patternCostBound F n d (P.depth d) (P.memoryCap d rows.length) pat := by
  unfold Problem18ConcreteFixedTestProgram20261002.patternCost patternCostBound
  have hc : ∀ cl ∈ clauses (qe (template n d pat)),
      22 + (12 * (ρ.arrs canonical.mem).length + 6 +
        Problem18ConcreteClauseDecision20261002.cost F cl (P.depth d)) ≤
      clauseCostBound F (P.depth d) (P.memoryCap d rows.length) cl := by
    intro cl _
    unfold clauseCostBound
    have hm := href.memory_length
    omega
  have h := existsMappedCost_mono
    (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 +
      Problem18ConcreteClauseDecision20261002.cost F cl (P.depth d)))
    (clauseCostBound F (P.depth d) (P.memoryCap d rows.length))
    (clauses (qe (template n d pat))) hc
  omega

theorem exactCost_le_fixedCost (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env)
    (href : Reference P F n d B rows ρ) :
    2 + existsMappedCost
      (Problem18ConcreteFixedTestProgram20261002.patternCost F ρ n d (P.depth d))
      (patterns (boxSize n (cpE n d))) ≤
      P.fixedCost F n d rows.length := by
  unfold Config.fixedCost fixedCostBound
  have h := existsMappedCost_mono
    (Problem18ConcreteFixedTestProgram20261002.patternCost F ρ n d (P.depth d))
    (patternCostBound F n d (P.depth d) (P.memoryCap d rows.length))
    (patterns (boxSize n (cpE n d)))
    (fun pat _ => patternCost_le_bound P F n d B rows ρ href pat)
  omega

/-- Fixed-component execution with a state-independent, row-monotone cost.
This is the fixed_spec contract at one actual machine word bound B. -/
theorem fixed_spec_at_B (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (hload : Loaded P F n 1 d B rows σ) :
    ∃ τ, Run B (P.program n d) σ τ (P.fixedCost F n d rows.length) ∧
      τ.vars P.fixedFlag = (if (fixedTest n d rows).1 then 1 else 0) ∧
      Loaded P F n 1 d B rows τ := by
  obtain ⟨ρ, href, hready⟩ := hload
  obtain ⟨τ, hr, hready', hflag⟩ :=
    Problem18ConcreteFixedTestProgram20261002.run F n d (P.depth d) B rows
      P.memoryBank P.layoutBank P.idx P.count P.clauseFlag P.patternFlag P.fixedFlag
      ρ σ hready href.slots href.memory_words href.count_value
      hP.memory_name hP.memory_scratch hP.layout_name hP.layout_scratch
      hP.idx_count hP.idx_protected hP.count_fresh href.seven href.image_bound
      href.zero href.cardinal href.cardinal_word href.expressions href.data
      href.words href.tape hP.clause_flag hP.clause_pattern hP.pattern_reg
      hP.pattern_fixed hP.fixed_reg
  refine ⟨τ, hr.mono (exactCost_le_fixedCost P F n d B rows ρ href),
    hflag, ⟨ρ, href, hready'⟩⟩

/-- The level index is inert for the fixed test, exactly as required by
LevelRoutines.fixed_spec; it is retained here to make the adapter literal. -/
theorem fixed_spec (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (n d0 l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (hload : Loaded P F n (l + 1) d B rows σ) :
    ∃ τ, Run B (P.program n d) σ τ (P.fixedCost F n d rows.length) ∧
      τ.vars P.fixedFlag = (if (fixedTest n d rows).1 then 1 else 0) ∧
      Loaded P F n (l + 1) d B rows τ := by
  simpa only [Loaded] using fixed_spec_at_B P hP F n d B rows σ hload

end
end Mathproof.Problem18ConcreteFixedLevelRoutine20261002
end

-- Module 1095/1686: Mathproof.Meta.Problem18ConcreteFixedNames20261002
section
/-! Concrete, collision-free names for the fixed-component controller. -/

set_option autoImplicit false

namespace Mathproof.Problem18ConcreteFixedNames20261002

open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002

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
  clauseFlag := Problem18ConcreteFiniteParameterSolver20261002.geoNames.z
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
      Problem18ConcreteFiniteParameterSolver20261002.geoNames]

end Mathproof.Problem18ConcreteFixedNames20261002
end

-- Module 1096/1686: Mathproof.Meta.Problem18ConcreteFixedReferenceStatic20261002
section
/-!
# Static discharge of the fixed-test reference bounds

The finite generated expression and workspace obligations are discharged from
computed maxima.  The remaining certificate contains only facts about the
chosen reference environment and its concrete loaded data.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteFixedReferenceStatic20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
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
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18ConcreteFixedStaticBounds20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The four numerical hypotheses which depend only on the fixed profile,
field cardinality, and selected machine word bound. -/
structure StaticRequirements (P : Config) (K : Type) [Fintype K]
    (n d B : Nat) : Prop where
  depth : requiredDepth n d ≤ P.depth d
  words : requiredWord n d < B
  seven : 7 < B
  cardinal : Fintype.card K < B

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
  cardinal : ρ.vars names.qr = Fintype.card K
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
      τ.vars P.fixedFlag = (if (fixedTest n d rows).1 then 1 else 0) ∧
      Loaded P F n 1 d B rows τ := by
  apply fixed_spec_at_B P hP F n d B rows σ
  exact loaded_of_static P F n 1 d B rows ρ σ hs hd hready

end
end Mathproof.Problem18ConcreteFixedReferenceStatic20261002
end

-- Module 1097/1686: Mathproof.Meta.Problem18ConcreteFixedConfigured20261002
section
/-!
# Fully configured concrete fixed-component routine

For a fixed tensor side length `n`, the expression depth is the computed maximum
`requiredDepth n`.  The reference-memory cap is the machine word bound itself;
this is independent of the input state and monotone in the row count.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteFixedConfigured20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseDecision20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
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
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18ConcreteFixedStaticBounds20261002
open Mathproof.Problem18ConcreteFixedReferenceStatic20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem constantMemory_mono (B : Nat) :
    ∀ d R R' : Nat, R ≤ R' → (fun _ _ => B) d R ≤ (fun _ _ => B) d R' := by
  intro d R R' h
  exact Nat.le_refl B

/-- All register names are concrete, depth is the exact computed maximum, and
the reference-memory cost is bounded by the actual machine word bound. -/
def fixedConfig (n B : Nat) : Config :=
  Mathproof.Problem18ConcreteFixedNames20261002.config
    (requiredDepth n) (fun _ _ => B) (constantMemory_mono B)

theorem fixedConfig_valid (n B : Nat) : (fixedConfig n B).Valid := by
  exact Mathproof.Problem18ConcreteFixedNames20261002.config_valid
    (requiredDepth n) (fun _ _ => B) (constantMemory_mono B)

@[simp] theorem fixedConfig_depth (n d B : Nat) :
    (fixedConfig n B).depth d = requiredDepth n d := rfl

@[simp] theorem fixedConfig_memoryCap (n d R B : Nat) :
    (fixedConfig n B).memoryCap d R = B := rfl

/-- Runtime facts about the loaded reference environment.  The only memory-size
condition is the exact, state-dependent inequality `length ≤ B`; all generated
expression-depth, constant, and workspace-size traversals have disappeared. -/
structure RuntimeReference (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)),
      Slots F canonical names.q.WS
        (size cl ((fixedConfig n B).depth d)) B ρ
  memory_words : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
    (ρ.arrs canonical.mem)[k] < B
  memory_length : (ρ.arrs canonical.mem).length ≤ B
  count_value : ρ.vars (fixedConfig n B).count =
    (ρ.arrs canonical.mem).length
  image_bound : ∀ v ∈ image (fixedConfig n B).count ρ, v < B
  zero : val F canonical names.q.WS ρ 0 = 0
  cardinal : ρ.vars names.qr = Fintype.card K
  data : ∀ i : Fin (boxSize n d * boxSize n d),
    val F canonical names.q.WS ρ (5 + i.val) =
      flatData (rowData n d rows) i
  tape : ρ.InpBounded B

theorem RuntimeReference.toDynamic (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env)
    (h : RuntimeReference F n d B rows ρ) :
    DynamicReference (fixedConfig n B) F n d B rows ρ := by
  refine
    { slots := h.slots
      memory_words := h.memory_words
      memory_length := ?_
      count_value := h.count_value
      image_bound := h.image_bound
      zero := h.zero
      cardinal := h.cardinal
      data := h.data
      tape := h.tape }
  simpa only [fixedConfig_memoryCap] using h.memory_length

theorem configured_staticRequirements (n d B : Nat)
    (hword : requiredWord n d < B) (hseven : 7 < B)
    (hcard : Fintype.card K < B) :
    StaticRequirements (fixedConfig n B) K n d B := by
  exact
    { depth := Nat.le_refl _
      words := hword
      seven := hseven
      cardinal := hcard }

/-- The strongest configured fixed-test theorem: concrete names, computed
expression depth, constant monotone memory cap, and no generated-expression or
generated-clause resource hypotheses. -/
theorem fixed_spec (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (hword : requiredWord n d < B) (hseven : 7 < B)
    (hcard : Fintype.card K < B)
    (href : RuntimeReference F n d B rows ρ)
    (hready : Ready F B ρ (fixedConfig n B).memoryBank
      (fixedConfig n B).layoutBank (fixedConfig n B).count σ) :
    ∃ τ, Run B ((fixedConfig n B).program n d) σ τ
        ((fixedConfig n B).fixedCost F n d rows.length) ∧
      τ.vars (fixedConfig n B).fixedFlag =
        (if (fixedTest n d rows).1 then 1 else 0) ∧
      Loaded (fixedConfig n B) F n 1 d B rows τ := by
  exact fixed_spec_of_static (fixedConfig n B) (fixedConfig_valid n B)
    F n d B rows ρ σ
    (configured_staticRequirements n d B hword hseven hcard)
    (href.toDynamic F n d B rows ρ) hready

end
end Mathproof.Problem18ConcreteFixedConfigured20261002
end

-- Module 1098/1686: Mathproof.Meta.Problem18ConcreteFixedDataLoader20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteFixedDataLoader20261002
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

private def anchor_m1097 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def cn : CNames :=
  ⟨"P34.fixed.load.ct","P34.fixed.load.cc","P34.fixed.load.R",
    "P34.fixed.load.z","P34.fixed.load.ck"⟩

theorem cn_valid : cn.Valid canonical names.q := by constructor <;> decide

def fillNames : LNames :=
  ⟨"P34.fixed.fill.bank","P34.fixed.fill.xs","P34.fixed.fill.vs",
    "P34.fixed.fill.nr","P34.fixed.fill.mr","P34.fixed.fill.Nr",
    "P34.fixed.fill.Lr","P34.fixed.fill.k","P34.fixed.fill.i",
    "P34.fixed.fill.ra","P34.fixed.fill.sa","P34.fixed.fill.ci"⟩

theorem fillNames_valid : fillNames.Valid canonical names.q := by constructor <;> decide

def gatherNames : MNames :=
  ⟨"P34.fixed.gather.t","P34.fixed.gather.R",
    "P34.fixed.gather.in","P34.fixed.gather.out"⟩

theorem gatherNames_valid : gatherNames.Valid canonical names.q := by constructor <;> decide

def chosenT : String := "P34.fixed.chosen.t"
def chosenSrc : String := "P34.fixed.chosen.src"
def chosenDst : String := "P34.fixed.chosen.dst"

def setupFill (N : Nat) : Com :=
  .seq (.assign fillNames.bank (.lit 5))
    (.assign fillNames.Lr (.lit (N*N)))

def setupGather (N : Nat) : Com :=
  .seq (.assign gatherNames.R (.var cn.cc))
    (.seq (.assign gatherNames.inB (.lit (inStart N 0)))
      (.assign gatherNames.oB (.lit 5)))

/-- From the compression routine's chosen-row store, zero-pad to a square
coefficient matrix and copy the chosen prefix into slots `5,...,5+N^2-1`. -/
def program {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K) (n d : Nat) : Com :=
  let N:=boxSize n d
  .seq (setupFill N)
    (.seq (fillCom canonical names.q fillNames)
      (.seq (chosenCom (fieldMacros F) names.q cn.cc chosenT chosenSrc chosenDst)
        (.seq (setupGather N)
          (rgLoop (fieldMacros F) names.q gatherNames N (targetTbl n d d)))))

variable (F : FieldPresentation K)

def cost (n d c : Nat) : Nat :=
  let N:=boxSize n d
  4 + fillCost F.e (N*N) +
    chosenCost (fieldMacros F) names.q cn.cc chosenT chosenSrc chosenDst N c +
    6 + rgCost (fieldMacros F) gatherNames N (targetTbl n d d) c

private theorem boundedFunctions_nodup_local_m1097 :
    ∀ n d, (boundedFunctions n d).Nodup := by
  intro n
  induction n with
  | zero => intro d; simp [boundedFunctions]
  | succ n ih =>
      intro d
      rw [boundedFunctions, List.nodup_flatMap]
      constructor
      · intro a ha
        apply List.Nodup.map
        · intro f g h
          funext i
          simpa using congrFun h i.succ
        · exact ih d
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        unfold Function.onFun
        rw [List.disjoint_left]
        intro u hui huj
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hui
        obtain ⟨g, hg, heq⟩ := List.mem_map.mp huj
        have h0 := congrFun heq 0
        have hab : (List.finRange (d+1))[i] ≠ (List.finRange (d+1))[j] := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        apply hab
        apply Fin.ext
        simpa using h0.symm

private theorem boundedExponents_nodup_local_m1097 (n d : Nat) :
    (boundedExponents n d).Nodup := by
  unfold boundedExponents
  apply List.Nodup.map
  · intro f g h
    funext i
    exact congrArg (fun z => z i) h
  · exact boundedFunctions_nodup_local_m1097 n d

theorem targetRow_self (n d : Nat) (v : DenseInput n d K) : targetRow d d v=v := by
  apply Vector.ext
  intro j hj
  unfold targetRow inputCoefficient
  simp only [Vector.getElem_ofFn]
  have he := List.Nodup.idxOf_getElem (boundedExponents_nodup_local_m1097 n d) j hj
  simp [he, hj]

/-- Exact semantic loader from an already-compressed row store. Allocation is
isolated to the supplied slot extent; every data movement is actual IMP. -/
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
  refine ⟨τ, ?_, hSτ, hdata, ?_,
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
end Mathproof.Problem18ConcreteFixedDataLoader20261002
end

-- Module 1100/1686: Mathproof.Meta.Problem18ConcreteFixedReferenceLoader20261002
section
/-!
# B-independent certified banks for the fixed-component routine

The controller's `Loaded` predicate cannot mention the machine word bound `B`.
The threshold is therefore stored in an immutable one-cell bank, and the
certificate carries a family of concrete references above that threshold.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteFixedReferenceLoader20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18ComponentParameters20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def thresholdValue (thresholdBank : String) (σ : Env) : Nat :=
  (σ.arrs thresholdBank).getD 0 0

/-- Bounded raw-row witness needed by the geometric-feasibility routine. -/
structure RawReady (F : FieldPresentation K) (q : RNames) (cn : CNames)
    (n d B : Nat) (rows : List (DenseInput n d K)) (S : Nat)
    (ρ : Env) : Prop where
  loaded : Mathproof.Problem18ClaudeIMPLoaded20261001.Loaded
    F canonical q cn d rows ρ
  slots : Slots F canonical q.WS S B ρ
  zero : val F canonical q.WS ρ 0 = 0
  workspace : rowStart (lenL n d (geoE n d))
      (rows.length * lenM n (geoE n d)) +
      rows.length * boxSize n d ≤ S
  separated : inStart (boxSize n d) 0 + rows.length * boxSize n d ≤
      rowStart (lenL n d (geoE n d))
        (rows.length * lenM n (geoE n d))
  rows_word : rows.length < B
  monomials_word : lenM n (geoE n d) < B
  dense_word : lenD n d < B
  rowsize_word : lenL n d (geoE n d) < B
  memory_words : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
    (ρ.arrs canonical.mem)[k] < B

/-- `RawReady` depends only on the field layout, the two input-size
registers, canonical memory, scratch length, and input tape. -/
theorem RawReady.of_equiv
    {F : FieldPresentation K} {q : RNames} {cn : CNames}
    {n d B S : Nat} {rows : List (DenseInput n d K)} {ρ τ : Env}
    (h : RawReady F q cn n d B rows S ρ)
    (he : τ.vars canonical.e = ρ.vars canonical.e)
    (hp : τ.vars canonical.p = ρ.vars canonical.p)
    (hm : τ.vars canonical.modBase = ρ.vars canonical.modBase)
    (hx : τ.vars canonical.exp = ρ.vars canonical.exp)
    (hws : τ.vars q.WS = ρ.vars q.WS)
    (hN : τ.vars q.N = ρ.vars q.N)
    (hR : τ.vars cn.R = ρ.vars cn.R)
    (hmem : τ.arrs canonical.mem = ρ.arrs canonical.mem)
    (hscratch : (τ.arrs canonical.scratch).length =
      (ρ.arrs canonical.scratch).length)
    (hinp : τ.inp = ρ.inp) :
    RawReady F q cn n d B rows S τ := by
  have hval : ∀ s, val F canonical q.WS τ s = val F canonical q.WS ρ s := by
    intro s
    unfold val
    apply congrArg (Mathproof.Problem18IMPFieldPresentation20261001.decode F)
    funext i
    simp only [Mathproof.Problem18IMPFieldPresentation20261001.slice, hws, hmem]
  refine
    { loaded := ?_
      slots := ?_
      zero := by simpa [hval] using h.zero
      workspace := h.workspace
      separated := h.separated
      rows_word := h.rows_word
      monomials_word := h.monomials_word
      dense_word := h.dense_word
      rowsize_word := h.rowsize_word
      memory_words := ?_ }
  · refine ⟨?_, ?_, ?_⟩
    · rw [hN]
      exact h.loaded.1
    · rw [hR]
      exact h.loaded.2.1
    · intro t ht k
      rw [hval]
      exact h.loaded.2.2 t ht k
  · exact
      { base :=
          { names := h.slots.base.names
            degree := he.trans h.slots.base.degree
            prime := hp.trans h.slots.base.prime
            arithmetic_word := h.slots.base.arithmetic_word
            inverse_word := h.slots.base.inverse_word
            memory_word := by simpa [hmem] using h.slots.base.memory_word
            scratch_word := by
              rw [hscratch]
              exact h.slots.base.scratch_word
            scratch_fit := by
              rw [hscratch]
              exact h.slots.base.scratch_fit
            modulus_fit := by
              rw [hm, hmem]
              exact h.slots.base.modulus_fit
            modulus_value := by
              intro i
              rw [hm, hmem]
              exact h.slots.base.modulus_value i
            exp_word := by rw [hx]; exact h.slots.base.exp_word
            priv := h.slots.base.priv }
        ws_reg := h.slots.ws_reg
        fit := by rw [hws, hmem]; exact h.slots.fit
        modulus_apart := by rw [hm, hws]; exact h.slots.modulus_apart
        canon := by
          intro s hs
          intro i
          change (τ.arrs canonical.mem).getD
            (τ.vars q.WS + s * F.e + i.val) 0 < F.p
          rw [hws, hmem]
          exact h.slots.canon s hs i
        slots_word := h.slots.slots_word }
  · intro k hk
    have hk' : k < (ρ.arrs canonical.mem).length := by
      simpa only [hmem] using hk
    simpa only [hmem] using h.memory_words k hk'

/-- Executable raw-row snapshot.  Besides the row memory it records the one
layout image needed to decode that memory after a destructive routine. -/
def RestorableRawBank (P : Config) (F : FieldPresentation K) (cn : CNames)
    (thresholdBank rowCountBank rawRowsBank : String) (n l d : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  ∃ ρ : Env,
    (∀ B, thresholdValue thresholdBank σ < B →
      ∃ S, RawReady F names.q cn n d B rows S ρ) ∧
    σ.arrs rawRowsBank = ρ.arrs canonical.mem ∧
    σ.arrs P.layoutBank = image P.count ρ ∧
    ρ.vars P.count = (ρ.arrs canonical.mem).length ∧
    (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
    (σ.arrs canonical.scratch).length = (ρ.arrs canonical.scratch).length ∧
    σ.inp = ρ.inp ∧
    (σ.arrs rowCountBank)[0]? = some rows.length

def rawMaterializeCost (P : Config) (d R : Nat) : Nat :=
  12 * P.memoryCap d R + 33

theorem rawMaterializeCost_mono (P : Config) (d R R' : Nat) (h : R ≤ R') :
    rawMaterializeCost P d R ≤ rawMaterializeCost P d R' := by
  unfold rawMaterializeCost
  have := P.memoryCap_mono d R R' h
  omega

def CertifiedBankLoaded (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String) (n l d : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  ∃ ρ : Env,
    (∀ B, thresholdValue thresholdBank σ < B →
      Reference P F n d B rows ρ) ∧
    σ.arrs P.memoryBank = ρ.arrs canonical.mem ∧
    σ.arrs P.layoutBank = image P.count ρ ∧
    (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
    σ.inp = ρ.inp ∧
    (σ.arrs rowCountBank)[0]? = some rows.length ∧
    0 < (σ.arrs thresholdBank).length

/-- Exact details needed by the fixed adapter.  The materializer is a real
`skip` command because the immutable banks already form `Ready`. -/
def materializeProgram : Com := .skip

def materializeCost (_d _R : Nat) : Nat := 1

theorem materializeCost_mono (d R R' : Nat) (h : R ≤ R') :
    materializeCost d R ≤ materializeCost d R' := by
  rfl

theorem materialize_details
    (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String)
    (n l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : CertifiedBankLoaded P F rowCountBank thresholdBank n l d rows σ)
    (hbase : Base F canonical B σ)
    (hbound : thresholdValue thresholdBank σ < B) :
    ∃ ξ ρ, Run B materializeProgram σ ξ (materializeCost d rows.length) ∧
      Reference P F n d B rows ρ ∧
      Ready F B ρ P.memoryBank P.layoutBank P.count ξ ∧
      (ξ.arrs rowCountBank)[0]? = some rows.length ∧
      thresholdValue thresholdBank ξ < B := by
  obtain ⟨ρ, href, hm, hl, hml, hi, hrc, _⟩ := h
  refine ⟨σ, ρ, ?_, href B hbound, ?_, hrc, hbound⟩
  · simpa only [materializeProgram, materializeCost] using
      (Run.skip (B := B) (σ := σ))
  · exact
      { base := hbase
        memory := hm
        layout := hl
        memLength := hml
        input := hi }

/-- The compact form consumed by the fixed-component adapter. -/
theorem materialize_run
    (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String)
    (n l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : CertifiedBankLoaded P F rowCountBank thresholdBank n l d rows σ)
    (hbase : Base F canonical B σ)
    (hbound : thresholdValue thresholdBank σ < B) :
    ∃ ξ, Run B materializeProgram σ ξ (materializeCost d rows.length) ∧
      Loaded P F n l d B rows ξ ∧
      (ξ.arrs rowCountBank)[0]? = some rows.length ∧
      thresholdValue thresholdBank ξ < B := by
  obtain ⟨ξ, ρ, hr, href, hready, hrow, hthreshold⟩ :=
    materialize_details P F rowCountBank thresholdBank n l d B rows σ
      h hbase hbound
  exact ⟨ξ, hr, ⟨ρ, href, hready⟩, hrow, hthreshold⟩

end
end Mathproof.Problem18ConcreteFixedReferenceLoader20261002
end

-- Module 1110/1686: Mathproof.Meta.Problem18ConcreteFixedLevelAdapter20261002
section
set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Mathproof.Problem18ConcreteFixedLevelAdapter20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteClauseBatch20261002
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ConcreteFixedStaticBounds20261002
open Mathproof.Problem18ConcreteFixedNames20261002
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18ConcreteFixedReferenceLoader20261002
open Mathproof.Problem18ClaudeControlLayer20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

abbrev BankLoaded (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String) (n l d : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  CertifiedBankLoaded P F rowCountBank thresholdBank n l d rows σ

def ControlPre (F : FieldPresentation K) (thresholdBank : String)
    (_d0 B : Nat) (σ : Env) : Prop :=
  Base F canonical B σ ∧ thresholdValue thresholdBank σ < B

def fixedCost (P : Config) (F : FieldPresentation K)
    (n d R : Nat) : Nat :=
  materializeCost d R + P.fixedCost F n d R

theorem fixedCost_mono (P : Config) (F : FieldPresentation K)
    (n d R R' : Nat) (h : R ≤ R') :
    fixedCost P F n d R ≤ fixedCost P F n d R' := by
  unfold fixedCost
  have h₁ := materializeCost_mono d R R' h
  have h₂ := P.fixedCost_mono F n d R R' h
  omega

/-- Shared controller payload: the fixed certificate and the ordered raw-row
snapshot required to reconstruct feasibility input after destructive calls. -/
def ControllerLoaded (P : Config) (F : FieldPresentation K)
    (cn : CNames)
    (rowCountBank thresholdBank rawRowsBank : String) (n l d : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  BankLoaded P F rowCountBank thresholdBank n l d rows σ ∧
  RestorableRawBank P F cn thresholdBank rowCountBank rawRowsBank n l d rows σ

/-- Controller-ready concrete names/depth and a loader-supplied monotone cap. -/
def controlConfig (n : Nat) (memoryCap : Nat → Nat → Nat)
    (hmono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R') : Config :=
  Mathproof.Problem18ConcreteFixedNames20261002.config
    (requiredDepth n) memoryCap hmono

end
end Mathproof.Problem18ConcreteFixedLevelAdapter20261002
end

-- Module 1112/1686: Mathproof.Meta.Problem18ConcreteRawBankInitializer20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteRawBankInitializer20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteScalarCell20261002
open Mathproof.Problem18ConcreteArrayBank20261002
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ConcreteFixedReferenceLoader20261002
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCompress20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def saveLayoutProgram (bank count : String) : Com :=
  .seq (.store bank (.lit 0) (.var canonical.e))
    (.seq (.store bank (.lit 1) (.var canonical.p))
      (.seq (.store bank (.lit 2) (.var canonical.modBase))
        (.seq (.store bank (.lit 3) (.var canonical.exp))
          (.seq (.store bank (.lit 4) (.var names.q.WS))
            (.seq (.store bank (.lit 5) (.var names.qr))
              (.store bank (.lit 6) (.var count)))))))

def savedLayout (bank count : String) (σ : Env) : Env :=
  ((((((σ.setArr bank 0 (σ.vars canonical.e)).setArr bank 1 (σ.vars canonical.p)).setArr
    bank 2 (σ.vars canonical.modBase)).setArr bank 3 (σ.vars canonical.exp)).setArr
    bank 4 (σ.vars names.q.WS)).setArr bank 5 (σ.vars names.qr)).setArr
    bank 6 (σ.vars count)

theorem saveLayout_run (bank count : String) (B : Nat) (σ : Env)
    (hlen : (σ.arrs bank).length = 7)
    (hbound : ∀ v ∈ image count σ, v < B)
    (hindex : 7 < B) :
    Run B (saveLayoutProgram bank count) σ (savedLayout bank count σ) 21 ∧
      (savedLayout bank count σ).arrs bank = image count σ ∧
      (∀ a, a ≠ bank → (savedLayout bank count σ).arrs a = σ.arrs a) ∧
      (savedLayout bank count σ).vars = σ.vars ∧
      (savedLayout bank count σ).inp = σ.inp ∧
      (savedLayout bank count σ).out = σ.out := by
  let σ1 := σ.setArr bank 0 (σ.vars canonical.e)
  let σ2 := σ1.setArr bank 1 (σ.vars canonical.p)
  let σ3 := σ2.setArr bank 2 (σ.vars canonical.modBase)
  let σ4 := σ3.setArr bank 3 (σ.vars canonical.exp)
  let σ5 := σ4.setArr bank 4 (σ.vars names.q.WS)
  let σ6 := σ5.setArr bank 5 (σ.vars names.qr)
  have h0 := Run.store (a := bank) (σ := σ)
    (evalB_lit (by omega : 0 < B))
    (evalB_var (hbound (σ.vars canonical.e) (by simp [image]))) (by omega : 0 < (σ.arrs bank).length)
  have h1 := Run.store (a := bank) (σ := σ1)
    (evalB_lit (by omega : 1 < B))
    (evalB_var (by simpa [σ1, vars_setArr] using hbound (σ.vars canonical.p) (by simp [image])))
    (by simpa [σ1, arrs_setArr] using (show 1 < (σ.arrs bank).length by omega))
  have h2 := Run.store (a := bank) (σ := σ2)
    (evalB_lit (by omega : 2 < B))
    (evalB_var (by simpa [σ2, σ1, vars_setArr] using hbound (σ.vars canonical.modBase) (by simp [image])))
    (by simpa [σ2, σ1, arrs_setArr] using (show 2 < (σ.arrs bank).length by omega))
  have h3 := Run.store (a := bank) (σ := σ3)
    (evalB_lit (by omega : 3 < B))
    (evalB_var (by simpa [σ3, σ2, σ1, vars_setArr] using hbound (σ.vars canonical.exp) (by simp [image])))
    (by simpa [σ3, σ2, σ1, arrs_setArr] using (show 3 < (σ.arrs bank).length by omega))
  have h4 := Run.store (a := bank) (σ := σ4)
    (evalB_lit (by omega : 4 < B))
    (evalB_var (by simpa [σ4, σ3, σ2, σ1, vars_setArr] using hbound (σ.vars names.q.WS) (by simp [image])))
    (by simpa [σ4, σ3, σ2, σ1, arrs_setArr] using (show 4 < (σ.arrs bank).length by omega))
  have h5 := Run.store (a := bank) (σ := σ5)
    (evalB_lit (by omega : 5 < B))
    (evalB_var (by simpa [σ5, σ4, σ3, σ2, σ1, vars_setArr] using hbound (σ.vars names.qr) (by simp [image])))
    (by simpa [σ5, σ4, σ3, σ2, σ1, arrs_setArr] using (show 5 < (σ.arrs bank).length by omega))
  have h6 := Run.store (a := bank) (σ := σ6)
    (evalB_lit (by omega : 6 < B))
    (evalB_var (by simpa [σ6, σ5, σ4, σ3, σ2, σ1, vars_setArr] using hbound (σ.vars count) (by simp [image])))
    (by simpa [σ6, σ5, σ4, σ3, σ2, σ1, arrs_setArr] using (show 6 < (σ.arrs bank).length by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [saveLayoutProgram, savedLayout, σ1, σ2, σ3, σ4, σ5, σ6,
      Expr.size, Nat.reduceAdd, vars_setArr] using
      h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6)))))
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < 7
    · interval_cases i <;> simp [savedLayout, image, hlen]
    · have hi' : 7 ≤ i := by omega
      have hl : ((savedLayout bank count σ).arrs bank).length = 7 := by
        simp [savedLayout, hlen]
      have hr : (image count σ).length = 7 := by simp [image]
      rw [List.getElem?_eq_none (by rw [hl]; exact hi'),
        List.getElem?_eq_none (by rw [hr]; exact hi')]
  · intro a ha
    simp [savedLayout, ha]
  · simp [savedLayout]
  · simp [savedLayout]
  · simp [savedLayout]

end
end Mathproof.Problem18ConcreteRawBankInitializer20261002
end

-- Module 1163/1686: Mathproof.Meta.Problem18FunctionFieldPlaceEquiv20260930
/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/
-- End of third-party portion.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Coordinate-free places and the two-chart presentation

This file proves that the intrinsic valuation-subring places of a one-dimensional function field
are equivalent to the finite/infinite two-chart presentation.  The proof restricts a place to
`k(X)`, applies Ostrowski's theorem, and recovers the unique height-one centre in the appropriate
integral closure.

## Main definitions

* `FunctionField.Place.ofChart`: regard a coordinate place as an intrinsic place.
* `FunctionField.Place.toChart`: recover a coordinate chart from an intrinsic place.
* `FunctionField.chartToPlace`: the equivalence between the two presentations.
* `FunctionField.placeValuation_isEquiv`: compatibility of normalized valuations.
-/

open scoped nonZeroDivisors Polynomial RatFunc WithZero

noncomputable section

namespace FunctionField

open MonoidWithZeroHom
open Chart

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- Classical decidable equality for the rational function field used by Ostrowski. -/
local instance instDecidableEqRatFuncPlaceEquiv : DecidableEq k⟮X⟯ := Classical.decEq _

/-- A coordinate place, regarded as an intrinsic valuation subring. -/
noncomputable def Place.ofChart (w : PlaceA k K) : Place k K := by
  let q := placeValuation k K w
  let V := q.valuationSubring
  have hqdisc : q.IsRankOneDiscrete := by
    rcases w with w | w <;> dsimp [q, placeValuation] <;> infer_instance
  have hqnontrivial : q.IsNontrivial := by
    rcases w with w | w <;> dsimp [q, placeValuation] <;> infer_instance
  refine
    { toValuationSubring := V
      ne_top := by
        change q.valuationSubring ≠ ⊤
        intro htop
        exact (Valuation.valuationSubring_eq_top_iff q).mp htop hqnontrivial
      triv_on_k := fun c => by
        rw [Valuation.mem_valuationSubring_iff]
        exact placeValuation_algebraMap_le_one k K w c
      isDiscrete := ?_ }
  let : q.IsRankOneDiscrete := hqdisc
  let h := Valuation.isEquiv_valuation_valuationSubring q
  exact ⟨h.orderMonoidIso₀.symm.trans
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q)⟩

@[simp]
theorem Place.ofChart_toValuationSubring (w : PlaceA k K) :
    (Place.ofChart k K w).toValuationSubring =
      (placeValuation k K w).valuationSubring := rfl

/-- The normalized intrinsic valuation attached to a coordinate place is exactly its coordinate
valuation. This strengthens equivalence by using uniqueness of the ordered `ℤᵐ⁰`
normalization. -/
theorem Place.ofChart_valuation_eq (w : PlaceA k K) :
    (Place.ofChart k K w).valuation = placeValuation k K w := by
  let q := placeValuation k K w
  let V := q.valuationSubring
  have hqdisc : q.IsRankOneDiscrete := by
    rcases w with w | w <;> dsimp [q, placeValuation] <;> infer_instance
  let : q.IsRankOneDiscrete := hqdisc
  let h := Valuation.isEquiv_valuation_valuationSubring q
  let e : ValueGroup₀ (.ofClass V.valuation) ≃*o ℤᵐ⁰ :=
    h.orderMonoidIso₀.symm.trans
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q)
  have hnorm : (Place.ofChart k K w).normalization = e :=
    orderMonoidIso_withZeroMulInt_unique _ _
  ext x
  change (Place.ofChart k K w).normalization
      (V.valuation.restrict x) = q x
  rw [hnorm]
  change (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q)
      (h.orderMonoidIso₀.symm (V.valuation.restrict x)) = q x
  rw [show h.orderMonoidIso₀.symm (V.valuation.restrict x) = q.restrict x by
    change h.orderMonoidIso₀.symm
      (q.valuationSubring.valuation.restrict x) = q.restrict x
    exact h.orderMonoidIso₀.symm_apply_eq.mpr (h.orderMonoidIso₀_spec x).symm]
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (by
        rcases w with w | w
        · exact w.valuation_surjective K
        · exact w.valuation_surjective K) x

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem Place.finite_X_le_one
    (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    w.valuation K (algebraMap k⟮X⟯ K RatFunc.X) ≤ 1 := by
  let r : ringOfIntegers k K := algebraMap k[X] (ringOfIntegers k K) Polynomial.X
  have hr := w.valuation_le_one (K := K) r
  have hr_eq : (r : K) = algebraMap k⟮X⟯ K RatFunc.X := by
    calc
      (r : K) = algebraMap (ringOfIntegers k K) K r := rfl
      _ = algebraMap k[X] K Polynomial.X := by
        simpa only [r] using
          (IsScalarTower.algebraMap_apply k[X] (ringOfIntegers k K) K Polynomial.X).symm
      _ = algebraMap k⟮X⟯ K RatFunc.X := by
        rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K, RatFunc.algebraMap_X]
  rw [← hr_eq]
  exact hr

namespace Place

variable {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L]
  [Algebra R L] [IsFractionRing R L]

/-- The centre in a Dedekind model of a valuation subring containing that model. -/
noncomputable def centerIdeal (V : ValuationSubring L)
    (hR : ∀ r : R, algebraMap R L r ∈ V) : Ideal R :=
  (IsLocalRing.maximalIdeal V).comap
    ((algebraMap R L).codRestrict V hR)

instance centerIdeal_isPrime (V : ValuationSubring L)
    (hR : ∀ r : R, algebraMap R L r ∈ V) : (centerIdeal V hR).IsPrime :=
  (IsLocalRing.maximalIdeal V).comap_isPrime _

/-- A nonzero centre is a height-one prime of a Dedekind model. -/
noncomputable def center (V : ValuationSubring L)
    (hR : ∀ r : R, algebraMap R L r ∈ V) (hne : centerIdeal V hR ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum R where
  asIdeal := centerIdeal V hR
  isPrime := inferInstance
  ne_bot := hne

theorem valuationSubringAtPrime_center (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hR : ∀ r : R, algebraMap R L r ∈ V) (hne : centerIdeal V hR ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L (center V hR hne) = V := by
  let w := center V hR hne
  let A := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L w
  have hle : A ≤ V := by
    rintro x hx
    have hvx : w.valuation L x ≤ 1 := by
      rw [← Valuation.mem_valuationSubring_iff,
        ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx
    obtain ⟨a, s, hxs⟩ := w.exists_primeCompl_mul_eq_of_integer x hvx
    have hs_not_center : (s : R) ∉ centerIdeal V hR := by
      change (s : R) ∉ w.asIdeal
      exact s.property
    have hs_inv_mem : (algebraMap R L s)⁻¹ ∈ V := by
      have hs_not_max :
          ((⟨algebraMap R L s, hR s⟩ : V) ∉ IsLocalRing.maximalIdeal V) := by
        exact hs_not_center
      have hs_unit : IsUnit (⟨algebraMap R L s, hR s⟩ : V) := by
        simpa [IsLocalRing.mem_maximalIdeal] using hs_not_max
      obtain ⟨u, hu⟩ := hs_unit
      have hinv_mem : (algebraMap R L s)⁻¹ ∈ V := by
        have huval : ((u : V) : L) = algebraMap R L s := by
          exact congrArg Subtype.val hu
        have huinv : (((u⁻¹ : Vˣ) : V) : L) = (algebraMap R L s)⁻¹ := by
          have hmV : ((u⁻¹ : Vˣ) : V) * (u : V) = 1 := by simp
          have hmL := congrArg (fun z : V => (z : L)) hmV
          change (((u⁻¹ : Vˣ) : V) : L) * ((u : V) : L) = 1 at hmL
          rw [huval] at hmL
          exact eq_inv_of_mul_eq_one_left hmL
        rw [← huinv]
        exact (u⁻¹ : Vˣ).val.property
      exact hinv_mem
    have hs_ne : algebraMap R L s ≠ 0 := by
      have hsR : (s : R) ≠ 0 := by
        intro hs0
        exact s.property (hs0 ▸ w.asIdeal.zero_mem)
      intro hs0
      apply hsR
      apply FaithfulSMul.algebraMap_injective R L
      simpa using hs0
    have hx_eq : x = algebraMap R L a * (algebraMap R L s)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq₀ hs_ne).2
      exact hxs
    rw [hx_eq]
    exact V.mul_mem _ _ (hR a) hs_inv_mem
  exact ValuationSubring.eq_of_le_of_ne_top A hle hV

end Place

namespace Place

local instance instTowerConstantsRatFunc : IsScalarTower k k⟮X⟯ K :=
  IsScalarTower.of_algebraMap_eq fun c => by
    exact (IsScalarTower.algebraMap_apply k k[X] K c).trans
      (IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K (algebraMap k k[X] c))

/-- The restriction of an intrinsic place to the rational function subfield. -/
noncomputable def restrict (v : Place k K) : Valuation k⟮X⟯ ℤᵐ⁰ :=
  v.valuation.comap (algebraMap k⟮X⟯ K)

instance restrict_isTrivialOn (v : Place k K) : (restrict k K v).IsTrivialOn k where
  eq_one c hc := by
    change v.valuation
      (algebraMap k⟮X⟯ K (algebraMap k k⟮X⟯ c)) = 1
    rw [← IsScalarTower.algebraMap_apply k k⟮X⟯ K]
    exact Valuation.IsTrivialOn.eq_one c hc

omit [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] in
theorem restrict_isNontrivial (v : Place k K) :
    (restrict k K v).IsNontrivial := by
  let q := restrict k K v
  by_contra hq
  let : v.valuation.IsTrivialOn k⟮X⟯ :=
    { eq_one := fun a ha => by
        change q a = 1
        by_contra hne
        apply hq
        refine ⟨a, ?_, hne⟩
        simp [restrict, ha] }
  obtain ⟨y, hy0, hy1⟩ :=
    (inferInstance : v.valuation.IsNontrivial).exists_val_nontrivial
  have hy : y ≠ 0 := v.valuation.ne_zero_iff.mp hy0
  exact (Valuation.transcendental_of_ne_one k⟮X⟯ y hy hy1)
    (Algebra.IsAlgebraic.isAlgebraic y)

omit [FunctionField k K] in
theorem restrict_classification (v : Place k K) :
    Xor ((restrict k K v).IsEquiv (RatFunc.inftyValuation k))
      (∃! u : IsDedekindDomain.HeightOneSpectrum k[X],
        (restrict k K v).IsEquiv (u.valuation k⟮X⟯)) := by
  let q := restrict k K v
  let : q.IsNontrivial := restrict_isNontrivial k K v
  let : q.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' q
  exact RatFunc.valuation_isEquiv_infty_or_adic (v := q)

omit [IsScalarTower k k[X] K] [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem finiteRing_le (v : Place k K)
    (u : IsDedekindDomain.HeightOneSpectrum k[X])
    (h : (restrict k K v).IsEquiv (u.valuation k⟮X⟯)) :
    ∀ r : ringOfIntegers k K, algebraMap (ringOfIntegers k K) K r ∈
      v.toValuationSubring := by
  have hpoly : ∀ p : k[X], algebraMap k[X] K p ∈ v.toValuationSubring := by
    intro p
    rw [← v.valuationSubring_valuation, Valuation.mem_valuationSubring_iff]
    rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K]
    exact h.le_one_iff_le_one.mpr (u.valuation_le_one p)
  let : IsIntegrallyClosedIn v.toValuationSubring.toSubring K :=
    Subring.isIntegrallyClosedIn_iff.mpr fun {_x} hx =>
      LocalSubring.mem_of_isMax_of_isIntegral
        v.toValuationSubring.isMax_toLocalSubring hx
  have hle : (ringOfIntegers k K).toSubring ≤ v.toValuationSubring.toSubring :=
    (Subring.integralClosure_le_iff).mpr hpoly
  exact fun r => hle r.property

omit [IsScalarTower k k[X] K] in
theorem finiteCenter_ne (v : Place k K)
    (u : IsDedekindDomain.HeightOneSpectrum k[X])
    (h : (restrict k K v).IsEquiv (u.valuation k⟮X⟯)) :
    centerIdeal v.toValuationSubring (finiteRing_le k K v u h) ≠ ⊥ := by
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u.ne_bot
  let r : ringOfIntegers k K := algebraMap k[X] (ringOfIntegers k K) a
  have hr_ne : r ≠ 0 := by
    intro hr
    apply ha_ne
    apply FaithfulSMul.algebraMap_injective k[X] (ringOfIntegers k K)
    simpa [r] using hr
  intro hbot
  have hr_center : r ∈
      centerIdeal v.toValuationSubring (finiteRing_le k K v u h) := by
    change (⟨algebraMap (ringOfIntegers k K) K r,
      finiteRing_le k K v u h r⟩ : v.toValuationSubring) ∈
        IsLocalRing.maximalIdeal v.toValuationSubring
    rw [v.toValuationSubring.valuation_lt_one_iff]
    have hnorm : v.valuation (algebraMap (ringOfIntegers k K) K r) < 1 := by
      rw [show algebraMap (ringOfIntegers k K) K r = algebraMap k[X] K a by
        simpa only [r] using
          (IsScalarTower.algebraMap_apply k[X] (ringOfIntegers k K) K a).symm,
        IsScalarTower.algebraMap_apply k[X] k⟮X⟯ K]
      exact h.lt_one_iff_lt_one.mpr
        ((u.valuation_lt_one_iff_mem a).mpr ha_mem)
    simpa only [map_one] using
      v.valuation_isEquiv_canonical.lt_one_iff_lt_one.mp hnorm
  rw [hbot] at hr_center
  exact hr_ne (Ideal.mem_bot.mp hr_center)

omit [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] in
theorem infiniteRing_le (v : Place k K)
    (h : (restrict k K v).IsEquiv (RatFunc.inftyValuation k)) :
    ∀ r : infiniteIntegers k K, algebraMap (infiniteIntegers k K) K r ∈
      v.toValuationSubring := by
  have hbase : ∀ a : inftyValuationSubring k,
      algebraMap (inftyValuationSubring k) K a ∈ v.toValuationSubring := by
    intro a
    rw [← v.valuationSubring_valuation, Valuation.mem_valuationSubring_iff]
    rw [IsScalarTower.algebraMap_apply (inftyValuationSubring k) k⟮X⟯ K]
    exact h.le_one_iff_le_one.mpr a.property
  let : IsIntegrallyClosedIn v.toValuationSubring.toSubring K :=
    Subring.isIntegrallyClosedIn_iff.mpr fun {_x} hx =>
      LocalSubring.mem_of_isMax_of_isIntegral
        v.toValuationSubring.isMax_toLocalSubring hx
  have hle : (infiniteIntegers k K).toSubring ≤ v.toValuationSubring.toSubring :=
    (Subring.integralClosure_le_iff).mpr hbase
  exact fun r => hle r.property

omit [Algebra k[X] K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] in
theorem infiniteCenter_ne (v : Place k K)
    (h : (restrict k K v).IsEquiv (RatFunc.inftyValuation k)) :
    centerIdeal v.toValuationSubring (infiniteRing_le k K v h) ≠ ⊥ := by
  let A := inftyValuationSubring k
  let u := IsDiscreteValuationRing.maximalIdeal A
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u.ne_bot
  let r : infiniteIntegers k K := algebraMap A (infiniteIntegers k K) a
  have hr_ne : r ≠ 0 := by
    intro hr
    apply ha_ne
    apply FaithfulSMul.algebraMap_injective A (infiniteIntegers k K)
    simpa [r] using hr
  intro hbot
  have hr_center : r ∈
      centerIdeal v.toValuationSubring (infiniteRing_le k K v h) := by
    change (⟨algebraMap (infiniteIntegers k K) K r,
      infiniteRing_le k K v h r⟩ : v.toValuationSubring) ∈
        IsLocalRing.maximalIdeal v.toValuationSubring
    rw [v.toValuationSubring.valuation_lt_one_iff]
    have hnorm : v.valuation (algebraMap (infiniteIntegers k K) K r) < 1 := by
      rw [show algebraMap (infiniteIntegers k K) K r = algebraMap A K a by
        simpa only [r] using
          (IsScalarTower.algebraMap_apply A (infiniteIntegers k K) K a).symm,
        IsScalarTower.algebraMap_apply A k⟮X⟯ K]
      exact h.lt_one_iff_lt_one.mpr
        ((Valuation.mem_maximalIdeal_iff (v := RatFunc.inftyValuation k)).mp ha_mem)
    simpa only [map_one] using
      v.valuation_isEquiv_canonical.lt_one_iff_lt_one.mp hnorm
  rw [hbot] at hr_center
  exact hr_ne (Ideal.mem_bot.mp hr_center)

omit [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [IsScalarTower k[X] k⟮X⟯ K] in
theorem infinite_X_gt_one
    (w : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    1 < w.valuation K (algebraMap k⟮X⟯ K RatFunc.X) := by
  let A := inftyValuationSubring k
  let u := IsDiscreteValuationRing.maximalIdeal A
  have hund : w.asIdeal.under A = u.asIdeal := by
    exact IsLocalRing.eq_maximalIdeal inferInstance
  let : w.asIdeal.LiesOver u.asIdeal := ⟨hund.symm⟩
  have hbase : (u.valuation k⟮X⟯).IsEquiv (RatFunc.inftyValuation k) := by
    rw [Valuation.isEquiv_iff_valuationSubring]
    apply ValuationSubring.toSubring_injective
    have hmap : Subring.map (algebraMap A k⟮X⟯) ⊤ = A.toSubring := by
      ext x
      constructor
      · rintro ⟨a, _, rfl⟩
        exact a.property
      · intro hx
        exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
    exact (IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := A) (K := k⟮X⟯)).symm.trans hmap
  have hbaseX : 1 < u.valuation k⟮X⟯ RatFunc.X :=
    hbase.one_lt_iff_one_lt.mpr (by simp [← WithZero.exp_zero])
  have he : u.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal u.ne_bot
  have hpow : 1 < (u.valuation k⟮X⟯ RatFunc.X) ^
      u.asIdeal.ramificationIdx' w.asIdeal := by
    exact one_lt_pow₀ hbaseX he
  rw [Ideal.ramificationIdx'_eq_ramificationIdx u.asIdeal w.asIdeal u.ne_bot,
    u.valuation_liesOver K w RatFunc.X] at hpow
  exact hpow

theorem ofChart_injective : Function.Injective (Place.ofChart k K) := by
  intro w₁ w₂ hw
  have hsub := congrArg Place.toValuationSubring hw
  simp only [Place.ofChart_toValuationSubring] at hsub
  rcases w₁ with w₁ | w₁ <;> rcases w₂ with w₂ | w₂
  · congr 1
    exact IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation
      ((Valuation.isEquiv_iff_valuationSubring _ _).mpr hsub)
  · have hequiv : (w₁.valuation K).IsEquiv (w₂.valuation K) :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mpr hsub
    have hle := hequiv.le_one_iff_le_one.mp (finite_X_le_one k K w₁)
    exact (not_le_of_gt (infinite_X_gt_one k K w₂) hle).elim
  · have hequiv : (w₂.valuation K).IsEquiv (w₁.valuation K) :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mpr hsub.symm
    have hle := hequiv.le_one_iff_le_one.mp (finite_X_le_one k K w₂)
    exact (not_le_of_gt (infinite_X_gt_one k K w₁) hle).elim
  · congr 1
    exact IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation
      ((Valuation.isEquiv_iff_valuationSubring _ _).mpr hsub)

/-- Every intrinsic place occurs on one of the two coordinate charts. -/
theorem exists_chart (v : Place k K) :
    ∃ w : PlaceA k K, Place.ofChart k K w = v := by
  rcases restrict_classification k K v with h | h
  · let w := center v.toValuationSubring
      (infiniteRing_le k K v h.1) (infiniteCenter_ne k K v h.1)
    refine ⟨Sum.inr w, Place.ext ?_⟩
    rw [Place.ofChart_toValuationSubring]
    change (w.valuation K).valuationSubring = _
    rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact valuationSubringAtPrime_center v.toValuationSubring v.ne_top
      (infiniteRing_le k K v h.1) (infiniteCenter_ne k K v h.1)
  · let u := h.1.choose
    have hu := h.1.choose_spec.1
    let w := center v.toValuationSubring
      (finiteRing_le k K v u hu) (finiteCenter_ne k K v u hu)
    refine ⟨Sum.inl w, Place.ext ?_⟩
    rw [Place.ofChart_toValuationSubring]
    change (w.valuation K).valuationSubring = _
    rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact valuationSubringAtPrime_center v.toValuationSubring v.ne_top
      (finiteRing_le k K v u hu) (finiteCenter_ne k K v u hu)

/-- Recover a coordinate chart containing an intrinsic place. -/
noncomputable def toChart (v : Place k K) : PlaceA k K :=
  Classical.choose (exists_chart k K v)

theorem ofChart_toChart (v : Place k K) :
    Place.ofChart k K (toChart k K v) = v :=
  Classical.choose_spec (exists_chart k K v)

/-- Coordinate places and intrinsic places are equivalent. -/
noncomputable def chartToPlaceCore : PlaceA k K ≃ Place k K where
  toFun := Place.ofChart k K
  invFun := toChart k K
  left_inv w := ofChart_injective k K (ofChart_toChart k K (Place.ofChart k K w))
  right_inv := ofChart_toChart k K

end Place

/-- The equivalence from the two-chart construction to coordinate-free places. -/
noncomputable abbrev chartToPlace : PlaceA k K ≃ Place k K :=
  Place.chartToPlaceCore k K

@[simp]
theorem chartToPlace_apply (w : PlaceA k K) :
    chartToPlace k K w = Place.ofChart k K w := rfl

/-- Compatibility of the chart and intrinsic normalized valuations. -/
theorem placeValuation_eq (w : PlaceA k K) :
    (chartToPlace k K w).valuation = placeValuation k K w :=
  Place.ofChart_valuation_eq k K w

end FunctionField

/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/

/-!
# Coordinate-free divisors and degree

This file transports the two-chart divisor group to intrinsic places and identifies the transported
degree with the residue-field weighted sum.

## Main definitions

* `FunctionField.Divisor`: divisors indexed by intrinsic places.
* `FunctionField.divisorEquivChart`: equivalence with the two-chart divisor group.
* `FunctionField.Divisor.deg`: intrinsic divisor degree.
* `FunctionField.principalDivisor`: coordinate-free principal divisors.
-/

open scoped nonZeroDivisors Polynomial RatFunc WithZero

noncomputable section

namespace FunctionField

open Chart

variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- Classical decidable equality for the coordinate rational function field. -/
local instance instDecidableEqRatFuncCoordinateFreeDivisor : DecidableEq k⟮X⟯ :=
  Classical.decEq _

namespace Place

/-- Constant-field algebra structure on a finite-place valuation subring. -/
noncomputable local instance finiteVspAlgebra
    (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    Algebra k (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) :=
  ((algebraMap (ringOfIntegers k K)
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w)).comp
      (algebraMap k (ringOfIntegers k K))).toAlgebra

/-- Scalar-tower compatibility for a finite-place valuation subring. -/
local instance finiteVspTower
    (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    IsScalarTower k (ringOfIntegers k K)
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The finite-chart valuation subring is the valuation subring of the intrinsic place. -/
noncomputable def finiteValuationSubringAlgEquiv
    (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w ≃ₐ[k]
      (Place.ofChart k K (Sum.inl w)).toValuationSubring := by
  let e : (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w).toSubring ≃+*
      (Place.ofChart k K (Sum.inl w)).toValuationSubring.toSubring :=
    RingEquiv.subringCongr <| congrArg ValuationSubring.toSubring <|
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring
        (K := K) (v := w)).trans (Place.ofChart_toValuationSubring k K (Sum.inl w)).symm
  exact
    { __ := e
      commutes' := fun c => by
        apply Subtype.ext
        change algebraMap (ringOfIntegers k K) K
          (algebraMap k (ringOfIntegers k K) c) = algebraMap k K c
        exact (IsScalarTower.algebraMap_apply k (ringOfIntegers k K) K c).symm }

/-- The finite-chart residue field is the intrinsic residue field. -/
noncomputable def finiteResidueAlgEquiv
    (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    (ringOfIntegers k K ⧸ w.asIdeal) ≃ₐ[k]
      (Place.ofChart k K (Sum.inl w)).residueField := by
  let e₀ : (ringOfIntegers k K ⧸ w.asIdeal) ≃ₐ[k] w.asIdeal.ResidueField :=
    AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom k (ringOfIntegers k K ⧸ w.asIdeal) w.asIdeal.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField w.asIdeal)
  let e₁ : w.asIdeal.ResidueField ≃ₐ[k]
      IsLocalRing.ResidueField
        (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) :=
    IsLocalRing.ResidueField.mapAlgEquiv
      ((IsDedekindDomain.HeightOneSpectrum.localizationAlgEquiv (K := K) w).restrictScalars k)
  let e₂ : IsLocalRing.ResidueField
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) ≃ₐ[k]
      (Place.ofChart k K (Sum.inl w)).residueField :=
    IsLocalRing.ResidueField.mapAlgEquiv (finiteValuationSubringAlgEquiv k K w)
  exact e₀.trans (e₁.trans e₂)

theorem finite_degree_eq (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    (Place.ofChart k K (Sum.inl w)).degree = placeDegree k K (Sum.inl w) := by
  exact (finiteResidueAlgEquiv k K w).toLinearEquiv.finrank_eq.symm

/-- Constant-field algebra structure on an infinite-place valuation subring. -/
noncomputable local instance infiniteVspAlgebra
    (w : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    Algebra k (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) :=
  ((algebraMap (infiniteIntegers k K)
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w)).comp
      (algebraMap k (infiniteIntegers k K))).toAlgebra

/-- Scalar-tower compatibility for an infinite-place valuation subring. -/
local instance infiniteVspTower
    (w : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    IsScalarTower k (infiniteIntegers k K)
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The infinite-chart valuation subring is the valuation subring of the intrinsic place. -/
noncomputable def infiniteValuationSubringAlgEquiv
    (w : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w ≃ₐ[k]
      (Place.ofChart k K (Sum.inr w)).toValuationSubring := by
  let e : (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w).toSubring ≃+*
      (Place.ofChart k K (Sum.inr w)).toValuationSubring.toSubring :=
    RingEquiv.subringCongr <| congrArg ValuationSubring.toSubring <|
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring
        (K := K) (v := w)).trans (Place.ofChart_toValuationSubring k K (Sum.inr w)).symm
  exact
    { __ := e
      commutes' := fun c => by
        apply Subtype.ext
        change algebraMap (infiniteIntegers k K) K
          (algebraMap k (infiniteIntegers k K) c) = algebraMap k K c
        exact (IsScalarTower.algebraMap_apply k (infiniteIntegers k K) K c).symm }

/-- The infinite-chart residue field is the intrinsic residue field. -/
noncomputable def infiniteResidueAlgEquiv
    (w : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    (infiniteIntegers k K ⧸ w.asIdeal) ≃ₐ[k]
      (Place.ofChart k K (Sum.inr w)).residueField := by
  let e₀ : (infiniteIntegers k K ⧸ w.asIdeal) ≃ₐ[k] w.asIdeal.ResidueField :=
    AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom k (infiniteIntegers k K ⧸ w.asIdeal) w.asIdeal.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField w.asIdeal)
  let e₁ : w.asIdeal.ResidueField ≃ₐ[k]
      IsLocalRing.ResidueField
        (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) :=
    IsLocalRing.ResidueField.mapAlgEquiv
      ((IsDedekindDomain.HeightOneSpectrum.localizationAlgEquiv (K := K) w).restrictScalars k)
  let e₂ : IsLocalRing.ResidueField
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K w) ≃ₐ[k]
      (Place.ofChart k K (Sum.inr w)).residueField :=
    IsLocalRing.ResidueField.mapAlgEquiv (infiniteValuationSubringAlgEquiv k K w)
  exact e₀.trans (e₁.trans e₂)

theorem infinite_degree_eq (w : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    (Place.ofChart k K (Sum.inr w)).degree = placeDegree k K (Sum.inr w) := by
  exact (infiniteResidueAlgEquiv k K w).toLinearEquiv.finrank_eq.symm

end Place

/-- The chart degree agrees with the intrinsic residue-field degree. -/
theorem placeDegree_eq (w : PlaceA k K) :
    placeDegree k K w = (chartToPlace k K w).degree := by
  rcases w with w | w
  · exact (Place.finite_degree_eq k K w).symm
  · exact (Place.infinite_degree_eq k K w).symm

end FunctionField
end
end
end

-- Module 1198/1686: Mathproof.Meta.Problem18Claude.Problem18BertiniRatFuncClosure20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BertiniRatFuncClosure20261001

/-! Item 10, Bertini step: pieces B2-a and B2-b of Lemma B2.

Dependency chain (from LEAD-BERTINI-PLAN.md): Core (generic hyperplane section of an
irreducible hypersurface stays geometrically irreducible) ⇐ Core' (function-field form:
`Ω(u')(w')` algebraically closed in `K(u')`) ⇐ B2 (two-variable Bertini–Noether:
`k(u, x + u y)` is algebraically closed in `F(u)` for `k` algebraically closed, `x, y`
algebraically independent, `u` transcendental over `F`).

B2-a (this file, `mem_adjoin_of_isAlgebraic`): if `K` is infinite and algebraically closed in an
intermediate field `L`, and `s` is transcendental over `L`, then `K(s)` is algebraically closed in
`L(s)`. Proof by specialization and interpolation (dimension count, no rank invariance). -/

open Polynomial
open scoped BigOperators

section LAC

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Transcendence over an intermediate field descends to the base field. -/
theorem aeval_ne_zero_of_transcendental (L : IntermediateField K Ω) {s : Ω}
    (hs : Transcendental L s) {p : K[X]} (hp : p ≠ 0) : aeval s p ≠ 0 := by
  intro h
  apply hs
  refine ⟨p.map (algebraMap K L), (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hp, ?_⟩
  rw [aeval_map_algebraMap]
  exact h

/-- Clearing denominators in an algebraic relation over `K(s)`. -/
theorem exists_clear_denominators {s : Ω} (hsK : ∀ p : K[X], p ≠ 0 → aeval s p ≠ 0) {w : Ω}
    (halg : IsAlgebraic (IntermediateField.adjoin K {s}) w) :
    ∃ (N : ℕ) (Φ : ℕ → K[X]), Φ N ≠ 0 ∧
      ∑ i ∈ Finset.range (N + 1), aeval s (Φ i) * w ^ i = 0 := by
  classical
  obtain ⟨P, hP0, hPw⟩ := halg
  have hc : ∀ i, ∃ p q : K[X], q ≠ 0 ∧
      ((P.coeff i : IntermediateField.adjoin K {s}) : Ω) * aeval s q = aeval s p := by
    intro i
    obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp (P.coeff i).2
    by_cases hq : aeval s q = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hrq, hq, div_zero, zero_mul, map_zero]
    · refine ⟨r, q, fun h => hq (by rw [h, map_zero]), ?_⟩
      rw [hrq, div_mul_cancel₀ _ hq]
  choose p q hq0 hpq using hc
  have hD : ∀ i ∈ Finset.range (P.natDegree + 1),
      aeval s (p i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, q j) =
        ((P.coeff i : IntermediateField.adjoin K {s}) : Ω) *
          ∏ j ∈ Finset.range (P.natDegree + 1), aeval s (q j) := by
    intro i hi
    rw [map_mul, map_prod, ← hpq i, mul_assoc,
      Finset.mul_prod_erase _ (fun j => aeval s (q j)) hi]
  refine ⟨P.natDegree, fun i => p i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, q j,
    ?_, ?_⟩
  · intro h0
    have hlead : ((P.coeff P.natDegree : IntermediateField.adjoin K {s}) : Ω) ≠ 0 := by
      rw [ne_eq, ZeroMemClass.coe_eq_zero]
      exact leadingCoeff_ne_zero.mpr hP0
    have hprod : ∏ j ∈ Finset.range (P.natDegree + 1), aeval s (q j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hsK _ (hq0 j))
    have h1 := hD P.natDegree (Finset.self_mem_range_succ _)
    have h2 : aeval s (p P.natDegree *
        ∏ j ∈ (Finset.range (P.natDegree + 1)).erase P.natDegree, q j) = 0 := by
      rw [show p P.natDegree * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase P.natDegree, q j = 0
        from h0, map_zero]
    rw [h2] at h1
    exact mul_ne_zero hlead hprod h1.symm
  · calc ∑ i ∈ Finset.range (P.natDegree + 1),
          aeval s (p i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, q j) * w ^ i
        = ∑ i ∈ Finset.range (P.natDegree + 1),
            (∏ j ∈ Finset.range (P.natDegree + 1), aeval s (q j)) *
              (((P.coeff i : IntermediateField.adjoin K {s}) : Ω) * w ^ i) :=
          Finset.sum_congr rfl (fun i hi => by rw [hD i hi]; ring)
      _ = (∏ j ∈ Finset.range (P.natDegree + 1), aeval s (q j)) * aeval w P := by
          rw [← Finset.mul_sum, aeval_eq_sum_range]
          congr 1
      _ = 0 := by rw [hPw, mul_zero]

/-- Specialization at a point `a ∈ K`: the value `r(a)/q(a)` is algebraic over `K`. -/
theorem isAlgebraic_specialize (L : IntermediateField K Ω) {s : Ω} (hs : Transcendental L s)
    {N : ℕ} {Φ : ℕ → K[X]} {w : Ω}
    (hsum : ∑ i ∈ Finset.range (N + 1), aeval s (Φ i) * w ^ i = 0)
    {r q : Polynomial L} (hq : aeval s q ≠ 0) (hw : w = aeval s r / aeval s q)
    (a : K) (hqa : q.eval (algebraMap K L a) ≠ 0) (hΦa : (Φ N).eval a ≠ 0) :
    IsAlgebraic K (r.eval (algebraMap K L a) / q.eval (algebraMap K L a)) := by
  set Ψ : Polynomial L :=
    ∑ i ∈ Finset.range (N + 1), (Φ i).map (algebraMap K L) * r ^ i * q ^ (N - i) with hΨ
  have hΨs : aeval s Ψ = 0 := by
    have hcalc : aeval s Ψ = aeval s q ^ N * ∑ i ∈ Finset.range (N + 1), aeval s (Φ i) * w ^ i := by
      rw [hΨ, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hqi : aeval s q ^ i ≠ 0 := pow_ne_zero _ hq
      have hsplit : aeval s q ^ N = aeval s q ^ (N - i) * aeval s q ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hiN]
      rw [map_mul, map_mul, map_pow, map_pow, aeval_map_algebraMap, hw, div_pow, hsplit]
      first | (field_simp; ring) | field_simp
    rw [hcalc, hsum, mul_zero]
  have hΨ0 : Ψ = 0 := by
    by_contra h
    exact hs ⟨Ψ, h, hΨs⟩
  have hev : ∑ i ∈ Finset.range (N + 1), algebraMap K L ((Φ i).eval a) *
      r.eval (algebraMap K L a) ^ i * q.eval (algebraMap K L a) ^ (N - i) = 0 := by
    have h1 := congrArg (Polynomial.eval (algebraMap K L a)) hΨ0
    rw [hΨ, eval_zero, eval_finsetSum] at h1
    simpa only [eval_mul, eval_pow, eval_map, eval₂_at_apply] using h1
  refine ⟨∑ i ∈ Finset.range (N + 1), C ((Φ i).eval a) * X ^ i, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun P : K[X] => P.coeff N) h0
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
    rw [Finset.sum_ite_eq] at h1
    simp [hΦa] at h1
  · have hqa' : q.eval (algebraMap K L a) ^ N ≠ 0 := pow_ne_zero _ hqa
    apply mul_right_cancel₀ hqa'
    rw [zero_mul, map_sum, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl (fun i hi => ?_)) hev
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqi : q.eval (algebraMap K L a) ^ i ≠ 0 := pow_ne_zero _ hqa
    have hsplit : q.eval (algebraMap K L a) ^ N =
        q.eval (algebraMap K L a) ^ (N - i) * q.eval (algebraMap K L a) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hiN]
    rw [map_mul, aeval_C, map_pow, aeval_X, div_pow, hsplit]
    first | (field_simp; ring) | field_simp

/-- Interpolation by dimension count: values in `K` at `2n+1` points of `K` force the quotient
`r/q` to be a quotient of polynomials over `K`. -/
theorem exists_poly_of_values (L : IntermediateField K Ω) (r q : Polynomial L) (hq0 : q ≠ 0)
    (n : ℕ) (hr : r.natDegree ≤ n) (hqn : q.natDegree ≤ n) (t : Finset K)
    (ht : t.card = 2 * n + 1) (c : K → K)
    (hc : ∀ a ∈ t, r.eval (algebraMap K L a) = algebraMap K L (c a) * q.eval (algebraMap K L a)) :
    ∃ f g : K[X], g ≠ 0 ∧ r * g.map (algebraMap K L) = f.map (algebraMap K L) * q := by
  classical
  let Λ : (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] (t → K) :=
    { toFun := fun v a => (v.1 : K[X]).eval (a : K) - c a * (v.2 : K[X]).eval (a : K)
      map_add' := by
        intro v v'
        funext a
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, eval_add, Pi.add_apply]
        ring
      map_smul' := by
        intro b v
        funext a
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, eval_smul, smul_eq_mul,
          Pi.smul_apply, RingHom.id_apply]
        ring }
  haveI : FiniteDimensional K (degreeLT K (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K (n + 1)).symm
  have hdim : Module.finrank K (t → K) <
      Module.finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_prod,
      (degreeLTEquiv K (n + 1)).finrank_eq, Module.finrank_fin_fun, Fintype.card_coe, ht]
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) hdim)
  have hval : ∀ a ∈ t, (v.1 : K[X]).eval a = c a * (v.2 : K[X]).eval a := by
    intro a ha
    have h1 := congrFun (LinearMap.mem_ker.mp hv) ⟨a, ha⟩
    simpa [Λ, sub_eq_zero] using h1
  have hdeg : ∀ p : K[X], p ∈ degreeLT K (n + 1) → p.natDegree ≤ n := by
    intro p hp
    by_cases h : p = 0
    · simp [h]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hp))
  have hΔ : r * (v.2 : K[X]).map (algebraMap K L) - (v.1 : K[X]).map (algebraMap K L) * q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (t.map ⟨algebraMap K L, (algebraMap K L).injective⟩)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      simp only [Function.Embedding.coeFn_mk, eval_sub, eval_mul, eval_map, eval₂_at_apply,
        hc a ha, hval a ha, map_mul]
      ring
    · rw [Finset.card_map, ht]
      have h1 := natDegree_sub_le (r * (v.2 : K[X]).map (algebraMap K L))
        ((v.1 : K[X]).map (algebraMap K L) * q)
      have h2 : (r * (v.2 : K[X]).map (algebraMap K L)).natDegree ≤ n + n :=
        natDegree_mul_le.trans (add_le_add hr (natDegree_map_le.trans (hdeg _ v.2.2)))
      have h3 : ((v.1 : K[X]).map (algebraMap K L) * q).natDegree ≤ n + n :=
        natDegree_mul_le.trans (add_le_add (natDegree_map_le.trans (hdeg _ v.1.2)) hqn)
      omega
  have hg : (v.2 : K[X]) ≠ 0 := by
    intro hg0
    apply hv0
    have hf0 : (v.1 : K[X]) = 0 := by
      rw [hg0, Polynomial.map_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hΔ
      rcases hΔ with h | h
      · exact (Polynomial.map_eq_zero_iff (algebraMap K L).injective).mp h
      · exact absurd h hq0
    exact Prod.ext (Subtype.ext hf0) (Subtype.ext hg0)
  exact ⟨v.1, v.2, hg, sub_eq_zero.mp hΔ⟩

/-- **B2-a (L-AC).** If `K` is infinite and algebraically closed in `L`, and `s` is transcendental
over `L`, then every element of `L(s)` algebraic over `K(s)` lies in `K(s)`. -/
theorem mem_adjoin_of_isAlgebraic [Infinite K] (L : IntermediateField K Ω)
    (hK : ∀ x : L, IsAlgebraic K x → ∃ b : K, algebraMap K L b = x)
    {s : Ω} (hs : Transcendental L s) {w : Ω} (hw : w ∈ IntermediateField.adjoin L {s})
    (halg : IsAlgebraic (IntermediateField.adjoin K {s}) w) :
    w ∈ IntermediateField.adjoin K {s} := by
  classical
  obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff L _).mp hw
  by_cases hq : aeval s q = 0
  · rw [hrq, hq, div_zero]
    exact zero_mem _
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have hsK : ∀ p : K[X], p ≠ 0 → aeval s p ≠ 0 := fun p hp =>
    aeval_ne_zero_of_transcendental L hs hp
  obtain ⟨N, Φ, hΦN, hsum⟩ := exists_clear_denominators hsK halg
  have hbad : {a : K | q.eval (algebraMap K L a) = 0 ∨ (Φ N).eval a = 0}.Finite := by
    rw [Set.setOf_or]
    apply Set.Finite.union
    · refine ((q.roots.toFinset.finite_toSet).preimage
        (algebraMap K L).injective.injOn).subset (fun a ha => ?_)
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0,
        IsRoot.def]
      exact ha
    · refine ((Φ N).roots.toFinset.finite_toSet).subset (fun a ha => ?_)
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hΦN, IsRoot.def]
      exact ha
  obtain ⟨t, htsub, htcard⟩ :=
    hbad.infinite_compl.exists_subset_card_eq (2 * max r.natDegree q.natDegree + 1)
  have hval : ∀ a ∈ t, ∃ b : K,
      r.eval (algebraMap K L a) = algebraMap K L b * q.eval (algebraMap K L a) := by
    intro a ha
    have hgood := htsub (Finset.mem_coe.mpr ha)
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_or] at hgood
    obtain ⟨b, hb⟩ := hK _ (isAlgebraic_specialize L hs hsum hq hrq a hgood.1 hgood.2)
    exact ⟨b, by rw [hb, div_mul_cancel₀ _ hgood.1]⟩
  choose! c hc using hval
  obtain ⟨f, g, hg0, hfg⟩ := exists_poly_of_values L r q hq0 (max r.natDegree q.natDegree)
    (le_max_left _ _) (le_max_right _ _) t htcard c hc
  have hgs : aeval s g ≠ 0 := hsK g hg0
  have h2 := congrArg (aeval s) hfg
  rw [map_mul, map_mul, aeval_map_algebraMap, aeval_map_algebraMap] at h2
  have hw' : w = aeval s f / aeval s g := by
    rw [hrq, div_eq_div_iff hq hgs]
    exact h2
  rw [hw']
  exact div_mem
    (IntermediateField.algebra_adjoin_le_adjoin K {s} (Polynomial.aeval_mem_adjoin_singleton K s))
    (IntermediateField.algebra_adjoin_le_adjoin K {s} (Polynomial.aeval_mem_adjoin_singleton K s))

end LAC

section F3

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Over a perfect field of characteristic `p`, a multivariate polynomial whose partial
derivatives all vanish is a `p`-th power. -/
theorem exists_pow_char_of_pderiv_eq_zero {σ : Type*} (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    [PerfectField k] (H : MvPolynomial σ k) (hH : ∀ i, MvPolynomial.pderiv i H = 0) :
    ∃ H₀ : MvPolynomial σ k, H = H₀ ^ p := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hdiv : ∀ m ∈ H.support, ∀ i, p ∣ m i := by
    intro m hm i
    by_cases hmi : m i = 0
    · rw [hmi]
      exact dvd_zero p
    · have hle : Finsupp.single i 1 ≤ m := by
        rw [Finsupp.single_le_iff]
        omega
      have hc := MvPolynomial.coeff_pderiv (i := i) H (m - Finsupp.single i 1)
      rw [hH i, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at hc
      have hmi' : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have hcast : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : k) + 1 = ((m i : ℕ) : k) := by
        rw [← hmi', Nat.cast_add, Nat.cast_one]
      rw [hcast] at hc
      have hcm : H.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hz : (m i : k) = 0 := by
        rcases mul_eq_zero.mp hc.symm with h | h
        · exact absurd h hcm
        · exact h
      exact (CharP.cast_eq_zero_iff k p (m i)).mp hz
  let H₁ : MvPolynomial σ k := ∑ m ∈ H.support,
    MvPolynomial.monomial (Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) m)
      (H.coeff m)
  have hexp : MvPolynomial.expand p H₁ = H := by
    rw [map_sum]
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff H]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' : p • Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) m = m := by
      ext i
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (hdiv m hm i)
    rw [MvPolynomial.expand_monomial, hm']
  refine ⟨MvPolynomial.map ((frobeniusEquiv k p).symm : k →+* k) H₁, ?_⟩
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.map_expand, MvPolynomial.map_map]
  have hid : (frobenius k p).comp ((frobeniusEquiv k p).symm : k →+* k) = RingHom.id k := by
    ext a
    simp
  rw [hid, MvPolynomial.map_id, hexp]

end F3

end Mathproof.Problem18BertiniRatFuncClosure20261001
end

-- Module 1218/1686: Mathproof.Meta.Problem18NormalBasisDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A concrete normal-basis injection into the actual Frobenius twisted field. -/
noncomputable section
namespace Mathproof.Problem18NormalBasisDescent20260930
open Module IntermediateField Problem18ConstantFieldDegree20260930
  Problem18ConstantTensorTwist20260930 Problem18FrobeniusTwistField20260930

variable (k E : Type*) [Field k] [Field E] [Fintype k] [Finite E] [Algebra k E]

variable (F L : Type*) [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]
  [FunctionField.IsFullConstantField k F]

end Mathproof.Problem18NormalBasisDescent20260930
end
end

-- Module 1219/1686: Mathproof.Meta.Problem18PlaceExtension20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual extension of places via integral closure and lying over. -/
noncomputable section
namespace Mathproof.Problem18PlaceExtension20260930
open FunctionField IsDedekindDomain
open Problem18PlaceRestriction20260930

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

instance placeRing_isDiscreteValuationRing (P : Place k F) :
    IsDiscreteValuationRing P.toValuationSubring := by
  rw [← P.valuationSubring_valuation]
  infer_instance

variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- Every actual place extends across a finite separable extension. -/
theorem restrictPlace_surjective : Function.Surjective (restrictPlace k F L) := by
  intro P
  let A := P.toValuationSubring
  letI : Algebra A L := ((algebraMap F L).comp A.subtype).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosure A L
  letI : IsDedekindDomain B := integralClosure.isDedekindDomain A F L
  letI : IsFractionRing B L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A F L B
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr (by
    intro a b h
    apply Subtype.ext
    apply (algebraMap F L).injective
    exact congrArg (algebraMap B L) h)
  let p := IsDiscreteValuationRing.maximalIdeal A
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p.asIdeal
  letI : q.IsMaximal := hq
  letI : q.LiesOver p.asIdeal := hqp
  let Q : HeightOneSpectrum B := ⟨q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q⟩
  have hval : ∀ a : A, Q.valuation L (algebraMap F L a) ≤ 1 := by
    intro a
    have h := Q.valuation_le_one (K := L) (algebraMap A B a)
    change Q.valuation L (algebraMap B L (algebraMap A B a)) ≤ 1 at h
    rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A F L] at h
    exact h
  let R : Place k L := placeOfValuation k L (Q.valuation L) fun c => by
    have h := hval ⟨algebraMap k F c, P.triv_on_k c⟩
    simpa only [← IsScalarTower.algebraMap_apply k F L] using h
  refine ⟨R, Place.ext ?_⟩
  symm
  apply ValuationSubring.eq_of_le_of_ne_top
  · intro x hx
    change x ∈ restrictPlace k F L R
    rw [mem_restrictPlace]
    exact hval ⟨x,hx⟩
  · exact (restrictPlace k F L R).ne_top

end Mathproof.Problem18PlaceExtension20260930
end
end

-- Module 1220/1686: Mathproof.Meta.Problem18NormalBasisPoleDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The actual normal-basis descent preserves uniform pole bounds. -/
noncomputable section
namespace Mathproof.Problem18NormalBasisPoleDescent20260930
open FunctionField Module IntermediateField
open Problem18PlaceRestriction20260930 Problem18PlaceExtension20260930
  Problem18ConstantFieldDegree20260930 Problem18ConstantTensorTwist20260930
  Problem18FrobeniusTwistField20260930 Problem18NormalBasisDescent20260930
  Problem18FixedConstantDescent20260930
open scoped WithZero

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- Intrinsic pole bound for the family `r * (x)_infinity`. -/
def PoleBound (x : F) (r : Nat) (f : F) : Prop :=
  ∀ P : Place k F, P.valuation f ≤ max 1 (P.valuation (x^r))

variable {k F}

theorem equivalent_pole_bound {v w : Valuation F ℤᵐ⁰} (h : v.IsEquiv w) (x f : F)
    (r : Nat) :
    v f ≤ max 1 (v (x^r)) ↔ w f ≤ max 1 (w (x^r)) := by
  simpa only [le_max_iff, map_one] using or_congr (h f 1) (h f (x^r))

/-- Pole comparisons are independent of a normalization of the place valuation. -/
theorem poleBound_valuation {x f : F} {r : Nat} (hf : PoleBound k F x r f)
    (v : Valuation F ℤᵐ⁰) [v.IsNontrivial] [v.IsTrivialOn k] :
    v f ≤ max 1 (v (x^r)) := by
  let P := placeOfValuation k F v (Valuation.IsTrivialOn.valuation_algebraMap_le_one v)
  have he : P.valuation.IsEquiv v := by
    apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    rw [P.valuationSubring_valuation]
    rfl
  exact (equivalent_pole_bound he x f r).mp (hf P)

/-- Pullback along an automorphism cannot trivialize a valuation. -/
theorem comap_equiv_nontrivial (v : Valuation F ℤᵐ⁰) [v.IsNontrivial]
    (σ : F ≃ₐ[k] F) : (v.comap σ.toRingEquiv.toRingHom).IsNontrivial := by
  obtain ⟨x,hx,hv⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  refine ⟨σ.symm x, ?_, ?_⟩
  · simpa using hx
  · simpa using hv.ne

variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- Pole bounds descend through an actual finite separable extension. -/
theorem poleBound_of_extension {x f : F} {r : Nat}
    (hf : PoleBound k L (algebraMap F L x) r (algebraMap F L f)) :
    PoleBound k F x r f := by
  intro P
  obtain ⟨Q,hQ⟩ := restrictPlace_surjective k F L P
  subst P
  apply (equivalent_pole_bound (restrictPlace_valuation_isEquiv k F L Q) x f r).mpr
  simpa only [Valuation.comap_apply, map_pow] using hf Q

section Descent
variable (k E : Type*) [Field k] [Field E] [Fintype k] [Finite E] [Algebra k E]
variable (F L : Type*) [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]
  [FunctionField.IsFullConstantField k F]

end Descent
end Mathproof.Problem18NormalBasisPoleDescent20260930
end
end

-- Module 1221/1686: Mathproof.Meta.Problem18TracePoleDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual trace coordinates preserve pole bounds in finite constant descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Mathproof.Problem18TracePoleDescent20260930
open Module FunctionField
open Problem18NormalBasisPoleDescent20260930 Problem18ConstantTensorTwist20260930
  Problem18ConstantFieldDegree20260930

variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Trace preserves every intrinsic uniform pole bound, in arbitrary characteristic. -/
theorem trace_poleBound [FiniteDimensional F L] [IsGalois F L]
    (x : F) (r : Nat) (f : L)
    (hf : PoleBound k L (algebraMap F L x) r f) :
    PoleBound k F x r (Algebra.trace F L f) := by
  apply poleBound_of_extension k F L
  intro Q
  rw [trace_eq_sum_automorphisms]
  apply Q.valuation.map_sum_le
  intro φ hφ
  let σ : L ≃ₐ[k] L := φ.restrictScalars k
  let w := Q.valuation.comap σ.toRingEquiv.toRingHom
  letI : w.IsNontrivial := comap_equiv_nontrivial Q.valuation σ
  letI : w.IsTrivialOn k := ⟨fun c hc => by
    change Q.valuation (σ (algebraMap k L c)) = 1
    rw [σ.commutes]
    exact Valuation.IsTrivialOn.eq_one c hc⟩
  have h := poleBound_valuation hf w
  change Q.valuation (φ f) ≤ max 1 (Q.valuation (φ ((algebraMap F L x)^r))) at h
  rw [map_pow, φ.commutes] at h
  exact h

/-- Constant multiples can be traced without creating extra poles. -/
theorem trace_constant_mul_poleBound [FiniteDimensional F L] [IsGalois F L]
    (E : Type*) [Field E] [Finite E] [Algebra k E] [Algebra E L]
    [IsScalarTower k E L] (c : E) (x : F) (r : Nat) (f : L)
    (hf : PoleBound k L (algebraMap F L x) r f) :
    PoleBound k F x r (Algebra.trace F L (algebraMap E L c*f)) := by
  apply trace_poleBound k F L x r
  intro Q
  rw [map_mul]
  calc
    _ ≤ 1*Q.valuation f := mul_le_mul'
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one Q.valuation c) le_rfl
    _ = Q.valuation f := one_mul _
    _ ≤ _ := hf Q

variable (E : Type*) [Field E] [Algebra k E] [Algebra E L]
  [IsScalarTower k E L] [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [FunctionField.IsFullConstantField k F]

/-- The actual constant-extension trace is the scalar extension of the constant trace. -/
theorem trace_constant (hgen : constantCompositum F E L = ⊤) (c : E) :
    Algebra.trace F L (algebraMap E L c) = algebraMap k F (Algebra.trace k E c) := by
  have he : Algebra.trace F L (algebraMap E L c) =
      Algebra.trace F (F ⊗[k] E) (1 ⊗ₜ[k] c) := by
    simpa using Algebra.trace_eq_of_algEquiv (constantTensorEquiv k F E L hgen) (1 ⊗ₜ[k] c)
  rw [he, Algebra.trace_apply]
  have hm : Algebra.lmul F (F ⊗[k] E) (1 ⊗ₜ[k] c) =
      (Algebra.lmul k E c).baseChange F := by
    ext a b
    simp [mul_comm]
  rw [hm, LinearMap.trace_baseChange]
  rfl

/-- Every constants basis yields actual coordinates for the compositum over F. -/
def extendedConstantBasis {ι : Type*} (b : Basis ι k E)
    (hgen : constantCompositum F E L = ⊤) : Basis ι F L :=
  (b.baseChange F).map (constantTensorEquiv k F E L hgen).toLinearEquiv

@[simp] theorem extendedConstantBasis_apply {ι : Type*} (b : Basis ι k E)
    (hgen : constantCompositum F E L = ⊤) (i : ι) :
    extendedConstantBasis k F L E b hgen i = algebraMap E L (b i) := by
  simp [extendedConstantBasis]

/-- Trace-dual coordinates of the extended basis are the actual constant trace-dual basis. -/
theorem extended_traceDual_apply [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k E)
    (hgen : constantCompositum F E L = ⊤) (i : ι) :
    (extendedConstantBasis k F L E b hgen).traceDual i = algebraMap E L (b.traceDual i) := by
  let B := extendedConstantBasis k F L E b hgen
  have he : (B.traceDual : ι → L) = fun i => algebraMap E L (b.traceDual i) := by
    apply B.traceDual_eq_iff.mpr
    intro i j
    rw [Algebra.traceForm_apply, extendedConstantBasis_apply, ← map_mul,
      trace_constant k F L E hgen, b.trace_traceDual_mul]
    split_ifs <;> simp
  exact congrFun he i

/-- Each actual coefficient is a trace against a constant, with no division by the degree. -/
theorem extended_repr_eq_trace [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k E)
    (hgen : constantCompositum F E L = ⊤) (f : L) (i : ι) :
    (extendedConstantBasis k F L E b hgen).repr f i =
      Algebra.trace F L (algebraMap E L (b.traceDual i)*f) := by
  let B := extendedConstantBasis k F L E b hgen
  have h := B.traceDual.traceDual_repr_apply f i
  rw [B.traceDual_traceDual, Algebra.traceForm_apply,
    extended_traceDual_apply k F L E b hgen i, mul_comm] at h
  exact h

/-- Descent coefficients inherit pole bounds even for semilinear descent in bad characteristic. -/
theorem extended_repr_poleBound [Finite E] [FiniteDimensional F L] [IsGalois F L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k E)
    (hgen : constantCompositum F E L = ⊤) (x : F) (r : Nat) (f : L)
    (hf : PoleBound k L (algebraMap F L x) r f) (i : ι) :
    PoleBound k F x r ((extendedConstantBasis k F L E b hgen).repr f i) := by
  rw [extended_repr_eq_trace]
  exact trace_constant_mul_poleBound k F L E (b.traceDual i) x r f hf

end Mathproof.Problem18TracePoleDescent20260930
end
end

-- Module 1222/1686: Mathproof.Meta.Problem18TwistGenus20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual Riemann--Roch comparison for Frobenius-twisted function fields. -/
noncomputable section
namespace Mathproof.Problem18TwistGenus20260930
open FunctionField FunctionField.Chart Module IntermediateField
open Problem18NormalBasisPoleDescent20260930
  Problem18FrobeniusTwistField20260930 Problem18ConstantFieldDegree20260930
open scoped Polynomial RatFunc WithZero

section PoleModel
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

/-- The pole divisor has exactly the advertised multiplicative valuation bound. -/
theorem exp_polarDivisor {x : K} (hx : x ≠ 0) (P : PlaceA k K) :
    WithZero.exp (polarDivisor k K x P) = max 1 (placeValuation k K P x) := by
  have hv := placeValuation_eq_exp_neg_principalDivisor k K
    (Additive.ofMul (Units.mk0 x hx)) P
  change placeValuation k K P x = _ at hv
  rw [polarDivisor, dif_neg hx, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, hv]
  have hm : Monotone (WithZero.exp : ℤ → ℤᵐ⁰) := fun _ _ h => WithZero.exp_le_exp.mpr h
  rw [hm.map_max, WithZero.exp_zero, max_comm]

/-- The intrinsic predicate equals membership in the actual Riemann--Roch pole family. -/
theorem mem_RRspace_poles_iff {x : K} (hx : x ≠ 0) (r : Nat) (f : K) :
    f ∈ RRspace k K (r • polarDivisor k K x) ↔ PoleBound k K x r f := by
  change (∀ P, placeValuation k K P f ≤ WithZero.exp ((r • polarDivisor k K x) P)) ↔ _
  have hb (P : PlaceA k K) : WithZero.exp ((r • polarDivisor k K x) P) =
      max 1 (placeValuation k K P (x^r)) := by
    rw [Finsupp.nsmul_apply, WithZero.exp_nsmul, exp_polarDivisor k K hx]
    rw [(pow_left_mono r).map_max, one_pow, map_pow]
  simp_rw [hb]
  constructor
  · intro h P
    obtain ⟨Q,rfl⟩ := (chartToPlace k K).surjective P
    simpa only [placeValuation_eq] using h Q
  · intro h Q
    simpa only [placeValuation_eq] using h (chartToPlace k K Q)
end PoleModel

section Twist
variable (k E F L : Type*) [Field k] [Field E] [Field F] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k F] [Algebra k L]
  [Algebra F L] [Algebra E L] [IsScalarTower k F L] [IsScalarTower k E L]
  [FunctionField.IsFullConstantField k F]
  [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F]
  [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ F L]
variable (hgen : constantCompositum F E L = ⊤) (σ : F ≃ₐ[k] F)
  (hσ : σ^(finrank k E)=1)
variable [Algebra k[X] (twistField k E F L hgen σ)] [Algebra k⟮X⟯ (twistField k E F L hgen σ)] [IsScalarTower k k[X] (twistField k E F L hgen σ)]
  [IsScalarTower k[X] k⟮X⟯ (twistField k E F L hgen σ)] [_root_.FunctionField k (twistField k E F L hgen σ)]
  [Algebra.IsSeparable k⟮X⟯ (twistField k E F L hgen σ)] [IsScalarTower k⟮X⟯ (twistField k E F L hgen σ) L]

local instance twist_constants : FunctionField.IsFullConstantField k (twistField k E F L hgen σ) :=
  twistField_full_constants k E F L hgen σ

end Twist
end Mathproof.Problem18TwistGenus20260930
end
end

