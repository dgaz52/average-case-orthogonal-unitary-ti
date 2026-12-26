/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1091
public import TI.M1111

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1114/1686: Mathproof.Meta.Problem18CFirstChildAssembly20261002
section
/-!
Literal binding of the C-written child controller to existing executable IMP
routines. This file constructs program bodies, not the remaining child_spec.
No solver/point-extraction implementation is supplied as a hypothesis.
The only configurable inputs are static dimensions, depth and memory-bank names.
Field coefficients, characteristic, extension degree and cardinality are runtime data.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CFirstChildAssembly20261002
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ConcreteSolverNames20261002
open Problem18ConcreteFixedLevelRoutine20261002
open Problem18CollisionChild20261001
open Problem18FixedComponentTest20261001
open Problem18FiniteParameterDecision20261001

open Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPCompress20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929
open Problem18ClaudeIMPLoad20261001

noncomputable section

private def anchor_m1113 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def rawRowsBank : String := "P34.controller.rawRows"
def rowCountBank : String := "P34.controller.rowCount"

def restoreReference (P : Config) : Com :=
  .seq (Problem18ConcreteLayoutBank20261002.program P.layoutBank P.count)
    (Problem18ConcreteArrayCopy20261002.program P.memoryBank canonical.mem P.idx P.count)

def pointRows {n d : Nat} (pc : Cand n d) : Nat :=
  (sysExprs pc.2).length + (pc.1.1 * childBox n d + 1)

def extractCandidate {n d : Nat} (D : Nat) (pc : Cand n d) : Com :=
  let N := pc.1.1 * childBox n d + 1
  let e := frobeniusDegree N (clauseDeg pc.2)
  .seq (Problem18ConcreteClausePointBridge20261002.program pc.2 D 0)
    (Problem18ConcretePointLoop20261002.program N e (pointRows pc) N)

/-- Static finite dispatch: branches are actual project programs. -/
def dispatch : List Com → Nat → Expr → Com
  | [], _, _ => .skip
  | c :: cs, index, e => .ite (.eq e (.lit index)) c (dispatch cs (index + 1) e)

/- Complete C-authored scan/extract/pack/rebuild program, with all external calls
resolved to existing project implementations. Its memory and execution theorem
remains to be proved; this definition alone is not a package closure. -/

/-- The nominal Q parameter of the reused clause bridge is erased from its code:
the actual field cardinality is already read from the runtime layout. -/
theorem clause_bridge_code_uniform {c0 m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c0 + m)) Int)
    (D Q Q' : Nat) :
    Problem18ConcreteClausePointBridge20261002.program cl D Q =
      Problem18ConcreteClausePointBridge20261002.program cl D Q' := by
  rfl

/-- The C binding invokes exactly the previously proved selected-candidate
extractor, with no field-dependent program syntax or parameter-data oracle. -/
theorem extractCandidate_eq_certified
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n d : Nat} (D : Nat) (pc : Cand n d)
    (a : Fin (Problem18ComponentParameters20261001.boxSize n d *
      Problem18ComponentParameters20261001.boxSize n d) → K) :
    extractCandidate D pc =
      .seq (Problem18ConcreteClausePointBridge20261002.program pc.2 D (Fintype.card K))
        (Problem18ConcreteCollisionChildProgram20261002.program n d a pc) := by
  have hlen : (Problem18ConcreteCollisionChildProgram20261002.pointSystem n d a pc).length =
      pointRows pc := by
    simp only [Problem18ConcreteCollisionChildProgram20261002.pointSystem,
      frobeniusSystem, List.length_append, List.length_map, coordinateSteps,
      List.length_finRange, clauseRows, pointRows,
      Problem18ConcreteCollisionChildProgram20261002.parameterCount]
  simp only [extractCandidate, Problem18ConcreteCollisionChildProgram20261002.program,
    hlen, Problem18ConcreteCollisionChildProgram20261002.parameterCount]
  rw [clause_bridge_code_uniform pc.2 D 0 (Fintype.card K)]

end
end Mathproof.Problem18CFirstChildAssembly20261002
end

-- Module 1115/1686: Mathproof.Meta.Problem18ConcreteAutoCollision20261002
section
/-! Concrete coefficient-to-child extraction with automatically sufficient
point workspace. This is a transitive P34 leaf, not the full machine theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConcreteAutoCollision20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18ConcreteCollisionChildProgram20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Only physical input/layout conditions; no execution or extraction oracle. -/
structure Input (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS
    (Problem18ConcreteClauseDecision20261002.size pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)) B σ
  zero : val F canonical names.q.WS σ 0 = 0
  cardinal : σ.vars names.qr = Fintype.card K
  cardinal_word : Fintype.card K < B
  format_word : Problem18ConcreteClauseAutoPoint20261002.wordNeed pc.2 < B
  data : ∀ i : Fin (boxSize n d*boxSize n d),
    val F canonical names.q.WS σ (5+i.val) = flatData (rowData n d rows) i
  tape : σ.InpBounded B

def program {n d : Nat} (pc : Cand n d) : Com :=
  Problem18CFirstChildAssembly20261002.extractCandidate
    (Problem18ConcreteClauseAutoPoint20261002.depth pc.2) pc

def cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d) : Nat :=
  Problem18ConcreteClausePointBridge20261002.cost F pc.2
    (Problem18ConcreteClauseAutoPoint20261002.depth pc.2) +
  polynomialCost F n d (flatData (rowData n d rows)) pc

/-- From the runtime coefficient block all the way to the selected collision
child's actual output coordinates, using the existing C-authored binding. -/
theorem selected_child_run (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d)
    (hfind : (childCands n d).find? (fun pc =>
      (candRun n d (flatData (rowData n d rows)) pc).1) = some pc)
    (σ : Env) (h : Input F n d B rows pc σ) :
    ∃ τ, Run B (program pc) σ τ (cost F n d rows pc) ∧
      Problem18ConcretePointStep20261002.Input F (parameterCount pc)
        (Problem18FiniteParameterDecision20261001.frobeniusDegree (parameterCount pc)
          (clauseDeg pc.2)) B
        (pointSystem n d (flatData (rowData n d rows)) pc) τ ∧
      (child n d rows).1 = childRowsOf pc.1.1
        (extracted F n d (flatData (rowData n d rows)) pc τ) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ, hr₁, hInput, _, _, hi₁, ho₁⟩ :=
    Problem18ConcreteClauseAutoPoint20261002.run F pc.2 B
      (flatData (rowData n d rows)) σ h.slots h.zero h.cardinal h.cardinal_word
      h.format_word h.data h.tape
  obtain ⟨τ, hr₂, hτ, hrows, hi₂, ho₂⟩ :=
    selected_child_run_bounded F n d B rows pc hfind ξ hInput
  refine ⟨τ, ?_, hτ, hrows, hi₂.trans hi₁, ho₂.trans ho₁⟩
  rw [program, Problem18CFirstChildAssembly20261002.extractCandidate_eq_certified
    (Problem18ConcreteClauseAutoPoint20261002.depth pc.2) pc
    (flatData (rowData n d rows))]
  exact hr₁.seq hr₂

end
end Mathproof.Problem18ConcreteAutoCollision20261002
end

-- Module 1117/1686: Mathproof.Meta.Problem18ConcreteAutoScan20261002
section
/-! Actual first-passing collision candidate scan. All candidate programs are
concrete prepared clause solvers; no predicate-testing oracle is supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18ConcreteAutoScan20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def index : String := "P34.autoChild.index"
def flag : String := Problem18ConcreteFiniteParameterSolver20261002.geoNames.z

def candidate {n d : Nat} (P : Config) (pc : Cand n d) : Com :=
  Problem18ConcretePreparedClause20261002.program pc.2
    (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)
    P.memoryBank P.layoutBank P.idx P.count

def program (P : Config) (n d : Nat) : Com :=
  Problem18FirstMappedScan20261002.program (candidate P) flag index 0 (childCands n d)

def candidateCost (F : FieldPresentation K) (ρ : Env) {n d : Nat} (pc : Cand n d) : Nat :=
  22+(12*(ρ.arrs canonical.mem).length+6+
    Problem18ConcreteClauseDecision20261002.cost F pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2))

def cost (F : FieldPresentation K) (ρ : Env) (n d : Nat) :=
  Problem18FirstMappedScan20261002.cost (candidateCost F ρ) (childCands n d)

/-- Concrete bank contents and sufficient finite-format bounds. These are
ordinary machine input conditions, not assumed candidate executions. -/
structure Reference (P : Config) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : ∀ pc∈childCands n d, Slots F canonical names.q.WS
    (Problem18ConcreteClauseDecision20261002.size pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)) B ρ
  memory_words : ∀ k (hk : k<(ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k]<B
  count : ρ.vars P.count=(ρ.arrs canonical.mem).length
  seven : 7<B
  image_bound : ∀ v∈image P.count ρ, v<B
  zero : val F canonical names.q.WS ρ 0=0
  cardinal : ρ.vars names.qr=Fintype.card K
  cardinal_word : Fintype.card K<B
  format_word : ∀ pc∈childCands n d, Problem18ConcreteClauseAutoPoint20261002.wordNeed pc.2<B
  data : ∀ i : Fin (boxSize n d*boxSize n d),
    val F canonical names.q.WS ρ (5+i.val)=flatData (rowData n d rows) i
  tape : ρ.InpBounded B
  candidates_word : (childCands n d).length<B

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ, Run B (program P n d) σ τ (cost F ρ n d) ∧
      Ready F B ρ P.memoryBank P.layoutBank P.count τ ∧
      τ.out=σ.out ∧
      (match Problem18FirstMappedScan20261002.select
        (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1) 0 (childCands n d) with
        | none => τ.vars flag=0
        | some (j,_) => τ.vars flag=1 ∧ τ.vars index=j) := by
  have hC : ∀ pc∈childCands n d, ∀ ξ,
      (Ready F B ρ P.memoryBank P.layoutBank P.count ξ ∧ ξ.out=σ.out) →
      ∃ υ, Run B (candidate P pc) ξ υ (candidateCost F ρ pc) ∧
        (Ready F B ρ P.memoryBank P.layoutBank P.count υ ∧ υ.out=σ.out) ∧
        υ.vars flag=(if (candRun n d (flatData (rowData n d rows)) pc).1 then 1 else 0) := by
    intro pc hpc ξ hξpair
    obtain ⟨hξ,houtξ⟩ := hξpair
    have hw := href.format_word pc hpc
    have hwords : Problem18ConcreteClauseAutoPoint20261002.words pc.2<B := by
      unfold Problem18ConcreteClauseAutoPoint20261002.wordNeed at hw
      have h := Nat.le_max_right
        (Problem18ConcreteFixedStaticBounds20261002.maxList
          ((sysExprs pc.2).flatMap fun p =>
            (Problem18ClaudeIMPClauseLoad20261001.rowExprs p (clauseDeg pc.2)).map
              Problem18ClaudePolyExprCom20261001.constBound))
        (Problem18ConcreteClauseAutoPoint20261002.words pc.2+
          Problem18ClaudeIMPMacaulay20261001.lenM (pc.1.1*childBox n d+1)
            (Problem18ConcretePointStep20261002.E (pc.1.1*childBox n d+1)
              (Problem18ConcreteClauseAutoPoint20261002.pointDegree pc.2)))
      omega
    obtain ⟨υ,hr,ha,hv,hbase,hmem,hlay,hlen,hin,houtυ⟩ :=
      Problem18ConcretePreparedClause20261002.run F pc.2
        (Problem18ConcreteClauseAutoPoint20261002.depth pc.2) B
        (flatData (rowData n d rows)) P.memoryBank P.layoutBank P.idx P.count ρ ξ
        (href.slots pc hpc) hξ.base hξ.memory href.memory_words hξ.layout hξ.memLength
        href.count hP.memory_name hP.memory_scratch hP.layout_name hP.layout_scratch
        hP.idx_count hP.idx_protected hP.count_fresh href.seven href.image_bound
        href.zero href.cardinal href.cardinal_word
        (Problem18ConcreteClauseAutoPoint20261002.expression_bounds pc.2 B hw)
        href.data hwords href.tape hξ.input
    refine ⟨υ,?_,⟨⟨hbase,hmem,hlay,hlen,hin⟩,houtυ.trans houtξ⟩,?_⟩
    · simpa only [candidate,candidateCost,hξ.memory] using hr
    · change υ.vars flag=(if (clauseRun pc.2 (flatData (rowData n d rows))).1 then 1 else 0)
      by_cases hp : (clauseRun pc.2 (flatData (rowData n d rows))).1=true
      · simpa [flag,hp] using ha.mpr hp
      · have hn : υ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z ≠ 1 := fun he => hp (ha.mp he)
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        change υ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z=0
        omega

  obtain ⟨τ,hr,hτ,hout⟩ := Problem18FirstMappedScan20261002.run
    (α:=Cand n d) (B:=B) (flag:=flag) (index:=index)
    (I:=fun ξ => Ready F B ρ P.memoryBank P.layoutBank P.count ξ ∧ ξ.out=σ.out)
    (test:=candidate (n:=n) (d:=d) P) (testCost:=candidateCost F ρ (n:=n) (d:=d))
    (p:=fun pc => (candRun n d (flatData (rowData n d rows)) pc).1)
    (by have := href.seven; omega) (by decide)
    (fun ξ hξ v => ⟨Ready.setVar F hξ.1 (by decide) v,hξ.2⟩)
    (fun ξ hξ => ⟨Ready.setVar F hξ.1 (by decide) 0,hξ.2⟩)
    (childCands n d) 0 (by simpa using href.candidates_word) hC σ ⟨hready,rfl⟩
  refine ⟨τ,hr,hτ.1,hτ.2,?_⟩
  cases heq : Problem18FirstMappedScan20261002.select
      (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1) 0 (childCands n d) with
  | none => simpa only [heq] using hout
  | some v => rcases v with ⟨j,pc⟩; simpa only [heq] using hout

end
end Mathproof.Problem18ConcreteAutoScan20261002
end

-- Module 1118/1686: Mathproof.Meta.Problem18ConcreteAutoRestore20261002
section
/-! Actual restoration of the selected candidate's coefficient workspace. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace Mathproof.Problem18ConcreteAutoRestore20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18MacaulayAlgorithm20260930
open Problem18IMPFieldPresentation20261001
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteCollisionChildProgram20261002
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSlotTransport20261002 Problem18ConcreteArrayBank20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (P : Config) : Com :=
  Problem18CFirstChildAssembly20261002.restoreReference P

def cost (ρ : Env) := 22+(12*(ρ.arrs canonical.mem).length+6)

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18ConcreteAutoScan20261002.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (pc : Cand n d) (hpc : pc∈childCands n d) :
    ∃ τ, Run B (program P) σ τ (cost ρ) ∧
      Problem18ConcreteAutoCollision20261002.Input F n d B rows pc τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ₀ := restored P.layoutBank P.count ρ σ
  obtain ⟨hr₀,hkeys₀,harr₀,hin₀,hout₀⟩ :=
    Problem18ConcreteLayoutBank20261002.run P.layoutBank P.count B ρ σ
      hready.layout href.image_bound href.seven hP.count_fresh
  have hbank : σ₀.arrs P.memoryBank=ρ.arrs canonical.mem := by
    rw [harr₀,hready.memory]
  have hcount : σ₀.vars P.count=(σ₀.arrs P.memoryBank).length := by
    rw [hkeys₀ P.count (by simp [targets]),hbank,href.count]
  have hword : ∀ k (hk : k<(σ₀.arrs P.memoryBank).length),
      (σ₀.arrs P.memoryBank)[k]<B := by
    simpa only [hbank] using href.memory_words
  obtain ⟨τ,hr₁,hmem,harr,hvars,hin,hout⟩ :=
    copy_all P.memoryBank canonical.mem P.idx P.count hP.memory_name hP.idx_count B σ₀
      (by rw [hbank]; exact (href.slots pc hpc).base.memory_word)
      hcount (by rw [harr₀,hready.memory,hready.memLength]) hword
  have hkey : ∀ x∈protectedNames P.count,τ.vars x=ρ.vars x := by
    intro x hx
    rw [hvars x (hP.idx_protected x hx).symm]
    exact hkeys₀ x (by simpa [targets,protectedNames] using hx)
  have hmem' : τ.arrs canonical.mem=ρ.arrs canonical.mem := hmem.trans hbank
  have hs : Slots F canonical names.q.WS
      (Problem18ConcreteClauseDecision20261002.size pc.2
        (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)) B τ := by
    apply Slots.restoreMemoryFrom (href.slots pc hpc) hready.base
    · exact hkey canonical.e (by simp [protectedNames])
    · exact hkey canonical.p (by simp [protectedNames])
    · exact hkey canonical.modBase (by simp [protectedNames])
    · exact hkey canonical.exp (by simp [protectedNames])
    · exact hkey names.q.WS (by simp [protectedNames])
    · exact hmem'
    · rw [harr canonical.scratch (by decide),harr₀]
  have hval : ∀ s,val F canonical names.q.WS τ s=val F canonical names.q.WS ρ s := by
    intro s
    unfold val slice
    rw [hmem',hkey names.q.WS (by simp [protectedNames])]
  refine ⟨τ,?_,⟨hs,?_,?_,href.cardinal_word,href.format_word pc hpc,?_,?_⟩,
    hin.trans hin₀,hout.trans hout₀⟩
  · simpa only [program,Problem18CFirstChildAssembly20261002.restoreReference,cost,hbank]
      using hr₀.seq hr₁
  · rw [hval]; exact href.zero
  · rw [hkey names.qr (by simp [protectedNames])]; exact href.cardinal
  · intro i; rw [hval]; exact href.data i
  · simpa only [Env.InpBounded,hin,σ₀,hin₀,hready.input] using href.tape

/-- Restoring and extracting the selected child is one actual program. -/
def extract {n d : Nat} (P : Config) (pc : Cand n d) : Com :=
  .seq (program P) (Problem18ConcreteAutoCollision20261002.program pc)

theorem extract_run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18ConcreteAutoScan20261002.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (pc : Cand n d) (hpc : pc∈childCands n d)
    (hfind : (childCands n d).find? (fun pc =>
      (candRun n d (Problem18FixedComponentTest20261001.flatData
        (Problem18FixedComponentTest20261001.rowData n d rows)) pc).1)=some pc) :
    ∃ τ, Run B (extract P pc) σ τ
        (cost ρ+Problem18ConcreteAutoCollision20261002.cost F n d rows pc) ∧
      Problem18ConcretePointStep20261002.Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (Problem18FixedComponentTest20261001.clauseDeg pc.2)) B
        (pointSystem n d (Problem18FixedComponentTest20261001.flatData
          (Problem18FixedComponentTest20261001.rowData n d rows)) pc) τ ∧
      (child n d rows).1=Problem18CollisionChild20261001.childRowsOf pc.1.1
        (Problem18ConcreteCollisionChildProgram20261002.extracted F n d
          (Problem18FixedComponentTest20261001.flatData
            (Problem18FixedComponentTest20261001.rowData n d rows)) pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr₁,hξ,hi₁,ho₁⟩ := run P hP F n d B rows ρ σ href hready pc hpc
  obtain ⟨τ,hr₂,hpoint,hrows,hi₂,ho₂⟩ :=
    Problem18ConcreteAutoCollision20261002.selected_child_run F n d B rows pc hfind ξ hξ
  exact ⟨τ,hr₁.seq hr₂,hpoint,hrows,hi₂.trans hi₁,ho₂.trans ho₁⟩

end
end Mathproof.Problem18ConcreteAutoRestore20261002
end

-- Module 1119/1686: Mathproof.Meta.Problem18RecursiveWorkspaceRestore20261002
section
/-! Restore the entire reserved workspace, not just the candidate's local prefix.
The reference is a saved concrete memory image; restoration is a counted IMP run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RecursiveWorkspaceRestore20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteArrayBank20261002 Problem18ConcreteSlotTransport20261002
open Problem18IMPFieldPresentation20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (S B : Nat)
    (ρ σ : Env) (hS : Slots F canonical names.q.WS S B ρ)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars P.count=(ρ.arrs canonical.mem).length)
    (hseven : 7 < B) (hi : ∀ v ∈ image P.count ρ, v < B)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ, Run B (Problem18ConcreteAutoRestore20261002.program P) σ τ
        (Problem18ConcreteAutoRestore20261002.cost ρ) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀ x ∈ protectedNames P.count, τ.vars x=ρ.vars x) ∧
      τ.arrs canonical.mem=ρ.arrs canonical.mem ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ₀ := restored P.layoutBank P.count ρ σ
  obtain ⟨hr₀,hkeys₀,harr₀,hin₀,hout₀⟩ :=
    Problem18ConcreteLayoutBank20261002.run P.layoutBank P.count B ρ σ
      hready.layout hi hseven hP.count_fresh
  have hbank : σ₀.arrs P.memoryBank=ρ.arrs canonical.mem := by
    rw [harr₀,hready.memory]
  obtain ⟨τ,hr₁,hmem,harr,hvars,hin,hout⟩ :=
    copy_all P.memoryBank canonical.mem P.idx P.count hP.memory_name hP.idx_count B σ₀
      (by rw [hbank]; exact hS.base.memory_word)
      (by rw [hkeys₀ P.count (by simp [targets]),hbank,hc])
      (by rw [harr₀,hready.memory,hready.memLength])
      (by simpa only [hbank] using hwords)
  have hkey : ∀ x ∈ protectedNames P.count,τ.vars x=ρ.vars x := by
    intro x hx
    rw [hvars x (hP.idx_protected x hx).symm]
    exact hkeys₀ x (by simpa [targets,protectedNames] using hx)
  have hmem' : τ.arrs canonical.mem=ρ.arrs canonical.mem := hmem.trans hbank
  refine ⟨τ,?_,?_,hkey,hmem',?_,hin.trans hin₀,hout.trans hout₀⟩
  · simpa only [Problem18ConcreteAutoRestore20261002.program,
      Problem18CFirstChildAssembly20261002.restoreReference,
      Problem18ConcreteAutoRestore20261002.cost,hbank] using hr₀.seq hr₁
  · apply Slots.restoreMemoryFrom hS hready.base
    · exact hkey canonical.e (by simp [protectedNames])
    · exact hkey canonical.p (by simp [protectedNames])
    · exact hkey canonical.modBase (by simp [protectedNames])
    · exact hkey canonical.exp (by simp [protectedNames])
    · exact hkey names.q.WS (by simp [protectedNames])
    · exact hmem'
    · rw [harr canonical.scratch (by decide),harr₀]
  · intro a ha
    rw [harr a ha,harr₀]
end
end Mathproof.Problem18RecursiveWorkspaceRestore20261002
end

-- Module 1120/1686: Mathproof.Meta.Problem18RecursiveRebase20261002
section
/-! Stage a local block, restore the full global workspace, and reinstall the
block at the global origin. Both copies and the restore are real IMP commands. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18RecursiveRebase20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSlotTransport20261002 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18RecursivePreparedCopy20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def stageBank : String := "P34.recursive.staged.digits"
def address (lo : Nat) : Expr :=
  .bin .add (.var names.q.WS) (.bin .mul (.lit lo) (.var canonical.e))
def digits (W : Nat) : Expr := .bin .mul (.lit W) (.var canonical.e)
def stage (lo W : Nat) : Com :=
  Problem18RecursivePreparedCopy20261002.program canonical.mem stageBank (address lo) (.lit 0) (digits W)
def install (lo W : Nat) : Com :=
  Problem18RecursivePreparedCopy20261002.program stageBank canonical.mem (.lit 0) (address lo) (digits W)
def program (P : Config) (lo W : Nat) : Com :=
  if W=0 then Problem18ConcreteAutoRestore20261002.program P else
    .seq (stage lo W) (.seq (Problem18ConcreteAutoRestore20261002.program P) (install lo W))
def cost (e M W : Nat) : Nat := 32*(W*e)+12*M+64

private theorem keys_fresh_m1119 (x : String)
    (hx : x ∈ [canonical.e,canonical.p,canonical.modBase,canonical.exp,names.q.WS]) : x ∉ work := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
private theorem independent_m1119 (lo W : Nat) :
    Independent (address lo) (.lit 0) (digits W) ∧
      Independent (.lit 0) (address lo) (digits W) := by
  constructor <;> intro x hx <;>
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    rcases hx with rfl|rfl|rfl|rfl <;> simp [address,digits,NoVar,ix,nr,sr,dr,names,canonical]

private theorem eval_address_m1119 (F : FieldPresentation K) {S B : Nat} {σ : Env}
    (hS : Slots F canonical names.q.WS S B σ) (lo : Nat) (hlo : lo ≤ S) :
    (address lo).evalB B σ=some (σ.vars names.q.WS+lo*F.e) := by
  have hf:=hS.fit
  have hm:=hS.base.memory_word
  have hs:=hS.slots_word
  have hl:=Nat.mul_le_mul_right F.e hlo
  have he : (Expr.var canonical.e).evalB B σ=some F.e := by
    calc
      _ = some (σ.vars canonical.e) := evalB_var (by rw [hS.base.degree]; exact e_lt F canonical hS.base)
      _ = some F.e := congrArg some hS.base.degree
  exact evalB_bin (evalB_var (by omega))
    (evalB_bin (evalB_lit (by omega)) he (by change lo*F.e < B; omega))
    (by change σ.vars names.q.WS+lo*F.e < B; omega)
private theorem eval_digits_m1119 (F : FieldPresentation K) {S B : Nat} {σ : Env}
    (hS : Slots F canonical names.q.WS S B σ) (W : Nat) (hW : W ≤ S) :
    (digits W).evalB B σ=some (W*F.e) := by
  have hf:=hS.fit
  have hm:=hS.base.memory_word
  have hs:=hS.slots_word
  have hl:=Nat.mul_le_mul_right F.e hW
  have he : (Expr.var canonical.e).evalB B σ=some F.e := by
    calc
      _ = some (σ.vars canonical.e) := evalB_var (by rw [hS.base.degree]; exact e_lt F canonical hS.base)
      _ = some F.e := congrArg some hS.base.degree
  exact evalB_bin (evalB_lit (by omega)) he (by change W*F.e < B; omega)

/-- Reconstruct the whole reserved workspace from any local extraction workspace.
The block is relocated through runtime origins, so no equality of origins is
assumed. The empty block executes only the restore, with no invalid address read. -/
theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (S T B lo W : Nat) (ρ σ : Env)
    (hglobal : Slots F canonical names.q.WS S B ρ)
    (hlocal : Slots F canonical names.q.WS T B σ)
    (hfit : lo+W ≤ S) (hlfit : W ≠ 0 → lo+W ≤ T)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars P.count=(ρ.arrs canonical.mem).length)
    (hseven : 7 < B) (himage : ∀ v ∈ image P.count ρ, v < B)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hstage : W*F.e ≤ (σ.arrs stageBank).length)
    (hstageMem : P.memoryBank ≠ stageBank) (hstageLayout : P.layoutBank ≠ stageBank) :
    ∃ τ, Run B (program P lo W) σ τ (cost F.e (ρ.arrs canonical.mem).length W) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀ k, k < W → val F canonical names.q.WS τ (lo+k)=val F canonical names.q.WS σ (lo+k)) ∧
      (∀ k, k < S → k < lo ∨ lo+W ≤ k → val F canonical names.q.WS τ k=val F canonical names.q.WS ρ k) ∧
      (∀ x ∈ protectedNames P.count, x ∉ work → τ.vars x=ρ.vars x) ∧
      (∀ a, a ≠ canonical.mem → a ≠ stageBank → τ.arrs a=σ.arrs a) ∧
      Problem18RecursiveMemoryWords20261002.Words B canonical.mem τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hρwords : Problem18RecursiveMemoryWords20261002.Words B canonical.mem ρ := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwords i hi
  by_cases hW : W=0
  · subst W
    obtain ⟨τ,hr,hs,hkeys,hm,ha,hi,ho⟩ :=
      Problem18RecursiveWorkspaceRestore20261002.run P hP F S B ρ σ hglobal hwords hc hseven himage hready
    refine ⟨τ,?_,hs,by simp,?_,fun x hx _ => hkeys x hx,fun a h _ => ha a h,by simpa only [Problem18RecursiveMemoryWords20261002.Words,hm] using hρwords,hi,ho⟩
    · apply hr.mono
      simp only [cost,Problem18ConcreteAutoRestore20261002.cost,Nat.zero_mul,Nat.zero_add]
      omega
    · intro k _ _
      unfold val slice
      rw [hkeys names.q.WS (by simp [protectedNames]),hm]
  have hlfit:=hlfit hW
  have hL:=hlocal.fit
  have hM:=hlocal.base.memory_word
  have hmul:=Nat.mul_le_mul_right F.e hlfit
  rw [Nat.add_mul] at hmul
  let start:=σ.vars names.q.WS+lo*F.e
  have hword : ∀ j, j < W*F.e → (σ.arrs canonical.mem).getD (start+j) 0 < B := by
    intro j hj
    have hepos:=F.degree_pos
    have hk : j/F.e < W := (Nat.div_lt_iff_lt_mul hepos).mpr hj
    have hv:=hlocal.canon (lo+j/F.e) (by omega) ⟨j%F.e,Nat.mod_lt j hepos⟩
    change (σ.arrs canonical.mem).getD (σ.vars names.q.WS+(lo+j/F.e)*F.e+j%F.e) 0 < F.p at hv
    have heq : σ.vars names.q.WS+(lo+j/F.e)*F.e+j%F.e=start+j := by
      dsimp [start]; nlinarith [Nat.div_add_mod j F.e]
    rw [heq] at hv
    have hpB : F.p < B := by have := hlocal.base.arithmetic_word; nlinarith
    exact hv.trans hpB
  obtain ⟨ξ,hr1,hcopy1,_,ha1,hv1,hi1,ho1⟩ :=
    Problem18RecursivePreparedCopy20261002.run canonical.mem stageBank (address lo) (.lit 0) (digits W)
      B start 0 (W*F.e) σ (independent_m1119 lo W).1 (by decide)
      (eval_address_m1119 F hlocal lo (by omega)) (evalB_lit (by omega))
      (eval_digits_m1119 F hlocal W (by omega)) (by omega) (by dsimp [start]; omega) (by omega)
      (by dsimp [start]; omega) (by simpa using hstage) hword
  have hlocalξ : Slots F canonical names.q.WS T B ξ := by
    apply Slots.transport hlocal
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact ha1 _ (by decide)
    · exact ha1 _ (by decide)
  have hreadyξ : Ready F B ρ P.memoryBank P.layoutBank P.count ξ :=
    ⟨hlocalξ.base,(ha1 _ hstageMem).trans hready.memory,
      (ha1 _ hstageLayout).trans hready.layout,
      ((run_frame hr1).2.2.1 canonical.mem).trans hready.memLength,hi1.trans hready.input⟩
  obtain ⟨υ,hr2,hSυ,hkeyυ,hmemυ,ha2,hi2,ho2⟩ :=
    Problem18RecursiveWorkspaceRestore20261002.run P hP F S B ρ ξ hglobal hwords hc hseven himage hreadyξ
  have hbank (j : Nat) (hj : j < W*F.e) :
      (υ.arrs stageBank).getD j 0=(σ.arrs canonical.mem).getD (start+j) 0 := by
    rw [ha2 stageBank (by decide)]
    simpa using hcopy1 j hj
  have hcan : ∀ k, k < W → Canonical F (fun i => (υ.arrs stageBank).getD (0+k*F.e+i.val) 0) := by
    intro k hk i
    have hj : k*F.e+i.val < W*F.e := by
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hh
      have := i.isLt
      omega
    simp only [Nat.zero_add]
    rw [hbank (k*F.e+i.val) hj]
    simpa [slice,start,Nat.add_mul,Nat.add_assoc] using hlocal.canon (lo+k) (by omega) i
  have hGF:=hSυ.fit
  have hGM:=hSυ.base.memory_word
  have hGmul:=Nat.mul_le_mul_right F.e hfit
  rw [Nat.add_mul] at hGmul
  have hstageυ : W*F.e ≤ (υ.arrs stageBank).length := by
    rw [(run_frame hr2).2.2.1 stageBank,(run_frame hr1).2.2.1 stageBank]
    exact hstage
  obtain ⟨τ,hr3,hcopy3,hout3,ha3,hv3,hi3,ho3⟩ :=
    Problem18RecursivePreparedCopy20261002.run stageBank canonical.mem (.lit 0) (address lo) (digits W)
      B 0 (υ.vars names.q.WS+lo*F.e) (W*F.e) υ (independent_m1119 lo W).2 (by decide)
      (evalB_lit (by omega)) (eval_address_m1119 F hSυ lo (by omega))
      (eval_digits_m1119 F hSυ W (by omega)) (by omega) (by omega) (by omega)
      (by simpa using hstageυ) (by omega) (by
        intro j hj
        simpa only [Nat.zero_add,hbank j hj] using hword j hj)
  have hf:=Problem18RecursiveSlotInstall20261002.slots_of_copy F canonical names.q.WS
    S B lo W 0 stageBank υ τ hSυ hfit hcan
    (fun x hx => hv3 x (keys_fresh_m1119 x hx)) ((run_frame hr3).2.2.1 canonical.mem)
    (ha3 _ (by decide)) hcopy3 hout3
  have hυwords : Problem18RecursiveMemoryWords20261002.Words B canonical.mem υ := by
    simpa only [Problem18RecursiveMemoryWords20261002.Words,hmemυ] using hρwords
  refine ⟨τ,?_,hf.1,?_,?_,?_,?_,Problem18RecursiveMemoryWords20261002.run_words hr3 canonical.mem hυwords,hi3.trans (hi2.trans hi1),ho3.trans (ho2.trans ho1)⟩
  · rw [program,if_neg hW]
    apply (hr1.seq (hr2.seq hr3)).mono
    simp only [address,digits,Expr.size,Problem18ConcreteAutoRestore20261002.cost,cost]
    omega
  · intro k hk
    rw [hf.2.1 k hk]
    unfold val
    congr 1
    funext i
    have hj : k*F.e+i.val < W*F.e := by
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hh
      have := i.isLt
      omega
    simp only [Nat.zero_add]
    rw [hbank (k*F.e+i.val) hj]
    simp [slice,start,Nat.add_mul,Nat.add_assoc]
  · intro k hk ho
    rw [hf.2.2 k hk ho]
    unfold val slice
    rw [hkeyυ names.q.WS (by simp [protectedNames]),hmemυ]
  · intro x hx hwork
    rw [hv3 x hwork,hkeyυ x hx]
  · intro a ham has
    rw [ha3 a ham,ha2 a ham,ha1 a has]
end
end Mathproof.Problem18RecursiveRebase20261002
end

-- Module 1121/1686: Mathproof.Meta.Problem18RecursiveRawRebuild20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18RecursiveRawRebuild20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18RecursiveRebase20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev cn := Problem18ConcreteFixedDataLoader20261002.cn

def program (P : Config) (n d R : Nat) : Com :=
  .seq (Problem18RecursiveRebase20261002.program P (inStart (boxSize n d) 0) (R*boxSize n d))
    (.seq (.assign names.q.N (.lit (boxSize n d))) (.assign cn.R (.lit R)))
def cost (e M n d R : Nat) := Problem18RecursiveRebase20261002.cost e M (R*boxSize n d)+4

/-- Actual child raw rows installed in the global reserved workspace. -/
theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (S T B n d R : Nat) (rows : List (DenseInput n d K)) (ρ σ : Env)
    (hR : rows.length=R) (hload : Loaded F canonical names.q cn d rows σ)
    (hglobal : Slots F canonical names.q.WS S B ρ)
    (hlocal : Slots F canonical names.q.WS T B σ)
    (hzero : val F canonical names.q.WS ρ 0=0)
    (hfit : inStart (boxSize n d) R ≤ S)
    (hlfit : R*boxSize n d ≠ 0 → inStart (boxSize n d) R ≤ T)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars P.count=(ρ.arrs canonical.mem).length)
    (hseven : 7 < B) (himage : ∀ v ∈ image P.count ρ, v < B)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hstage : (R*boxSize n d)*F.e ≤ (σ.arrs stageBank).length)
    (hstageMem : P.memoryBank ≠ stageBank) (hstageLayout : P.layoutBank ≠ stageBank)
    (hRB : R < B) (hNB : boxSize n d < B) :
    ∃ τ, Run B (program P n d R) σ τ (cost F.e (ρ.arrs canonical.mem).length n d R) ∧
      Loaded F canonical names.q cn d rows τ ∧
      Slots F canonical names.q.WS S B τ ∧ val F canonical names.q.WS τ 0=0 ∧
      (∀ a, a ≠ canonical.mem → a ≠ stageBank → τ.arrs a=σ.arrs a) ∧
      Problem18RecursiveMemoryWords20261002.Words B canonical.mem τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hshape : inStart (boxSize n d) 0+R*boxSize n d=inStart (boxSize n d) R := by
    unfold inStart; omega
  obtain ⟨ξ,hr,hS,hcopy,hframe,hkeys,ha,hwordξ,hi,ho⟩ :=
    Problem18RecursiveRebase20261002.run P hP F S T B (inStart (boxSize n d) 0)
      (R*boxSize n d) ρ σ hglobal hlocal (hshape ▸ hfit)
      (fun h => hshape ▸ hlfit h) hwords hc hseven himage hready hstage hstageMem hstageLayout
  let ξ1:=ξ.setVar names.q.N (boxSize n d)
  let τ:=ξ1.setVar cn.R R
  have hr1 : Run B (.assign names.q.N (.lit (boxSize n d))) ξ ξ1 2 := Run.assign (evalB_lit hNB)
  have hr2 : Run B (.assign cn.R (.lit R)) ξ1 τ 2 := Run.assign (evalB_lit hRB)
  have hs1:=hS.setVar F canonical (x:=names.q.N) (by decide) (by decide) (boxSize n d)
  have hs2:=hs1.setVar F canonical (x:=cn.R) (by decide) (by decide) R
  have hv (j : Nat) : val F canonical names.q.WS τ j=val F canonical names.q.WS ξ j := by
    dsimp [τ,ξ1]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide)]
  refine ⟨τ,hr.seq (hr1.seq hr2),?_,hs2,?_,ha,hwordξ,hi,ho⟩
  · refine ⟨by simp [τ,ξ1,cn,Problem18ConcreteFixedDataLoader20261002.cn,names],by simp [τ,hR],?_⟩
    intro t ht j
    have htR : t < R := by omega
    have hj:=j.isLt
    have hidx : t*boxSize n d+j.val < R*boxSize n d := by
      have hh:=Nat.mul_le_mul_right (boxSize n d) (Nat.succ_le_of_lt htR)
      rw [Nat.succ_mul] at hh
      omega
    have haddr : inStart (boxSize n d) t+j.val=inStart (boxSize n d) 0+(t*boxSize n d+j.val) := by
      unfold inStart; omega
    rw [hv,haddr,hcopy _ hidx,← haddr]
    exact hload.2.2 t ht j
  · rw [hv,hframe 0 (by unfold inStart rowStart at hfit; omega) (Or.inl (by unfold inStart rowStart; omega))]
    exact hzero
end
end Mathproof.Problem18RecursiveRawRebuild20261002
end

-- Module 1123/1686: Mathproof.Meta.Problem18ConcreteStaticDispatch20261002
section
/-! Kernel-checked execution of the C binding's finite static dispatch. -/
set_option autoImplicit false
namespace Mathproof.Problem18ConcreteStaticDispatch20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18CFirstChildAssembly20261002

def cost (cs : List Com) (t : Nat) := 4*cs.length+t

theorem run (B : Nat) (cs : List Com) (i k : Nat) (e : Expr) (c : Com)
    (σ τ : Env) (t : Nat) (he : e.evalB B σ=some (i+k))
    (hb : i+cs.length<B) (hk : cs[k]?=some c)
    (hc : Run B c σ τ t) :
    Run B (dispatch cs i e) σ τ ((e.size+3)*cs.length+t) := by
  induction cs generalizing i k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hk
      subst c
      have hcond : (Cond.eq e (.lit i)).evalB B σ=some true := by
        rw [evalB_condEq he (evalB_lit (by simp only [List.length_cons] at hb; omega))]
        simp
      exact (Run.ite_true (d:=dispatch as (i+1) e) hcond hc).mono (by
        simp only [Cond.size,Expr.size,List.length_cons,Nat.mul_add,Nat.mul_one]; omega)
    | succ k =>
      have he' : e.evalB B σ=some ((i+1)+k) := by simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he
      have hcond : (Cond.eq e (.lit i)).evalB B σ=some false := by
        rw [evalB_condEq he (evalB_lit (by simp only [List.length_cons] at hb; omega))]
        simp
      have hr := ih (i+1) k he' (by simp only [List.length_cons] at hb; omega)
        (by simpa using hk)
      exact (Run.ite_false (c:=a) hcond hr).mono (by
        simp only [Cond.size,Expr.size,List.length_cons,Nat.mul_add,Nat.mul_one]; omega)

end Mathproof.Problem18ConcreteStaticDispatch20261002
end

-- Module 1124/1686: Mathproof.Meta.Problem18ConcreteAutoChild20261002
section
/-! Concrete collision-child selection, restoration and extraction. The passing
candidate is computed by the program, not supplied by the caller. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18ConcreteAutoChild20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18ConcreteClauseBatch20261002
open Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteCollisionChildProgram20261002
open Problem18FiniteParameterDecision20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (P : Config) (n d : Nat) : Com :=
  .seq (Problem18ConcreteAutoScan20261002.program P n d)
    (Problem18CFirstChildAssembly20261002.dispatch
      ((childCands n d).map (Problem18ConcreteAutoRestore20261002.extract P)) 0
      (.var Problem18ConcreteAutoScan20261002.index))

def extractCost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) (pc : Cand n d) : Nat :=
  Problem18ConcreteAutoRestore20261002.cost ρ+
    Problem18ConcreteAutoCollision20261002.cost F n d rows pc

def cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Nat :=
  Problem18ConcreteAutoScan20261002.cost F ρ n d+4*(childCands n d).length+
    Problem18ConcreteFixedStaticBounds20261002.maxList
      ((childCands n d).map (extractCost F n d rows ρ))

/-- Every coefficient input has a passing candidate, by the already proved
collision-basis theorem over an algebraic closure. -/
theorem select_exists (n d : Nat) (rows : List (DenseInput n d K)) :
    ∃ j pc, Problem18FirstMappedScan20261002.select
      (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1)
      0 (childCands n d)=some (j,pc) := by
  let p := fun pc => (candRun n d (flatData (rowData n d rows)) pc).1
  cases h : Problem18FirstMappedScan20261002.select p 0 (childCands n d) with
  | some v => exact ⟨v.1,v.2,rfl⟩
  | none =>
    have hf := Problem18FirstMappedScan20261002.select_find p 0 (childCands n d)
    rw [h] at hf
    have hn : (childCands n d).find? p=none := hf.symm
    rw [List.find?_eq_none] at hn
    obtain ⟨pc,hpc,hpass⟩ := exists_passing (L:=AlgebraicClosure K) n d (rowData n d rows)
    exact False.elim (hn pc hpc (by simpa [p] using hpass))

/-- No selected-candidate, decision, or point-extraction oracle remains. Input
conditions describe only physical coefficient storage and finite resource bounds. -/
theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18ConcreteAutoScan20261002.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ pc, Run B (program P n d) σ τ (cost F n d rows ρ) ∧
      pc∈childCands n d ∧
      Problem18ConcretePointStep20261002.Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
        (pointSystem n d (flatData (rowData n d rows)) pc) τ ∧
      (child n d rows).1=childRowsOf pc.1.1
        (extracted F n d (flatData (rowData n d rows)) pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨j,pc,hsel⟩ := select_exists n d rows
  have hfind : (childCands n d).find?
      (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1)=some pc := by
    rw [← Problem18FirstMappedScan20261002.select_find _ 0,hsel]
    rfl
  have hpc := List.mem_of_find?_eq_some hfind
  obtain ⟨k,hjk,hk⟩ := Problem18FirstMappedScan20261002.select_index _ 0 _ j pc hsel
  have hjk' : j=k := by omega
  subst k
  have hj : j<(childCands n d).length := List.getElem?_eq_some_iff.mp hk |>.1
  obtain ⟨ξ,hr₁,hξ,houtξ,hselout⟩ :=
    Problem18ConcreteAutoScan20261002.run P hP F n d B rows ρ σ href hready
  have hindex : ξ.vars Problem18ConcreteAutoScan20261002.index=j := by
    exact (show ξ.vars Problem18ConcreteAutoScan20261002.flag=1 ∧ ξ.vars Problem18ConcreteAutoScan20261002.index=j from by simpa only [hsel] using hselout).2
  obtain ⟨τ,hr₂,hpoint,hrows,hin,hout⟩ :=
    Problem18ConcreteAutoRestore20261002.extract_run P hP F n d B rows ρ ξ
      href hξ pc hpc hfind
  have hget : ((childCands n d).map
      (Problem18ConcreteAutoRestore20261002.extract P))[j]?=
      some (Problem18ConcreteAutoRestore20261002.extract P pc) := by
    simp only [List.getElem?_map,hk,Option.map_some]
  have he : (Expr.var Problem18ConcreteAutoScan20261002.index).evalB B ξ=some (0+j) := by
    calc
      _ = some (ξ.vars Problem18ConcreteAutoScan20261002.index) :=
        evalB_var (by rw [hindex]; exact hj.trans href.candidates_word)
      _ = some (0+j) := by rw [hindex,Nat.zero_add]
  have hr₃ := Problem18ConcreteStaticDispatch20261002.run B _ 0 j _ _ ξ τ _ he
    (by simpa only [List.length_map,Nat.zero_add] using href.candidates_word) hget hr₂
  have hbound : extractCost F n d rows ρ pc ≤
      Problem18ConcreteFixedStaticBounds20261002.maxList
        ((childCands n d).map (extractCost F n d rows ρ)) :=
    Problem18ConcreteFixedStaticBounds20261002.le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  refine ⟨τ,pc,?_,hpc,hpoint,hrows,hin.trans hξ.input |>.trans hready.input.symm,?_⟩
  · apply (hr₁.seq hr₃).mono
    simp only [Expr.size,List.length_map,cost]
    change _ ≤ _ at hbound ⊢
    unfold extractCost at hbound ⊢
    omega
  · exact hout.trans houtξ

end
end Mathproof.Problem18ConcreteAutoChild20261002
end

-- Module 1125/1686: Mathproof.Meta.Problem18ConcreteChildStatePacking20261002
section
/-! Executable packing of a selected collision child's flat output into the
canonical raw-row ABI consumed by the next controller level. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteChildStatePacking20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPLoaded20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcretePointStep20261002
open Mathproof.Problem18ConcreteCollisionChildProgram20261002
open Mathproof.Problem18ConcreteFixedReferenceLoader20261002
open Mathproof.Problem18CollisionChild20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929
open Problem18FiniteParameterDecision20261001 Problem18CollisionLocus20261001
open Problem18FixedComponentTest20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCompress20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def anchor_m1124 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- The first field slot written by the concrete point extractor. -/
def source (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Nat :=
  outBase (parameterCount pc)
    (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
    (pointSystem n d a pc).length

/-- Number of field elements in the selected child's raw row block. -/
def words (n d : Nat) (pc : Cand n d) : Nat :=
  pc.1.1 * childBox n d

/-- Copy the extracted flat prefix to `inStart`, then restore the two scalar
registers required by `Loaded`. -/
def program (cn : CNames) (n d : Nat)
    (a : Fin (boxSize n d * boxSize n d) → K) (pc : Cand n d) : Com :=
  .seq (.assign names.q.N (.lit (words n d pc)))
    (.seq (copyLoop (fieldMacros anchor_m1124) names.q
      (.lit (inStart (childBox n d) 0)) (.lit (source n d a pc)))
      (.seq (.assign names.q.N (.lit (childBox n d)))
        (.assign cn.R (.lit pc.1.1))))

variable (F : FieldPresentation K)

def cost (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Nat :=
  2 + copyCost (fieldMacros F)
      (.lit (inStart (childBox n d) 0)) (.lit (source n d a pc))
      (words n d pc) + 4

private theorem childRowsOf_length_m1124 (n d k : Nat)
    (u : Fin (k * childBox n d) → K) :
    (childRowsOf k u).length = k := by
  simp [childRowsOf]

private theorem childRowsOf_read_m1124 (n d k : Nat)
    (u : Fin (k * childBox n d) → K) (t : Nat) (ht : t < k)
    (j : Fin (childBox n d)) :
    read ((childRowsOf k u)[t]'(by simpa [childRowsOf] using ht)) j =
      u ⟨t * childBox n d + j.val, by
        have h := Nat.add_lt_add_left j.isLt (t * childBox n d)
        have h' := Nat.mul_le_mul_right (childBox n d) (Nat.succ_le_of_lt ht)
        rw [Nat.succ_mul] at h'
        omega⟩ := by
  simp [childRowsOf, unflat, finProdFinEquiv,childBox,boxSize,Nat.mul_comm,Nat.add_comm]

/-- Actual IMP packing theorem.  The source is precisely the output prefix of
`SelectedChildContinuation`; the result is the exact raw `Loaded` ABI for the
child rows. -/
theorem run (cn : CNames) (hcn : cn.Valid canonical names.q)
    (n d B Sn : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hsource : source n d a pc + words n d pc ≤ Sn)
    (hdest : inStart (childBox n d) 0 + words n d pc ≤ Sn)
    (hdisjoint : inStart (childBox n d) 0 + words n d pc ≤ source n d a pc ∨
      source n d a pc + words n d pc ≤ inStart (childBox n d) 0)
    (hwords : words n d pc < B)
    (hchildBox : childBox n d < B)
    (hrows : pc.1.1 < B) :
    ∃ τ, Run B (program cn n d a pc) σ τ (cost F n d a pc) ∧
      Loaded F canonical names.q cn (collDeg n d)
        (childRowsOf pc.1.1 (extracted F n d a pc σ)) τ ∧
      Slots F canonical names.q.WS Sn B τ ∧
      val F canonical names.q.WS τ 0=val F canonical names.q.WS σ 0 ∧
      (∀ x, x ∉ regNames canonical → x ≠ names.q.j →
        x ≠ names.q.N → x ≠ cn.R → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hq := names_valid.q
  have hNreg : names.q.N ∉ regNames canonical := by decide
  have hNws : names.q.N ≠ names.q.WS := by decide
  have hRreg : cn.R ∉ regNames canonical := hcn.avoid cn.R (by simp [CNames.list])
  have hsep := (List.nodup_append.mp hcn.nodup).2.2
  have hRws : cn.R ≠ names.q.WS := by
    intro he
    exact hsep names.q.WS (by simp [RNames.list]) cn.R (by simp [CNames.list]) he.symm
  have hNR : names.q.N ≠ cn.R := by
    intro he
    exact hsep names.q.N (by simp [RNames.list]) cn.R (by simp [CNames.list]) he
  let σ0 := σ.setVar names.q.N (words n d pc)
  have hr0 : Run B (.assign names.q.N (.lit (words n d pc))) σ σ0 2 :=
    Run.assign (evalB_lit hwords)
  have hS0 : Slots F canonical names.q.WS Sn B σ0 :=
    hS.setVar F canonical hNreg hNws _
  have hN0 : σ0.vars names.q.N = words n d pc := by
    simp [σ0, vars_setVar]
  have hdstB : inStart (childBox n d) 0 < B := by
    have := hS.slots_word
    omega
  have hsrcB : source n d a pc < B := by
    have := hS.slots_word
    omega
  obtain ⟨σ1, hr1, hS1, hcopy, hframe1, hvars1, -, -, hi1, ho1⟩ :=
    copy_run (fieldMacros F) names.q hq [] (by simp)
      (.lit (inStart (childBox n d) 0)) (.lit (source n d a pc))
      trivial trivial hS0 (evalB_lit hdstB) (evalB_lit hsrcB) hN0
      hdest hsource hdisjoint
  let σ2 := σ1.setVar names.q.N (childBox n d)
  have hr2 : Run B (.assign names.q.N (.lit (childBox n d))) σ1 σ2 2 :=
    Run.assign (evalB_lit hchildBox)
  have hS2 : Slots F canonical names.q.WS Sn B σ2 :=
    hS1.setVar F canonical hNreg hNws _
  let τ := σ2.setVar cn.R pc.1.1
  have hr3 : Run B (.assign cn.R (.lit pc.1.1)) σ2 τ 2 :=
    Run.assign (evalB_lit hrows)
  have hSτ : Slots F canonical names.q.WS Sn B τ :=
    hS2.setVar F canonical hRreg hRws _
  have hloaded : Loaded F canonical names.q cn (collDeg n d)
      (childRowsOf pc.1.1 (extracted F n d a pc σ)) τ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [τ, σ2, childBox,hNR]
    · simp [τ, vars_setVar, hNR.symm, childRowsOf_length_m1124]
    · intro t ht j
      have htpc : t < pc.1.1 := by
        simpa [childRowsOf_length_m1124] using ht
      rw [val_setVar F canonical hRws, val_setVar F canonical hNws]
      have hidx : t * childBox n d + j.val < words n d pc := by
        have hj : j.val<childBox n d := j.isLt
        unfold words
        have h := Nat.add_lt_add_left j.isLt (t * childBox n d)
        have h' := Nat.mul_le_mul_right (childBox n d) (Nat.succ_le_of_lt htpc)
        rw [Nat.succ_mul] at h'
        omega
      rw [show inStart (childBox n d) t + j.val =
          inStart (childBox n d) 0 + (t * childBox n d + j.val) by
        unfold inStart; omega,
        hcopy _ hidx]
      rw [childRowsOf_read_m1124 n d pc.1.1 (extracted F n d a pc σ) t htpc j]
      change val F canonical names.q.WS (σ.setVar names.q.N _) _ = _
      rw [val_setVar F canonical hNws]
      rfl
  refine ⟨τ, ?_, hloaded, hSτ, ?_, ?_, ?_, ?_⟩
  · have hc : (fieldMacros anchor_m1124).copy = (fieldMacros F).copy := rfl
    simpa [program, cost, copyLoop, copyBody, hc, σ0, σ2, τ,Nat.add_assoc] using
      hr0.seq (hr1.seq (hr2.seq hr3))
  · change val F canonical names.q.WS (σ2.setVar cn.R _) 0=_
    rw [val_setVar F canonical hRws]
    change val F canonical names.q.WS (σ1.setVar names.q.N _) 0=_
    rw [val_setVar F canonical hNws]
    have hd : 0 < inStart (childBox n d) 0 := by
      unfold inStart Problem18ClaudeIMPPivot20261001.rowStart; omega
    have hs0 : 0<Sn := by omega
    rw [hframe1 0 hs0 (Or.inl hd)]
    exact val_setVar F canonical hNws _ _ _
  · intro x hx hxj hxN hxR
    simp only [τ, σ2, vars_setVar, if_neg hxR, if_neg hxN]
    rw [hvars1 x hx hxj]
    simp only [σ0, vars_setVar, if_neg hxN]
  · simp [τ, σ2, hi1,σ0]
  · simp [τ, σ2, ho1,σ0]

end
end Mathproof.Problem18ConcreteChildStatePacking20261002
end

-- Module 1126/1686: Mathproof.Meta.Problem18ConcreteChildPackingBounds20261002
section
/-! Nonempty collision outputs fit strictly above the next raw row block in the
existing point workspace. No separate disjointness assumption is needed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace Mathproof.Problem18ConcreteChildPackingBounds20261002
open Problem18CollisionChild20261001 Problem18ConcreteCollisionChildProgram20261002
open Problem18ConcretePointStep20261002 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPLoad20261001
open Problem18MacaulayAlgorithm20260930 Problem18FixedComponentTest20261001
open Problem18BoundedEncoding20260930 Problem18ComponentParameters20261001
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
noncomputable section

theorem multiplier_pos (n E : Nat) : 1≤lenM n E := by
  have hm : (0 : Fin n →₀ Nat)∈multiplierExponents n E := by
    rw [mem_multiplierExponents_iff]; simp
  have hl:=List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
  exact hl

theorem rowsize_large (n d : Nat) : n+1≤L n d := by
  have hE : 1≤E n d := by
    unfold E Problem18EffectiveEliminationBackend20261001.certificateDegree
    omega
  have hpow : n+1≤(d+E n d+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hbase : 2≤d+E (n+1) d+1 := by
        unfold E Problem18EffectiveEliminationBackend20261001.certificateDegree
        omega
      have htwo : n+2≤2^(n+1) := by
        have := (n+1).lt_two_pow_self
        omega
      exact htwo.trans (Nat.pow_le_pow_left hbase _)
  simpa only [L,lenL,boundedExponents_length] using hpow

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem nonempty_disjoint (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K)
    (pc : Cand n d) (hpc : pc∈childCands n d) (hk : 0<pc.1.1) :
    inStart (childBox n d) 0+pc.1.1*childBox n d ≤
      outBase (parameterCount pc) (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
        (pointSystem n d a pc).length := by
  let C := childBox n d
  let N := parameterCount pc
  let D := frobeniusDegree N (clauseDeg pc.2)
  let count := (pointSystem n d a pc).length
  let l := L N D
  let r := R N D count
  have hkC : pc.1.1≤C := patterns_le _ (of_mem_childCands pc hpc).1
  have hNC : C+1≤N := by dsimp [N,parameterCount,C]; nlinarith
  have hcount : N≤ count := by
    dsimp [count,pointSystem]
    simp only [frobeniusSystem,List.length_append,coordinateSteps,List.length_map,
      List.length_finRange]
    omega
  have hm := multiplier_pos N (E N D)
  have hr : N+1≤ r := by dsimp [r,R]; nlinarith
  have hl : N+1≤l := rowsize_large N D
  have hrl : C*C≤ r*l := Nat.mul_le_mul (by omega) (by omega)
  have hrr : C*C≤ r*r := Nat.mul_le_mul (by omega) (by omega)
  have hkCC : pc.1.1*C≤C*C := Nat.mul_le_mul_right C hkC
  change (5+C+C*C+C*C+0*C)+pc.1.1*C ≤ 5+(l+r)+r*(l+r)+r*l+l+r
  nlinarith

end
end Mathproof.Problem18ConcreteChildPackingBounds20261002
end

-- Module 1127/1686: Mathproof.Meta.Problem18ConcreteAutoPack20261002
section
/-! Collision-row packing with all layout separation bounds discharged, including
an explicit empty-row branch. The code is independent of field coefficients. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18ConcreteAutoPack20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPLoad20261001
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18ConcreteCollisionChildProgram20261002 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParameters20261001
open Problem18FiniteParameterDecision20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def emptyProgram (cn : CNames) (n d : Nat) : Com :=
  .seq (.assign names.q.N (.lit (childBox n d))) (.assign cn.R (.lit 0))

def program (cn : CNames) {n d : Nat} (pc : Cand n d) : Com :=
  if pc.1.1=0 then emptyProgram cn n d else
    Problem18ConcreteChildStatePacking20261002.program cn n d (fun _ => (0:ZMod 2)) pc

def pointSize {n d : Nat} (pc : Cand n d) : Nat :=
  Problem18ConcretePointStep20261002.size (parameterCount pc)
    (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
    ((sysExprs pc.2).length+parameterCount pc)

def cost (F : FieldPresentation K) {n d : Nat} (pc : Cand n d) : Nat :=
  if pc.1.1=0 then 4 else
    Problem18ConcreteChildStatePacking20261002.cost F n d (fun _ => 0) pc

theorem point_length (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) :
    (pointSystem n d a pc).length=(sysExprs pc.2).length+parameterCount pc := by
  simp [pointSystem,frobeniusSystem,coordinateSteps,clauseRows,parameterCount]

theorem code_uniform (cn : CNames) (n d : Nat)
    (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) :
    Problem18ConcreteChildStatePacking20261002.program cn n d (fun _=>(0:ZMod 2)) pc=
      Problem18ConcreteChildStatePacking20261002.program cn n d a pc := by
  simp only [Problem18ConcreteChildStatePacking20261002.program,
    Problem18ConcreteChildStatePacking20261002.source,point_length]

theorem run (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat)
    (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d)
    (hpc : pc∈childCands n d) (σ : Env)
    (h : Problem18ConcretePointStep20261002.Input F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d a pc) σ)
    (hbox : childBox n d<B) :
    ∃ τ, Run B (program cn pc) σ τ (cost F pc) ∧
      Loaded F canonical names.q cn (collDeg n d)
        (childRowsOf pc.1.1 (extracted F n d a pc σ)) τ ∧
      Slots F canonical names.q.WS (pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hs : Slots F canonical names.q.WS (pointSize pc) B σ := by
    simpa only [pointSize,point_length] using h.slots
  have hsep := (List.nodup_append.mp hcn.nodup).2.2
  have hRreg : cn.R∉regNames canonical := hcn.avoid _ (by simp [CNames.list])
  have hRws : cn.R≠names.q.WS :=
    (hsep _ (by simp [RNames.list]) _ (by simp [CNames.list])).symm
  have hNR : names.q.N≠cn.R := hsep _ (by simp [RNames.list]) _ (by simp [CNames.list])
  have hNreg : names.q.N∉regNames canonical := by decide
  have hNws : names.q.N≠names.q.WS := by decide
  by_cases hk : pc.1.1=0
  · let ξ:=σ.setVar names.q.N (childBox n d)
    let τ:=ξ.setVar cn.R 0
    have hr1 : Run B (.assign names.q.N (.lit (childBox n d))) σ ξ 2 :=
      Run.assign (evalB_lit hbox)
    have hr2 : Run B (.assign cn.R (.lit 0)) ξ τ 2 :=
      Run.assign (evalB_lit (by omega))
    have hξ := hs.setVar F canonical hNreg hNws (childBox n d)
    have hτ := hξ.setVar F canonical hRreg hRws 0
    refine ⟨τ,?_,?_,hτ,?_,rfl,rfl⟩
    · simpa only [program,cost,hk,if_pos,emptyProgram] using hr1.seq hr2
    · refine ⟨?_,?_,?_⟩
      · simp [τ,ξ,vars_setVar,hNR,childBox]
      · simp [τ,vars_setVar,childRowsOf,hk]
      · intro t ht
        simp [childRowsOf,hk] at ht
    · change val F canonical names.q.WS (ξ.setVar cn.R 0) 0=0
      rw [val_setVar F canonical hRws]
      change val F canonical names.q.WS (σ.setVar names.q.N _) 0=0
      rw [val_setVar F canonical hNws]
      exact h.zero
  · have hkpos : 0<pc.1.1 := Nat.pos_of_ne_zero hk
    have hdis := Problem18ConcreteChildPackingBounds20261002.nonempty_disjoint n d a pc hpc hkpos
    have hsource : Problem18ConcreteChildStatePacking20261002.source n d a pc+
        Problem18ConcreteChildStatePacking20261002.words n d pc≤pointSize pc := by
      unfold Problem18ConcreteChildStatePacking20261002.source
        Problem18ConcreteChildStatePacking20261002.words pointSize
        Problem18ConcretePointStep20261002.size Problem18ConcretePointStep20261002.inBase
      rw [point_length]
      have hp : pc.1.1*childBox n d<parameterCount pc := by unfold parameterCount; omega
      omega
    have hdest : inStart (childBox n d) 0+
        Problem18ConcreteChildStatePacking20261002.words n d pc≤pointSize pc := by
      change _ ≤ Problem18ConcreteChildStatePacking20261002.source n d a pc at hdis
      exact hdis.trans (by omega)
    have hw : Problem18ConcreteChildStatePacking20261002.words n d pc<B := by
      have hb:=hs.slots_word; omega
    have hr : pc.1.1<B := (patterns_le _ (of_mem_childCands pc hpc).1).trans_lt hbox
    obtain ⟨τ,hrun,hload,hslots,hzero,_,hin,hout⟩ :=
      Problem18ConcreteChildStatePacking20261002.run F cn hcn n d B (pointSize pc)
        a pc σ hs hsource hdest (Or.inl hdis) hw hbox hr
    refine ⟨τ,?_,hload,hslots,hzero.trans h.zero,hin,hout⟩
    rw [program,if_neg hk,code_uniform cn n d a pc]
    simpa only [cost,if_neg hk,
      Problem18ConcreteChildStatePacking20261002.cost,
      Problem18ConcreteChildStatePacking20261002.source,point_length] using hrun

end
end Mathproof.Problem18ConcreteAutoPack20261002
end

-- Module 1128/1686: Mathproof.Meta.Problem18ConcreteAutoRawChild20261002
section
/-! Concrete collision-child selection, restoration and extraction. The passing
candidate is computed by the program, not supplied by the caller. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18ConcreteAutoRawChild20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18ConcreteClauseBatch20261002
open Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteCollisionChildProgram20261002
open Problem18FiniteParameterDecision20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPLoaded20261001
open Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def branch (P : Config) (cn : CNames) {n d : Nat} (pc : Cand n d) : Com :=
  .seq (Problem18ConcreteAutoRestore20261002.extract P pc)
    (Problem18ConcreteAutoPack20261002.program cn pc)

def program (P : Config) (cn : CNames) (n d : Nat) : Com :=
  .seq (Problem18ConcreteAutoScan20261002.program P n d)
    (Problem18CFirstChildAssembly20261002.dispatch
      ((childCands n d).map (branch P cn)) 0
      (.var Problem18ConcreteAutoScan20261002.index))

def extractCost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) (pc : Cand n d) : Nat :=
  Problem18ConcreteAutoRestore20261002.cost ρ+
    Problem18ConcreteAutoCollision20261002.cost F n d rows pc+
    Problem18ConcreteAutoPack20261002.cost F pc

def cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Nat :=
  Problem18ConcreteAutoScan20261002.cost F ρ n d+4*(childCands n d).length+
    Problem18ConcreteFixedStaticBounds20261002.maxList
      ((childCands n d).map (extractCost F n d rows ρ))

/-- No selected-candidate, decision, or point-extraction oracle remains. Input
conditions describe only physical coefficient storage and finite resource bounds. -/
theorem run (P : Config) (hP : P.Valid) (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18ConcreteAutoScan20261002.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hbox : childBox n d<B) :
    ∃ τ pc, Run B (program P cn n d) σ τ (cost F n d rows ρ) ∧
      pc∈childCands n d ∧
      Loaded F canonical names.q cn (collDeg n d) (child n d rows).1 τ ∧
      Slots F canonical names.q.WS (Problem18ConcreteAutoPack20261002.pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨j,pc,hsel⟩ := Problem18ConcreteAutoChild20261002.select_exists n d rows
  have hfind : (childCands n d).find?
      (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1)=some pc := by
    rw [← Problem18FirstMappedScan20261002.select_find _ 0,hsel]
    rfl
  have hpc := List.mem_of_find?_eq_some hfind
  obtain ⟨k,hjk,hk⟩ := Problem18FirstMappedScan20261002.select_index _ 0 _ j pc hsel
  have hjk' : j=k := by omega
  subst k
  have hj : j<(childCands n d).length := List.getElem?_eq_some_iff.mp hk |>.1
  obtain ⟨ξ,hr₁,hξ,houtξ,hselout⟩ :=
    Problem18ConcreteAutoScan20261002.run P hP F n d B rows ρ σ href hready
  have hindex : ξ.vars Problem18ConcreteAutoScan20261002.index=j := by
    exact (show ξ.vars Problem18ConcreteAutoScan20261002.flag=1 ∧ ξ.vars Problem18ConcreteAutoScan20261002.index=j from by simpa only [hsel] using hselout).2
  obtain ⟨υ,hr₂,hpoint,hrows,hin,hout⟩ :=
    Problem18ConcreteAutoRestore20261002.extract_run P hP F n d B rows ρ ξ
      href hξ pc hpc hfind
  obtain ⟨τ,hrPack,hload,hslots,hzero,hiPack,hoPack⟩ :=
    Problem18ConcreteAutoPack20261002.run cn hcn F n d B
      (flatData (rowData n d rows)) pc hpc υ hpoint hbox
  have hbranch : Run B (branch P cn pc) ξ τ (extractCost F n d rows ρ pc) := by
    exact hr₂.seq hrPack
  have hget : ((childCands n d).map
      (branch P cn))[j]?=
      some (branch P cn pc) := by
    simp only [List.getElem?_map,hk,Option.map_some]
  have he : (Expr.var Problem18ConcreteAutoScan20261002.index).evalB B ξ=some (0+j) := by
    calc
      _ = some (ξ.vars Problem18ConcreteAutoScan20261002.index) :=
        evalB_var (by rw [hindex]; exact hj.trans href.candidates_word)
      _ = some (0+j) := by rw [hindex,Nat.zero_add]
  have hr₃ := Problem18ConcreteStaticDispatch20261002.run B _ 0 j _ _ ξ τ _ he
    (by simpa only [List.length_map,Nat.zero_add] using href.candidates_word) hget hbranch
  have hbound : extractCost F n d rows ρ pc ≤
      Problem18ConcreteFixedStaticBounds20261002.maxList
        ((childCands n d).map (extractCost F n d rows ρ)) :=
    Problem18ConcreteFixedStaticBounds20261002.le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  refine ⟨τ,pc,?_,hpc,?_,hslots,hzero,hiPack.trans (hin.trans hξ.input |>.trans hready.input.symm),?_⟩
  · apply (hr₁.seq hr₃).mono
    simp only [Expr.size,List.length_map,cost]
    change _ ≤ _ at hbound ⊢
    unfold extractCost at hbound ⊢
    omega
  · rw [hrows]; exact hload
  · exact hoPack.trans (hout.trans houtξ)

end
end Mathproof.Problem18ConcreteAutoRawChild20261002
end

-- Module 1129/1686: Mathproof.Meta.Problem18ConcreteAutoChildCost20261002
section
/-! Implementation-derived cost of coefficient evaluation and child extraction.
All coefficients below depend only on the generated finite format. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18ConcreteAutoChildCost20261002
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCopy20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteClauseDecision20261002
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18FiniteParameterDecision20261001 Problem18MacaulayAlgorithm20260930
open Problem18ConcreteCollisionChildProgram20261002
open Problem18ConcreteFixedStaticBounds20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def bridgeCoefficient {c m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c+m)) Int) (D : Nat) : Nat :=
  Problem18ConcreteClausePolynomial20261002.coefficient cl D+
    100*((sysExprs cl).length+(m+1))*
      Problem18ClaudeIMPMacaulay20261001.lenD (m+1) (frobeniusDegree (m+1) (clauseDeg cl))+100

theorem point_copy_cost (F : FieldPresentation K) (n d R src : Nat) :
    Problem18ConcretePointInputLoader20261002.cost F n d R src ≤
      macroBudget F*(100*Problem18ConcretePointInputLoader20261002.words n d R+100) := by
  have h1 := (concrete_costBound F).one
  have hp := (concrete_costBound F).point
  have hs : 4+copyStep (fieldMacros F)
      (.lit (Problem18ConcretePointInputLoader20261002.destination n d R)) (.lit src) ≤
      100*macroBudget F := by
    simp only [copyStep,Expr.size]
    omega
  have hm := Nat.mul_le_mul_right (Problem18ConcretePointInputLoader20261002.words n d R) hs
  unfold Problem18ConcretePointInputLoader20261002.cost copyCost
  nlinarith

theorem bridge_cost (F : FieldPresentation K) {c m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c+m)) Int) (D : Nat) :
    Problem18ConcreteClausePointBridge20261002.cost F cl D ≤
      macroBudget F*bridgeCoefficient cl D*((Fintype.card K).size+1) := by
  have hc := Problem18ConcreteClausePolynomial20261002.cost_bound F cl D
  have hp := point_copy_cost F (m+1) (frobeniusDegree (m+1) (clauseDeg cl))
    ((sysExprs cl).length+(m+1))
    (Problem18ConcreteSolverLayout20261002.system (m+1) (clauseDeg cl)
      (sysExprs cl).length (Problem18ConcreteClauseDecision20261002.reserve cl D))
  have hscale := Nat.le_mul_of_pos_right
    (macroBudget F*(100*Problem18ConcretePointInputLoader20261002.words
      (m+1) (frobeniusDegree (m+1) (clauseDeg cl)) ((sysExprs cl).length+(m+1))+100))
    (show 0<(Fintype.card K).size+1 by omega)
  unfold Problem18ConcreteClausePointBridge20261002.cost
    Problem18ConcreteDecisionPointBridge20261002.cost
  unfold Problem18ConcreteClauseDecision20261002.cost at hc
  unfold bridgeCoefficient
  unfold Problem18ConcretePointInputLoader20261002.words at hp hscale
  nlinarith

def pointRows {n d : Nat} (pc : Cand n d) : Nat :=
  (sysExprs pc.2).length+parameterCount pc

def coefficient {n d : Nat} (pc : Cand n d) : Nat :=
  bridgeCoefficient pc.2 (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)+
    Problem18ConcretePointLoop20261002.coefficient (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
      (pointRows pc)

theorem extraction_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d) :
    Problem18ConcreteAutoCollision20261002.cost F n d rows pc ≤
      macroBudget F*coefficient pc*((Fintype.card K).size+1) := by
  have hb := bridge_cost F pc.2 (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)
  have hlen : (pointSystem n d (flatData (rowData n d rows)) pc).length=pointRows pc := by
    simp [pointSystem,pointRows,frobeniusSystem,coordinateSteps,clauseRows,parameterCount]
  have hscale := Nat.le_mul_of_pos_right
    (macroBudget F*Problem18ConcretePointLoop20261002.coefficient (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
      (pointRows pc))
    (show 0<(Fintype.card K).size+1 by omega)
  unfold Problem18ConcreteAutoCollision20261002.cost polynomialCost
  rw [hlen]
  unfold coefficient
  nlinarith

end
end Mathproof.Problem18ConcreteAutoChildCost20261002
end

-- Module 1130/1686: Mathproof.Meta.Problem18ConcreteAutoChildTotalCost20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18ConcreteAutoChildTotalCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18CollisionChild20261001 Problem18MacaulayAlgorithm20260930
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ConcreteAutoChildCost20261002 Problem18ConcreteFixedStaticBounds20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def budget (F : FieldPresentation K) (ρ : Env) : Nat :=
  (ρ.arrs canonical.mem).length+1+macroBudget F*((Fintype.card K).size+1)

def scanCoefficient {n d : Nat} (pc : Cand n d) : Nat :=
  28+Problem18ConcreteClausePolynomial20261002.coefficient pc.2
    (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)

def totalCoefficient (n d : Nat) : Nat :=
  (Problem18FirstMappedScan20261002.cost scanCoefficient (childCands n d))+
    4*(childCands n d).length+maxList ((childCands n d).map fun pc => 28+coefficient pc)

theorem budget_pos (F : FieldPresentation K) (ρ : Env) : 1≤budget F ρ := by
  unfold budget; omega

theorem scan_candidate_cost (F : FieldPresentation K) (ρ : Env)
    {n d : Nat} (pc : Cand n d) :
    Problem18ConcreteAutoScan20261002.candidateCost F ρ pc ≤
      scanCoefficient pc*budget F ρ := by
  have hc := Problem18ConcreteClausePolynomial20261002.cost_bound F pc.2
    (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)
  have hm : (ρ.arrs canonical.mem).length+1 ≤ budget F ρ := by unfold budget; omega
  have hs : macroBudget F*((Fintype.card K).size+1) ≤ budget F ρ := by unfold budget; omega
  have hs' := Nat.mul_le_mul_left
    (Problem18ConcreteClausePolynomial20261002.coefficient pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2)) hs
  unfold Problem18ConcreteAutoScan20261002.candidateCost scanCoefficient
  nlinarith

theorem extraction_with_restore_cost (F : FieldPresentation K) (ρ : Env)
    (n d : Nat) (rows : List (DenseInput n d K)) (pc : Cand n d) :
    Problem18ConcreteAutoChild20261002.extractCost F n d rows ρ pc ≤
      (28+coefficient pc)*budget F ρ := by
  have hc := extraction_cost F n d rows pc
  have hm : (ρ.arrs canonical.mem).length+1 ≤ budget F ρ := by unfold budget; omega
  have hs : macroBudget F*((Fintype.card K).size+1) ≤ budget F ρ := by unfold budget; omega
  have hs' := Nat.mul_le_mul_left (coefficient pc) hs
  unfold Problem18ConcreteAutoChild20261002.extractCost Problem18ConcreteAutoRestore20261002.cost
  nlinarith

theorem scan_cost_le {α : Type} (f g : α → Nat) (H : Nat) (hH : 1≤H)
    (as : List α) (h : ∀a∈as,f a≤g a*H) :
    Problem18FirstMappedScan20261002.cost f as ≤
      Problem18FirstMappedScan20261002.cost g as*H := by
  induction as with
  | nil => simp only [Problem18FirstMappedScan20261002.cost]; omega
  | cons a as ih =>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    simp only [Problem18FirstMappedScan20261002.cost]
    nlinarith

theorem max_cost_le {α : Type} (f g : α → Nat) (H : Nat)
    (as : List α) (h : ∀a∈as,f a≤g a*H) :
    maxList (as.map f) ≤ maxList (as.map g)*H := by
  induction as with
  | nil => simp [maxList]
  | cons a as ih =>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons,maxList]
    apply max_le
    · exact ha.trans (Nat.mul_le_mul_right H (Nat.le_max_left _ _))
    · exact ht.trans (Nat.mul_le_mul_right H (Nat.le_max_right _ _))

/-- The whole child program has one format-only coefficient. Its field-size
factor is bit length, never cardinality; memory copying is charged explicitly. -/
theorem total_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) :
    Problem18ConcreteAutoChild20261002.cost F n d rows ρ ≤
      totalCoefficient n d*budget F ρ := by
  have hH := budget_pos F ρ
  have hs := scan_cost_le (Problem18ConcreteAutoScan20261002.candidateCost F ρ)
    scanCoefficient (budget F ρ) hH (childCands n d)
    (fun pc _=>scan_candidate_cost F ρ pc)
  have he := max_cost_le (Problem18ConcreteAutoChild20261002.extractCost F n d rows ρ)
    (fun pc=>28+coefficient pc) (budget F ρ) (childCands n d)
    (fun pc _=>extraction_with_restore_cost F ρ n d rows pc)
  unfold Problem18ConcreteAutoChild20261002.cost totalCoefficient
  unfold Problem18ConcreteAutoScan20261002.cost at *
  nlinarith

end
end Mathproof.Problem18ConcreteAutoChildTotalCost20261002
end

-- Module 1131/1686: Mathproof.Meta.Problem18ConcreteAutoRawCost20261002
section
/-! Uniform operational cost for selection, extraction and raw-row packing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Mathproof.Problem18ConcreteAutoRawCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18CollisionChild20261001 Problem18ConcreteAutoChildCost20261002
open Problem18IMPConcreteEliminationBounds20261001 Problem18ConcreteAutoChildTotalCost20261002
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCopy20261001
open Problem18ConcreteFixedStaticBounds20261002 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ClaudeIMPSlots20261001 Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def packCoefficient {n d : Nat} (pc : Cand n d) : Nat := 100*(pc.1.1*childBox n d+1)

theorem pack_cost (F : FieldPresentation K) {n d : Nat} (pc : Cand n d) :
    Problem18ConcreteAutoPack20261002.cost F pc ≤ packCoefficient pc*macroBudget F := by
  have h1 := (concrete_costBound F).one
  have hp := (concrete_costBound F).point
  unfold Problem18ConcreteAutoPack20261002.cost
  split
  · rename_i hk; simp only [packCoefficient,hk,Nat.zero_mul,Nat.zero_add,Nat.mul_one]; omega
  · have hs : 37+(fieldMacros F).costPoint≤100*macroBudget F := by omega
    have hm:=Nat.mul_le_mul_right (pc.1.1*childBox n d) hs
    unfold Problem18ConcreteChildStatePacking20261002.cost copyCost copyStep
      Problem18ConcreteChildStatePacking20261002.words packCoefficient
    simp only [Expr.size]
    nlinarith

def totalCoefficient (n d : Nat) : Nat :=
  Problem18FirstMappedScan20261002.cost scanCoefficient (childCands n d)+
    4*(childCands n d).length+
    maxList ((childCands n d).map fun pc=>28+coefficient pc+packCoefficient pc)

theorem branch_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) (pc : Cand n d) :
    Problem18ConcreteAutoRawChild20261002.extractCost F n d rows ρ pc ≤
      (28+coefficient pc+packCoefficient pc)*budget F ρ := by
  have he := extraction_with_restore_cost F ρ n d rows pc
  have hp := pack_cost F pc
  have hscale : macroBudget F≤budget F ρ := by
    have hs := Nat.le_mul_of_pos_right (macroBudget F) (show 0<(Fintype.card K).size+1 by omega)
    unfold budget; omega
  have hb := Nat.mul_le_mul_left (packCoefficient pc) hscale
  unfold Problem18ConcreteAutoRawChild20261002.extractCost
  unfold Problem18ConcreteAutoChild20261002.extractCost at he
  nlinarith

theorem total_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) :
    Problem18ConcreteAutoRawChild20261002.cost F n d rows ρ ≤
      totalCoefficient n d*budget F ρ := by
  have hH := budget_pos F ρ
  have hs := scan_cost_le (Problem18ConcreteAutoScan20261002.candidateCost F ρ)
    scanCoefficient (budget F ρ) hH (childCands n d)
    (fun pc _=>scan_candidate_cost F ρ pc)
  have he := max_cost_le (Problem18ConcreteAutoRawChild20261002.extractCost F n d rows ρ)
    (fun pc=>28+coefficient pc+packCoefficient pc) (budget F ρ) (childCands n d)
    (fun pc _=>branch_cost F n d rows ρ pc)
  unfold Problem18ConcreteAutoRawChild20261002.cost totalCoefficient
  unfold Problem18ConcreteAutoScan20261002.cost at *
  nlinarith

theorem run_bounded
    (P : Problem18ConcreteFixedLevelRoutine20261002.Config) (hP : P.Valid)
    (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat) (rows : List (DenseInput n d K))
    (ρ σ : Env)
    (href : Problem18ConcreteAutoScan20261002.Reference P F n d B rows ρ)
    (hready : Problem18ConcreteClauseBatch20261002.Ready F B ρ
      P.memoryBank P.layoutBank P.count σ) (hbox : childBox n d<B) :
    ∃ τ pc, Run B (Problem18ConcreteAutoRawChild20261002.program P cn n d) σ τ
        (totalCoefficient n d*budget F ρ) ∧ pc∈childCands n d ∧
      Loaded F canonical names.q cn (collDeg n d) (child n d rows).1 τ ∧
      Slots F canonical names.q.WS (Problem18ConcreteAutoPack20261002.pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,pc,hr,hpc,hload,hslots,hzero,hin,hout⟩ :=
    Problem18ConcreteAutoRawChild20261002.run P hP cn hcn F n d B rows ρ σ href hready hbox
  exact ⟨τ,pc,hr.mono (total_cost F n d rows ρ),hpc,hload,hslots,hzero,hin,hout⟩

end
end Mathproof.Problem18ConcreteAutoRawCost20261002
end

-- Module 1132/1686: Mathproof.Meta.Problem18ConcreteAutoChildBanks20261002
section
/-! The complete child step preserves every caller-owned bank. This is the frame
needed to restore a larger global workspace after extracting and staging rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18ConcreteAutoChildBanks20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18AllFormatRoot20260930
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCompress20261001
open Problem18ConcreteFixedLevelRoutine20261002 Problem18CollisionChild20261001
open Problem18ConcreteSolverNames20261002 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18CollisionLocus20261001
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteClauseBatch20261002
noncomputable section

@[simp] theorem scope_bridge {c m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c+m)) Int) (D Q : Nat) :
    Scoped canonical (Problem18ConcreteClausePointBridge20261002.program cl D Q) := by
  simp [Problem18ConcreteClausePointBridge20261002.program,
    Problem18ConcreteDecisionPointBridge20261002.program,
    Problem18ConcretePointInputLoader20261002.program,field_scoped]

@[simp] theorem scope_point_step (n d R : Nat) (i : Fin n) :
    Scoped canonical (Problem18ConcretePointStep20261002.program n d R i) := by
  simp [Problem18ConcretePointStep20261002.program,Problem18ConcretePointStep20261002.setup,
    Problem18ConcreteSolverCoordinateValue20261002.program]
  exact (field_scoped _).copy

@[simp] theorem scope_point_loop (n d R k : Nat) :
    Scoped canonical (Problem18ConcretePointLoop20261002.program n d R k) := by
  induction k with
  | zero => simp [Problem18ConcretePointLoop20261002.program]
  | succ k ih =>
    simp only [Problem18ConcretePointLoop20261002.program]
    split <;> simp [ih]

@[simp] theorem scope_extract {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18ConcreteAutoCollision20261002.program pc) := by
  simp [Problem18ConcreteAutoCollision20261002.program,
    Problem18CFirstChildAssembly20261002.extractCandidate]

@[simp] theorem scope_restore (P : Config) :
    Scoped canonical (Problem18ConcreteAutoRestore20261002.program P) := by
  simp [Problem18ConcreteAutoRestore20261002.program,
    Problem18CFirstChildAssembly20261002.restoreReference,
    Problem18ConcreteLayoutBank20261002.program,
    Problem18ConcreteArrayCopy20261002.program,Problem18ConcreteArrayCopy20261002.body]

@[simp] theorem scope_candidate (P : Config) {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18ConcreteAutoScan20261002.candidate P pc) := by
  simp [Problem18ConcreteAutoScan20261002.candidate,
    Problem18ConcretePreparedClause20261002.program,
    Problem18ConcreteClauseSandbox20261002.program,Problem18ConcreteLayoutBank20261002.program,
    Problem18ConcreteArrayCopy20261002.program,Problem18ConcreteArrayCopy20261002.body]

theorem scope_scan {α : Type} (test : α → Com) (flag index : String)
    (as : List α) (ht : ∀a∈as,Scoped canonical (test a)) (i : Nat) :
    Scoped canonical (Problem18FirstMappedScan20261002.program test flag index i as) := by
  induction as generalizing i with
  | nil => simp [Problem18FirstMappedScan20261002.program]
  | cons a as ih =>
    simp only [Problem18FirstMappedScan20261002.program,scope_seq,scope_ite,scope_assign,true_and]
    exact ⟨ht a List.mem_cons_self,ih (fun x hx=>ht x (List.mem_cons_of_mem a hx)) (i+1)⟩

theorem scope_dispatch (cs : List Com) (hc : ∀c∈cs,Scoped canonical c) (i : Nat) (e : Expr) :
    Scoped canonical (Problem18CFirstChildAssembly20261002.dispatch cs i e) := by
  induction cs generalizing i with
  | nil => simp [Problem18CFirstChildAssembly20261002.dispatch]
  | cons c cs ih =>
    simp only [Problem18CFirstChildAssembly20261002.dispatch,scope_ite]
    exact ⟨hc c List.mem_cons_self,ih (fun x hx=>hc x (List.mem_cons_of_mem c hx)) (i+1)⟩

@[simp] theorem scope_pack (cn : CNames) {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18ConcreteAutoPack20261002.program cn pc) := by
  unfold Problem18ConcreteAutoPack20261002.program
  split <;> simp [Problem18ConcreteAutoPack20261002.emptyProgram,
    Problem18ConcreteChildStatePacking20261002.program,field_scoped]

@[simp] theorem scope_branch (P : Config) (cn : CNames) {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18ConcreteAutoRawChild20261002.branch P cn pc) := by
  simp [Problem18ConcreteAutoRawChild20261002.branch,Problem18ConcreteAutoRestore20261002.extract]

@[simp] theorem scope_program (P : Config) (cn : CNames) (n d : Nat) :
    Scoped canonical (Problem18ConcreteAutoRawChild20261002.program P cn n d) := by
  rw [Problem18ConcreteAutoRawChild20261002.program,scope_seq]
  constructor
  · exact scope_scan _ _ _ _ (fun pc _=>scope_candidate P pc) 0
  · apply scope_dispatch
    intro c hc
    obtain ⟨pc,_,rfl⟩ := List.mem_map.mp hc
    exact scope_branch P cn pc

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

end
end Mathproof.Problem18ConcreteAutoChildBanks20261002
end

-- Module 1133/1686: Mathproof.Meta.Problem18RecursiveCoefficientRebuild20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18RecursiveCoefficientRebuild20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPChosenPrefix20261002
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18PolynomialCompression20261001 Problem18FixedComponentTest20261001
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
open Problem18ConcreteFixedDataLoader20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (n d : Nat) : Com :=
  .seq (compressCom (fieldMacros F) names.q cn)
    (Problem18ConcreteFixedDataLoader20261002.program F n d)

/-- Compression and square coefficient reconstruction from actual raw rows.
The global slot extent is preserved, and all separate caller banks are framed. -/
theorem run (F : FieldPresentation K) (n d S B : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (hL : Loaded F canonical names.q cn d rows σ)
    (hS : Slots F canonical names.q.WS S B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hR : rows.length < B) (hN : boxSize n d < B)
    (hraw : inStart (boxSize n d) rows.length ≤ S)
    (hcomp : inStart (boxSize n d) (boxSize n d) ≤ S)
    (hsquare : 5+boxSize n d*boxSize n d ≤ S) :
    ∃ τ c, c ≤ boxSize n d ∧
      Run B (program F n d) σ τ
        (compressCost (fieldMacros F) names.q cn (boxSize n d) rows.length+
          Problem18ConcreteFixedDataLoader20261002.cost F n d c) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀ i : Fin (boxSize n d*boxSize n d),
        val F canonical names.q.WS τ (5+i.val)=flatData (rowData n d rows) i) ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr1,hS1,hc1,hcomp1,hframe1,hvars1,ha1,hi1,ho1⟩ :=
    compress_of_loaded (fieldMacros F) names.q cn d rows hL
      ⟨hS,hz,names_valid.q,cn_valid,by rw [hL.2.1]; exact hR,by rw [hL.1,hL.2.1]; exact hraw⟩
  have hc : ξ.vars cn.cc ≤ boxSize n d := by rw [hc1]; exact compress_length rows
  have hNc : ξ.vars names.q.N=boxSize n d := by
    rw [hvars1 names.q.N (by decide) (by decide)]; exact hL.1
  have hzc : val F canonical names.q.WS ξ 0=0 := by
    rw [hframe1 0 (by omega) (Or.inl rfl)]; exact hz
  have hfitc : inStart (boxSize n d) (ξ.vars cn.cc) ≤ S := by
    have hh:=Nat.mul_le_mul_right (boxSize n d) hc
    unfold inStart at *
    omega
  obtain ⟨τ,hr2,hS2,_,hdata,hzero,hi2,ho2⟩ :=
    Problem18RecursiveFixedData20261002.run_from_compressed F n d B S rows ξ
      hS1 hzc hNc hcomp1 hc hfitc hsquare hN
  have hscope : Scoped canonical (Problem18ConcreteFixedDataLoader20261002.program F n d) := by
    simp [Problem18ConcreteFixedDataLoader20261002.program,setupFill,setupGather,
      Problem18ClaudeIMPBankLoad20261001.fillCom,
      Problem18ClaudeIMPBankLoad20261001.fillBody,
      Problem18ClaudeIMPChosenPrefix20261002.chosenCom,
      Problem18ClaudeIMPChosenPrefix20261002.chosenBody,field_scoped]
  refine ⟨τ,ξ.vars cn.cc,hc,hr1.seq hr2,hS2,hdata,hzero,?_,hi2.trans hi1,ho2.trans ho1⟩
  intro a hm hs
  exact (caller_array_preserved hscope hr2 a hm hs).trans (ha1 a hm hs)
end
end Mathproof.Problem18RecursiveCoefficientRebuild20261002
end

-- Module 1134/1686: Mathproof.Meta.Problem18RecursiveSnapshot20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RecursiveSnapshot20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteArrayBank20261002 Problem18ConcreteRawBankInitializer20261002
open Problem18ConcreteSlotTransport20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (P : Config) : Com :=
  .seq (Problem18ConcreteArrayCopy20261002.program canonical.mem P.memoryBank P.idx P.count)
    (saveLayoutProgram P.layoutBank P.count)

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (S B : Nat)
    (σ : Env) (hS : Slots F canonical names.q.WS S B σ)
    (hc : σ.vars P.count=(σ.arrs canonical.mem).length)
    (hbank : (σ.arrs P.memoryBank).length=(σ.arrs canonical.mem).length)
    (hlayout : (σ.arrs P.layoutBank).length=7)
    (hwords : ∀ k (hk : k < (σ.arrs canonical.mem).length), (σ.arrs canonical.mem)[k] < B)
    (himage : ∀ v ∈ image P.count σ, v < B) (hseven : 7 < B)
    (hapart : P.memoryBank ≠ P.layoutBank) :
    ∃ τ, Run B (program P) σ τ (12*(σ.arrs canonical.mem).length+27) ∧
      Slots F canonical names.q.WS S B τ ∧
      Ready F B σ P.memoryBank P.layoutBank P.count τ ∧
      τ.arrs canonical.mem=σ.arrs canonical.mem ∧
      (∀ a, a ≠ P.memoryBank → a ≠ P.layoutBank → τ.arrs a=σ.arrs a) ∧
      (∀ x, x ≠ P.idx → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr1,hmem,ha,hv,hi,ho⟩ := copy_all canonical.mem P.memoryBank P.idx P.count
    hP.memory_name.symm hP.idx_count B σ hS.base.memory_word hc hbank hwords
  have himageξ : image P.count ξ=image P.count σ := by
    unfold image
    have hh (x : String) (hx : x ∈ protectedNames P.count) := hv x (hP.idx_protected x hx).symm
    rw [hh canonical.e (by simp [protectedNames]),hh canonical.p (by simp [protectedNames]),
      hh canonical.modBase (by simp [protectedNames]),hh canonical.exp (by simp [protectedNames]),
      hh names.q.WS (by simp [protectedNames]),hh names.qr (by simp [protectedNames]),
      hh P.count (by simp [protectedNames])]
  obtain ⟨hr2,hl2,ha2,hv2,hi2,ho2⟩ := saveLayout_run P.layoutBank P.count B ξ
    (by rw [ha P.layoutBank hapart.symm]; exact hlayout)
    (by rw [himageξ]; exact himage) hseven
  let τ:=savedLayout P.layoutBank P.count ξ
  have hmemτ : τ.arrs canonical.mem=σ.arrs canonical.mem :=
    (ha2 _ hP.layout_name.symm).trans (ha _ hP.memory_name.symm)
  have hsτ : Slots F canonical names.q.WS S B τ := by
    apply Slots.transport hS
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · exact hmemτ
    · exact (ha2 _ hP.layout_scratch.symm).trans (ha _ hP.memory_scratch.symm)
  refine ⟨τ,?_,hsτ,?_,hmemτ,?_,?_,hi2.trans hi,ho2.trans ho⟩
  · apply (hr1.seq hr2).mono; omega
  · exact ⟨hsτ.base,(ha2 _ hapart).trans hmem,hl2.trans himageξ,
      congrArg List.length hmemτ,hi2.trans hi⟩
  · intro a hm hl; exact (ha2 a hl).trans (ha a hm)
  · intro x hx; rw [show τ.vars=ξ.vars from hv2]; exact hv x hx
end
end Mathproof.Problem18RecursiveSnapshot20261002
end

-- Module 1135/1686: Mathproof.Meta.Problem18RecursiveCapture20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RecursiveCapture20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteSlotTransport20261002 Problem18RecursiveMemoryWords20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (P : Config) (capacity : String) : Com :=
  .seq (.assign P.count (.get capacity (.lit 6)))
    (.seq (.assign names.qr (.get capacity (.lit 5))) (Problem18RecursiveSnapshot20261002.program P))
def prepared (P : Config) (M Q : Nat) (σ : Env) : Env :=
  (σ.setVar P.count M).setVar names.qr Q

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (S B M Q : Nat)
    (capacity : String) (σ : Env) (hS : Slots F canonical names.q.WS S B σ)
    (hM : (σ.arrs canonical.mem).length=M) (hcap : (σ.arrs capacity)[6]?=some M)
    (hcard : (σ.arrs capacity)[5]?=some Q) (hQ : Q < B)
    (hbank : (σ.arrs P.memoryBank).length=M) (hlayout : (σ.arrs P.layoutBank).length=7)
    (hwords : Words B canonical.mem σ) (hseven : 7 < B)
    (hapart : P.memoryBank ≠ P.layoutBank) (hcount : P.count ∉ regNames canonical) :
    ∃ τ, Run B (program P capacity) σ τ (12*M+33) ∧
      Slots F canonical names.q.WS S B (prepared P M Q σ) ∧
      Slots F canonical names.q.WS S B τ ∧
      Ready F B (prepared P M Q σ) P.memoryBank P.layoutBank P.count τ ∧
      τ.arrs canonical.mem=σ.arrs canonical.mem ∧
      (∀ a, a ≠ P.memoryBank → a ≠ P.layoutBank → τ.arrs a=σ.arrs a) ∧
      (∀ x, x ≠ P.idx → x ≠ P.count → x ≠ names.qr → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hMB : M < B := by rw [← hM]; exact hS.base.memory_word
  let ξ:=σ.setVar P.count M
  let η:=prepared P M Q σ
  have hcw : P.count ≠ names.q.WS := by
    intro h; exact hP.count_fresh (by rw [h]; simp [fixedTargets])
  have hcq : P.count ≠ names.qr := by
    intro h; exact hP.count_fresh (by rw [h]; simp [fixedTargets])
  have hsη : Slots F canonical names.q.WS S B η :=
    (hS.setVar F canonical hcount hcw M).setVar F canonical (by decide) (by decide) Q
  have hr1 : Run B (.assign P.count (.get capacity (.lit 6))) σ ξ 3 :=
    Run.assign (evalB_get (evalB_lit (by omega)) hcap hMB)
  have hr2 : Run B (.assign names.qr (.get capacity (.lit 5))) ξ η 3 :=
    Run.assign (evalB_get (evalB_lit (by omega)) hcard hQ)
  have hcη : η.vars P.count=(η.arrs canonical.mem).length := by
    simp [η,prepared,hcq,hM]
  have hqη : η.vars names.qr=Q := by simp [η,prepared]
  have himage : ∀ v ∈ image P.count η, v < B := by
    intro v hv
    simp only [image,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hsη.base.degree]; exact e_lt F canonical hsη.base
    · rw [hsη.base.prime]; have := hsη.base.arithmetic_word; nlinarith
    · have := hsη.base.modulus_fit; have := hsη.base.memory_word; omega
    · exact hsη.base.exp_word
    · have := hsη.fit; have := hsη.base.memory_word; omega
    · exact hQ
    · rw [hcη]; exact hsη.base.memory_word
  obtain ⟨τ,hr3,hsτ,hrdy,hmτ,ha,hv,hi,ho⟩ :=
    Problem18RecursiveSnapshot20261002.run P hP F S B η hsη hcη
      (by simpa [η,prepared,hM] using hbank) hlayout
      (fun k hk => hwords _ (List.getElem_mem hk)) himage hseven hapart
  refine ⟨τ,?_,hsη,hsτ,hrdy,hmτ,ha,?_,hi,ho⟩
  · apply (hr1.seq (hr2.seq hr3)).mono
    simp only [η,prepared,arrs_setVar,hM]; omega
  · intro x hi hc hq
    rw [hv x hi]
    simp [η,prepared,hc,hq]
end
end Mathproof.Problem18RecursiveCapture20261002
end

-- Module 1136/1686: Mathproof.Meta.Problem18ConcreteDescendantBudget20261002
section
/-! A finite allocation envelope covering all collision descendants. The level
index is used here: every descent inherits a proved smaller resource envelope.
This is the numerical part of allocation, not a claim that memory is initialized. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConcreteDescendantBudget20261002
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18ConcreteFixedStaticBounds20261002
open Problem18FixedComponentTest20261001 Problem18ComponentParameters20261001
open Problem18QuantifiedFormulaElimination20261001 Problem18QuantifierElimination20261001
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParametersGeom20261001
noncomputable section

def childSlots (n d : Nat) : Nat :=
  maxList ((childCands n d).map fun pc =>
    Problem18ConcreteClauseDecision20261002.size pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2))

def childWords (n d : Nat) : Nat :=
  max (childCands n d).length (maxList ((childCands n d).map fun pc =>
    Problem18ConcreteClauseAutoPoint20261002.wordNeed pc.2))

def fixedSlots (n d : Nat) : Nat :=
  maxList ((patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).map fun cl =>
      Problem18ConcreteClauseDecision20261002.size cl (requiredDepth n d))

/-- Coefficient reference and child solver allocation, all independent of q. -/
def localSlots (n d : Nat) : Nat := max (childSlots n d) (fixedSlots n d)
def localWords (n d : Nat) : Nat := max (childWords n d) (requiredWord n d)

/-- Maximum over a finite chain of static descendant degrees. -/
def envelope (need : Nat → Nat → Nat) (n : Nat) : Nat → Nat → Nat
  | 0,d => need n d
  | l+1,d => max (need n d) (envelope need n l (collDeg n d))

theorem local_le_envelope (need : Nat → Nat → Nat) (n l d : Nat) :
    need n d ≤ envelope need n l d := by
  cases l with
  | zero => rfl
  | succ l => exact Nat.le_max_left _ _

theorem child_le_envelope (need : Nat → Nat → Nat) (n l d : Nat) :
    envelope need n l (collDeg n d) ≤ envelope need n (l+1) d :=
  Nat.le_max_right _ _

/-- One allocation bound descends without any monotonicity assumption on degree
or on the sizes of generated formulas. -/
theorem descend (need : Nat → Nat → Nat) (n l d S : Nat)
    (h : envelope need n (l+1) d ≤ S) :
    envelope need n l (collDeg n d) ≤ S :=
  (child_le_envelope need n l d).trans h

theorem candidate_slots (n l d : Nat) (pc : Cand n d) (hpc : pc∈childCands n d) :
    Problem18ConcreteClauseDecision20261002.size pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2) ≤ envelope localSlots n l d := by
  have h : Problem18ConcreteClauseDecision20261002.size pc.2
      (Problem18ConcreteClauseAutoPoint20261002.depth pc.2) ≤ childSlots n d :=
    le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  exact (h.trans (Nat.le_max_left _ _)).trans (local_le_envelope localSlots n l d)

theorem candidate_words (n l d : Nat) (pc : Cand n d) (hpc : pc∈childCands n d) :
    Problem18ConcreteClauseAutoPoint20261002.wordNeed pc.2 ≤ envelope localWords n l d := by
  have h : Problem18ConcreteClauseAutoPoint20261002.wordNeed pc.2 ≤
      maxList ((childCands n d).map fun pc =>
        Problem18ConcreteClauseAutoPoint20261002.wordNeed pc.2) :=
    le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  exact ((h.trans (Nat.le_max_right _ _)).trans (Nat.le_max_left _ _)).trans
    (local_le_envelope localWords n l d)

theorem candidate_count (n l d : Nat) :
    (childCands n d).length ≤ envelope localWords n l d :=
  ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans
    (local_le_envelope localWords n l d)

theorem fixed_slots (n l d : Nat)
    (pat : Σ k : Nat,Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat∈patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d*boxSize n d+pat.1*boxSize n (cpE n d))) Int)
    (hcl : cl∈clauses (qe (template n d pat))) :
    Problem18ConcreteClauseDecision20261002.size cl (requiredDepth n d) ≤
      envelope localSlots n l d := by
  have h : Problem18ConcreteClauseDecision20261002.size cl (requiredDepth n d) ≤
      fixedSlots n d := by
    apply le_maxList_of_mem
    exact List.mem_flatMap.mpr ⟨pat,hpat,List.mem_map.mpr ⟨cl,hcl,rfl⟩⟩
  exact (h.trans (Nat.le_max_right _ _)).trans (local_le_envelope localSlots n l d)

end
end Mathproof.Problem18ConcreteDescendantBudget20261002
end

-- Module 1137/1686: Mathproof.Meta.Problem18RecursiveBankRebuild20261002
section
/-! One complete physical rebuild: relocate raw rows into the global reserve,
save a raw image, compute the coefficient image, and save it separately.
The two images deliberately own separate layouts. No reference family or
execution oracle is an input to this reconstruction theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18RecursiveBankRebuild20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18ConcreteFixedStaticBounds20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18RecursiveMemoryWords20261002 Problem18RecursiveCapture20261002
open Problem18ConcreteDescendantBudget20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def config (n M : Nat) : Config :=
  Problem18ConcreteFixedNames20261002.config (requiredDepth n) (fun _ _ => M) (by intros; rfl)
def rawConfig (n M : Nat) : Config :=
  { config n M with memoryBank := "P34.recursive.raw.memory", layoutBank := "P34.recursive.raw.layout" }
theorem config_valid (n M : Nat) : (config n M).Valid :=
  Problem18ConcreteFixedNames20261002.config_valid _ _ _
theorem rawConfig_valid (n M : Nat) : (rawConfig n M).Valid :=
  { config_valid n M with
    memory_name := by dsimp only [rawConfig]; decide
    memory_scratch := by dsimp only [rawConfig]; decide
    layout_name := by dsimp only [rawConfig]; decide
    layout_scratch := by dsimp only [rawConfig]; decide }

def program (F : FieldPresentation K) (n d R M : Nat) : Com :=
  .seq (Problem18RecursiveRawRebuild20261002.program (config n M) n d R)
    (.seq (Problem18RecursiveCapture20261002.program (rawConfig n M) (config n M).layoutBank)
      (.seq (Problem18RecursiveCoefficientRebuild20261002.program F n d)
        (Problem18RecursiveCapture20261002.program (config n M) (config n M).layoutBank)))
def cost (F : FieldPresentation K) (n d R M c : Nat) : Nat :=
  Problem18RecursiveRawRebuild20261002.cost F.e M n d R+24*M+66+
    compressCost (fieldMacros F) names.q cn (boxSize n d) R+
    Problem18ConcreteFixedDataLoader20261002.cost F n d c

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

private theorem prepared_val_m1136 (F : FieldPresentation K) (n M Q : Nat) (σ : Env) (j : Nat) :
    val F canonical names.q.WS (prepared (config n M) M Q σ) j=val F canonical names.q.WS σ j := by
  unfold prepared
  rw [val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)),val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]
private theorem raw_prepared_val_m1136 (F : FieldPresentation K) (n M Q : Nat) (σ : Env) (j : Nat) :
    val F canonical names.q.WS (prepared (rawConfig n M) M Q σ) j=val F canonical names.q.WS σ j := by
  unfold prepared
  rw [val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)),val_setVar F canonical (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]

/-- Reconstruct both child banks, their own layouts and the entire global slot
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
    (hstage : (R*boxSize n d)*F.e ≤ (σ.arrs Problem18RecursiveRebase20261002.stageBank).length)
    (hrawMem : (σ.arrs (rawConfig n M).memoryBank).length=M)
    (hrawLayout : (σ.arrs (rawConfig n M).layoutBank).length=7)
    (hRB : R < B) (hNB : boxSize n d < B) :
    ∃ τ c, c ≤ boxSize n d ∧ Run B (program F n d R M) σ τ (cost F n d R M c) ∧
      BankPair F n d S B M Q rows τ ∧
      (τ.arrs canonical.mem).length=M ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨σ1,hr1,hL1,hS1,hz1,ha1,hw1,hi1,ho1⟩ :=
    Problem18RecursiveRawRebuild20261002.run (config n M) (config_valid n M) F S T B n d R rows ρ σ
      hR hload hglobal hlocal hzero hfit hlfit hwords (hc.trans hM.symm) hseven himage hready hstage
      (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) hRB hNB
  have hm1 : (σ1.arrs canonical.mem).length=M :=
    ((run_frame hr1).2.2.1 canonical.mem).trans (hready.memLength.trans hM)
  have hcap1 : σ1.arrs (config n M).layoutBank=image (config n M).count ρ :=
    (ha1 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))).trans hready.layout
  have hcapCell1 : (σ1.arrs (config n M).layoutBank)[6]?=some M := by simp [hcap1,image,hc]
  have hcardCell1 : (σ1.arrs (config n M).layoutBank)[5]?=some Q := by simp [hcap1,image,hQ]
  obtain ⟨σ2,hr2,hSr,hS2,hreadyR,hm2,ha2,hv2,hi2,ho2⟩ :=
    Problem18RecursiveCapture20261002.run (rawConfig n M) (rawConfig_valid n M) F S B M Q
      (config n M).layoutBank σ1 hS1 hm1 hcapCell1 hcardCell1 hQB
      (by rw [(run_frame hr1).2.2.1]; exact hrawMem)
      (by rw [(run_frame hr1).2.2.1]; exact hrawLayout) hw1 hseven (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))
  let ρr:=prepared (rawConfig n M) M Q σ1
  have hraw : RawImage F n d S B M Q rows ρr := by
    refine ⟨hSr,?_,?_,?_,hm1,?_,hw1⟩
    · refine ⟨?_,?_,?_⟩
      · simpa [ρr,prepared,rawConfig,config,Problem18ConcreteFixedNames20261002.config,names,cn] using hL1.1
      · simpa [ρr,prepared,rawConfig,config,Problem18ConcreteFixedNames20261002.config,names,cn] using hL1.2.1
      · intro t ht j
        rw [raw_prepared_val_m1136]
        exact hL1.2.2 t ht j
    · rw [raw_prepared_val_m1136]; exact hz1
    · simp [ρr,prepared,rawConfig,config,Problem18ConcreteFixedNames20261002.config,names]
    · simp [ρr,prepared]
  have hval2 (j : Nat) : val F canonical names.q.WS σ2 j=val F canonical names.q.WS σ1 j := by
    unfold val Problem18IMPFieldPresentation20261001.slice
    rw [hm2,hv2 names.q.WS (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]
  have hL2 : Loaded F canonical names.q cn d rows σ2 := by
    refine ⟨?_,?_,?_⟩
    · rw [hv2 names.q.N (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]; exact hL1.1
    · rw [hv2 cn.R (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]; exact hL1.2.1
    · intro t ht j; rw [hval2]; exact hL1.2.2 t ht j
  obtain ⟨σ3,c,hcN,hr3,hS3,hdata3,hz3,ha3,hi3,ho3⟩ :=
    Problem18RecursiveCoefficientRebuild20261002.run F n d S B rows σ2 hL2 hS2
      (by rw [hval2]; exact hz1) (by omega) hNB (by rw [hR]; exact hfit) hcomp hsquare
  have hm3 : (σ3.arrs canonical.mem).length=M :=
    ((run_frame hr3).2.2.1 canonical.mem).trans (((run_frame hr2).2.2.1 canonical.mem).trans hm1)
  have hcap3 : σ3.arrs (config n M).layoutBank=σ1.arrs (config n M).layoutBank :=
    (ha3 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))).trans (ha2 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)))
  have hw3 : Words B canonical.mem σ3 :=
    run_words hr3 canonical.mem (run_words hr2 canonical.mem hw1)
  obtain ⟨τ,hr4,hSc,hSτ,hreadyC,hm4,ha4,hv4,hi4,ho4⟩ :=
    Problem18RecursiveCapture20261002.run (config n M) (config_valid n M) F S B M Q
      (config n M).layoutBank σ3 hS3 hm3 (by rw [hcap3]; exact hcapCell1)
      (by rw [hcap3]; exact hcardCell1) hQB
      (by rw [(run_frame hr3).2.2.1,(run_frame hr2).2.2.1,(run_frame hr1).2.2.1,hready.memory]; exact hM)
      (by rw [hcap3,hcap1]; simp [image]) hw3 hseven (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))
  let ρc:=prepared (config n M) M Q σ3
  have hcoeff : CoefficientImage F n d S B M Q rows ρc := by
    refine ⟨hSc,?_,?_,?_,hm3,?_,hw3⟩
    · intro i; rw [prepared_val_m1136]; exact hdata3 i
    · rw [prepared_val_m1136]; exact hz3
    · simp [ρc,prepared,config,Problem18ConcreteFixedNames20261002.config,names]
    · simp [ρc,prepared]
  have hreadyRτ : Ready F B ρr (rawConfig n M).memoryBank (rawConfig n M).layoutBank (rawConfig n M).count τ := by
    refine ⟨hSτ.base,?_,?_,?_,?_⟩
    · rw [ha4 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)),ha3 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]; exact hreadyR.memory
    · rw [ha4 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)),ha3 _ (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide)) (by first | decide | (dsimp only [rawConfig,config,Problem18ConcreteFixedNames20261002.config]; decide))]; exact hreadyR.layout
    · exact ((run_frame hr4).2.2.1 canonical.mem).trans (((run_frame hr3).2.2.1 canonical.mem).trans hreadyR.memLength)
    · exact hi4.trans (hi3.trans hreadyR.input)
  refine ⟨τ,c,hcN,?_,⟨ρr,ρc,hraw,hcoeff,hreadyRτ,hreadyC⟩,
    ((run_frame hr4).2.2.1 canonical.mem).trans hm3,hi4.trans (hi3.trans (hi2.trans hi1)),
    ho4.trans (ho3.trans (ho2.trans ho1))⟩
  apply (hr1.seq (hr2.seq (hr3.seq hr4))).mono
  simp only [cost,hM,hR]
  omega
end
end Mathproof.Problem18RecursiveBankRebuild20261002
end

-- Module 1138/1686: Mathproof.Meta.Problem18RecursiveChildFootprint20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18RecursiveChildFootprint20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18ConcreteClauseBatch20261002
open Problem18ConcreteFixedLevelRoutine20261002
open Problem18ConcreteCollisionChildProgram20261002
open Problem18FiniteParameterDecision20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPLoaded20261001
open Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Problem18ConcreteAutoRawChild20261002 Problem18ClaudeIMPLoad20261001

theorem run (P : Config) (hP : P.Valid) (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18ConcreteAutoScan20261002.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hbox : childBox n d<B) :
    ∃ τ pc, Run B (program P cn n d) σ τ (cost F n d rows ρ) ∧
      pc∈childCands n d ∧
      Loaded F canonical names.q cn (collDeg n d) (child n d rows).1 τ ∧
      Slots F canonical names.q.WS (Problem18ConcreteAutoPack20261002.pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧
      ((child n d rows).1.length*childBox n d ≠ 0 →
        inStart (childBox n d) (child n d rows).1.length ≤ Problem18ConcreteAutoPack20261002.pointSize pc) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨j,pc,hsel⟩ := Problem18ConcreteAutoChild20261002.select_exists n d rows
  have hfind : (childCands n d).find?
      (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1)=some pc := by
    rw [← Problem18FirstMappedScan20261002.select_find _ 0,hsel]
    rfl
  have hpc := List.mem_of_find?_eq_some hfind
  obtain ⟨k,hjk,hk⟩ := Problem18FirstMappedScan20261002.select_index _ 0 _ j pc hsel
  have hjk' : j=k := by omega
  subst k
  have hj : j<(childCands n d).length := List.getElem?_eq_some_iff.mp hk |>.1
  obtain ⟨ξ,hr₁,hξ,houtξ,hselout⟩ :=
    Problem18ConcreteAutoScan20261002.run P hP F n d B rows ρ σ href hready
  have hindex : ξ.vars Problem18ConcreteAutoScan20261002.index=j := by
    exact (show ξ.vars Problem18ConcreteAutoScan20261002.flag=1 ∧ ξ.vars Problem18ConcreteAutoScan20261002.index=j from by simpa only [hsel] using hselout).2
  obtain ⟨υ,hr₂,hpoint,hrows,hin,hout⟩ :=
    Problem18ConcreteAutoRestore20261002.extract_run P hP F n d B rows ρ ξ
      href hξ pc hpc hfind
  obtain ⟨τ,hrPack,hload,hslots,hzero,hiPack,hoPack⟩ :=
    Problem18ConcreteAutoPack20261002.run cn hcn F n d B
      (flatData (rowData n d rows)) pc hpc υ hpoint hbox
  have hbranch : Run B (branch P cn pc) ξ τ (extractCost F n d rows ρ pc) := by
    exact hr₂.seq hrPack
  have hget : ((childCands n d).map
      (branch P cn))[j]?=
      some (branch P cn pc) := by
    simp only [List.getElem?_map,hk,Option.map_some]
  have he : (Expr.var Problem18ConcreteAutoScan20261002.index).evalB B ξ=some (0+j) := by
    calc
      _ = some (ξ.vars Problem18ConcreteAutoScan20261002.index) :=
        evalB_var (by rw [hindex]; exact hj.trans href.candidates_word)
      _ = some (0+j) := by rw [hindex,Nat.zero_add]
  have hr₃ := Problem18ConcreteStaticDispatch20261002.run B _ 0 j _ _ ξ τ _ he
    (by simpa only [List.length_map,Nat.zero_add] using href.candidates_word) hget hbranch
  have hbound : extractCost F n d rows ρ pc ≤
      Problem18ConcreteFixedStaticBounds20261002.maxList
        ((childCands n d).map (extractCost F n d rows ρ)) :=
    Problem18ConcreteFixedStaticBounds20261002.le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  refine ⟨τ,pc,?_,hpc,?_,hslots,hzero,?_,hiPack.trans (hin.trans hξ.input |>.trans hready.input.symm),?_⟩
  · apply (hr₁.seq hr₃).mono
    simp only [Expr.size,List.length_map,Problem18ConcreteAutoRawChild20261002.cost]
    change _ ≤ _ at hbound ⊢
    unfold extractCost at hbound ⊢
    omega
  · rw [hrows]; exact hload
  · intro hn
    have hlen : (child n d rows).1.length=pc.1.1 := by rw [hrows]; simp [childRowsOf]
    rw [hlen]
    have hk : 0 < pc.1.1 := by
      rw [hlen] at hn
      by_contra h
      have heq : pc.1.1=0 := by omega
      simp [heq] at hn
    have hdis:=Problem18ConcreteChildPackingBounds20261002.nonempty_disjoint n d
      (flatData (rowData n d rows)) pc hpc hk
    have hsource : Problem18ConcreteChildStatePacking20261002.source n d
        (flatData (rowData n d rows)) pc+pc.1.1*childBox n d ≤ Problem18ConcreteAutoPack20261002.pointSize pc := by
      unfold Problem18ConcreteChildStatePacking20261002.source Problem18ConcreteAutoPack20261002.pointSize
        Problem18ConcretePointStep20261002.size Problem18ConcretePointStep20261002.inBase
      rw [Problem18ConcreteAutoPack20261002.point_length]
      have hp : pc.1.1*childBox n d < parameterCount pc := by unfold parameterCount; omega
      omega
    change inStart (childBox n d) 0+pc.1.1*childBox n d ≤
      Problem18ConcreteChildStatePacking20261002.source n d (flatData (rowData n d rows)) pc at hdis
    have hh : inStart (childBox n d) pc.1.1=inStart (childBox n d) 0+pc.1.1*childBox n d := by unfold inStart; omega
    rw [hh]; omega
  · exact hoPack.trans (hout.trans houtξ)

end
end Mathproof.Problem18RecursiveChildFootprint20261002
end

-- Module 1139/1686: Mathproof.Meta.Problem18RecursiveWorkspace20261002
section
/-! Level-indexed recursive invariant with real bank contents. The numerical
reservation descends, and the executed child reconstruction restores that same
physical reserve. This replaces the previous inert level parameter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18RecursiveWorkspace20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18ConcreteFixedStaticBounds20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18ConcreteSlotTransport20261002
open Problem18RecursiveBankRebuild20261002 Problem18ConcreteDescendantBudget20261002
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18RecursiveMemoryWords20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def slotNeed (n d : Nat) : Nat :=
  max (localSlots n d) (inStart (boxSize n d) (boxSize n d)+5+boxSize n d*boxSize n d)
def wordNeed (n d : Nat) : Nat := max (localWords n d) (childBox n d+2)

structure Loaded (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop where
  banks : BankPair F n d S B M (Fintype.card K) rows σ
  slots : envelope slotNeed n l d ≤ S
  words : envelope wordNeed n l d < B
  stage : (σ.arrs Problem18RecursiveRebase20261002.stageBank).length=M
  seven : 7 < B
  cardinal : Fintype.card K < B
  tape : σ.InpBounded B

/-- All global bank data needed by the old concrete candidate solver are derived
from the actual coefficient image and finite computed resource maxima. -/
theorem reference (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env)
    (h : CoefficientImage F n d S B M (Fintype.card K) rows ρ)
    (hslots : envelope slotNeed n l d ≤ S) (hwords : envelope wordNeed n l d < B)
    (hseven : 7 < B) (hcard : Fintype.card K < B) (htape : ρ.InpBounded B) :
    Problem18ConcreteAutoScan20261002.Reference (config n M) F n d B rows ρ := by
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
  refine ⟨?_,?_,h.count.trans h.memoryLength.symm,hseven,himage,h.zero,h.cardinal,hcard,?_,h.data,?_,?_⟩
  · intro pc hpc
    exact Problem18ConcreteSlotTransport20261002.Slots.prefix h.slots ((candidate_slots n 0 d pc hpc).trans hs)
  · intro k hk; exact h.words _ (List.getElem_mem hk)
  · intro pc hpc
    exact (candidate_words n 0 d pc hpc).trans_lt hw
  · exact htape
  · exact (candidate_count n 0 d).trans_lt hw
end
end Mathproof.Problem18RecursiveWorkspace20261002
end

-- Module 1140/1686: Mathproof.Meta.Problem18RecursiveWorkspaceStep20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18RecursiveWorkspaceStep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPCompress20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18ConcreteFixedStaticBounds20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18ConcreteSlotTransport20261002
open Problem18RecursiveBankRebuild20261002 Problem18ConcreteDescendantBudget20261002
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18RecursiveMemoryWords20261002 Problem18RecursiveWorkspace20261002
open Problem18ConcreteSolverScopeAssembly20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def rebuilds (F : FieldPresentation K) (n d M : Nat) : List Com :=
  (List.range (childBox n d+1)).map fun R => Problem18RecursiveBankRebuild20261002.program F n (collDeg n d) R M
def program (F : FieldPresentation K) (n d M : Nat) : Com :=
  .seq (Problem18ConcreteAutoRawChild20261002.program (config n M) cn n d)
    (Problem18CFirstChildAssembly20261002.dispatch (rebuilds F n d M) 0 (.var cn.R))
def rebuildCost (F : FieldPresentation K) (n d M : Nat) : Nat :=
  maxList ((List.range (childBox n d+1)).flatMap fun R =>
    (List.range (childBox n d+1)).map fun c => Problem18RecursiveBankRebuild20261002.cost F n (collDeg n d) R M c)
def cost (F : FieldPresentation K) (n d M : Nat) : Nat :=
  Problem18ConcreteAutoRawCost20261002.totalCoefficient n d*
    (M+1+Problem18IMPConcreteEliminationBounds20261001.macroBudget F*((Fintype.card K).size+1))+
    4*(childBox n d+1)+rebuildCost F n d M

/-- One actual collision descent fully rebuilds both banks and retains the
reservation for every remaining descendant. No child implementation is assumed. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F n (l+1) d S B M rows σ) :
    ∃ τ, Run B (program F n d M) σ τ (cost F n d M) ∧
      Loaded F n l (collDeg n d) S B M (child n d rows).1 τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρr,ρ,hr,hc,hreadyR,hready⟩ := h.banks
  have htape : ρ.InpBounded B := by simpa only [Env.InpBounded,hready.input] using h.tape
  have href := reference F n (l+1) d S B M rows ρ hc h.slots h.words h.seven h.cardinal htape
  have hbox : childBox n d+1 < B := by
    have hh : childBox n d+2 ≤ envelope wordNeed n (l+1) d :=
      (Nat.le_max_right _ _).trans (local_le_envelope wordNeed n (l+1) d)
    have := h.words; omega
  obtain ⟨ξ,pc,hr1,hpc,hL,hS,hz,hfoot,hi1,ho1⟩ :=
    Problem18RecursiveChildFootprint20261002.run (config n M) (config_valid n M) cn cn_valid
      F n d B rows ρ σ href hready (by omega)
  have hscope := Problem18ConcreteAutoChildBanks20261002.scope_program (config n M) cn n d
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
  have hlen : (child n d rows).1.length ≤ childBox n d := child_length n d rows
  have hrawfit : inStart (childBox n d) (child n d rows).1.length ≤ S := by
    have hm:=Nat.mul_le_mul_right (childBox n d) hlen
    unfold inStart at *
    omega
  have hstage : ((child n d rows).1.length*childBox n d)*F.e ≤
      (ξ.arrs Problem18RecursiveRebase20261002.stageBank).length := by
    rw [(run_frame hr1).2.2.1,h.stage]
    have hsm : S*F.e ≤ M := by have hf:=hc.slots.fit; rw [hc.memoryLength] at hf; omega
    have hrs : (child n d rows).1.length*childBox n d ≤ S := by
      unfold inStart at hrawfit; omega
    exact (Nat.mul_le_mul_right F.e hrs).trans hsm
  obtain ⟨τ,c,hcN,hr2,hbanks,hMτ,hi2,ho2⟩ :=
    Problem18RecursiveBankRebuild20261002.run F n (collDeg n d) (child n d rows).1.length S
      (Problem18ConcreteAutoPack20261002.pointSize pc) B M (Fintype.card K) (child n d rows).1 ρ ξ
      rfl hL hc.slots hS hc.zero hrawfit hfoot (by change inStart (childBox n d) (childBox n d) ≤ S; omega)
      (by change 5+childBox n d*childBox n d ≤ S; omega)
      href.memory_words hc.count hc.memoryLength hc.cardinal h.cardinal h.seven href.image_bound hreadyξ hstage
      (by rw [(run_frame hr1).2.2.1,hreadyR.memory]; exact hr.memoryLength)
      (by rw [(run_frame hr1).2.2.1,hreadyR.layout]; simp [image]) (by omega) (by exact Nat.lt_of_succ_lt hbox)
  have hget : (rebuilds F n d M)[(child n d rows).1.length]?=
      some (Problem18RecursiveBankRebuild20261002.program F n (collDeg n d) (child n d rows).1.length M) := by
    simp [rebuilds,List.getElem?_range,show (child n d rows).1.length < childBox n d+1 by omega]
  have he : (Expr.var cn.R).evalB B ξ=some (0+(child n d rows).1.length) := by
    have hh := evalB_var (show ξ.vars cn.R < B by rw [hL.2.1]; omega)
    simpa only [hL.2.1,Nat.zero_add] using hh
  have hdispatch := Problem18ConcreteStaticDispatch20261002.run B (rebuilds F n d M) 0
    (child n d rows).1.length (.var cn.R) _ ξ τ _ he
    (by simpa [rebuilds] using hbox) hget hr2
  have hcost2 : Problem18RecursiveBankRebuild20261002.cost F n (collDeg n d) (child n d rows).1.length M c ≤
      rebuildCost F n d M := by
    apply le_maxList_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨(child n d rows).1.length,by simp; omega,?_⟩
    apply List.mem_map.mpr
    exact ⟨c,by simpa only [List.mem_range] using Nat.lt_succ_of_le hcN,rfl⟩
  have hcost1 := Problem18ConcreteAutoRawCost20261002.total_cost F n d rows ρ
  rw [Problem18ConcreteAutoChildTotalCost20261002.budget,hc.memoryLength] at hcost1
  have hrun : Run B (program F n d M) σ τ (cost F n d M) := by
    apply (hr1.seq hdispatch).mono
    simp only [cost,Expr.size,rebuilds,List.length_map,List.length_range]
    omega
  refine ⟨τ,hrun,⟨hbanks,hres,?_,?_,h.seven,h.cardinal,hrun.inpBounded h.tape⟩,hi2.trans hi1,ho2.trans ho1⟩
  · exact (child_le_envelope wordNeed n l d).trans_lt h.words
  · rw [(run_frame hrun).2.2.1]; exact h.stage
end
end Mathproof.Problem18RecursiveWorkspaceStep20261002
end

-- Module 1141/1686: Mathproof.Meta.Problem18RecursiveCodeUniform20261002
section
set_option autoImplicit false
namespace Mathproof.Problem18RecursiveCodeUniform20261002
open Problem18AllFormatRoot20260930
open Problem18ClaudeCodeCongruence20261001 Problem18ClaudeCodeCongruenceChosen20261002
noncomputable section
variable {K L : Type} [Field K] [Fintype K] [DecidableEq K]
  [Field L] [Fintype L] [DecidableEq L]
theorem coefficients (F : FieldPresentation K) (G : FieldPresentation L) (n d : Nat) :
    Problem18RecursiveCoefficientRebuild20261002.program F n d =
    Problem18RecursiveCoefficientRebuild20261002.program G n d := by
  simp only [Problem18RecursiveCoefficientRebuild20261002.program,
    Problem18ConcreteFixedDataLoader20261002.program,
    chosenCom_uniform F G, rgLoop_congr (fieldMacros_codeEq F G)]
  rfl

theorem banks (F : FieldPresentation K) (G : FieldPresentation L) (n d R M : Nat) :
    Problem18RecursiveBankRebuild20261002.program F n d R M =
    Problem18RecursiveBankRebuild20261002.program G n d R M := by
  simp only [Problem18RecursiveBankRebuild20261002.program, coefficients F G]

theorem step (F : FieldPresentation K) (G : FieldPresentation L) (n d M : Nat) :
    Problem18RecursiveWorkspaceStep20261002.program F n d M =
    Problem18RecursiveWorkspaceStep20261002.program G n d M := by
  simp only [Problem18RecursiveWorkspaceStep20261002.program,
    Problem18RecursiveWorkspaceStep20261002.rebuilds, banks F G]
end
end Mathproof.Problem18RecursiveCodeUniform20261002
end

-- Module 1142/1686: Mathproof.Meta.Problem18RecursiveWorkspaceChain20261002
section
/-! Arbitrarily many bounded collision descents, with exact child systems and a
single unchanged physical memory reservation throughout the entire execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RecursiveWorkspaceChain20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18MacaulayAlgorithm20260930 Problem18CollisionChild20261001
open Problem18CollisionLocus20261001 Problem18RecursiveWorkspace20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def descendants (n : Nat) : Nat → (Σ d, List (DenseInput n d K)) → (Σ d, List (DenseInput n d K))
  | 0,p => p
  | l+1,⟨d,rows⟩ => descendants n l ⟨collDeg n d,(child n d rows).1⟩
def program (F : FieldPresentation K) (n M : Nat) : Nat → Nat → Com
  | 0,_ => .skip
  | l+1,d => .seq (Problem18RecursiveWorkspaceStep20261002.program F n d M)
      (program F n M l (collDeg n d))
def cost (F : FieldPresentation K) (n M : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | l+1,d => Problem18RecursiveWorkspaceStep20261002.cost F n d M+cost F n M l (collDeg n d)

/-- Every subsequent recursive workspace is constructed by the program, with
correct child rows, intact bank snapshots, and the inherited remaining reserve. -/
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
    obtain ⟨ξ,hr1,hξ,hi1,ho1⟩ := Problem18RecursiveWorkspaceStep20261002.run F n l d S B M rows σ h
    obtain ⟨τ,hr2,hτ,ha2,hi2,ho2⟩ := ih (collDeg n d) (child n d rows).1 ξ hξ
    exact ⟨τ,hr1.seq hr2,hτ,fun a => (ha2 a).trans ((run_frame hr1).2.2.1 a),
      hi2.trans hi1,ho2.trans ho1⟩

theorem code_uniform {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (F : FieldPresentation K) (G : FieldPresentation L) (n M l d : Nat) :
    program F n M l d=program G n M l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
    unfold program
    rw [ih, Problem18RecursiveCodeUniform20261002.step F G]
end
end Mathproof.Problem18RecursiveWorkspaceChain20261002
end

-- Module 1143/1686: Mathproof.Meta.Problem18RecursiveWorkspaceCost20261002
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Mathproof.Problem18RecursiveWorkspaceCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPBankLoad20261001 Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeIMPGather20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeCodeCongruenceChosen20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18ConcreteSolverNames20261002
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18ConcreteFixedStaticBounds20261002 Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def scale (F : FieldPresentation K) (M : Nat) : Nat :=
  M+1+macroBudget F*((Fintype.card K).size+1)

theorem scale_bounds (F : FieldPresentation K) (M : Nat) :
    1 ≤ scale F M ∧ M ≤ scale F M ∧ F.e ≤ scale F M ∧ macroBudget F ≤ scale F M := by
  have hw : macroBudget F ≤ macroBudget F*((Fintype.card K).size+1) :=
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
    Problem18ConcreteFixedDataLoader20261002.cost F n d c ≤ loaderCoefficient n d c*H := by
  have hf:=fill_bound F.e (boxSize n d*boxSize n d) H he hH
  have hg:=gather_bound F (boxSize n d) c H (targetTbl n d d) hw hH
  have hc: Problem18ClaudeIMPChosenPrefix20261002.chosenCost (fieldMacros F) names.q cn.cc
      chosenT chosenSrc chosenDst (boxSize n d) c ≤250*H*(boxSize n d+1)*(c+1) :=
    (chosenCost_le F names.q cn.cc chosenT chosenSrc chosenDst (boxSize n d) c).trans
      (by gcongr)
  unfold Problem18ConcreteFixedDataLoader20261002.cost loaderCoefficient
  nlinarith

def rebuildCoefficient (n d R c : Nat) : Nat :=
  32*(R*boxSize n d)+36+134+2100*(boxSize n d+1)^3*(R+1)+loaderCoefficient n d c

theorem rebuild_bound (F : FieldPresentation K) (n d R M c : Nat) :
    Problem18RecursiveBankRebuild20261002.cost F n d R M c ≤
      rebuildCoefficient n d R c*scale F M := by
  obtain ⟨h1,hM,he,hw⟩:=scale_bounds F M
  have hl:=loader_bound F n d c (scale F M) he hw h1
  have hc: Problem18ClaudeIMPCompress20261001.compressCost (fieldMacros F) names.q cn
      (boxSize n d) R ≤2100*scale F M*(boxSize n d+1)^3*(R+1) :=
    (compress_cost F names.q cn (boxSize n d) R).trans (by gcongr)
  have hr:=Nat.mul_le_mul_left (32*(R*boxSize n d)) he
  unfold Problem18RecursiveBankRebuild20261002.cost Problem18RecursiveRawRebuild20261002.cost
    Problem18RecursiveRebase20261002.cost rebuildCoefficient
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
    Problem18RecursiveWorkspaceStep20261002.rebuildCost F n d M ≤ rebuildMaximum n d*scale F M := by
  apply maximum_bound
  intro x hx
  obtain ⟨R,hR,hx⟩:=List.mem_flatMap.mp hx
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx
  apply (rebuild_bound F n (collDeg n d) R M c).trans
  apply Nat.mul_le_mul_right
  exact le_maxList_of_mem (List.mem_flatMap.mpr ⟨R,hR,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)

def stepCoefficient (n d : Nat) : Nat :=
  Problem18ConcreteAutoRawCost20261002.totalCoefficient n d+
    4*(Problem18CollisionChild20261001.childBox n d+1)+rebuildMaximum n d

theorem step_bound (F : FieldPresentation K) (n d M : Nat) :
    Problem18RecursiveWorkspaceStep20261002.cost F n d M ≤ stepCoefficient n d*scale F M := by
  have hmax:=rebuild_maximum_bound F n d M
  have h1 : 1 ≤ scale F M := (scale_bounds F M).1
  have hc:=Nat.mul_le_mul_left (4*(Problem18CollisionChild20261001.childBox n d+1)) h1
  change Problem18ConcreteAutoRawCost20261002.totalCoefficient n d*scale F M+
    4*(Problem18CollisionChild20261001.childBox n d+1)+_≤_
  unfold stepCoefficient
  nlinarith

def coefficient (n : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | l+1,d => stepCoefficient n d+coefficient n l (collDeg n d)

theorem chain_bound (F : FieldPresentation K) (n M l d : Nat) :
    Problem18RecursiveWorkspaceChain20261002.cost F n M l d ≤ coefficient n l d*scale F M := by
  induction l generalizing d with
  | zero => simpa only [Problem18RecursiveWorkspaceChain20261002.cost, coefficient, Nat.one_mul] using (scale_bounds F M).1
  | succ l ih =>
    have hs:=step_bound F n d M
    have ht:=ih (collDeg n d)
    change Problem18RecursiveWorkspaceStep20261002.cost F n d M+
      Problem18RecursiveWorkspaceChain20261002.cost F n M l (collDeg n d) ≤
      (stepCoefficient n d+coefficient n l (collDeg n d))*scale F M
    nlinarith

/-- Full repeated reconstruction, with one format-only coefficient multiplying
memory extent plus a polynomial in the field presentation's bit parameters. -/
theorem run_bounded (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows σ) :
    ∃ τ, Run B (Problem18RecursiveWorkspaceChain20261002.program F n M l d) σ τ
        (coefficient n l d*scale F M) ∧
      Problem18RecursiveWorkspace20261002.Loaded F n 0
        (Problem18RecursiveWorkspaceChain20261002.descendants n l ⟨d,rows⟩).1 S B M
        (Problem18RecursiveWorkspaceChain20261002.descendants n l ⟨d,rows⟩).2 τ ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,ha,hi,ho⟩:=Problem18RecursiveWorkspaceChain20261002.run F n l d S B M rows σ h
  exact ⟨τ,hr.mono (chain_bound F n M l d),hτ,ha,hi,ho⟩
end
end Mathproof.Problem18RecursiveWorkspaceCost20261002
end

-- Module 1144/1686: Mathproof.Meta.Problem18P34Machine20261002Resources
section
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Machine20261002Resources
open Problem18AllFormatRoot20260930 Problem18PresentationSize20260930
open Problem18IMPConcreteEliminationBounds20261001 Problem18RecursiveWorkspaceCost20261002
variable {K : Type} [Field K] [Fintype K]

def bits : Nat := (Fintype.card K).size+1

theorem field_bounds (F : FieldPresentation K) :
    1 ≤ bits (K:=K) ∧ F.e+1 ≤ bits (K:=K) ∧ F.p.size+1 ≤ bits (K:=K) ∧
    F.p+1 ≤ 2^bits (K:=K) ∧ Fintype.card K < 2^bits (K:=K) := by
  have he:=presentation_degree_lt_size F
  have hp:=Nat.size_le_size (presentation_prime_le_card F)
  have hc:=Nat.lt_size_self (Fintype.card K)
  have hpow:=Nat.pow_le_pow_right (by omega : 1≤2)
    (show (Fintype.card K).size ≤ bits (K:=K) by unfold bits;omega)
  have hpc:=presentation_prime_le_card F
  unfold bits at *
  omega

theorem macro_bound (F : FieldPresentation K) :
    macroBudget F ≤ 2012001*(bits (K:=K))^4 := by
  obtain ⟨ht,he,hp,_,_⟩:=field_bounds F
  let t:=bits (K:=K)
  have het:F.e≤t:=by dsimp [t];omega
  have ht2:t≤t^2:=by nlinarith
  have ht4:t^2≤t^4:=Nat.pow_le_pow_right ht (by omega)
  have hm:F.e*(F.p.size+1)≤t*t:=Nat.mul_le_mul het hp
  have hin:F.e*(F.p.size+1)+1≤2*t^2:=by nlinarith
  have hs:(F.e+1)^2≤t^2:=Nat.pow_le_pow_left he 2
  have hp4:(F.e+1)^2*(F.e*(F.p.size+1)+1)≤2*t^4:=by
    have hh:=Nat.mul_le_mul hs hin
    nlinarith [hh]
  unfold macroBudget
  change 1+2000*(F.e+1)+10000*(F.e+1)^2+
    1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)≤2012001*t^4
  nlinarith

def memory (F : FieldPresentation K) (S : Nat) : Nat := F.e+1+S*F.e

theorem memory_bound (F : FieldPresentation K) (S : Nat) :
    memory F S ≤ (S+2)*bits (K:=K) := by
  obtain ⟨ht,he,_,_,_⟩:=field_bounds F
  have hh:=Nat.mul_le_mul_left S (show F.e≤bits (K:=K) by omega)
  unfold memory
  nlinarith

theorem scale_bound (F : FieldPresentation K) (S : Nat) :
    scale F (memory F S) ≤ (S+2012004)*(bits (K:=K))^5 := by
  have hm:=memory_bound F S
  have hb:=macro_bound F
  have ht:1≤bits (K:=K):=(field_bounds F).1
  let t:=bits (K:=K)
  have h15:1≤t^5:=one_le_pow₀ ht
  have ht5:t≤t^5:=by
    have h14:1≤t^4:=one_le_pow₀ ht
    nlinarith [show t^5=t^4*t by ring]
  have hh:=Nat.mul_le_mul_right t hb
  have hmem:memory F S≤(S+2)*t^5:=(memory_bound F S).trans (Nat.mul_le_mul_left _ ht5)
  change memory F S+1+macroBudget F*t≤(S+2012004)*t^5
  nlinarith [show t^4*t=t^5 by ring]

/-- A quadratic polynomial in field bit length dominates all native scalar words.
S and W are fixed format/capacity constants, independent of the field. -/
def exponent (S W t : Nat) : Nat := W+(S+3)*(t+1)^2+4

theorem word_bounds (F : FieldPresentation K) (S W : Nat) :
    let B:=2^exponent S W (bits (K:=K))
    memory F S < B ∧ W < B ∧ Fintype.card K < B ∧
    (F.p+1)^2 < B ∧ (F.p+1)^(F.e+1) < B := by
  obtain ⟨ht,he,hp,hpword,hcard⟩:=field_bounds F
  let t:=bits (K:=K)
  have hmem:=memory_bound F S
  have hm:memory F S≤exponent S W t:=by unfold exponent; nlinarith
  have hw:W≤exponent S W t:=by unfold exponent;omega
  have htE:t≤exponent S W t:=by unfold exponent;nlinarith
  have h2:2*t<exponent S W t:=by unfold exponent;nlinarith
  have htt:t*t<exponent S W t:=by unfold exponent;nlinarith
  have har:(F.p+1)^2≤2^(2*t):=by
    calc (F.p+1)^2≤(2^t)^2:=Nat.pow_le_pow_left hpword 2
         _=2^(2*t):=by rw [←pow_mul];congr 1;omega
  have hiv:(F.p+1)^(F.e+1)≤2^(t*t):=by
    calc (F.p+1)^(F.e+1)≤(2^t)^(F.e+1):=Nat.pow_le_pow_left hpword _
         _≤(2^t)^t:=Nat.pow_le_pow_right (by positivity) he
         _=2^(t*t):=by rw [←pow_mul]
  refine ⟨(Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by omega) hm),
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by omega) hw),
    hcard.trans_le (Nat.pow_le_pow_right (by omega) htE),?_,?_⟩
  · exact har.trans_lt (Nat.pow_lt_pow_right (by omega) h2)
  · exact hiv.trans_lt (Nat.pow_lt_pow_right (by omega) htt)

end Mathproof.Problem18P34Machine20261002Resources
end

-- Module 1145/1686: Mathproof.Meta.Problem18RecursiveWorkspaceCertificate20261002
section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18RecursiveWorkspaceCertificate20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18MacaulayAlgorithm20260930 Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Capacity is read from runtime layout cells, not embedded in the program. -/
theorem step_memory_uniform (F : FieldPresentation K) (n d M M' : Nat) :
    Problem18RecursiveWorkspaceStep20261002.program F n d M =
      Problem18RecursiveWorkspaceStep20261002.program F n d M' := by rfl

theorem memory_uniform (F : FieldPresentation K) (n l d M M' : Nat) :
    Problem18RecursiveWorkspaceChain20261002.program F n M l d =
      Problem18RecursiveWorkspaceChain20261002.program F n M' l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
    simp only [Problem18RecursiveWorkspaceChain20261002.program, step_memory_uniform F n d M M', ih]

/-- One fixed program for the format handles every adequate runtime capacity.
The `0` in its syntax is irrelevant metadata, as `memory_uniform` proves; actual
copy lengths come from saved layouts. Its run preserves every allocated extent. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows σ) :
    ∃ τ, Run B (Problem18RecursiveWorkspaceChain20261002.program F n 0 l d) σ τ
        (Problem18RecursiveWorkspaceCost20261002.coefficient n l d*
          Problem18RecursiveWorkspaceCost20261002.scale F M) ∧
      Problem18RecursiveWorkspace20261002.Loaded F n 0
        (Problem18RecursiveWorkspaceChain20261002.descendants n l ⟨d,rows⟩).1 S B M
        (Problem18RecursiveWorkspaceChain20261002.descendants n l ⟨d,rows⟩).2 τ ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  simpa only [memory_uniform F n l d M 0] using
    Problem18RecursiveWorkspaceCost20261002.run_bounded F n l d S B M rows σ h
end
end Mathproof.Problem18RecursiveWorkspaceCertificate20261002
end

-- Module 1146/1686: Mathproof.Meta.Problem18P34Input20261002Banks
section
/-! Executed entry into the dual-bank recursive invariant. The input is an
actual canonical raw-row memory, not a supplied reference family. All snapshot,
compression, coefficient loading, and bank writes execute in the statement. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Input20261002Banks
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ConcreteFixedDataLoader20261002 Problem18ConcreteLayoutBank20261002
open Problem18RecursiveBankRebuild20261002 Problem18RecursiveMemoryWords20261002
open Problem18ConcreteDescendantBudget20261002 Problem18RecursiveWorkspace20261002
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (n d R M : Nat) : Com :=
  .seq (Problem18RecursiveSnapshot20261002.program (config n M))
    (Problem18RecursiveBankRebuild20261002.program F n d R M)

/-- A concrete input-state contract: loaded raw coefficients and allocated banks.
No coefficient image, child solver, execution oracle, or reference family is supplied. -/
structure RawInput (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop where
  raw : RawImage F n d S B M (Fintype.card K) rows σ
  rowFit : inStart (boxSize n d) rows.length ≤ S
  rowBound : rows.length < B
  boxBound : boxSize n d < B
  reserve : envelope slotNeed n l d ≤ S
  words : envelope wordNeed n l d < B
  memory : (σ.arrs (config n M).memoryBank).length=M
  layout : (σ.arrs (config n M).layoutBank).length=7
  rawMemory : (σ.arrs (rawConfig n M).memoryBank).length=M
  rawLayout : (σ.arrs (rawConfig n M).layoutBank).length=7
  stage : (σ.arrs Problem18RecursiveRebase20261002.stageBank).length=M
  seven : 7 < B
  cardinal : Fintype.card K < B
  tape : σ.InpBounded B

theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : RawInput F n l d S B M rows σ) :
    ∃ τ c, c ≤ boxSize n d ∧
      Run B (program F n d rows.length M) σ τ
        (12*M+27+Problem18RecursiveBankRebuild20261002.cost F n d rows.length M c) ∧
      Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows τ ∧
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
    Problem18RecursiveSnapshot20261002.run (config n M) (config_valid n M) F S B σ
      h.raw.slots (h.raw.count.trans h.raw.memoryLength.symm)
      (h.memory.trans h.raw.memoryLength.symm) h.layout
      (fun k hk=>h.raw.words _ (List.getElem_mem hk)) himage h.seven
      (by dsimp only [config,Problem18ConcreteFixedNames20261002.config]; decide)
  have hv (j : Nat) : val F canonical names.q.WS ξ j=val F canonical names.q.WS σ j := by
    unfold val Problem18IMPFieldPresentation20261001.slice
    rw [hm1,hv1 names.q.WS (by dsimp only [config,Problem18ConcreteFixedNames20261002.config]; decide)]
  have hL : Problem18ClaudeIMPLoaded20261001.Loaded F canonical names.q cn d rows ξ := by
    refine ⟨?_,?_,?_⟩
    · rw [hv1 names.q.N (by dsimp only [config,Problem18ConcreteFixedNames20261002.config]; decide)]; exact h.raw.loaded.1
    · rw [hv1 cn.R (by dsimp only [config,Problem18ConcreteFixedNames20261002.config]; decide)]; exact h.raw.loaded.2.1
    · intro t ht j; rw [hv]; exact h.raw.loaded.2.2 t ht j
  have hs : inStart (boxSize n d) (boxSize n d)+5+boxSize n d*boxSize n d ≤ S :=
    (Nat.le_max_right _ _).trans ((local_le_envelope slotNeed n l d).trans h.reserve)
  have hstage : (rows.length*boxSize n d)*F.e ≤ (ξ.arrs Problem18RecursiveRebase20261002.stageBank).length := by
    rw [(run_frame hr1).2.2.1,h.stage,←h.raw.memoryLength]
    have hi : rows.length*boxSize n d ≤ S := by
      have hh := h.rowFit
      unfold inStart Problem18ClaudeIMPPivot20261001.rowStart at hh; omega
    exact (Nat.mul_le_mul_right F.e hi).trans (Nat.le_add_left _ _ |>.trans h.raw.slots.fit)
  obtain ⟨τ,c,hc,hr2,hbanks,hm2,hi2,ho2⟩ :=
    Problem18RecursiveBankRebuild20261002.run F n d rows.length S S B M (Fintype.card K)
      rows σ ξ rfl hL h.raw.slots hS1 h.raw.zero h.rowFit (fun _=>h.rowFit)
      (by omega) (by omega) (fun k hk=>h.raw.words _ (List.getElem_mem hk))
      h.raw.count h.raw.memoryLength h.raw.cardinal h.cardinal h.seven himage hready hstage
      (by rw [(run_frame hr1).2.2.1]; exact h.rawMemory)
      (by rw [(run_frame hr1).2.2.1]; exact h.rawLayout) h.rowBound h.boxBound
  have hr : Run B (program F n d rows.length M) σ τ
      (12*M+27+Problem18RecursiveBankRebuild20261002.cost F n d rows.length M c) := by
    simpa only [program,h.raw.memoryLength] using hr1.seq hr2
  refine ⟨τ,c,hc,hr,⟨hbanks,h.reserve,h.words,?_,h.seven,h.cardinal,?_⟩,
    (run_frame hr).2.2.1,hi2.trans hi1,ho2.trans ho1⟩
  · rw [(run_frame hr).2.2.1]; exact h.stage
  · simpa only [Env.InpBounded,hi2,hi1] using h.tape
end
end Mathproof.Problem18P34Input20261002Banks
end

-- Module 1155/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeSmallCom20261001
section
/-! # The small-field routine

`smallCom`: load the constant `1` into its slot, clear the answer, compute `Q = q^n` from the
register holding `q = p^e` (natural powering), and run the enumeration loop.  `smallCom_run`: the
answer register ends as `if (smallFieldDecide F rows).1 then 1 else 0`, with the workspace invariant
and the register/array frames.  This is the `small` routine of `TopRoutines`.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeSmallCom20261001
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
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeRowCom20261001
open Mathproof.Problem18ClaudeRowsZeroCom20261001
open Mathproof.Problem18ClaudeSmallLoop20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18SmallFieldEnumeration20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}
  (M : FieldMacros F r)

/-! ## Names -/

/-- The powering registers (`ne` exponent, `idx` index) and the field-size register `qr`. -/
structure PNames where
  qr : String
  ne : String
  idx : String

/-- Validity of the powering registers. -/
structure PNames.Valid (r : FieldNames) (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames)
    (pn : PNames) : Prop where
  ne_reg : pn.ne ∉ regNames r
  idx_reg : pn.idx ∉ regNames r
  qr_reg : pn.qr ∉ regNames r
  ne_idx : pn.ne ≠ pn.idx
  ne_WS : pn.ne ≠ q.WS
  idx_WS : pn.idx ≠ q.WS
  qr_WS : pn.qr ≠ q.WS
  qr_Q : pn.qr ≠ sn.Q
  qr_idx : pn.qr ≠ pn.idx
  qr_ne : pn.qr ≠ pn.ne
  qr_k : pn.qr ≠ sn.k
  qr_ans : pn.qr ≠ sn.ans
  qr_c : pn.qr ≠ sn.c
  ne_Q : pn.ne ≠ sn.Q
  idx_Q : pn.idx ≠ sn.Q
  ne_k : pn.ne ≠ sn.k
  idx_k : pn.idx ≠ sn.k
  ne_ans : pn.ne ≠ sn.ans
  idx_ans : pn.idx ≠ sn.ans
  ne_c : pn.ne ≠ sn.c
  idx_c : pn.idx ≠ sn.c
  ne_N : pn.ne ≠ q.N
  idx_N : pn.idx ≠ q.N
  ne_R : pn.ne ≠ cn.R
  idx_R : pn.idx ≠ cn.R

/-! ## The program -/

/-- The natural-power names: `Q := qr ^ ne`. -/
def powNames (sn : SNames) (pn : PNames) : Problem18IMPNaturalPower20261001.Names :=
  ⟨pn.qr, pn.ne, sn.Q, pn.idx⟩

/-- The small-field routine. -/
def smallCom (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) (pn : PNames) (rs : RowSlots)
    (n d : ℕ) : Com :=
  .seq (constLoad r q sn.k (.lit rs.ONE) 1)
    (.seq (.assign sn.ans (.lit 0))
      (.seq (.assign pn.ne (.lit n))
        (.seq (Problem18IMPNaturalPower20261001.naturalPowerRoutine (powNames sn pn))
          (.seq (.assign sn.c (.lit 0)) (smallLoop M q cn zn sn rs n d)))))

/-- Its cost bound. -/
def smallCost (rs : RowSlots) (n d R e Qv : ℕ) : ℕ :=
  constCost (Expr.lit rs.ONE) e + 2 + 2 + 20 * (n + 1) + 2 + smallLoopCost M n d R e Qv

theorem one_lt_pow_le {a n i : ℕ} (ha : 1 ≤ a) (hi : i ≤ n) : a ^ i ≤ a ^ n :=
  Nat.pow_le_pow_right ha hi

/-- **The small-field routine.** -/
theorem smallCom_run (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) (pn : PNames)
    (rs : RowSlots) {n d : ℕ} (rows : List (DenseInput n d K)) {S B : ℕ} {σ : Env}
    (hz : zn.Valid r q cn) (hsn : sn.Valid r q cn zn) (hpn : pn.Valid r q cn zn sn)
    (hd : RowDistinct rs n) (hb : RowBelow rs n (inStart (boxSize n d) 0)) (hcb : CoordBlock rs n)
    (hone_pos : 0 < rs.ONE) (hdB : d < B) (hnB : n < B) (hqvB : F.p ^ F.e < B)
    (hQB : (F.p ^ F.e) ^ n < B)
    (hL : Loaded F r q cn d rows σ) (hP : Pre F r q cn B S σ) (hqr : σ.vars pn.qr = F.p ^ F.e) :
    ∃ τ : Env, Run B (smallCom M q cn zn sn pn rs n d) σ τ
        (smallCost M rs n d rows.length F.e ((F.p ^ F.e) ^ n)) ∧
      τ.vars sn.ans = (if (smallFieldDecide F rows).1 then 1 else 0) ∧
      Slots F r q.WS S B τ ∧
      (∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase → y ≠ r.exp →
        y ≠ zn.t → y ≠ zn.z → y ≠ sn.c → y ≠ sn.ans → y ≠ sn.w → y ≠ sn.k → y ≠ sn.Q →
        y ≠ pn.ne → y ≠ pn.idx → τ.vars y = σ.vars y) ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨hN, hR, hin⟩ := hL
  obtain ⟨hS, hz0, hq, hcn, hRB, hfit⟩ := hP
  rw [hN, hR] at hfit
  rw [hR] at hRB
  set qv := F.p ^ F.e with hqv
  set Qv := qv ^ n with hQv
  have hSB := hS.slots_word
  have hX0 := inStart_zero_le (boxSize n d) rows.length
  have hpos : 0 < S := by have := hb.a0; omega
  have hB1 : 1 < B := by omega
  have hONE : rs.ONE < S := by have := hb.one; omega
  have hq1 : 1 ≤ qv := Nat.one_le_pow _ _ F.prime.pos
  -- 1. the constant one
  obtain ⟨τ₁, hrun₁, hS₁, hone₁, hoth₁, hv₁, ha₁, hi₁, ho₁⟩ :=
    const_run (F := F) (r := r) q sn.k hsn.k_reg hsn.k_WS [] (by simp) (.lit rs.ONE) trivial hS
      (evalB_lit (by omega)) hONE F.prime.one_lt
  rw [Nat.cast_one] at hone₁
  -- 2. clear the answer, set the exponent
  have hrun₂ := Run.assign (B := B) (σ := τ₁) (x := sn.ans) (evalB_lit (n := 0) (by omega))
  set τ₂ := τ₁.setVar sn.ans 0 with hτ₂
  have hrun₃ := Run.assign (B := B) (σ := τ₂) (x := pn.ne) (evalB_lit (n := n) hnB)
  set τ₃ := τ₂.setVar pn.ne n with hτ₃
  -- 3. the power
  have hqr₃ : τ₃.vars pn.qr = qv := by
    simp only [τ₃, τ₂, vars_setVar, if_neg hpn.qr_ne, if_neg hpn.qr_ans]
    rw [hv₁ _ hpn.qr_k]; exact hqr
  have hne₃ : τ₃.vars pn.ne = n := by simp [τ₃, vars_setVar]
  have hrun₄ := Problem18IMPNaturalPower20261001.naturalPower_run (powNames sn pn) τ₃
    hpn.idx_Q.symm ⟨hpn.qr_Q, hpn.qr_idx⟩ ⟨hpn.ne_Q, hpn.ne_idx⟩
    (by show τ₃.vars pn.ne < B; rw [hne₃]; exact hnB)
    (by show τ₃.vars pn.qr < B; rw [hqr₃]; exact hqvB)
    (by intro i hi
        change i ≤ τ₃.vars pn.ne at hi
        rw [hne₃] at hi
        show τ₃.vars pn.qr ^ i < B
        rw [hqr₃]
        exact lt_of_le_of_lt (one_lt_pow_le hq1 hi) hQB)
  change Run B (Problem18IMPNaturalPower20261001.naturalPowerRoutine (powNames sn pn)) τ₃
    (Problem18IMPNaturalPower20261001.state (powNames sn pn) τ₃ (τ₃.vars pn.ne))
    (20 * (τ₃.vars pn.ne + 1)) at hrun₄
  rw [hne₃] at hrun₄
  set τ₄ := Problem18IMPNaturalPower20261001.state (powNames sn pn) τ₃ n with hτ₄
  have hτ₄def : τ₄ = (τ₃.setVar sn.Q (τ₃.vars pn.qr ^ n)).setVar pn.idx n := rfl
  rw [hqr₃] at hτ₄def
  -- 4. the counter
  have hrun₅ := Run.assign (B := B) (σ := τ₄) (x := sn.c) (evalB_lit (n := 0) (by omega))
  set σ₀ := τ₄.setVar sn.c 0 with hσ₀
  -- registers through the initialisation
  have hvars₀ : ∀ y, y ≠ sn.k → y ≠ sn.ans → y ≠ pn.ne → y ≠ sn.Q → y ≠ pn.idx → y ≠ sn.c →
      σ₀.vars y = σ.vars y := by
    intro y h1 h2 h3 h4 h5 h6
    simp only [σ₀, hτ₄def, τ₃, τ₂, vars_setVar, if_neg h6, if_neg h5, if_neg h4, if_neg h3, if_neg h2]
    exact hv₁ y h1
  have hval₀ : ∀ s, val F r q.WS σ₀ s = val F r q.WS τ₁ s := by
    intro s
    simp only [σ₀, hτ₄def, τ₃, τ₂]
    rw [val_setVar F r hsn.c_WS, val_setVar F r hpn.idx_WS, val_setVar F r hsn.Q_WS,
      val_setVar F r hpn.ne_WS, val_setVar F r hsn.ans_WS]
  have hS₀ : Slots F r q.WS S B σ₀ := by
    simp only [σ₀, hτ₄def, τ₃, τ₂]
    exact Slots.setVar F r (Slots.setVar F r (Slots.setVar F r (Slots.setVar F r
      (Slots.setVar F r hS₁ hsn.ans_reg hsn.ans_WS 0) hpn.ne_reg hpn.ne_WS n) hsn.Q_reg hsn.Q_WS _)
      hpn.idx_reg hpn.idx_WS n) hsn.c_reg hsn.c_WS 0
  have harr₀ : ∀ arr, arr ≠ r.mem → σ₀.arrs arr = σ.arrs arr := by
    intro arr h
    simp only [σ₀, hτ₄def, τ₃, τ₂, arrs_setVar]
    exact ha₁ arr h
  have hinp₀ : σ₀.inp = σ.inp := by simp only [σ₀, hτ₄def, τ₃, τ₂, Env.setVar]; exact hi₁
  have hout₀ : σ₀.out = σ.out := by simp only [σ₀, hτ₄def, τ₃, τ₂, Env.setVar]; exact ho₁
  -- the invariant at the start of the loop
  have hI0 : LoopInv F r q cn zn sn rs rows S B Qv σ₀ 0 σ₀ := by
    refine ⟨by simp [σ₀, vars_setVar], hS₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    · rw [hvars₀ _ hsn.k_N.symm hsn.ans_N.symm hpn.ne_N.symm hsn.Q_N.symm hpn.idx_N.symm
        hsn.c_N.symm]; exact hN
    · rw [hvars₀ _ hsn.k_R.symm hsn.ans_R.symm hpn.ne_R.symm hsn.Q_R.symm hpn.idx_R.symm
        hsn.c_R.symm]; exact hR
    · show σ₀.vars sn.Q = qv ^ n
      simp only [σ₀, hτ₄def, vars_setVar, if_neg hsn.c_Q.symm, if_neg hpn.idx_Q.symm, if_true]
    · intro t ht k
      have h1 := inStart_le (N := boxSize n d) ht
      have h2 := inStart_zero_le (boxSize n d) t
      have hk := k.isLt
      have := hb.one
      rw [hval₀, hoth₁ _ (by omega) (by omega)]
      exact hin t ht k
    · rw [hval₀]; exact hone₁
    · rw [hval₀, hoth₁ 0 hpos (by omega)]; exact hz0
    · rw [show σ₀.vars sn.ans = 0 by
        simp only [σ₀, hτ₄def, τ₃, τ₂, vars_setVar, if_neg hsn.c_ans.symm, if_neg hpn.idx_ans.symm,
          if_neg hsn.Q_ans.symm, if_neg hpn.ne_ans.symm, if_true], ansFlag_zero]
  -- 5. the loop
  obtain ⟨τ, hrunL, hI⟩ := smallLoop_run M q cn zn sn rs rows hq hcn hz hsn hd hb hcb hdB hfit hRB
    hQB hI0
  refine ⟨τ, ?_, ?_, hI.slots, ?_, ?_, ?_, ?_⟩
  · have h := hrun₁.seq (hrun₂.seq (hrun₃.seq (hrun₄.seq (hrun₅.seq hrunL))))
    refine h.mono ?_
    simp only [smallCost, Expr.size]
    omega
  · rw [hI.ans, hQv, hqv]; exact ansFlag_eq_smallFieldDecide F rows
  · intro y hy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    rw [hI.vars y hy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, hvars₀ y h10 h8 h12 h11 h13 h7]
  · intro arr h1 h2
    rw [hI.arrays arr h1 h2, harr₀ arr h1]
  · rw [hI.inp, hinp₀]
  · rw [hI.out, hout₀]

end Mathproof.Problem18ClaudeSmallCom20261001
end

-- Module 1156/1686: Mathproof.Meta.Problem18P34Control20261002Small
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Control20261002Small
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeSmallCom20261001 Problem18ClaudeSmallLoop20261001
open Problem18ClaudeRowsZeroCom20261001 Problem18ClaudeRowCom20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteFixedDataLoader20261002
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18SmallFieldEnumeration20261001 Problem18PresentationSize20260930
open Problem18P34Input20261002Banks
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def zn : ZNames := ⟨"P34.small.row","P34.small.zero"⟩
def sn : SNames := ⟨"P34.small.counter","P34.small.total","P34.answer","P34.small.digitWord","P34.small.digitIndex"⟩
def pn : PNames := ⟨names.qr,"P34.small.exponent","P34.small.powIndex"⟩
def rs : RowSlots where
  X:=8
  A0:=2
  A1:=3
  T:=4
  ONE:=1
  S0:=5
  S1:=6
  P:=7

theorem zn_valid : zn.Valid canonical names.q cn := by constructor <;> decide
theorem sn_valid : sn.Valid canonical names.q cn zn := by constructor <;> decide
theorem pn_valid : pn.Valid canonical names.q cn zn sn := by constructor <;> decide
theorem rs_distinct (n : Nat) : RowDistinct rs n := by
  constructor <;> (try {intro i hi}) <;> simp only [rs] <;> omega
theorem rs_below (n lo : Nat) (h : n+8 ≤ lo) : RowBelow rs n lo := by
  constructor <;> simp only [rs] <;> omega
theorem rs_block (n : Nat) : CoordBlock rs n := by constructor <;> simp [rs]

def program (F : FieldPresentation K) (n d : Nat) : Com :=
  smallCom (fieldMacros F) names.q cn zn sn pn rs n d

def cost (F : FieldPresentation K) (n d R : Nat) : Nat :=
  smallCost (fieldMacros F) rs n d R F.e ((Fintype.card K)^n)

/-- Real finite enumeration on the same canonical raw-row input as the large
controller. Numeric bounds are explicit; no execution oracle is an input. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) (h : RawInput F n l d S B M rows σ)
    (hspace : n+8 ≤ inStart (boxSize n d) 0) (hd : d < B) (hn : n < B)
    (hpow : (Fintype.card K)^n < B) :
    ∃τ,Run B (program F n d) σ τ (cost F n d rows.length) ∧
      τ.vars sn.ans=(if (smallFieldDecide F rows).1 then 1 else 0) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hpre : Pre F canonical names.q cn B S σ :=
    ⟨h.raw.slots,h.raw.zero,names_valid.q,cn_valid,
      h.raw.loaded.2.1 ▸ h.rowBound,by rw [h.raw.loaded.1,h.raw.loaded.2.1]; exact h.rowFit⟩
  obtain ⟨τ,hr,hans,hS,hv,ha,hi,ho⟩:=smallCom_run (fieldMacros F) names.q cn zn sn pn rs rows
    zn_valid sn_valid pn_valid (rs_distinct n) (rs_below n _ hspace) (rs_block n)
    (by decide) hd hn (by rw [←presentation_card F]; exact h.cardinal) (by rwa [←presentation_card F])
    h.raw.loaded hpre (by change σ.vars names.qr=F.p^F.e; rw [h.raw.cardinal,presentation_card F])
  exact ⟨τ,by simpa only [program,cost,←presentation_card F] using hr,hans,hi,ho⟩

theorem run_correct (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) (h : RawInput F n l d S B M rows σ)
    (hspace : n+8 ≤ inStart (boxSize n d) 0) (hd : d < B) (hn : n < B)
    (hpow : (Fintype.card K)^n < B) :
    ∃τ,Run B (program F n d) σ τ (cost F n d rows.length) ∧
      (τ.vars sn.ans=1 ↔ ∃x:Fin n → K,∀v∈rows,
        Problem18PolynomialCompression20261001.denseEval x (Problem18ArrayElimination20260929.read v)=0) ∧
      τ.vars sn.ans ≤ 1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hans,hi,ho⟩:=run F n l d S B M rows σ h hspace hd hn hpow
  refine ⟨τ,hr,?_,?_,hi,ho⟩
  · rw [←smallFieldDecide_correct F rows,hans]
    cases (smallFieldDecide F rows).1 <;> simp
  · rw [hans]; split <;> omega
end
end Mathproof.Problem18P34Control20261002Small
end

-- Module 1157/1686: Mathproof.Meta.Problem18P34Control20261002Fixed
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Control20261002Fixed
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseBatch20261002 Problem18ConcreteClauseSandbox20261002
open Problem18ConcreteLayoutBank20261002 Problem18ConcreteFixedLevelRoutine20261002
open Problem18RecursiveBankRebuild20261002 Problem18RecursiveWorkspace20261002
open Problem18ConcreteDescendantBudget20261002 Problem18ConcreteFixedStaticBounds20261002
open Problem18MacaulayAlgorithm20260930 Problem18FixedComponentTest20261001
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
open Problem18ConcreteFixedReferenceStatic20261002 Problem18IndexedSequencers20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The complete physical recursion invariant survives a destructive routine
that retains its two saved images and leaves a valid field base. -/
theorem transport (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ τ : Env)
    (h : Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows σ)
    (hb : Base F canonical B τ)
    (ha : ∀ a,a≠canonical.mem→a≠canonical.scratch→τ.arrs a=σ.arrs a)
    (hlen : ∀ a,(τ.arrs a).length=(σ.arrs a).length) (hi : τ.inp=σ.inp) :
    Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows τ := by
  obtain ⟨ρr,ρc,hr,hc,hrr,hrc⟩:=h.banks
  refine ⟨⟨ρr,ρc,hr,hc,?_,?_⟩,h.slots,h.words,?_,h.seven,h.cardinal,?_⟩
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
    (h : Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows σ)
    (hc : CoefficientImage F n d S B M (Fintype.card K) rows ρ)
    (hr : Ready F B ρ (config n M).memoryBank (config n M).layoutBank (config n M).count σ) :
    Reference (config n M) F n d B rows ρ := by
  have ht : ρ.InpBounded B := by simpa only [Env.InpBounded,hr.input] using h.tape
  have hauto:=Problem18RecursiveWorkspace20261002.reference F n l d S B M rows ρ hc h.slots h.words h.seven h.cardinal ht
  have hs : localSlots n d≤S:= (Nat.le_max_left _ _).trans
    ((local_le_envelope Problem18RecursiveWorkspace20261002.slotNeed n l d).trans h.slots)
  have hw : requiredWord n d<B:= (Nat.le_max_right _ _).trans_lt
    ((Nat.le_max_left _ _).trans_lt ((local_le_envelope Problem18RecursiveWorkspace20261002.wordNeed n l d).trans_lt h.words))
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
  simp only [Config.program,Problem18ConcreteFixedTestProgram20261002.program,scope_seq,scope_assign,true_and]
  apply scope_exists
  intro pat hp
  simp only [Problem18ConcreteFixedTestProgram20261002.patternProgram,
    Problem18ConcretePatternProgram20261002.program,scope_seq,scope_assign,true_and,
    Problem18ConcreteClauseBatch20261002.program]
  apply scope_exists
  intro cl hcl
  simp [Problem18ConcreteClauseBatch20261002.compile,Problem18ConcretePreparedClause20261002.program,
    Problem18ConcreteClauseSandbox20261002.program,Problem18ConcreteLayoutBank20261002.program,
    Problem18ConcreteArrayCopy20261002.program,Problem18ConcreteArrayCopy20261002.body]

theorem run (F : FieldPresentation K) (n l d S B M : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows σ) :
    ∃ τ,Run B ((config n M).program n d) σ τ ((config n M).fixedCost F n d rows.length) ∧
      τ.vars (config n M).fixedFlag=(if (fixedTest n d rows).1 then 1 else 0) ∧
      Problem18RecursiveWorkspace20261002.Loaded F n l d S B M rows τ ∧ τ.inp=σ.inp := by
  obtain ⟨ρr,ρc,hraw,hcoef,hrr,hrc⟩:=h.banks
  have href:=fixedReference F n l d S B M rows ρc σ h hcoef hrc
  let P:=config n M
  have hP:=config_valid n M
  obtain ⟨τ,hr0,hready',hflag⟩ := Problem18ConcreteFixedTestProgram20261002.run F n d (P.depth d) B rows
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
end Mathproof.Problem18P34Control20261002Fixed
end

-- Module 1158/1686: Mathproof.Meta.Problem18P34Control20261002Cost
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Control20261002Cost
open Problem18AllFormatRoot20260930 Problem18RecursiveWorkspaceCost20261002
open Problem18ConcreteFixedLevelRoutine20261002 Problem18IndexedSequencers20261002
open Problem18FixedComponentTest20261001 Problem18ComponentParameters20261001
open Problem18ComponentParametersGeom20261001 Problem18QuantifierElimination20261001
open Problem18QuantifiedFormulaElimination20261001 Problem18ConcreteFixedStaticBounds20261002
open Problem18IMPConcreteEliminationBounds20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def clauseCoeff {a b : Nat} (cl : Clause (Fin (a+b)) Int) (D : Nat) : Nat :=
  40+Problem18ConcreteClausePolynomial20261002.coefficient cl D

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
  have hc:=Problem18ConcreteClausePolynomial20261002.cost_bound F cl D
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have hM:M ≤ scale F M := (scale_bounds F M).2.1
  have hw:macroBudget F*((Fintype.card K).size+1) ≤ scale F M := by unfold scale; omega
  have ht:=Nat.mul_le_mul_left (Problem18ConcreteClausePolynomial20261002.coefficient cl D) hw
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
    (Problem18RecursiveBankRebuild20261002.config n M).fixedCost F n d R ≤ fixedCoeff n d*scale F M := by
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have ht:=mapped_bound (patternCostBound F n d (requiredDepth n d) M)
    (patternCoeff n d (requiredDepth n d)) (scale F M) h1
    (patterns (boxSize n (cpE n d))) (fun pat _=>pattern_bound F n d (requiredDepth n d) M pat)
  change 2+existsMappedCost (patternCostBound F n d (requiredDepth n d) M) (patterns (boxSize n (cpE n d))) ≤ _
  unfold fixedCoeff
  nlinarith
end
end Mathproof.Problem18P34Control20261002Cost
end

-- Module 1159/1686: Mathproof.Meta.Problem18P34Control20261002SmallCost
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Control20261002SmallCost
open Problem18P34Control20261002Small Problem18AllFormatRoot20260930
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18IMPConcreteEliminationBounds20261001
open Problem18RecursiveWorkspaceCost20261002 Problem18ClaudeMonomialCom20261001
open Problem18ClaudeRowCom20261001 Problem18ClaudeRowsZeroCom20261001
open Problem18ClaudeSmallCom20261001 Problem18ClaudeSmallLoop20261001
open Problem18ClaudeDigitsSlots20261001 Problem18ClaudeDigitsCom20261001
open Problem18ClaudeIMPConst20261001 Problem18DenseMonomialEnumeration20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def monoCoeff {n : Nat} (a : Fin n → Nat) : List (Fin n) → Nat
  | [] => 1
  | i::is => 40+(a i).size+monoCoeff a is

def rowCoeff {n : Nat} (d : Nat) : List (Fin (boundedExponents n d).length) → Nat
  | [] => 1
  | k::ks => 73+monoCoeff (expo d k) (List.finRange n)+rowCoeff d ks

def coefficient (n d R Q : Nat) : Nat :=
  200+20*n+(29*n+72+(rowCoeff d (List.finRange (boundedExponents n d).length)+52)*R)*Q

theorem mono_bound (F : FieldPresentation K) (M : Nat) {n : Nat} (a : Fin n → Nat) (xs : List (Fin n)) :
    monoStepsCost (fieldMacros F) a xs ≤ monoCoeff a xs*scale F M := by
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have hw:macroBudget F ≤ scale F M := (scale_bounds F M).2.2.2
  have hmul:(fieldMacros F).costMul ≤ scale F M := (concrete_costBound F).mul.trans hw
  induction xs with
  | nil => simpa [monoStepsCost,monoCoeff] using h1
  | cons i is ih =>
    have hp:100000*(F.e+1)^2 ≤ scale F M := by
      have hx:=Nat.le_mul_of_pos_right (1000000*(F.e+1)^2) (show 0<F.e*(F.p.size+1)+1 by omega)
      unfold macroBudget at hw; nlinarith
    have ht:=Nat.mul_le_mul_right ((a i).size+1) hp
    change 38+100000*(F.e+1)^2*((a i).size+1)+(fieldMacros F).costMul+monoStepsCost (fieldMacros F) a is ≤ _
    simp only [monoCoeff]
    nlinarith

theorem row_bound (F : FieldPresentation K) (M : Nat) {n : Nat} (d : Nat)
    (xs : List (Fin (boundedExponents n d).length)) :
    rowStepsCost (fieldMacros F) d 15 xs ≤ rowCoeff d xs*scale F M := by
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  have hw:macroBudget F ≤ scale F M := (scale_bounds F M).2.2.2
  have hmul:(fieldMacros F).costMul ≤ scale F M := (concrete_costBound F).mul.trans hw
  have hp:(fieldMacros F).costPoint ≤ scale F M := (concrete_costBound F).point.trans hw
  induction xs with
  | nil => simpa [rowStepsCost,rowCoeff] using h1
  | cons k ks ih =>
    have hm:=mono_bound F M (expo d k) (List.finRange n)
    simp only [rowStepsCost,rowStepCost,monoCost,rowCoeff]
    nlinarith

theorem cost_bound (F : FieldPresentation K) (n d R M Q : Nat) (hQ : (Fintype.card K)^n ≤ Q) :
    cost F n d R ≤ coefficient n d R Q*scale F M := by
  obtain ⟨h1,hM,he,hw⟩:=scale_bounds F M
  have hp:(fieldMacros F).costPoint ≤ scale F M := (concrete_costBound F).point.trans hw
  have hEq:(fieldMacros F).costEq ≤ scale F M := (concrete_costBound F).eq.trans hw
  have hr:=row_bound F M d (List.finRange (boundedExponents n d).length)
  have hrow: rowsZeroCost (fieldMacros F) n d R ≤
      ((rowCoeff d (List.finRange (boundedExponents n d).length)+52)*R+8)*scale F M := by
    unfold rowsZeroCost rowBodyCost rowCost
    nlinarith
  have hbody:smallBodyCost (fieldMacros F) n d R F.e+4 ≤
      (29*n+72+(rowCoeff d (List.finRange (boundedExponents n d).length)+52)*R)*scale F M := by
    unfold smallBodyCost digitsSlotsCost digitsCost
    nlinarith
  have hprod: (smallBodyCost (fieldMacros F) n d R F.e+4)*(Fintype.card K)^n ≤
      ((29*n+72+(rowCoeff d (List.finRange (boundedExponents n d).length)+52)*R)*scale F M)*Q :=
    Nat.mul_le_mul hbody hQ
  unfold cost smallCost smallLoopCost constCost coefficient
  simp only [rs,Lax13Proofs.Imp.Expr.size]
  nlinarith
end
end Mathproof.Problem18P34Control20261002SmallCost
end

-- Module 1160/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeTopControl20261001
section
/-! # The top-level decision as a static program

`decideT` (compute `q = p^e`, compare with the format threshold, then either enumerate the small
field or run the geometric recursion) compiled to a `Com`, with the field-size routine and the
small-field enumeration routine as parameters with specifications, on top of the level recursion of
`Problem18ClaudeControlLayer20261001`.  The threshold is a literal (format constant).
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeTopControl20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18ClaudeInterfaceRun20261001
open Mathproof.Problem18ClaudeControlLayer20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18BinaryPower20260930

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-- The two top-level routines: computing the field size into a register, and the small-field
enumeration writing the answer register. -/
structure TopRoutines (n : Nat) (T : Nat → Nat) extends LevelRoutines (K := K) n where
  /-- Register receiving `p^e`. -/
  q : String
  q_ne_answer : q ≠ answer
  /-- Field data of the presentation are in the registers of `σ`. -/
  FieldIn : FieldPresentation K → Env → Prop
  power : Com
  powerCost : Nat
  small : Nat → Com
  smallCost : Nat → Nat → Nat
  power_spec : ∀ (F : FieldPresentation K) (d B : Nat) (rows : List (DenseInput n d K)) (σ : Env),
    FieldIn F σ → Loaded (n + 1) d rows σ → Pre d B σ → ∃ τ : Env, Run B power σ τ powerCost ∧
      τ.vars q = F.p ^ F.e ∧ F.p ^ F.e < B ∧ FieldIn F τ ∧ Loaded (n + 1) d rows τ ∧ Pre d B τ
  small_spec : ∀ (F : FieldPresentation K) (d B : Nat) (rows : List (DenseInput n d K)) (σ : Env),
    FieldIn F σ → Loaded (n + 1) d rows σ → Pre d B σ → ∃ τ : Env, Run B (small d) σ τ (smallCost d rows.length) ∧
      τ.vars answer = (if (smallFieldDecide F rows).1 then 1 else 0)
  /-- The level routines keep the field data. -/
  feas_field : ∀ (F : FieldPresentation K) (d B : Nat) (rows : List (DenseInput n d K)) (σ τ : Env)
    (cost : Nat), FieldIn F σ → Run B (feas d) σ τ cost → FieldIn F τ
  /-- The level threshold of every format degree fits the word. -/
  thr_word : ∀ (d B : Nat) (σ : Env), Pre d B σ → levelThresholdT n T (n + 1) d < B

theorem cond_size_lit_var (x : String) (m : Nat) : (Cond.lt (.lit m) (.var x)).size = 3 := rfl

end Mathproof.Problem18ClaudeTopControl20261001
end

-- Module 1189/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudePrimitiveRelation20261001
section
/-! # A bounded relation for a linear combination of the coordinates (H4 from H2)

If `y₁, …, yₙ ∈ F` satisfy nonmonic relations over `K[t]` (`t` transcendental) of degree `≤ D`
in `yⱼ` and coefficient degree `≤ B`, then every `K`-linear combination `z = Σ cⱼ yⱼ` satisfies a
nonmonic relation over `K[t]` of coefficient degree `≤ D^n · (2nB + BD)`.

Proof: `wⱼ = aⱼ(t) yⱼ` is integral over `K[t]` with coefficient degrees `≤ BD`; `u = a(t) z`
(`a = Π aⱼ`) acts on the `K[t]`-span of the monomials `Π wⱼ^{αⱼ}`, `αⱼ < hⱼ`, by a matrix with
entries of degree `≤ (n-1)B + BD`; the determinant trick gives `χ(u) = 0` for its characteristic
polynomial, whose coefficients are bounded by `charpoly_coeff_natDegree_le'`; substituting
`u = a z` gives the relation.  Claude lane, 2026-10-02. -/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudePrimitiveRelation20261001
open Polynomial
open Mathproof.Problem18ClaudeCurveInputs20261001
open Mathproof.Problem18ClaudeCharpolyDegree20261001

/-! ## Integral form of one relation -/

section Integralize
variable {K : Type} {F : Type*} [Field K] [Field F] [Algebra K F]

/-- A monic relation `w^h + Σ_{k<h} c_k(t) w^k = 0` for `w = a(t) y`, `1 ≤ h ≤ D`,
`deg c_k ≤ B·D`. -/
theorem integralize {B D : ℕ} {t y : F} (ht : Transcendental K t)
    (hr : BoundedRelation K B D t y) :
    ∃ (h : ℕ) (a : Polynomial K) (c : Fin h → Polynomial K), 1 ≤ h ∧ h ≤ D ∧ a ≠ 0 ∧
      a.natDegree ≤ B ∧ (∀ k, (c k).natDegree ≤ B * D) ∧
      (aeval t a * y) ^ h + ∑ k : Fin h, aeval t (c k) * (aeval t a * y) ^ k.val = 0 := by
  obtain ⟨h, hD, c0, a, ha, haB, hc0, hrel⟩ := hr
  have hta : aeval t a ≠ 0 := fun h0 => ht ⟨a, ha, h0⟩
  have h1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hrel
      exact absurd hrel hta
    · exact hpos
  refine ⟨h, a, fun k => c0 k * a ^ (h - 1 - k.val), h1, hD, ha, haB, ?_, ?_⟩
  · intro k
    calc (c0 k * a ^ (h - 1 - k.val)).natDegree
        ≤ (c0 k).natDegree + (h - 1 - k.val) * a.natDegree := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          exact Nat.add_le_add_left (Polynomial.natDegree_pow_le) _
      _ ≤ B + (h - 1 - k.val) * B := Nat.add_le_add (hc0 k) (Nat.mul_le_mul_left _ haB)
      _ = (h - k.val) * B := by
          have hk := k.isLt
          rw [show h - k.val = 1 + (h - 1 - k.val) by omega, add_mul, one_mul]
      _ ≤ B * D := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  · have hmul := congrArg (fun x => aeval t a ^ (h - 1) * x) hrel
    simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
    rw [← hmul]
    congr 1
    · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel h1]
    · apply Finset.sum_congr rfl
      intro k _
      have hk := k.isLt
      have he : aeval t a ^ (h - 1) = aeval t a ^ (h - 1 - k.val) * aeval t a ^ k.val := by
        rw [← pow_add]; congr 1; omega
      rw [map_mul, map_pow, mul_pow, he]
      ring

end Integralize

/-! ## Multiplication by `w_j` on the monomials -/

section Monomials
variable {F : Type*} [Field F] {K : Type} [Field K] [Algebra K F]
variable {n : ℕ} (t : F) (h : Fin n → ℕ) (w : Fin n → F) (c : (j : Fin n) → Fin (h j) → Polynomial K)

/-- The monomial `Π wⱼ^{αⱼ}`. -/
def mono (α : (j : Fin n) → Fin (h j)) : F := ∏ j, w j ^ (α j : ℕ)

/-- The matrix of multiplication by `w j` on the monomials, with entries in `K[t]`. -/
def mulMat (j : Fin n) : Matrix ((l : Fin n) → Fin (h l)) ((l : Fin n) → Fin (h l)) (Polynomial K) :=
  fun α β =>
    if hlt : (α j : ℕ) + 1 < h j then (if β = Function.update α j ⟨(α j : ℕ) + 1, hlt⟩ then 1 else 0)
    else (if ∀ l, l ≠ j → β l = α l then -(c j (β j)) else 0)

theorem mono_update (α : (j : Fin n) → Fin (h j)) (j : Fin n) (v : Fin (h j)) :
    mono h w (Function.update α j v) = w j ^ (v : ℕ) * ∏ l ∈ Finset.univ.erase j, w l ^ (α l : ℕ) := by
  unfold mono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem mono_eq (α : (j : Fin n) → Fin (h j)) (j : Fin n) :
    mono h w α = w j ^ (α j : ℕ) * ∏ l ∈ Finset.univ.erase j, w l ^ (α l : ℕ) := by
  have := mono_update h w α j (α j)
  rwa [Function.update_eq_self] at this

theorem mulMat_spec (hw : ∀ j, w j ^ h j + ∑ k : Fin (h j), aeval t (c j k) * w j ^ k.val = 0)
    (j : Fin n) (α : (l : Fin n) → Fin (h l)) :
    w j * mono h w α = ∑ β, aeval t (mulMat h c j α β) * mono h w β := by
  classical
  by_cases hlt : (α j : ℕ) + 1 < h j
  · simp only [mulMat, dif_pos hlt]
    simp only [apply_ite (aeval t), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mono_update, mono_eq h w α j, ← mul_assoc, ← pow_succ']
  · simp only [mulMat, dif_neg hlt]
    have hj : (α j : ℕ) + 1 = h j := by have := (α j).isLt; omega
    -- the β with `β l = α l` for `l ≠ j` are exactly the updates of `α` at `j`
    have hfilter : (Finset.univ.filter fun β : (l : Fin n) → Fin (h l) => ∀ l, l ≠ j → β l = α l) =
        Finset.univ.image (fun v : Fin (h j) => Function.update α j v) := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hβ
        refine ⟨β j, ?_⟩
        funext l
        by_cases hl : l = j
        · subst hl; rw [Function.update_self]
        · rw [Function.update_of_ne hl, hβ l hl]
      · rintro ⟨v, rfl⟩ l hl
        rw [Function.update_of_ne hl]
    have hinj : Function.Injective (fun v : Fin (h j) => Function.update α j v) := by
      intro v v' hv
      have := congrFun hv j
      simpa using this
    simp only [apply_ite (aeval t), map_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter, hfilter, Finset.sum_image (fun v _ v' _ hv => hinj hv)]
    simp only [Function.update_self, mono_update]
    have hrest := hw j
    rw [mono_eq h w α j, ← mul_assoc, ← pow_succ', hj]
    have hsum : ∑ v : Fin (h j), aeval t (-c j v) * (w j ^ (v : ℕ) *
        ∏ l ∈ Finset.univ.erase j, w l ^ (α l : ℕ)) =
        -(∑ k : Fin (h j), aeval t (c j k) * w j ^ k.val) *
          ∏ l ∈ Finset.univ.erase j, w l ^ (α l : ℕ) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [map_neg]
      ring
    rw [hsum, eq_neg_of_add_eq_zero_left hrest]

end Monomials

/-! ## The determinant trick -/

section Determinant
variable {K : Type} {F : Type*} [Field K] [Field F] [Algebra K F]

theorem charpoly_eval_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (t u : F) (g : ι → F)
    (α0 : ι) (hg0 : g α0 = 1) (M : Matrix ι ι (Polynomial K))
    (hact : ∀ α, u * g α = ∑ β, aeval t (M α β) * g β) :
    (M.charpoly.map (aeval t : Polynomial K →ₐ[K] F).toRingHom).eval u = 0 := by
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
  apply (Matrix.exists_mulVec_eq_zero_iff).mp
  refine ⟨g, fun h0 => by simpa [hg0] using congrFun h0 α0, ?_⟩
  funext α
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, hact α]
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply]

end Determinant

/-! ## The relation of a linear combination -/

section Combination
variable {K : Type} {F : Type*} [Field K] [Field F] [Algebra K F]

/-- The coefficient bound for a combination of `n` coordinates. -/
def combBound (n B D : ℕ) : ℕ := D ^ n * (2 * n * B + B * D)

theorem combination_relation {B D : ℕ} {t : F} (ht : Transcendental K t) {n : ℕ}
    (y : Fin n → F) (hr : ∀ j, BoundedRelation K B D t (y j)) (cc : Fin n → K) :
    NonmonicRelation K (combBound n B D) t (∑ j, algebraMap K F (cc j) * y j) := by
  classical
  choose h a c h1 hD ha haB hc hw using fun j => integralize ht (hr j)
  set w : Fin n → F := fun j => aeval t (a j) * y j with hw_def
  let ι := (l : Fin n) → Fin (h l)
  let A : Fin n → Polynomial K := fun j => ∏ l ∈ Finset.univ.erase j, a l
  let b : Fin n → Polynomial K := fun j => Polynomial.C (cc j) * A j
  let M : Matrix ι ι (Polynomial K) := ∑ j, b j • mulMat h c j
  let atot : Polynomial K := ∏ j, a j
  set z : F := ∑ j, algebraMap K F (cc j) * y j with hz_def
  set u : F := aeval t atot * z with hu_def
  -- `u` in terms of the `w j`
  have hu : u = ∑ j, aeval t (b j) * w j := by
    rw [hu_def, hz_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsplit : atot = a j * A j := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    simp only [hw_def, b, hsplit, map_mul, Polynomial.aeval_C]
    ring
  -- the action on monomials
  have hact : ∀ α : ι, u * mono h w α = ∑ β, aeval t (M α β) * mono h w β := by
    intro α
    rw [hu, Finset.sum_mul]
    have hsp : ∀ j, aeval t (b j) * w j * mono h w α =
        ∑ β, aeval t (b j * mulMat h c j α β) * mono h w β := by
      intro j
      rw [mul_assoc, mulMat_spec t h w c hw j α, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      rw [map_mul (aeval t) (b j) (mulMat h c j α β)]
      ring
    simp only [hsp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    simp [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- entry degrees
  have hA : ∀ j, (A j).natDegree ≤ (n - 1) * B := by
    intro j
    refine le_trans (Polynomial.natDegree_prod_le (s := _) (f := _)) ?_
    refine (Finset.sum_le_sum fun l _ => haB l).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hMj : ∀ j α β, (mulMat h c j α β).natDegree ≤ B * D := by
    intro j α β
    simp only [mulMat]
    split_ifs <;> simp [hc]
  have hM : ∀ α β, (M α β).natDegree ≤ (n - 1) * B + B * D := by
    intro α β
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hMj j α β))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hA j)
  -- the determinant trick
  let α0 : ι := fun l => ⟨0, h1 l⟩
  have hg0 : mono h w α0 = 1 := by simp [mono, α0]
  have hχ := charpoly_eval_eq_zero t u (mono h w) α0 hg0 M hact
  set χ := M.charpoly with hχ_def
  set N := Fintype.card ι with hN_def
  have hχdeg : χ.natDegree = N := Matrix.charpoly_natDegree_eq_dim M
  have hχlead : χ.coeff N = 1 := by
    rw [← hχdeg]; exact (Matrix.charpoly_monic M).coeff_natDegree
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hχdeg, Finset.sum_range_succ,
    hχlead, map_one, one_mul, Finset.sum_range] at hχ
  -- the bound on the number of monomials
  have hNle : N ≤ D ^ n := by
    rw [hN_def, Fintype.card_pi]
    simp only [Fintype.card_fin]
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin n)) h D (fun j _ => hD j)
    simpa using this
  have hatot : atot.natDegree ≤ n * B := by
    refine le_trans (Polynomial.natDegree_prod_le (s := _) (f := _)) ?_
    refine (Finset.sum_le_sum fun l _ => haB l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hatot0 : atot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  -- the relation for `z`
  refine ⟨N, fun i => χ.coeff i * atot ^ (i : ℕ), atot ^ N, pow_ne_zero _ hatot0, ?_, ?_, ?_⟩
  · calc (atot ^ N).natDegree ≤ N * atot.natDegree := Polynomial.natDegree_pow_le
      _ ≤ N * (n * B) := Nat.mul_le_mul_left _ hatot
      _ ≤ D ^ n * (2 * n * B + B * D) := by
          apply Nat.mul_le_mul hNle
          nlinarith
  · intro i
    have hi := i.isLt
    calc (χ.coeff i * atot ^ (i : ℕ)).natDegree
        ≤ (χ.coeff i).natDegree + (i : ℕ) * atot.natDegree :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
      _ ≤ (N - i) * ((n - 1) * B + B * D) + (i : ℕ) * (n * B) :=
          Nat.add_le_add (charpoly_coeff_natDegree_le' M hM i) (Nat.mul_le_mul_left _ hatot)
      _ ≤ N * ((n - 1) * B + B * D + n * B) := by
          have e1 : (N - i) * ((n - 1) * B + B * D) ≤ N * ((n - 1) * B + B * D) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have e2 : (i : ℕ) * (n * B) ≤ N * (n * B) := Nat.mul_le_mul_right _ hi.le
          have e3 : N * ((n - 1) * B + B * D + n * B) =
              N * ((n - 1) * B + B * D) + N * (n * B) := mul_add _ _ _
          omega
      _ ≤ D ^ n * (2 * n * B + B * D) := by
          apply Nat.mul_le_mul hNle
          have : (n - 1) * B ≤ n * B := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          nlinarith
  · convert hχ using 1
    rw [add_comm, hu_def]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, mul_pow]
      ring
    · rw [map_pow, mul_pow]

end Combination

end Mathproof.Problem18ClaudePrimitiveRelation20261001
end
end

-- Module 1190/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudePrimitiveCombination20261001
section
/-! # Primitive elements as ground-field linear combinations

For a finite separable extension `E/F` generated by `x₁, …, xₙ` and a finite subfield `K ⊆ F`
with `|K| > [E:F]²`, some `K`-linear combination `Σ cⱼ xⱼ` generates `E` over `F`.  This is the
primitive element theorem with the coefficient taken from a prescribed finite field: the bad
coefficients for one pair `(α, β)` are at most `deg (minpoly α) · deg (minpoly β)` many, and the
pairs are combined one generator at a time.  The core step (`adjoin_pair_eq_of_good`) follows the
proof of `Field.primitive_element_inf_aux` in Mathlib with the coefficient made explicit.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Mathproof.Problem18ClaudePrimitiveCombination20261001
open Polynomial IntermediateField

/-! ## Counting the bad coefficients -/

section Count
variable {K E' : Type*} [Field K] [Fintype K] [Field E']

theorem exists_good_coefficient (ι : K →+* E') (α β : E') (sf sg : Multiset E') (a b : Nat)
    (hf : Multiset.card sf ≤ a) (hg : Multiset.card sg ≤ b) (hq : a * b < Fintype.card K) :
    ∃ c : K, ∀ α' ∈ sf, ∀ β' ∈ sg, -(α' - α) / (β' - β) ≠ ι c := by
  classical
  let t : Multiset E' := sf.bind fun α' => sg.map fun β' => -(α' - α) / (β' - β)
  let s : Finset E' := t.toFinset
  let s' : Finset K := s.preimage ι (fun x _ y _ h => ι.injective h)
  have ht : Multiset.card t ≤ a * b := by
    have h1 : Multiset.card t = (sf.map fun α' =>
        Multiset.card (sg.map fun β' => -(α' - α) / (β' - β))).sum := Multiset.card_bind _ _
    rw [h1]
    have h2 : ∀ x ∈ sf.map (fun α' => Multiset.card (sg.map fun β' => -(α' - α) / (β' - β))),
        x ≤ b := by
      intro x hx
      obtain ⟨α', -, rfl⟩ := Multiset.mem_map.mp hx
      rw [Multiset.card_map]; exact hg
    have h3 := Multiset.sum_le_card_nsmul _ b h2
    rw [Multiset.card_map, smul_eq_mul] at h3
    exact h3.trans (Nat.mul_le_mul_right b hf)
  have hs : s.card ≤ a * b := (Multiset.toFinset_card_le t).trans ht
  have hs' : s'.card ≤ a * b := by
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans hs
  by_contra hcon
  push Not at hcon
  have hall : ∀ c : K, c ∈ s' := by
    intro c
    obtain ⟨α', hα', β', hβ', h⟩ := hcon c
    simp only [s', s, t, Finset.mem_preimage, Multiset.mem_toFinset, Multiset.mem_bind,
      Multiset.mem_map]
    exact ⟨α', hα', β', hβ', h⟩
  have huniv : (Finset.univ : Finset K) ⊆ s' := fun c _ => hall c
  have := Finset.card_le_card huniv
  rw [Finset.card_univ] at this
  omega

end Count

/-! ## One pair with an explicit coefficient -/

section Pair
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] (α β : E)

/-- The bad-coefficient condition of Mathlib's `primitive_element_inf_aux`, stated for an explicit
`c`. -/
def GoodCoefficient (c : F) : Prop :=
  ∀ α' ∈ ((minpoly F α).map ((algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E)))).comp
      (algebraMap F E))).roots,
    ∀ β' ∈ ((minpoly F β).map ((algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E)))).comp
      (algebraMap F E))).roots,
      -(α' - algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E))) α) /
        (β' - algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E))) β) ≠
        ((algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E)))).comp
          (algebraMap F E)) c

/-- Mathlib's core step with the coefficient made explicit. -/
theorem adjoin_pair_eq_of_good [Algebra.IsSeparable F E] (c : F) (hc : GoodCoefficient F α β c) :
    F⟮α, β⟯ = F⟮α + c • β⟯ := by
  have hα := Algebra.IsSeparable.isIntegral F α
  have hβ := Algebra.IsSeparable.isIntegral F β
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (SplittingField (g.map ιFE))
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    apply le_antisymm
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  classical
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (C γ - C (ιFE c) * X)) (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, p_linear,
        mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero)]
    rw [finale]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ (.map (Algebra.IsSeparable.isSeparable F β))
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map_algebraMap, minpoly.aeval]
  have h_splits : Splits (h.map ιEE') := by
    rw [← Polynomial.gcd_map]
    exact (SplittingField.splits _).of_dvd (map_ne_zero map_g_ne_zero)
      (EuclideanDomain.gcd_dvd_right _ _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, map_add, map_mul, RingHom.comp_apply]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert! (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
    congr

/-- A good coefficient exists in any finite subfield larger than the product of the degrees. -/
theorem exists_pair_coefficient (K : Type*) [Field K] [Fintype K] [Algebra K F]
    [Algebra.IsSeparable F E]
    (hq : (minpoly F α).natDegree * (minpoly F β).natDegree < Fintype.card K) :
    ∃ c : K, F⟮α, β⟯ = F⟮α + algebraMap K F c • β⟯ := by
  classical
  obtain ⟨c, hc⟩ := exists_good_coefficient
    (((algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E)))).comp
      (algebraMap F E)).comp (algebraMap K F))
    (algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E))) α)
    (algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E))) β)
    ((minpoly F α).map ((algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E)))).comp
      (algebraMap F E))).roots
    ((minpoly F β).map ((algebraMap E (SplittingField ((minpoly F β).map (algebraMap F E)))).comp
      (algebraMap F E))).roots
    (minpoly F α).natDegree (minpoly F β).natDegree
    ((card_roots' _).trans natDegree_map_le) ((card_roots' _).trans natDegree_map_le) hq
  exact ⟨c, adjoin_pair_eq_of_good F α β (algebraMap K F c) hc⟩

end Pair

/-! ## Iterating over a family of generators -/

section Family
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] (K : Type*) [Field K] [Fintype K] [Algebra K F]

theorem natDegree_minpoly_le (a : E) : (minpoly F a).natDegree ≤ Module.finrank F E :=
  minpoly.natDegree_le a

theorem exists_primitive_combination (hq : Module.finrank F E * Module.finrank F E < Fintype.card K) :
    ∀ (n : Nat) (x : Fin n → E), ∃ c : Fin n → K,
      adjoin F (Set.range x) = F⟮∑ j, algebraMap K F (c j) • x j⟯ := by
  intro n
  induction n with
  | zero =>
    intro x
    refine ⟨fun i => i.elim0, ?_⟩
    rw [Set.range_eq_empty, Finset.univ_eq_empty, Finset.sum_empty, adjoin_zero, adjoin_empty]
  | succ n ih =>
    intro x
    obtain ⟨c, hc⟩ := ih (Fin.tail x)
    set y : E := ∑ j, algebraMap K F (c j) • Fin.tail x j with hy
    have hrange : Set.range x = insert (x 0) (Set.range (Fin.tail x)) := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      exact Fin.range_cons _ _
    have hpair : adjoin F (Set.range x) = F⟮x 0, y⟯ := by
      rw [hrange, ← adjoin_insert_adjoin, hc, adjoin_insert_adjoin]
    have hdeg : (minpoly F (x 0)).natDegree * (minpoly F y).natDegree < Fintype.card K :=
      lt_of_le_of_lt (Nat.mul_le_mul (natDegree_minpoly_le F (x 0)) (natDegree_minpoly_le F y)) hq
    obtain ⟨d, hd⟩ := exists_pair_coefficient F (x 0) y K hdeg
    refine ⟨Fin.cons 1 (fun j => d * c j), ?_⟩
    rw [hpair, hd]
    congr 2
    rw [Fin.sum_univ_succ, Fin.cons_zero, map_one, one_smul, hy, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.cons_succ, map_mul, mul_smul]
    rfl

end Family

end Mathproof.Problem18ClaudePrimitiveCombination20261001
end

-- Module 1191/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCurveFromCoords20261001
section
/-! # Curve case of item 10 from H1, H2, H3 (H4 derived)

The primitive element `z = Σ cⱼ yⱼ` (`Problem18ClaudePrimitiveCombination20261001`, needs
`|K| > Dg²`) has a bounded relation by `combination_relation`, so the curve case needs only the
Weil lower bound (H1), the coordinate relations (H2) and the degree bound (H3):

  `curvePoint_of_coords : WeilLower K → CoordRelations n dd B Dg → CoordDegree n dd Dg →
     ∀ fs, Bounded dd fs → IrredDimT L fs 1 → curveQcCoords n B Dg < |K| → ∃ x, …`.

Claude lane, 2026-10-02. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudeCurveFromCoords20261001
open MvPolynomial
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudePointBridgeT20261001
open Mathproof.Problem18ClaudeCurveInputs20261001
open Mathproof.Problem18ClaudePrimitiveRelation20261001

/-! ## The primitive element with its relation, on an abstract field -/

section Generic
variable {K : Type} [Field K] [Fintype K] {F : Type*} [Field F] [Algebra K F]

theorem primitive_of_relations {n : ℕ} (y : Fin n → F) (i : Fin n)
    (ht : Transcendental K (y i))
    [FiniteDimensional (IntermediateField.adjoin K {y i}) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K {y i}) F]
    (hgen : IntermediateField.adjoin K (Set.range y) = ⊤) {B D : ℕ}
    (hr : ∀ j, BoundedRelation K B D (y i) (y j)) (hdeg : degOver K (y i) ≤ D)
    (hq : D * D < Fintype.card K) :
    ∃ z : F, GeneratesWith K (y i) z ∧ NonmonicRelation K (combBound n B D) (y i) z := by
  classical
  set E := IntermediateField.adjoin K {y i} with hE
  have hfr : Module.finrank E F * Module.finrank E F < Fintype.card K :=
    lt_of_le_of_lt (Nat.mul_le_mul hdeg hdeg) hq
  obtain ⟨cc, hcc⟩ :=
    Problem18ClaudePrimitiveCombination20261001.exists_primitive_combination E K hfr n y
  have hz : (∑ j, algebraMap K E (cc j) • y j) = ∑ j, algebraMap K F (cc j) * y j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  refine ⟨∑ j, algebraMap K F (cc j) * y j, ?_, combination_relation ht y hr cc⟩
  rw [← hz]
  unfold GeneratesWith
  apply top_unique
  rw [← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : y j ∈ IntermediateField.adjoin E (Set.range y) :=
    IntermediateField.subset_adjoin E _ (Set.mem_range_self j)
  rw [hcc] at hmem
  have hres := IntermediateField.adjoin_adjoin_left K {y i}
    ({∑ j, algebraMap K E (cc j) • y j} : Set F)
  rw [Set.singleton_union] at hres
  rw [← hres]
  exact hmem

end Generic

/-! ## The curve case -/

section Assembly
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-- Field-size threshold for the curve case with H4 derived. -/
def curveQcCoords (n B Dg : ℕ) : ℕ := max (curveQc n B (combBound n B Dg) Dg) (Dg * Dg)

/-- **Curve case of item 10** from the Weil lower bound (H1), the coordinate relations (H2) and
the degree bound (H3). -/
theorem curvePoint_of_coords (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (n dd B Dg : ℕ)
    (hW : WeilLower K) (hrel : CoordRelations (K := K) (L := L) n dd B Dg)
    (hdeg : CoordDegree (K := K) (L := L) n dd Dg) :
    ∀ fs : List (MvPolynomial (Fin n) K), Bounded dd fs → IrredDimT L fs 1 →
      curveQcCoords n B Dg < Fintype.card K → ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0 := by
  classical
  intro fs hb hirr hQ
  obtain ⟨P, hP, hdim⟩ := hirr
  have hmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
    rw [hP]; exact Set.mem_singleton P
  haveI : P.IsPrime := hmem.isPrime
  have hfix0 := unique_component_fixed L fs P hP
  have hfix : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P := by
    ext x
    have hx := Ideal.ext_iff.mp hfix0 x
    rw [Ideal.mem_comap] at hx ⊢
    exact hx
  have hdim1 : Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) = 1 := by
    rw [hdim]; norm_num
  haveI : FunctionField.IsFullConstantField K (CoordinateField (K := K) P) := fullConstants P hfix
  obtain ⟨i, hti, hfin, hsep⟩ :=
    Problem18FixedCurveOriginalCoordinate20261001.exists_original_separating_coordinate P hfix hdim1
  haveI := hfin
  haveI := hsep
  have hS : ∀ f ∈ systemSet fs, aeval (coordinate (K := K) P) f = 0 := fun f hf =>
    coordinate_relation P f (hmem.1.2 (Ideal.subset_span ⟨f, hf, rfl⟩))
  have hQ1 : curveQc n B (combBound n B Dg) Dg < Fintype.card K :=
    lt_of_le_of_lt (le_max_left _ _) hQ
  have hQ2 : Dg * Dg < Fintype.card K := lt_of_le_of_lt (le_max_right _ _) hQ
  have hnum := curveQc_spec n B (combBound n B Dg) Dg (Fintype.card K) hQ1
  rw [← Nat.card_eq_fintype_card] at hnum
  have hr := hrel fs hb P hP hdim1 i hti
  have hd := hdeg fs hb P hP hdim1 i hti
  have hprim := primitive_of_relations (coordinate (K := K) P) i hti
    (Problem18FixedCurveOriginalCoordinate20261001.coordinate_adjoin_eq_top P) hr hd hQ2
  obtain ⟨x, hx⟩ := point_of_separating_coordinate (CoordinateField (K := K) P)
    (coordinate (K := K) P) i hti B (combBound n B Dg) Dg hr hd hprim hW hnum (systemSet fs) hS
  exact ⟨x, fun f hf => hx f hf⟩

end Assembly

end Mathproof.Problem18ClaudeCurveFromCoords20261001
end
end

-- Module 1192/1686: Mathproof.Meta.Problem18Claude.Problem18AlgClosedTensorDomain20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Tensor products over an algebraically closed field (item 10, B2-e support)

(T2) If `k` is algebraically closed and `A`, `B` are `k`-domains, then `B ⊗[k] A` is a domain.
Proof: reduce `B` to a finitely generated subalgebra (flatness); write elements in a `k`-basis of
`A`; evaluate at the `k`-points `B → B/m ≅ k` (Zariski's lemma); the product of a nonzero
coefficient of each factor lies in every maximal ideal, hence in the Jacobson radical of `0`,
which is `0` since `B` is a reduced Jacobson ring. -/

namespace Mathproof.Problem18AlgClosedTensorDomain20261001

open scoped TensorProduct

section T2

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Every maximal ideal of a finitely generated algebra over an algebraically closed field is the
kernel of a `k`-point. -/
theorem exists_algHom_ker_eq {B : Type*} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (m : Ideal B) [m.IsMaximal] : ∃ φ : B →ₐ[k] k, ∀ c : B, φ c = 0 ↔ c ∈ m := by
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  haveI : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  have hbij : Function.Bijective (algebraMap k (B ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), fun c => ?_⟩
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _
    e.symm.injective, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- Evaluation of `B ⊗ A` at a `k`-point of `B`. -/
noncomputable def evalAt {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : B →ₐ[k] k) : B ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id k A))

theorem evalAt_tmul {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : B →ₐ[k] k) (c : B) (a : A) : evalAt φ (c ⊗ₜ[k] a) = φ c • a := by
  simp [evalAt, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul]

omit [IsAlgClosed k] in
/-- Expansion in the basis induced by a `k`-basis of `A`. -/
theorem eq_sum_tmul {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {ι : Type*} (bA : Module.Basis ι k A) (z : B ⊗[k] A) :
    z = ∑ i ∈ ((Algebra.TensorProduct.basis B bA).repr z).support,
      ((Algebra.TensorProduct.basis B bA).repr z i) ⊗ₜ[k] bA i := by
  conv_lhs => rw [← (Algebra.TensorProduct.basis B bA).linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Algebra.TensorProduct.basis_repr_symm_apply' bA _ i

/-- If the evaluation at `φ` vanishes, every coefficient vanishes at `φ`. -/
theorem coeff_eval_zero {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {ι : Type*} (bA : Module.Basis ι k A) (φ : B →ₐ[k] k) (z : B ⊗[k] A) (hz : evalAt φ z = 0)
    (i : ι) : φ ((Algebra.TensorProduct.basis B bA).repr z i) = 0 := by
  classical
  by_cases hi : i ∈ ((Algebra.TensorProduct.basis B bA).repr z).support
  · have h1 : ∑ j ∈ ((Algebra.TensorProduct.basis B bA).repr z).support,
        φ ((Algebra.TensorProduct.basis B bA).repr z j) • bA j = 0 := by
      rw [eq_sum_tmul bA z, map_sum] at hz
      simpa only [evalAt_tmul] using hz
    exact linearIndependent_iff'.mp bA.linearIndependent _
      (fun j => φ ((Algebra.TensorProduct.basis B bA).repr z j)) h1 i hi
  · rw [Finsupp.notMem_support_iff.mp hi, map_zero]

/-- (T2), finitely generated case. -/
theorem eq_zero_or_eq_zero_of_finiteType {A B : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] (x y : B ⊗[k] A)
    (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  have bA : Module.Basis _ k A := Module.Basis.ofVectorSpace k A
  have hcx : (Algebra.TensorProduct.basis B bA).repr x ≠ 0 := fun h =>
    hx ((Algebra.TensorProduct.basis B bA).repr.injective (h.trans (map_zero _).symm))
  have hcy : (Algebra.TensorProduct.basis B bA).repr y ≠ 0 := fun h =>
    hy ((Algebra.TensorProduct.basis B bA).repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hcx
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hcy
  have hi' := Finsupp.mem_support_iff.mp hi
  have hj' := Finsupp.mem_support_iff.mp hj
  have hc0 := mul_ne_zero hi' hj'
  haveI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hjac : (⊥ : Ideal B).jacobson = ⊥ := IsJacobsonRing.out ‹_› Ideal.isRadical_bot
  apply hc0
  rw [← Ideal.mem_bot, ← hjac]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  haveI : m.IsMaximal := hm.2
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) m
  have hprod : evalAt φ x * evalAt φ y = 0 := by rw [← map_mul, hxy, map_zero]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Ideal.mul_mem_right _ _ ((hφ _).mp (coeff_eval_zero bA φ x h i))
  · exact Ideal.mul_mem_left _ _ ((hφ _).mp (coeff_eval_zero bA φ y h j))

omit [IsAlgClosed k] in
/-- `B₀ ⊗ A → B ⊗ A` is injective for a subalgebra `B₀ ≤ B` (flatness over a field). -/
theorem map_val_injective {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (B0 : Subalgebra k B) :
    Function.Injective (Algebra.TensorProduct.map B0.val (AlgHom.id k A)) := by
  have heq : (Algebra.TensorProduct.map B0.val (AlgHom.id k A) : B0 ⊗[k] A → B ⊗[k] A) =
      (B0.val.toLinearMap.rTensor A : B0 ⊗[k] A → B ⊗[k] A) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b a => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  rw [heq]
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := A) B0.val.toLinearMap
    Subtype.val_injective

/-- Every element of `B ⊗ A` comes from `B₀ ⊗ A` for every finitely generated subalgebra `B₀`
containing a suitable finite set. -/
theorem exists_fg_preimage {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (z : B ⊗[k] A) : ∃ s : Finset B, ∀ t : Finset B, s ⊆ t →
      ∃ z' : Algebra.adjoin k (t : Set B) ⊗[k] A,
        Algebra.TensorProduct.map (Algebra.adjoin k (t : Set B)).val (AlgHom.id k A) z' = z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun t _ => ⟨0, map_zero _⟩⟩
  | tmul b a =>
    refine ⟨{b}, fun t ht => ⟨⟨b, Algebra.subset_adjoin (Finset.mem_coe.mpr
      (ht (Finset.mem_singleton_self b)))⟩ ⊗ₜ[k] a, ?_⟩⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  | add x y hx hy =>
    obtain ⟨s1, h1⟩ := hx
    obtain ⟨s2, h2⟩ := hy
    refine ⟨s1 ∪ s2, fun t ht => ?_⟩
    obtain ⟨x', hx'⟩ := h1 t (Finset.union_subset_left ht)
    obtain ⟨y', hy'⟩ := h2 t (Finset.union_subset_right ht)
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩

/-- (T2): over an algebraically closed field, the tensor product of two domains has no zero
divisors. -/
theorem noZeroDivisors_tensor {A B : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] : NoZeroDivisors (B ⊗[k] A) := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  obtain ⟨s1, h1⟩ := exists_fg_preimage (k := k) x
  obtain ⟨s2, h2⟩ := exists_fg_preimage (k := k) y
  obtain ⟨x', hx'⟩ := h1 (s1 ∪ s2) Finset.subset_union_left
  obtain ⟨y', hy'⟩ := h2 (s1 ∪ s2) Finset.subset_union_right
  haveI : Algebra.FiniteType k (Algebra.adjoin k ((s1 ∪ s2 : Finset B) : Set B)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have hinj := map_val_injective (A := A) (Algebra.adjoin k ((s1 ∪ s2 : Finset B) : Set B))
  have h0 : x' * y' = 0 := hinj (by rw [map_mul, hx', hy', hxy, map_zero])
  rcases eq_zero_or_eq_zero_of_finiteType _ _ h0 with h | h
  · left
    rw [← hx', h, map_zero]
  · right
    rw [← hy', h, map_zero]

theorem isDomain_tensor {A B : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] : IsDomain (B ⊗[k] A) := by
  haveI : NoZeroDivisors (B ⊗[k] A) := noZeroDivisors_tensor
  haveI : Nontrivial (B ⊗[k] A) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right k B A
      (algebraMap k B).injective
  exact NoZeroDivisors.to_isDomain _

end T2

section T1

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- (T1-core) If every element of `F` integral over `E` comes from `E`, irreducible monic
polynomials over `E` stay irreducible over `F`. No separability is needed. -/
theorem irreducible_map_of_isIntegral_mem
    (hE : ∀ a : F, IsIntegral E a → a ∈ Set.range (algebraMap E F))
    {f : Polynomial E} (hm : f.Monic) (hf : Irreducible f) :
    Irreducible (f.map (algebraMap E F)) := by
  have hinj := Polynomial.map_injective (algebraMap E F) (algebraMap E F).injective
  have hmF : (f.map (algebraMap E F)).Monic := hm.map _
  rw [hmF.irreducible_iff_natDegree]
  refine ⟨fun h1 => hf.not_isUnit ?_, fun g h hg hh hgh => ?_⟩
  · have : f = 1 := hinj (by rw [h1, Polynomial.map_one])
    rw [this]
    exact isUnit_one
  · have hlift : ∀ q : Polynomial F, q.Monic → q ∣ f.map (algebraMap E F) →
        ∃ q0 : Polynomial E, q0.map (algebraMap E F) = q := by
      intro q hq hdvd
      have hl : q ∈ Polynomial.lifts (algebraMap E F) := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro n
        exact hE _ (Polynomial.isIntegral_coeff_of_dvd f q hm hq hdvd n)
      obtain ⟨q0, hq0⟩ := hl
      exact ⟨q0, hq0⟩
    obtain ⟨g0, hg0⟩ := hlift g hg ⟨h, hgh.symm⟩
    obtain ⟨h0, hh0⟩ := hlift h hh ⟨g, by rw [← hgh, mul_comm]⟩
    have hprod : g0 * h0 = f := hinj (by rw [Polynomial.map_mul, hg0, hh0, hgh])
    have hg0m : g0.Monic :=
      Polynomial.monic_of_injective (algebraMap E F).injective (by rw [hg0]; exact hg)
    have hh0m : h0.Monic :=
      Polynomial.monic_of_injective (algebraMap E F).injective (by rw [hh0]; exact hh)
    rcases (hm.irreducible_iff_natDegree.mp hf).2 g0 h0 hg0m hh0m hprod with h1 | h1
    · left
      rw [← hg0, Polynomial.natDegree_map]
      exact h1
    · right
      rw [← hh0, Polynomial.natDegree_map]
      exact h1

/-- (Lemma A) If `L = E(α)` with `α` integral, and `E` is integrally closed in the field `F`, then
`L ⊗[E] F` is a field. -/
theorem isField_tensor_of_adjoin_eq_top
    (hE : ∀ a : F, IsIntegral E a → a ∈ Set.range (algebraMap E F))
    {L : Type*} [Field L] [Algebra E L] (α : L) (hα : IsIntegral E α)
    (htop : IntermediateField.adjoin E {α} = ⊤) : IsField (L ⊗[E] F) := by
  classical
  have hirr : Irreducible ((minpoly E α).map (algebraMap E F)) :=
    irreducible_map_of_isIntegral_mem hE (minpoly.monic hα) (minpoly.irreducible hα)
  haveI : Fact (Irreducible ((minpoly E α).map (algebraMap E F))) := ⟨hirr⟩
  haveI : Nontrivial (L ⊗[E] F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right E L F
      (algebraMap E L).injective
  let i : F →+* L ⊗[E] F := (Algebra.TensorProduct.includeRight : F →ₐ[E] L ⊗[E] F).toRingHom
  have hi : i.comp (algebraMap E F) = algebraMap E (L ⊗[E] F) :=
    RingHom.ext fun c => (Algebra.TensorProduct.includeRight : F →ₐ[E] L ⊗[E] F).commutes c
  have hroot : ((minpoly E α).map (algebraMap E F)).eval₂ i (α ⊗ₜ[E] (1 : F)) = 0 := by
    rw [Polynomial.eval₂_map, hi, ← Polynomial.aeval_def]
    have h1 : (α ⊗ₜ[E] (1 : F)) = (Algebra.TensorProduct.includeLeft : L →ₐ[E] L ⊗[E] F) α := rfl
    rw [h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let ψ : AdjoinRoot ((minpoly E α).map (algebraMap E F)) →+* L ⊗[E] F :=
    AdjoinRoot.lift i (α ⊗ₜ[E] (1 : F)) hroot
  have hψroot : ψ (AdjoinRoot.root _) = α ⊗ₜ[E] (1 : F) := AdjoinRoot.lift_root hroot
  have hψof : ∀ b : F, ψ (AdjoinRoot.of _ b) = (1 : L) ⊗ₜ[E] b := fun b =>
    AdjoinRoot.lift_of hroot
  have hinj : Function.Injective ψ := ψ.injective
  have hconst : ∀ c : E, (Algebra.TensorProduct.includeLeft : L →ₐ[E] L ⊗[E] F)
      (algebraMap E L c) ∈ ψ.range := by
    intro c
    refine ⟨AdjoinRoot.of _ (algebraMap E F c), ?_⟩
    rw [hψof, AlgHom.commutes]
    exact ((Algebra.TensorProduct.includeRight : F →ₐ[E] L ⊗[E] F).commutes c)
  have hpoly : ∀ p : Polynomial E,
      (Algebra.TensorProduct.includeLeft : L →ₐ[E] L ⊗[E] F) (Polynomial.aeval α p) ∈ ψ.range := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      rw [Polynomial.aeval_C]
      exact hconst c
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | monomial n c _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow]
      refine mul_mem (hconst c) (pow_mem ?_ _)
      exact ⟨AdjoinRoot.root _, hψroot⟩
  have hL : ∀ l : L, l ⊗ₜ[E] (1 : F) ∈ ψ.range := by
    intro l
    have hl : l ∈ (IntermediateField.adjoin E {α}).toSubalgebra := by
      rw [htop]
      trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hl
    obtain ⟨p, rfl⟩ := hl
    exact hpoly p
  have hrange : ∀ z : L ⊗[E] F, z ∈ ψ.range := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul l b =>
      have h1 : l ⊗ₜ[E] b = (l ⊗ₜ[E] (1 : F)) * ((1 : L) ⊗ₜ[E] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1]
      exact mul_mem (hL l) ⟨AdjoinRoot.of _ b, hψof b⟩
    | add x y hx hy => exact add_mem hx hy
  have hsurj : Function.Surjective ψ := fun z => RingHom.mem_range.mp (hrange z)
  exact MulEquiv.isField (Field.toIsField _)
    (RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm.toMulEquiv

end T1

section TPrime

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- Expansion in the basis induced by an `E`-basis of the right factor. -/
theorem eq_sum_tmul_right {K : Type*} [CommRing K] [Algebra E K] {ι : Type*}
    (bF : Module.Basis ι E F) (z : K ⊗[E] F) :
    z = ∑ i ∈ ((Algebra.TensorProduct.basis K bF).repr z).support,
      ((Algebra.TensorProduct.basis K bF).repr z i) ⊗ₜ[E] bF i := by
  conv_lhs => rw [← (Algebra.TensorProduct.basis K bF).linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Algebra.TensorProduct.basis_repr_symm_apply' bF _ i

/-- `L ⊗ F → K ⊗ F` is injective for an intermediate field `L` of `K / E`. -/
theorem map_val_injective_field {K : Type*} [Field K] [Algebra E K]
    (L : IntermediateField E K) :
    Function.Injective (Algebra.TensorProduct.map L.val (AlgHom.id E F)) := by
  have heq : (Algebra.TensorProduct.map L.val (AlgHom.id E F) : L ⊗[E] F → K ⊗[E] F) =
      (L.val.toLinearMap.rTensor F : L ⊗[E] F → K ⊗[E] F) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b a => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  rw [heq]
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := F) L.val.toLinearMap
    Subtype.val_injective

/-- (T′) If `E` is integrally closed in the field `F` and `K / E` is algebraic, every element of
`K ⊗[E] F` is nilpotent or a unit. -/
theorem isNilpotent_or_isUnit
    (hE : ∀ a : F, IsIntegral E a → a ∈ Set.range (algebraMap E F))
    {K : Type*} [Field K] [Algebra E K] [Algebra.IsAlgebraic E K] (z : K ⊗[E] F) :
    IsNilpotent z ∨ IsUnit z := by
  classical
  obtain ⟨q, hq⟩ := ExpChar.exists E
  haveI : Nontrivial (K ⊗[E] F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right E K F
      (algebraMap E K).injective
  haveI : ExpChar (K ⊗[E] F) q :=
    expChar_of_injective_algebraMap (algebraMap E (K ⊗[E] F)).injective q
  have bF : Module.Basis _ E F := Module.Basis.ofVectorSpace E F
  have hsep : ∀ i, ∃ n : ℕ, (Algebra.TensorProduct.basis K bF).repr z i ^ q ^ n ∈
      separableClosure E K := by
    intro i
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure E K) q
      ((Algebra.TensorProduct.basis K bF).repr z i)
    refine ⟨n, ?_⟩
    rw [← hy]
    exact y.2
  choose n hn using hsep
  obtain ⟨N, hN⟩ : ∃ N, N = ((Algebra.TensorProduct.basis K bF).repr z).support.sup n := ⟨_, rfl⟩
  have hNmem : ∀ i ∈ ((Algebra.TensorProduct.basis K bF).repr z).support,
      (Algebra.TensorProduct.basis K bF).repr z i ^ q ^ N ∈ separableClosure E K := by
    intro i hi
    have hle : n i ≤ N := hN ▸ Finset.le_sup (f := n) hi
    have hpow : q ^ N = q ^ n i * q ^ (N - n i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, pow_mul]
    exact pow_mem (hn i) _
  obtain ⟨S, hS⟩ : ∃ S : Finset K, S = ((Algebra.TensorProduct.basis K bF).repr z).support.image
      (fun i => (Algebra.TensorProduct.basis K bF).repr z i ^ q ^ N) := ⟨_, rfl⟩
  haveI : FiniteDimensional E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral)
  haveI : Algebra.IsSeparable E (IntermediateField.adjoin E (S : Set K)) := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    intro x hx
    rw [hS] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_separableClosure_iff.mp (hNmem i hi)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E (IntermediateField.adjoin E (S : Set K))
  have hfield : IsField (IntermediateField.adjoin E (S : Set K) ⊗[E] F) :=
    isField_tensor_of_adjoin_eq_top hE α (Algebra.IsIntegral.isIntegral α) hα
  have hιinj := map_val_injective_field (F := F) (IntermediateField.adjoin E (S : Set K))
  have hmemL : ∀ i ∈ ((Algebra.TensorProduct.basis K bF).repr z).support,
      (Algebra.TensorProduct.basis K bF).repr z i ^ q ^ N ∈
        IntermediateField.adjoin E (S : Set K) := fun i hi =>
    IntermediateField.subset_adjoin E _
      (Finset.mem_coe.mpr (hS ▸ Finset.mem_image_of_mem _ hi))
  obtain ⟨w, hw⟩ : ∃ w : IntermediateField.adjoin E (S : Set K) ⊗[E] F,
      Algebra.TensorProduct.map (IntermediateField.adjoin E (S : Set K)).val (AlgHom.id E F) w =
        z ^ q ^ N := by
    refine ⟨∑ i ∈ ((Algebra.TensorProduct.basis K bF).repr z).support.attach,
      (⟨(Algebra.TensorProduct.basis K bF).repr z i ^ q ^ N, hmemL i i.2⟩ :
        IntermediateField.adjoin E (S : Set K)) ⊗ₜ[E] (bF i ^ q ^ N), ?_⟩
    rw [map_sum]
    have hz : z ^ q ^ N = iterateFrobenius (K ⊗[E] F) q N z := by
      rw [iterateFrobenius_def]
    rw [hz]
    conv_rhs => rw [eq_sum_tmul_right bF z, map_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterateFrobenius_def, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    rfl
  by_cases hw0 : w = 0
  · left
    exact ⟨q ^ N, by rw [← hw, hw0, map_zero]⟩
  · right
    obtain ⟨w', hw'⟩ := hfield.mul_inv_cancel hw0
    have hu : IsUnit (z ^ q ^ N) := by
      rw [← hw]
      exact IsUnit.of_mul_eq_one
        (Algebra.TensorProduct.map (IntermediateField.adjoin E (S : Set K)).val (AlgHom.id E F) w')
        (by rw [← map_mul, hw', map_one])
    exact (isUnit_pow_iff (pow_ne_zero _ (expChar_pos E q).ne')).mp hu

/-- A ring in which every element is nilpotent or a unit has a maximal nilradical. -/
theorem nilradical_isMaximal_of_forall {R : Type*} [CommRing R] [Nontrivial R]
    (h : ∀ z : R, IsNilpotent z ∨ IsUnit z) : (nilradical R).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hle hx hxJ => ?_⟩
  · obtain ⟨m, hm⟩ := mem_nilradical.mp h1
    rw [one_pow] at hm
    exact one_ne_zero hm
  · rcases h x with hn | hu
    · exact absurd (mem_nilradical.mpr hn) hx
    · obtain ⟨y, hy⟩ := hu.exists_right_inv
      rw [← hy]
      exact J.mul_mem_right y hxJ

/-- The minimal primes of an ideal whose radical is prime. -/
theorem minimalPrimes_eq_radical {R : Type*} [CommRing R] (I : Ideal R) (h : I.radical.IsPrime) :
    I.minimalPrimes = {I.radical} := by
  rw [← Ideal.radical_minimalPrimes]
  exact Ideal.minimalPrimes_eq_subsingleton_self

/-- (T′, abstract form) `Eb` an algebraically closed algebraic extension of `E` inside `Ω`. -/
theorem nilradical_isPrime_tensor_of
    (hE : ∀ a : F, IsIntegral E a → a ∈ Set.range (algebraMap E F))
    {Eb Ω : Type*} [Field Eb] [IsAlgClosed Eb] [Algebra E Eb] [Algebra.IsAlgebraic E Eb]
    [Field Ω] [Algebra E Ω] [Algebra Eb Ω] [IsScalarTower E Eb Ω] :
    (nilradical (Ω ⊗[E] F)).IsPrime := by
  classical
  haveI : Nontrivial (Eb ⊗[E] F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right E Eb F
      (algebraMap E Eb).injective
  have hR : ∀ z : Eb ⊗[E] F, IsNilpotent z ∨ IsUnit z := isNilpotent_or_isUnit hE
  haveI hmax : (nilradical (Eb ⊗[E] F)).IsMaximal := nilradical_isMaximal_of_forall hR
  letI : Field ((Eb ⊗[E] F) ⧸ nilradical (Eb ⊗[E] F)) := Ideal.Quotient.field _
  have hker : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id Eb Ω)
      (Ideal.Quotient.mkₐ Eb (nilradical (Eb ⊗[E] F)))) = (nilradical (Eb ⊗[E] F)).map
      (Algebra.TensorProduct.includeRight : Eb ⊗[E] F →ₐ[Eb] Ω ⊗[Eb] (Eb ⊗[E] F)) := by
    rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective Eb _)]
    congr 1
    ext x
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  haveI : IsDomain (Ω ⊗[Eb] ((Eb ⊗[E] F) ⧸ nilradical (Eb ⊗[E] F))) := isDomain_tensor (k := Eb)
  have hprime : (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id Eb Ω)
      (Ideal.Quotient.mkₐ Eb (nilradical (Eb ⊗[E] F))))).IsPrime := RingHom.ker_isPrime _
  have hnil : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id Eb Ω)
      (Ideal.Quotient.mkₐ Eb (nilradical (Eb ⊗[E] F)))) =
      nilradical (Ω ⊗[Eb] (Eb ⊗[E] F)) := by
    refine le_antisymm ?_ (nilradical_le_prime _)
    rw [hker, Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_nilradical.mpr ((mem_nilradical.mp hx).map _)
  have hP : (nilradical (Ω ⊗[Eb] (Eb ⊗[E] F))).IsPrime := hnil ▸ hprime
  let e : Ω ⊗[E] F ≃+* Ω ⊗[Eb] (Eb ⊗[E] F) :=
    (Algebra.TensorProduct.cancelBaseChange E Eb Ω Ω F).symm.toRingEquiv
  have hmap : nilradical (Ω ⊗[E] F) = (nilradical (Ω ⊗[Eb] (Eb ⊗[E] F))).comap e := by
    ext x
    rw [Ideal.mem_comap, mem_nilradical, mem_nilradical]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, e.injective (by rw [map_pow, hm, map_zero])⟩
  rw [hmap]
  exact Ideal.comap_isPrime e _

/-- (T′, geometric form) If `E` is algebraically closed in `F` and `Ω ⊇ E` is algebraically
closed, the nilradical of `Ω ⊗[E] F` is prime, so `Ω ⊗[E] F` has a unique minimal prime. -/
theorem nilradical_isPrime_tensor
    (hE : ∀ a : F, IsIntegral E a → a ∈ Set.range (algebraMap E F))
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra E Ω] :
    (nilradical (Ω ⊗[E] F)).IsPrime := by
  haveI : IsAlgClosed (algebraicClosure E Ω) := IsAlgClosure.isAlgClosed E
  exact nilradical_isPrime_tensor_of (Eb := algebraicClosure E Ω) hE

end TPrime

end Mathproof.Problem18AlgClosedTensorDomain20261001
end

-- Module 1193/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeSectionStepT20261001
section
/-! # Section step glue, transcendence-degree form (version 2)

Version 1 (receipt 133336-d7a0cd) carried `[Algebra.IsAlgebraic K Ω]` next to `Transcendental K u`
and was vacuous; agent A found the defect.  This version keeps every transcendence-degree statement
on the lead side.  The template (agent A, item 6) only has to express, over an algebraically closed
`E` and for a system whose geometric locus is irreducible,

  `(∃ x, fs(x) = 0 ∧ ℓ(x) ≠ 0) ∧ (the section fs ∪ {ℓ} has exactly one minimal prime)`.

Over `L` this forces the prime of the section strictly above the prime of the component, so the
transcendence degree drops (`trdeg_drop_of_sectionCond`).  Over `Ω`, the Bertini output
`(BC) ∧ (Gen)` (agent C) gives the same condition through the Nullstellensatz (`bertini_output`).
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeSectionStepT20261001
open MvPolynomial
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18GenericPointSpecialization20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudePointBridgeT20261001
open Mathproof.Problem18ClaudeSectionStep20261001
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ClaudeDimensionTrdeg20261001
open Mathproof.Problem18AlgClosedTensorDomain20261001

/-! ## Ideal bookkeeping -/

section Ideals
variable {n : Nat}

theorem aeval_self_eq_eval {E : Type} [Field E] (x : Fin n → E) (p : MvPolynomial (Fin n) E) :
    aeval x p = eval x p := rfl

theorem geometricIdeal_self {E : Type} [Field E] (S : Set (MvPolynomial (Fin n) E)) :
    geometricIdeal (K := E) (L := E) S = Ideal.span S := by
  simp only [geometricIdeal, Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.coe_id,
    Set.image_id', Set.image_id]

theorem geometricIdeal_tower {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] (S : Set (MvPolynomial (Fin n) K)) :
    geometricIdeal (L := Ω) S =
      Ideal.map (MvPolynomial.map (algebraMap L Ω)) (geometricIdeal (L := L) S) := by
  unfold geometricIdeal
  rw [Ideal.map_span, ← Set.image_comp]
  have hcomp : (MvPolynomial.map (algebraMap L Ω) : MvPolynomial (Fin n) L → MvPolynomial (Fin n) Ω)
      ∘ MvPolynomial.map (algebraMap K L) = MvPolynomial.map (algebraMap K Ω) := by
    funext p
    simp only [Function.comp, MvPolynomial.map_map]
    rw [IsScalarTower.algebraMap_eq K L Ω]
  rw [hcomp]

/-- Dimension drop across a strict inclusion of primes in a polynomial ring over a field. -/
theorem exists_trdeg_lt_of_lt {E : Type} [Field E] (P Q : Ideal (MvPolynomial (Fin n) E))
    [P.IsPrime] [Q.IsPrime] (t : Nat)
    (ht : Algebra.trdeg E (MvPolynomial (Fin n) E ⧸ P) = (t : Cardinal)) (hlt : P < Q) :
    ∃ t' : Nat, t' < t ∧ Algebra.trdeg E (MvPolynomial (Fin n) E ⧸ Q) = (t' : Cardinal) := by
  have hft : Algebra.FiniteType E (MvPolynomial (Fin n) E ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E P) (Ideal.Quotient.mkₐ_surjective E P)
  have hle : P ≤ Q := hlt.le
  have hker : RingHom.ker (Ideal.Quotient.mkₐ E P) = P := Ideal.mk_ker
  haveI hQ' : (Q.map (Ideal.Quotient.mkₐ E P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective E P) (by rw [hker]; exact hle)
  have hne : Q.map (Ideal.Quotient.mkₐ E P) ≠ ⊥ := by
    intro h0
    rw [Ideal.map_eq_bot_iff_le_ker, hker] at h0
    exact (lt_irrefl _) (lt_of_lt_of_le hlt h0)
  have h1 := trdeg_quotient_lt (k := E) (Q.map (Ideal.Quotient.mkₐ E P)) hne
  have h2 : Algebra.trdeg E ((MvPolynomial (Fin n) E ⧸ P) ⧸ Q.map (Ideal.Quotient.mkₐ E P))
      = Algebra.trdeg E (MvPolynomial (Fin n) E ⧸ Q) :=
    (DoubleQuot.quotQuotEquivQuotOfLEₐ E hle).trdeg_eq
  have hlt' : Algebra.trdeg E (MvPolynomial (Fin n) E ⧸ Q) < (t : Cardinal) := by
    rw [← h2, ← ht]; exact h1
  obtain ⟨t', ht'⟩ := Cardinal.lt_aleph0.mp (lt_trans hlt' (Cardinal.natCast_lt_aleph0 (n := t)))
  refine ⟨t', ?_, ht'⟩
  rw [ht'] at hlt'
  exact_mod_cast hlt'

end Ideals

/-! ## The template contract (item 6 expressibility), dimension-free -/

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-- The geometric locus of `gs` over the algebraically closed field `E` is irreducible. -/
def UniqueComp (E : Type) [Field E] {n : Nat} (gs : List (MvPolynomial (Fin n) E)) : Prop :=
  ∃ P : Ideal (MvPolynomial (Fin n) E),
    (geometricIdeal (K := E) (L := E) (systemSet gs)).minimalPrimes = {P}

/-- The pencil member `x_i + a x_j = b` is not identically zero on the locus of `gs`, and cuts it in
an irreducible section. -/
def SectionCond (E : Type) [Field E] {n : Nat} (gs : List (MvPolynomial (Fin n) E)) (i j : Fin n)
    (a b : E) : Prop :=
  (∃ x : Fin n → E, (∀ f ∈ gs, eval x f = 0) ∧ eval x (X i + MvPolynomial.C a * X j - MvPolynomial.C b) ≠ 0) ∧
  ∃ Q : Ideal (MvPolynomial (Fin n) E),
    (geometricIdeal (K := E) (L := E) (systemSet (sectionSystem gs i j a b))).minimalPrimes = {Q}

/-- A fixed integer formula template expressing `SectionCond` over every algebraically closed
`K`-algebra, for systems with irreducible locus. -/
structure SectionTemplateT (n d c₀ : Nat) where
  encode : List (MvPolynomial (Fin n) K) → Fin c₀ → K
  template : Fin n → Fin n → Formula ℤ (c₀ + 2)
  degreeBound : Nat
  template_degree : ∀ (i j : Fin n), ∀ cl ∈ clauses (qe (template i j)), ∀ l ∈ cl,
    l.1.degree ≤ degreeBound
  clauseBound : Nat
  template_clauses : ∀ (i j : Fin n), ∀ cl ∈ clauses (qe (template i j)), cl.length ≤ clauseBound
  semantics : ∀ (E : Type) [Field E] [Algebra K E] [IsAlgClosed E]
    (fs : List (MvPolynomial (Fin n) K)), Bounded d fs → ∀ (i j : Fin n) (a b : E),
    UniqueComp E (fs.map (MvPolynomial.map (algebraMap K E))) →
    ((template i j).Holds (Int.castRingHom E)
        ((Sum.elim (algebraMap K E ∘ encode fs) ![a, b]) ∘ fun v => finSumFinEquiv.symm v) ↔
      SectionCond E (fs.map (MvPolynomial.map (algebraMap K E))) i j a b)

/-! ## Over `L`: the section condition forces a dimension drop -/

section OverL
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem uniqueComp_of_irredDimT {n : Nat} (fs : List (MvPolynomial (Fin n) K)) (t : Nat)
    (hirr : IrredDimT L fs t) : UniqueComp L (fs.map (MvPolynomial.map (algebraMap K L))) := by
  obtain ⟨P, hP, -⟩ := hirr
  exact ⟨P, by rw [← geometricIdeal_map_eq L fs]; exact hP⟩

theorem trdeg_drop_of_sectionCond {n : Nat} (fs : List (MvPolynomial (Fin n) K)) (t : Nat)
    (hirr : IrredDimT L fs t) (i j : Fin n) (a b : K)
    (hc : SectionCond L (fs.map (MvPolynomial.map (algebraMap K L))) i j
      (algebraMap K L a) (algebraMap K L b)) :
    ∃ t' : Nat, t' < t ∧ IrredDimT L (sectionSystem fs i j a b) t' := by
  obtain ⟨P, hP, ht⟩ := hirr
  obtain ⟨⟨x, hx, hℓ⟩, Q, hQ⟩ := hc
  have hJ : geometricIdeal (K := L) (L := L) (systemSet (sectionSystem
        (fs.map (MvPolynomial.map (algebraMap K L))) i j (algebraMap K L a) (algebraMap K L b)))
      = geometricIdeal (L := L) (systemSet (sectionSystem fs i j a b)) := by
    rw [geometricIdeal_map_eq L (sectionSystem fs i j a b), sectionSystem_map]
  rw [hJ] at hQ
  have hPmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
    rw [hP]; exact Set.mem_singleton P
  have hQmem : Q ∈ (geometricIdeal (L := L) (systemSet (sectionSystem fs i j a b))).minimalPrimes := by
    rw [hQ]; exact Set.mem_singleton Q
  haveI hPp : P.IsPrime := hPmem.isPrime
  haveI hQp : Q.IsPrime := hQmem.isPrime
  -- `P ≤ Q`
  have hIJ : geometricIdeal (L := L) (systemSet fs) ≤
      geometricIdeal (L := L) (systemSet (sectionSystem fs i j a b)) := by
    apply Ideal.span_mono
    apply Set.image_mono
    intro f hf
    exact List.mem_append_left _ hf
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le (le_trans hIJ hQmem.1.2)
  rw [hP] at hp
  have hPQ : P ≤ Q := by rw [← Set.mem_singleton_iff.mp hp]; exact hpQ
  -- the linear form lies in `Q`
  have hℓJ : MvPolynomial.map (algebraMap K L) (X i + MvPolynomial.C a * X j - MvPolynomial.C b) ∈
      geometricIdeal (L := L) (systemSet (sectionSystem fs i j a b)) :=
    Ideal.subset_span ⟨X i + MvPolynomial.C a * X j - MvPolynomial.C b,
      List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  have hℓQ : MvPolynomial.map (algebraMap K L) (X i + MvPolynomial.C a * X j - MvPolynomial.C b) ∈ Q := hQmem.1.2 hℓJ
  have hℓL : MvPolynomial.map (algebraMap K L) (X i + MvPolynomial.C a * X j - MvPolynomial.C b)
      = X i + MvPolynomial.C (algebraMap K L a) * X j - MvPolynomial.C (algebraMap K L b) := by
    simp only [map_sub, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
  -- but not in `P`, because `P` vanishes at `x`
  have hIm : geometricIdeal (L := L) (systemSet fs) ≤ vanishingIdeal L ({x} : Set (Fin n → L)) := by
    rw [geometricIdeal, Ideal.span_le]
    rintro g ⟨f, hf, rfl⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, aeval_self_eq_eval]
    exact hx _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  obtain ⟨p', hp', hp'm⟩ := Ideal.exists_minimalPrimes_le hIm
  rw [hP] at hp'
  have hPm : P ≤ vanishingIdeal L ({x} : Set (Fin n → L)) := by
    rw [← Set.mem_singleton_iff.mp hp']; exact hp'm
  have hℓP : MvPolynomial.map (algebraMap K L) (X i + MvPolynomial.C a * X j - MvPolynomial.C b) ∉ P := by
    intro hmem
    have h0 := (mem_vanishingIdeal_iff.mp (hPm hmem)) x (Set.mem_singleton x)
    rw [aeval_self_eq_eval, hℓL] at h0
    exact hℓ h0
  have hlt : P < Q := lt_of_le_of_ne hPQ (fun h => hℓP (h ▸ hℓQ))
  obtain ⟨t', ht', hQt⟩ := exists_trdeg_lt_of_lt P Q t ht hlt
  exact ⟨t', ht', Q, hQ, hQt⟩

end OverL

/-! ## Over `Ω`: the Bertini output gives the section condition -/

section OverOmega
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]

theorem bertini_output {n : Nat} (fs : List (MvPolynomial (Fin n) K))
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P})
    (i j : Fin n) (u u₀ : Ω)
    (hBC : (Ideal.map (MvPolynomial.map (algebraMap L Ω)) P).IsPrime)
    (Q : Ideal (MvPolynomial (Fin n) Ω))
    (hQ : (geometricIdeal (K := Ω) (L := Ω) (systemSet (sectionSystem
      (fs.map (MvPolynomial.map (algebraMap K Ω))) i j u u₀))).minimalPrimes = {Q})
    (hlt : Ideal.map (MvPolynomial.map (algebraMap L Ω)) P < Q) :
    UniqueComp Ω (fs.map (MvPolynomial.map (algebraMap K Ω))) ∧
      SectionCond Ω (fs.map (MvPolynomial.map (algebraMap K Ω))) i j u u₀ := by
  have hIΩ : geometricIdeal (K := Ω) (L := Ω) (systemSet (fs.map (MvPolynomial.map (algebraMap K Ω))))
      = Ideal.map (MvPolynomial.map (algebraMap L Ω)) (geometricIdeal (L := L) (systemSet fs)) := by
    rw [← geometricIdeal_map_eq Ω fs, geometricIdeal_tower (L := L)]
  have hPmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
    rw [hP]; exact Set.mem_singleton P
  haveI := hPmem.isPrime
  have hradL : (geometricIdeal (L := L) (systemSet fs)).radical = P := by
    rw [← Ideal.sInf_minimalPrimes, hP, sInf_singleton]
  have hrad : (geometricIdeal (K := Ω) (L := Ω)
      (systemSet (fs.map (MvPolynomial.map (algebraMap K Ω))))).radical
      = Ideal.map (MvPolynomial.map (algebraMap L Ω)) P := by
    apply le_antisymm
    · rw [hBC.radical_le_iff, hIΩ]; exact Ideal.map_mono hPmem.1.2
    · rw [hIΩ, ← hradL]; exact Ideal.map_radical_le _
  have huc : (geometricIdeal (K := Ω) (L := Ω)
      (systemSet (fs.map (MvPolynomial.map (algebraMap K Ω))))).minimalPrimes
      = {Ideal.map (MvPolynomial.map (algebraMap L Ω)) P} := by
    rw [← hrad]; exact minimalPrimes_eq_radical _ (hrad ▸ hBC)
  refine ⟨⟨_, huc⟩, ?_, Q, hQ⟩
  -- the linear form is not in the extended prime
  have hℓnot : (X i + MvPolynomial.C u * X j - MvPolynomial.C u₀ : MvPolynomial (Fin n) Ω) ∉
      Ideal.map (MvPolynomial.map (algebraMap L Ω)) P := by
    intro hℓ
    have hJle : geometricIdeal (K := Ω) (L := Ω) (systemSet (sectionSystem
        (fs.map (MvPolynomial.map (algebraMap K Ω))) i j u u₀)) ≤
        Ideal.map (MvPolynomial.map (algebraMap L Ω)) P := by
      rw [geometricIdeal_self, Ideal.span_le]
      intro g hg
      rcases List.mem_append.mp hg with h | h
      · have hgI : g ∈ geometricIdeal (K := Ω) (L := Ω)
            (systemSet (fs.map (MvPolynomial.map (algebraMap K Ω)))) := by
          rw [geometricIdeal_self]; exact Ideal.subset_span h
        rw [← hrad]; exact Ideal.le_radical hgI
      · rw [List.mem_singleton.mp h]; exact hℓ
    haveI := hBC
    obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le hJle
    rw [hQ] at hp
    have hQle : Q ≤ Ideal.map (MvPolynomial.map (algebraMap L Ω)) P := by
      rw [← Set.mem_singleton_iff.mp hp]; exact hpP
    exact (lt_irrefl _) (lt_of_lt_of_le hlt hQle)
  -- Nullstellensatz: a point of the locus where the linear form does not vanish
  have hℓrad : (X i + MvPolynomial.C u * X j - MvPolynomial.C u₀ : MvPolynomial (Fin n) Ω) ∉ (geometricIdeal (K := Ω) (L := Ω)
      (systemSet (fs.map (MvPolynomial.map (algebraMap K Ω))))).radical := by
    rw [hrad]; exact hℓnot
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff] at hℓrad
  push Not at hℓrad
  obtain ⟨x, hxV, hxℓ⟩ := hℓrad
  refine ⟨x, ?_, ?_⟩
  · intro f hf
    have hfI : f ∈ geometricIdeal (K := Ω) (L := Ω)
        (systemSet (fs.map (MvPolynomial.map (algebraMap K Ω)))) := by
      rw [geometricIdeal_self]; exact Ideal.subset_span hf
    have := (mem_zeroLocus_iff.mp hxV) f hfI
    rwa [aeval_self_eq_eval] at this
  · rwa [aeval_self_eq_eval] at hxℓ

end OverOmega

/-! ## The glue theorem -/

section Glue
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- From template semantics and the generic section condition to a rational pencil member whose
section is irreducible of strictly smaller transcendence degree. -/
theorem section_stepT_of_template {n d c₀ : Nat} (T : SectionTemplateT (K := K) n d c₀)
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (u u₀ : Ω)
    (hu : Transcendental K u) (hu₀ : Transcendental (Polynomial.aeval u : Polynomial K →ₐ[K] Ω).range u₀)
    (hgen : ∀ (fs : List (MvPolynomial (Fin n) K)) (t : Nat), Bounded d fs → 2 ≤ t →
      IrredDimT L fs t → ∃ i j : Fin n,
        UniqueComp Ω (fs.map (MvPolynomial.map (algebraMap K Ω))) ∧
        SectionCond Ω (fs.map (MvPolynomial.map (algebraMap K Ω))) i j u u₀)
    (hq : 2 * (T.clauseBound * T.degreeBound) < Fintype.card K)
    (fs : List (MvPolynomial (Fin n) K)) (t : Nat) (hb : Bounded d fs) (ht : 2 ≤ t)
    (hirr : IrredDimT L fs t) :
    ∃ (i j : Fin n) (a b : K) (t' : Nat), t' < t ∧ IrredDimT L (sectionSystem fs i j a b) t' := by
  classical
  obtain ⟨i, j, hucΩ, hscΩ⟩ := hgen fs t hb ht hirr
  have hT := (T.semantics Ω fs hb i j u u₀ hucΩ).mpr hscΩ
  obtain ⟨cl, hcl, hholds⟩ := (qe_clauses_correct (Int.castRingHom Ω) (T.template i j) _).mpr hT
  have hsum : clauseHolds (Int.castRingHom Ω)
      (Sum.elim (algebraMap K Ω ∘ T.encode fs) ![u, u₀]) (toSumClause cl) :=
    (clauseHolds_toSumClause _ cl).mpr hholds
  have hcomp : (algebraMap K Ω).comp (Int.castRingHom K) = Int.castRingHom Ω := RingHom.ext_int _ _
  have hgenHolds : GenericallyHolds (Int.castRingHom K) (T.encode fs) (toSumClause cl) := by
    rw [← clauseHolds_generic_iff (Int.castRingHom K) (T.encode fs) (toSumClause cl) u u₀ hu hu₀, hcomp]
    exact hsum
  have hdeg := toSumClause_degree cl T.degreeBound (T.template_degree i j cl hcl)
  have hlen : (toSumClause cl).length ≤ T.clauseBound := by
    rw [toSumClause_length]; exact T.template_clauses i j cl hcl
  have hq' : 2 * ((toSumClause cl).length * T.degreeBound) < Fintype.card K :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hlen)) hq
  obtain ⟨a, b, hab⟩ := exists_rational_instance (Int.castRingHom K) (T.encode fs) (toSumClause cl)
    hgenHolds T.degreeBound hdeg hq'
  have habL : clauseHolds (Int.castRingHom L)
      (Sum.elim (algebraMap K L ∘ T.encode fs) ![algebraMap K L a, algebraMap K L b])
      (toSumClause cl) := by
    have h := (clauseHolds_map (algebraMap K L) (Sum.elim (T.encode fs) ![a, b]) (toSumClause cl)).mp hab
    convert h using 2
    funext v
    rcases v with v | v
    · rfl
    · fin_cases v <;> rfl
  have hTL : (T.template i j).Holds (Int.castRingHom L)
      ((Sum.elim (algebraMap K L ∘ T.encode fs) ![algebraMap K L a, algebraMap K L b]) ∘
        fun v => finSumFinEquiv.symm v) :=
    (qe_clauses_correct (Int.castRingHom L) (T.template i j) _).mp
      ⟨cl, hcl, (clauseHolds_toSumClause _ cl).mp habL⟩
  have hscL := (T.semantics L fs hb i j (algebraMap K L a) (algebraMap K L b)
    (uniqueComp_of_irredDimT L fs t hirr)).mp hTL
  obtain ⟨t', ht', hsec⟩ := trdeg_drop_of_sectionCond L fs t hirr i j a b hscL
  exact ⟨i, j, a, b, t', ht', hsec⟩

end Glue

end Mathproof.Problem18ClaudeSectionStepT20261001
end

