/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1501
public import TI.M1553

@[expose] public section
set_option linter.all false

-- Module 1611/1686: Mathproof.Meta.Problem18P35RuntimeClosure20261003
section
/-!
# Problem 18, package 35: common loading, framing, and machine runtime

This is intentionally an unoptimised reuse facade.  It collects the concrete
source parser/router, field machines, matrix/polynomial routines, P34 loader,
boundary workspace/controller, large-branch algebra generator, and the
RAM-to-finite-TM compiler already verified elsewhere in the tree.  The two
branch-specific P35 modules can therefore supply literal executions without
rebuilding any loader, memory frame, arithmetic machine, or TM simulation.
-/

set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P35RuntimeClosure20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18OperationalMachine20260930
open Turing Lax51.RamPolytime Lax51.BinaryWordEncoding

/-- Retain an imported certificate at its complete inferred type. -/
structure Certificate where
  contract : Prop
  certified : contract

/-- Complete common-runtime inventory.  Every field is filled by a concrete
existing theorem or implementation; branch semantics are deliberately owned
by the two branch-specific P35 packages. -/
structure Package where
  p33 : Mathproof.Problem18P33Closure20261003.P33
  p34 : Mathproof.Problem18P34Frozen20261002.P34
  fieldMachines : Mathproof.Problem18UniformFieldMachines20261001.Package
  rootSyntaxMachine : Certificate
  sourceDispatchMachine : Certificate
  sourceDispatchSpec : Certificate
  p34InputAndSolver : Certificate
  boundaryInitialization : Certificate
  boundaryControllerWordBound : Certificate
  boundaryControllerRun : Certificate
  boundaryOrbitFrame : Certificate
  boundaryNativeRun : Certificate
  boundaryAllOrientations : Certificate
  boundarySizePolynomial : Certificate
  algebraInitialization : Certificate
  algebraGeneration : Certificate
  denseAlgebraGeneration : Certificate
  finiteCompiler :
    ∀ {ι : Type} (input output : ι → List Nat)
      (p : Lax13.Ram.Program) (W T : Polynomial Nat),
      (∀ i, FitsInWords (W.eval (bitSize (input i)))
        (((input i).length :: input i) ++ output i) ∧
        ∀ w, W.eval (bitSize (input i)) ≤ w →
          ∃ t ≤ T.eval (bitSize (input i)),
            Lax13.Ram.RunsTo w p ((input i).length :: input i) (output i) t) →
      ∃ M : TM2ComputableInPolyTime
          (fun i => BitstringEncoding.bitEncode (input i))
          BitstringEncoding.bitEncode output,
        ∀ k, Finite (M.tm.Γ k)

noncomputable def package : Package where
  p33 := Mathproof.Problem18P33Closure20261003.p33
  p34 := Mathproof.Problem18P34ConcreteClosure20261003.p34
  fieldMachines := Mathproof.Problem18UniformFieldMachines20261001.complete
  rootSyntaxMachine := ⟨_, Mathproof.Problem18RootSyntaxMachine20261001.syntax_machine_exists⟩
  sourceDispatchMachine := ⟨_, @Mathproof.Problem18EncodedSourceDispatchMachine20261001.dispatch_machine⟩
  sourceDispatchSpec := ⟨_, @Mathproof.Problem18EncodedSourceDispatchMachine20261001.dispatch_machine_spec⟩
  p34InputAndSolver := ⟨_, Mathproof.Problem18P34ConcreteClosure20261003.p34⟩
  boundaryInitialization := ⟨_, @Mathproof.Problem18IMPBoundaryInitialization20261002.initialize_run⟩
  boundaryControllerWordBound := ⟨_, @Mathproof.Problem18IMPBoundarySweepController20261002.wordBounds_controllerBound⟩
  boundaryControllerRun := ⟨_, @Mathproof.Problem18IMPBoundarySweepController20261002.program_run⟩
  boundaryOrbitFrame := ⟨_, @Mathproof.Problem18IMPBoundaryOrbitFrame20261002.program_memory_frame⟩
  boundaryNativeRun := ⟨_, @Mathproof.Problem18IMPBoundaryDispatchAdapter20261002.program_run_source⟩
  boundaryAllOrientations := ⟨_, @Mathproof.Problem18IMPBoundaryOrientationAdapter20261002.program_run_source_all_orientations⟩
  boundarySizePolynomial := ⟨_, @Mathproof.Problem18IMPBoundarySizeExpressions20261002.word_polynomial_bound⟩
  algebraInitialization := ⟨_, @Mathproof.Problem18IMPAlgebraInitialization20261002.initialize_run⟩
  algebraGeneration := ⟨_, @Mathproof.Problem18IMPAlgebraGeneration20261002.generation_run⟩
  denseAlgebraGeneration := ⟨_, @Mathproof.Problem18IMPAlgebraDenseGeneration20261002.dense_generation_run⟩
  finiteCompiler := by
    intro ι input output p W T h
    exact Mathproof.Problem18RAMUniformCompiler20261001.uniform_root_machine
      input output p W T h

end Mathproof.Problem18P35RuntimeClosure20261003
end

-- Module 1621/1686: Mathproof.Meta.Problem18P35Closure20261003
section
/-!
# Problem 18, package 35: frozen literal-program integration contract

This file states the weakest machine-level target recorded for roadmap package
35.  Package 36, rather than package 35, owns the single total encoded
recognizer, and package 37 owns the single query machine.  Thus package 35 uses
dimension/profile-indexed literal `Com` programs.  It still requires actual
programs (not callbacks or theorem inventories) and universal bounded `Run`
proofs from serialized root queries of each profile to the exact answer.

The current boundary module proves the native source-recognizer execution and
the functional pair decision separately; it does not yet lower the latter to
`Com`.  The current large module proves the semantic pair decision and several
machine components; it does not yet compose the tensor materializers,
intertwiner, and final tests into one `Com`.  Consequently no inhabitant of
`P35` is declared here until those two literal execution fields are proved.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P35Closure20261003
universe u

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18OperationalMachine20260930
open Lax51.BinaryWordEncoding

/-- Semantic data carried only in the theorem index.  The compiled program
receives `words`; neither the carrier nor any typeclass reaches the machine. -/
structure Query where
  fieldData : Mathproof.Problem18P34Machine20261002.FieldData
  unitary : Bool
  q : Nat
  a : Nat
  b : Nat
  c : Nat
  valid : validSize fieldData.carrier unitary q
  positiveA : 0 < a
  positiveB : 0 < b
  positiveC : 0 < c
  source : RectTensor a b c fieldData.carrier
  target : RectTensor a b c fieldData.carrier

noncomputable def sourceAccepted (cutoff : Nat) (x : Query) : Bool := by
  classical
  letI : BEq x.fieldData.carrier := instBEqOfDecidableEq
  exact Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff
    x.unitary x.q x.source

def words (x : Query) : List Nat :=
  Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords
    x.fieldData.presentation x.unitary x.q x.source x.target

noncomputable def answer (x : Query) : Option Bool := by
  classical
  exact some (decide (equivalent x.unitary x.q x.source x.target))

/-- Promised singleton-axis inputs routed to the boundary branch.  The source
predicate is the exact root recognizer, so output refinement is strong enough
for the later total dispatcher. -/
structure BoundaryQuery (cutoff : Nat) extends Query where
  singletonAxis : min a (min b c) = 1
  accepted : sourceAccepted cutoff toQuery = true

/-- Promised large-format inputs routed to the large branch. -/
structure LargeQuery (cutoff : Nat) extends Query where
  largeA : 2 ≤ a
  largeB : 2 ≤ b
  largeC : 2 ≤ c
  outsideBoundedMedian : cutoff ≤ median a b c
  accepted : sourceAccepted cutoff toQuery = true

def boundaryWords {cutoff : Nat} (x : BoundaryQuery cutoff) : List Nat := words x.toQuery
def largeWords {cutoff : Nat} (x : LargeQuery cutoff) : List Nat := words x.toQuery
noncomputable def boundaryAnswer {cutoff : Nat} (x : BoundaryQuery cutoff) : Option Bool :=
  answer x.toQuery
noncomputable def largeAnswer {cutoff : Nat} (x : LargeQuery cutoff) : Option Bool :=
  answer x.toQuery

/-- Static information on which package-35 code generation may depend.  Input
coefficients, the field presentation, and `q` remain runtime words. -/
structure Profile where
  unitary : Bool
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def profile (x : Query) : Profile := ⟨x.unitary, x.a, x.b, x.c⟩
def boundaryProfile {cutoff : Nat} (x : BoundaryQuery cutoff) : Profile := profile x.toQuery
def largeProfile {cutoff : Nat} (x : LargeQuery cutoff) : Profile := profile x.toQuery

/-- Exact compiler-ready contract for a static family of literal branch
programs. `wordPolynomial` controls every word and `timePolynomial` controls
the complete stage count uniformly across profiles.  The output equality is
the branch refinement theorem. -/
structure ProfiledBranchProgram (ι : Type u) (input : ι → List Nat)
    (result : ι → Option Bool) (profileOf : ι → Profile) where
  layout : Profile → Lax13Proofs.Compile.Layout
  program : Profile → Com
  wordPolynomial : Polynomial Nat
  timePolynomial : Polynomial Nat
  ok : ∀ p, Lax13Proofs.Compile.Com.Ok (layout p) (program p)
  run : ∀ x : ι, ∃ (ext : String → Nat) (σ : Env),
    Run (2 ^ (wordPolynomial.eval (bitSize (input x)) + bitSize (input x) + 1))
      (program (profileOf x)) (initEnv ext ((input x).length :: input x)) σ
      (timePolynomial.eval (bitSize (input x))) ∧
    σ.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (result x)

/-- The roadmap-35 machine-level package: literal boundary and large programs with their
complete universal execution proofs, plus the already certified common runtime
bundle.  There is no assumed solver, branch executor, or callback field. -/
structure Package (cutoff : Nat) where
  runtime : Mathproof.Problem18P35RuntimeClosure20261003.Package
  boundary : ProfiledBranchProgram (BoundaryQuery cutoff)
    (@boundaryWords cutoff) (@boundaryAnswer cutoff) (@boundaryProfile cutoff)
  large : ProfiledBranchProgram (LargeQuery cutoff)
    (@largeWords cutoff) (@largeAnswer cutoff) (@largeProfile cutoff)

end Mathproof.Problem18P35Closure20261003
end

-- Module 1622/1686: Mathproof.Meta.Problem18P35BoundedBoundary20261003
section
/-! The frozen P35 boundary promise includes small-median inputs, because its
source recognizer accepts them before testing boundary regularity. This subcase
is discharged by the concrete P34 program, including its serialized input and
bit-machine runtime. No additional boundary regularity premise is imposed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P35BoundedBoundary20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OperationalMachine20260930
open Problem18P35Closure20261003
open Lax51.BinaryWordEncoding
noncomputable section

def Input (cutoff : Nat) :=
  {x : BoundaryQuery cutoff // median x.a x.b x.c<cutoff}

def toP34 {cutoff : Nat} (x : Input cutoff) : Problem18P34Machine20261002.Query cutoff where
  fieldData := x.val.fieldData
  unitary := x.val.unitary
  q := x.val.q
  a := x.val.a
  b := x.val.b
  c := x.val.c
  valid := x.val.valid
  positiveA := x.val.positiveA
  positiveB := x.val.positiveB
  positiveC := x.val.positiveC
  bounded := x.property
  source := x.val.source
  target := x.val.target

def input {cutoff : Nat} (x : Input cutoff) : List Nat := boundaryWords x.val
def result {cutoff : Nat} (x : Input cutoff) : Option Bool := boundaryAnswer x.val
def inputProfile {cutoff : Nat} (x : Input cutoff) : Profile := boundaryProfile x.val

def program (cutoff : Nat) : Com :=
  .seq (Problem18P34Subfield20261003Machine.inputProgram cutoff)
    (Problem18P34ConcreteClosure20261003.tail cutoff)
def wordPolynomial (cutoff : Nat) : Polynomial Nat :=
  Problem18P34Subfield20261003Machine.wordPolynomial cutoff
def timePolynomial (cutoff : Nat) : Polynomial Nat :=
  Problem18P34Subfield20261003Machine.prefixTime cutoff+
    Problem18P34ConcreteClosure20261003.time cutoff

theorem run {cutoff : Nat} (x : Input cutoff) :
    ∃ (ext : String→Nat) (σ : Env),
      Run (2^((wordPolynomial cutoff).eval (bitSize (input x))+bitSize (input x)+1))
        (program cutoff) (initEnv ext ((input x).length::input x)) σ
        ((timePolynomial cutoff).eval (bitSize (input x))) ∧
      σ.out=Problem18RAMAnswerCodec20261001.answerWords (result x) := by
  exact Problem18P34Subfield20261003Machine.executes cutoff
    (Problem18P34ConcreteClosure20261003.tail cutoff)
    (Problem18P34ConcreteClosure20261003.time cutoff)
    Problem18P34ConcreteClosure20261003.tail_run (toP34 x)

/-- Actual full branch program, with every execution field supplied. -/
def branch (cutoff : Nat) :
    ProfiledBranchProgram (Input cutoff) (@input cutoff) (@result cutoff) (@inputProfile cutoff) where
  layout := fun _=>Problem18P34Machine20261002Layout.layout (program cutoff)
  program := fun _=>program cutoff
  wordPolynomial := wordPolynomial cutoff
  timePolynomial := timePolynomial cutoff
  ok := fun _=>Problem18P34Machine20261002Layout.layout_ok (program cutoff)
  run := run

end
end Mathproof.Problem18P35BoundedBoundary20261003
end

-- Module 1623/1686: Mathproof.Meta.Problem18P35BranchAssembly20261003
section
/-! Static branch composition for the frozen P35 program interface. This is
compiler/runtime assembly, not a proof that the remaining branch exists. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P35BranchAssembly20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P35Closure20261003 Problem18AllFormatRoot20260930
open Lax51.BinaryWordEncoding
universe u
noncomputable section

/-- Combining two programs according to static profile data preserves one
uniform word polynomial and one uniform execution polynomial. -/
def join {ι : Type u} (input : ι→List Nat) (result : ι→Option Bool)
    (profile : ι→Profile) (test : Profile→Prop) [DecidablePred test]
    (yes : ProfiledBranchProgram {x : ι // test (profile x)}
      (fun x=>input x.val) (fun x=>result x.val) (fun x=>profile x.val))
    (no : ProfiledBranchProgram {x : ι // ¬test (profile x)}
      (fun x=>input x.val) (fun x=>result x.val) (fun x=>profile x.val)) :
    ProfiledBranchProgram ι input result profile where
  layout := fun p=>if test p then yes.layout p else no.layout p
  program := fun p=>if test p then yes.program p else no.program p
  wordPolynomial := yes.wordPolynomial+no.wordPolynomial
  timePolynomial := yes.timePolynomial+no.timePolynomial
  ok := by
    intro p
    by_cases hp : test p
    · simpa only [if_pos hp] using yes.ok p
    · simpa only [if_neg hp] using no.ok p
  run := by
    intro x
    by_cases hx : test (profile x)
    · obtain ⟨ext,σ,hr,ho⟩:=yes.run ⟨x,hx⟩
      refine ⟨ext,σ,?_,ho⟩
      simp only [if_pos hx]
      have hB : 2^(yes.wordPolynomial.eval (bitSize (input x))+bitSize (input x)+1) ≤
          2^((yes.wordPolynomial+no.wordPolynomial).eval (bitSize (input x))+bitSize (input x)+1) := by
        apply Nat.pow_le_pow_right (by omega)
        simp only [Polynomial.eval_add]
        omega
      exact (Problem18P34Assembly20261003BoundMono.run hB hr).mono
        (by simp only [Polynomial.eval_add];omega)
    · obtain ⟨ext,σ,hr,ho⟩:=no.run ⟨x,hx⟩
      refine ⟨ext,σ,?_,ho⟩
      simp only [if_neg hx]
      have hB : 2^(no.wordPolynomial.eval (bitSize (input x))+bitSize (input x)+1) ≤
          2^((yes.wordPolynomial+no.wordPolynomial).eval (bitSize (input x))+bitSize (input x)+1) := by
        apply Nat.pow_le_pow_right (by omega)
        simp only [Polynomial.eval_add]
        omega
      exact (Problem18P34Assembly20261003BoundMono.run hB hr).mono
        (by simp only [Polynomial.eval_add];omega)

def UnboundedBoundary (cutoff : Nat) :=
  {x : BoundaryQuery cutoff // ¬ median x.a x.b x.c<cutoff}

/-- The bounded part is an actual certified program. The only remaining input
here is the literal program for the complementary boundary formats. -/
def boundary (cutoff : Nat)
    (remaining : ProfiledBranchProgram (UnboundedBoundary cutoff)
      (fun x=>boundaryWords x.val) (fun x=>boundaryAnswer x.val)
      (fun x=>boundaryProfile x.val)) :
    ProfiledBranchProgram (BoundaryQuery cutoff) (@boundaryWords cutoff)
      (@boundaryAnswer cutoff) (@boundaryProfile cutoff) :=
  join (@boundaryWords cutoff) (@boundaryAnswer cutoff) (@boundaryProfile cutoff)
    (fun p=>median p.a p.b p.c<cutoff)
    (Problem18P35BoundedBoundary20261003.branch cutoff) remaining

end
end Mathproof.Problem18P35BranchAssembly20261003
end

-- Module 1624/1686: Mathproof.Meta.Problem18P35BoundaryCompleteSemantics20261003
section
/-!
# P35 unbounded boundary: exact deterministic semantic normal form

This file removes the remaining semantic/orientation ambiguity from the native
boundary controller.  Every promised unbounded boundary query sorts to a
literal first-axis singleton query whose source passes `firstCheck`.  The
deterministic query below uses the already certified cyclic sweep on both Gram
orientations, and returns a total exact answer in unitary, characteristic two,
and odd-characteristic modes.

The definitions are intentionally the same functional objects consumed by the
existing IMP leaves.  No executor or machine run is postulated here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P35BoundaryCompleteSemantics20261003

open Matrix
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18TensorSorting20261001 Problem18TypedSourceCheck20261001
open Problem18BoundaryRawChecks20261001 Problem18BoundaryQueryAssembly20261001
open Problem18P35Closure20261003 Problem18P35BranchAssembly20261003
open Problem18DimensionOneBoundary20260930

theorem sorted_first_min (a b c : Nat) :
    (shape (sortOrder a b c) a b c).1 = min a (min b c) := by
  simp only [sortOrder]
  split_ifs <;> simp_all [shape] <;> omega

theorem unbounded_sorted_first {cutoff : Nat} (x : UnboundedBoundary cutoff) :
    (shape (sortOrder x.val.a x.val.b x.val.c) x.val.a x.val.b x.val.c).1 = 1 := by
  rw [sorted_first_min]
  exact x.val.singletonAxis

theorem sortedBoundaryTensor_equivalent {K : Type} [Field K]
    {a b c : Nat} (o : Order) (u : Bool) (q : Nat)
    (A B : RectTensor a b c K) (h : (shape o a b c).1 = 1) :
    equivalent u q
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor o A h)
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor o B h) ↔
    equivalent u q (tensorEquiv o A) (tensorEquiv o B) := by
  revert h
  cases o <;> intro h <;> simp only [shape] at h ⊢ <;> cases h <;> rfl

noncomputable def sortedSource {cutoff : Nat} (x : UnboundedBoundary cutoff) :
    RectTensor 1
      (shape (sortOrder x.val.a x.val.b x.val.c) x.val.a x.val.b x.val.c).2.1
      (shape (sortOrder x.val.a x.val.b x.val.c) x.val.a x.val.b x.val.c).2.2
      x.val.fieldData.carrier :=
  Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
    (sortOrder x.val.a x.val.b x.val.c) x.val.source (unbounded_sorted_first x)

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

end Mathproof.Problem18P35BoundaryCompleteSemantics20261003
end

-- Module 1625/1686: Mathproof.Meta.Problem18PairBoundarySemantics20261004
section
/-!
# Pair boundary: the exact three-mode bit computed by the machine

For sorted singleton tensors `sA sT : RectTensor 1 n d K` with `n ≤ d`, the
machine computes both (oriented, possibly Frobenius-twisted) Gram matrices,
their native sweep vectors and sweep polynomials, and the guarded recognizer
bit of the target. `modeAnswer` is the resulting decision in the three modes.
It coincides with `Problem18BoundaryQueryAssembly20261001.trial` and hence
decides the unchanged root relation on every accepted source.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundarySemantics20261004

open Matrix Polynomial
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18TensorSorting20261001
open Problem18DimensionOneBoundary20260930

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {n d : Nat}

noncomputable def gramOf (u : Bool) (q : Nat) (s : RectTensor 1 n d K) :
    Matrix (Fin n) (Fin n) K :=
  Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q s

noncomputable def sweepOf (S : Matrix (Fin n) (Fin n) K) : (Fin n → K) × K[X] :=
  Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n

/-- The three-mode bit. -/
noncomputable def modeAnswer (u : Bool) (p q : Nat) (sA sT : RectTensor 1 n d K) : Bool :=
  let SA := gramOf u q sA
  let SB := gramOf u q sT
  let rT := Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck SB
  if u then rT && decide ((sweepOf SA).2=(sweepOf SB).2)
  else if p=2 then Problem18CharTwoBooleanQuery20261001.queryCheck (matrixOf sA) (matrixOf sT)
  else rT && decide ((sweepOf SA).2=(sweepOf SB).2) &&
    Problem18OddBooleanTrial20261001.passedCheck q (matrixOf sA) (matrixOf sT)
      (sweepOf SA).1 (sweepOf SB).1

theorem guarded_squarefree (S : Matrix (Fin n) (Fin n) K)
    (h : Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S=true) :
    Squarefree S.charpoly :=
  ((Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_correct S).mp h).2

theorem sweep_charpoly (S : Matrix (Fin n) (Fin n) K) (hs : Squarefree S.charpoly) :
    (sweepOf S).2=S.charpoly := by
  have h:=Problem18DeterministicCyclicSweep20261001.final_polynomial_eq_charpoly S.toLin'
    (by rwa [Matrix.charpoly_toLin'])
  rw [Matrix.charpoly_toLin'] at h
  exact h

theorem characteristic_beq (X Y : Matrix (Fin n) (Fin n) K) :
    (Problem18BoundaryBooleanChecks20260930.matrixCharacteristic X==
      Problem18BoundaryBooleanChecks20260930.matrixCharacteristic Y)=
      decide (X.charpoly=Y.charpoly) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_iff,
    ← Problem18BoundaryBooleanChecks20260930.matrixCharacteristic_correct,
    ← Problem18BoundaryBooleanChecks20260930.matrixCharacteristic_correct]
  exact CompPoly.CPolynomial.ringEquiv.injective.eq_iff.symm

theorem sweep_cyclic (S : Matrix (Fin n) (Fin n) K) (hs : Squarefree S.charpoly) :
    Problem18ArrayKrylov20261001.cyclicCheck S (sweepOf S).1=true := by
  apply (Problem18ArrayKrylov20261001.cyclicCheck_correct _ _).mpr
  exact (Problem18KrylovCandidate20260930.krylovMatrix_isUnit_det _ _
    (Problem18DeterministicCyclicSweep20261001.cyclicVector_correct S.toLin'
      (by rwa [Matrix.charpoly_toLin']))).ne_zero

theorem gramOf_false (q : Nat) (s : RectTensor 1 n d K) :
    gramOf false q s=(matrixOf s).transpose*matrixOf s := rfl

theorem gramOf_true (q : Nat) (s : RectTensor 1 n d K) :
    gramOf true q s=Problem18UnitaryRawQuery20261001.gram q (matrixOf s) := rfl

/-- The machine bit is the terminal value of the frozen boundary trial. -/
theorem trial_eq (u : Bool) (p q : Nat) (sA sT : RectTensor 1 n d K) (hnd : n ≤ d)
    (hA : Problem18BoundaryRawChecks20261001.firstCheck u q sA=true) :
    Problem18BoundaryQueryAssembly20261001.trial u q p (matrixOf sA) (matrixOf sT)
      (sweepOf (gramOf u q sA)).1 (sweepOf (gramOf u q sT)).1=
      some (modeAnswer u p q sA sT) := by
  have hraw : Problem18BoundaryRawChecks20261001.rawCheck u q (matrixOf sA)=true := by
    simpa [Problem18BoundaryRawChecks20261001.firstCheck,
      Problem18BoundaryRawChecks20261001.orientedCheck,hnd] using hA
  have hsA : Squarefree (gramOf u q sA).charpoly := by
    apply guarded_squarefree
    rw [Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_eq]
    cases u <;> simpa [Problem18BoundaryRawChecks20261001.rawCheck,gramOf,
      Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram] using hraw
  cases u with
  | true =>
    simp only [Problem18BoundaryQueryAssembly20261001.trial,modeAnswer,if_true,
      Option.some.injEq]
    unfold Problem18UnitaryRawQuery20261001.queryCheck
    rw [characteristic_beq,← gramOf_true q sA,← gramOf_true q sT]
    have hr : Problem18BoundaryRawChecks20261001.rawCheck true q (matrixOf sT)=
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck (gramOf true q sT) := by
      rw [Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_eq]
      rfl
    rw [hr]
    cases hT : Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck (gramOf true q sT)
    · simp
    · simp [sweep_charpoly _ hsA,sweep_charpoly _ (guarded_squarefree _ hT)]
  | false =>
    by_cases hp : p=2
    · simp [Problem18BoundaryQueryAssembly20261001.trial,modeAnswer,hp]
    · simp only [Problem18BoundaryQueryAssembly20261001.trial,modeAnswer,
        Bool.false_eq_true,if_false,hp]
      unfold Problem18OddBooleanTrial20261001.trial
      have hr : Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck (matrixOf sT)=
          Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck (gramOf false q sT) := by
        rw [Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_eq]
        rfl
      unfold Problem18OddBooleanTrial20261001.characteristicCheck
      rw [hr,characteristic_beq,← gramOf_false q sA,← gramOf_false q sT]
      cases hT : Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck (gramOf false q sT)
      · simp
      · rw [sweep_charpoly _ hsA,sweep_charpoly _ (guarded_squarefree _ hT)]
        by_cases hc : (gramOf false q sA).charpoly=(gramOf false q sT).charpoly
        · have h1:=sweep_cyclic _ hsA
          have h2:=sweep_cyclic _ (guarded_squarefree _ hT)
          simp [hc,h1,h2]
        · simp [hc]

/-- Exact correctness on sorted tensors. -/
theorem modeAnswer_correct (u : Bool) (p q : Nat) [CharP K p] (hv : validSize K u q)
    (sA sT : RectTensor 1 n d K) (hnd : n ≤ d)
    (hA : Problem18BoundaryRawChecks20261001.firstCheck u q sA=true) :
    modeAnswer u p q sA sT=true ↔ equivalent u q sA sT := by
  have ht:=trial_eq u p q sA sT hnd hA
  have ho : Problem18BoundaryQueryAssembly20261001.firstTrial u q p sA sT
      (sweepOf (gramOf u q sA)).1 (sweepOf (gramOf u q sT)).1 0 0=
      some (modeAnswer u p q sA sT) := by
    simp only [Problem18BoundaryQueryAssembly20261001.firstTrial,
      Problem18BoundaryQueryAssembly20261001.orientedTrial,if_pos hnd]
    exact ht
  exact Problem18BoundaryQueryAssembly20261001.firstTrial_zero_error u q p hv sA sT hA
    _ _ 0 0 _ ho

/-- Exact correctness on the original tensors of a route-2 query. -/
theorem pair_correct {a b c : Nat} (u : Bool) (p q : Nat) [CharP K p] (hv : validSize K u q)
    (A T : RectTensor a b c K) (hfirst : (shape (sortOrder a b c) a b c).1=1)
    (hA : Problem18BoundaryRawChecks20261001.firstCheck u q
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A hfirst)=true) :
    modeAnswer u p q
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A hfirst)
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) T hfirst)=true ↔ equivalent u q A T := by
  have hnd := (sorted_shape a b c).2
  rw [modeAnswer_correct u p q hv _ _ hnd hA]
  exact (Problem18P35BoundaryCompleteSemantics20261003.sortedBoundaryTensor_equivalent
    (sortOrder a b c) u q A T hfirst).trans (tensorEquiv_equivalent _ u q A T).symm

end Mathproof.Problem18PairBoundarySemantics20261004
end

-- Module 1626/1686: Mathproof.Meta.Problem18PairBoundaryPrefix20261004
section
/-!
# Pair boundary: snapshots of the native bank and invariant transport

The native bank after a sweep is copied word-for-word into `pairBank`. The
snapshot keeps the Gram matrix, the final sweep vector and the final sweep
polynomial in canonical field slots.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Mathproof.Problem18PairBoundaryPrefix20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryTransfer20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight workBank tensorBank)

abbrev WS : String := Problem18IMPBoundaryPhaseState20261002.workspaceName
abbrev dimName : String := Problem18IMPBoundaryPhaseMetadata20261002.dimName
abbrev indexName : String := Problem18IMPBoundaryPhaseMetadata20261002.indexName

def keepBank : String := "P18.pairBoundary.keepBank"

/-- Exact native bank length `e+1+slots n*e` as fixed syntax. -/
def memLenSize : SizeExpr :=
  Problem18IMPBoundaryPhaseMetadata20261002.S.byte Problem18IMPBoundaryPhaseMetadata20261002.S.slots

def memLen (n e : Nat) : Nat := e+1+slots n*e

theorem memLenSize_value (n e : Nat) : value memLenSize n e=memLen n e := by
  simp [memLenSize,memLen,value,Problem18IMPBoundaryPhaseMetadata20261002.S.byte,
    Problem18IMPBoundaryPhaseMetadata20261002.S.slots,
    Problem18IMPBoundaryPhaseMetadata20261002.S.workspace,
    Problem18IMPBoundaryPhaseMetadata20261002.S.orbitWork,
    Problem18IMPBoundaryPhaseMetadata20261002.S.orbit,
    Problem18IMPBoundaryPhaseMetadata20261002.S.productWork,
    Problem18IMPBoundaryPhaseMetadata20261002.S.product,
    Problem18IMPBoundaryPhaseMetadata20261002.S.temp,
    Problem18IMPBoundaryPhaseMetadata20261002.S.action,
    Problem18IMPBoundaryPhaseMetadata20261002.S.matrix,
    Problem18IMPBoundaryPhaseMetadata20261002.S.seed,
    Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
    Problem18IMPBoundaryPhaseMetadata20261002.S.divisor,
    Problem18IMPBoundaryPhaseMetadata20261002.S.factor,
    Problem18IMPBoundaryPhaseMetadata20261002.S.first,
    Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
    Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
    slots,orbitWork,orbit,productWork,product,temp,action,matrix,seed,candidate,divisor,
    factor,first,scratchEnd,capacity,Problem18IMPBoundaryDependence20261001.maxLength,
    Problem18ClaudeIMPPivot20261001.rowStart]
  try ring

def memLenExpr : Expr :=
  expression Problem18IMPTensorGather20261002.cols canonical.e memLenSize

theorem memLenExpr_eval {B n e : Nat} {σ : Env}
    (hn : σ.vars Problem18IMPTensorGather20261002.cols=n)
    (he : σ.vars canonical.e=e) (hb : majorant memLenSize n e<B) :
    memLenExpr.evalB B σ=some (memLen n e) := by
  rw [← memLenSize_value]
  exact expression_eval memLenSize _ _ hn he hb

def zeroGap : Com := .store canonical.mem (.var canonical.e) (.lit 0)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- A field element stored in slot `s` of a native-bank snapshot at word offset `off`. -/
noncomputable def pairSlot (σ : Env) (off s : Nat) : K :=
  Problem18IMPFieldPresentation20261001.decode F
    (fun i => (σ.arrs pairBank).getD (off+(F.e+1)+s*F.e+i.val) 0)

/-- Semantic content of a snapshot. -/
structure Snap (σ : Env) (off : Nat) {n : Nat} (S : Matrix (Fin n) (Fin n) K) : Prop where
  matrix : ∀i j:Fin n,pairSlot F σ off (matrix n+i.val*n+j.val)=S i j
  vector : ∀j:Fin n,pairSlot F σ off (candidate n+j.val)=
    (Problem18PairBoundarySemantics20261004.sweepOf S).1 j
  polynomial : ∀j<capacity n,pairSlot F σ off (first n+j)=
    (Problem18PairBoundarySemantics20261004.sweepOf S).2.coeff (capacity n-1-j)
  canonical : ∀k < memLen n F.e,(σ.arrs pairBank).getD (off+k) 0<F.p

theorem slot_lt {n s i e : Nat} (hs : s < slots n) (hi : i<e) :
    e+1+s*e+i < memLen n e := by
  unfold memLen
  have : s*e+i < slots n*e := by
    calc s*e+i < s*e+e := by omega
      _=(s+1)*e := by ring
      _ ≤ slots n*e := Nat.mul_le_mul_right _ hs
  omega

theorem snap_of_state {B n off : Nat} {S : Matrix (Fin n) (Fin n) K} {σ0 σ : Env}
    (hs : Problem18IMPBoundarySweepState20261002.State F B S n σ0)
    (hv : ValidMemory F B σ0)
    (hcopy : ∀k < memLen n F.e,(σ.arrs pairBank).getD (off+k) 0=
      (σ0.arrs canonical.mem).getD k 0) :
    Snap F σ off S := by
  have hval : ∀s < slots n,pairSlot F σ off s=val F canonical WS σ0 s := by
    intro s hsl
    unfold pairSlot Problem18ClaudeIMPSlots20261001.val
    congr 1
    funext i
    unfold Problem18IMPFieldPresentation20261001.slice
    rw [hs.workspace]
    have := hcopy (F.e+1+s*F.e+i.val) (slot_lt hsl i.isLt)
    rw [← this]
    congr 1
    omega
  obtain ⟨_,_,_,_,_,hf,hg,hd,hcand,hseed,hm,ha,ht,hp,hw,hor,hsl⟩:=allocation n
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [hval _ (by
      have h1:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      have h2:=j.isLt
      simp only [Nat.succ_mul] at h1
      omega)]
    exact hs.matrix i j
  · intro j
    rw [hval _ (by have:=j.isLt;omega)]
    exact hs.vector j
  · intro j hj
    rw [hval _ (by omega)]
    exact hs.polynomial j hj
  · intro k hk
    rw [hcopy k hk]
    apply hv.coefficients
    rw [hs.length]
    exact hk

/-- The sweep invariant is transported across code that leaves the native
bank (outside the gap word) and the native ABI registers unchanged. -/
theorem state_transfer {B n i j : Nat} {S : Matrix (Fin n) (Fin n) K} {σ τ : Env}
    (hs : Problem18IMPBoundarySweepState20261002.State F B S i σ)
    (hm : MemAgree F WS j σ τ)
    (hdim : τ.vars dimName=σ.vars dimName)
    (hidx : τ.vars indexName=σ.vars indexName) :
    Problem18IMPBoundarySweepState20261002.State F B S i τ := by
  refine ⟨⟨hm.slots F hs.slots,?_,?_,?_,?_,?_⟩,?_,hs.index_le,?_,?_⟩
  · rw [hm.ws];exact hs.workspace
  · rw [hdim];exact hs.dimension
  · rw [hm.modBase];exact hs.modulus
  · rw [hm.length];exact hs.length
  · intro a b;rw [hm.val F];exact hs.matrix a b
  · rw [hidx];exact hs.index
  · intro a;rw [hm.val F];exact hs.vector a
  · intro a ha;rw [hm.val F];exact hs.polynomial a ha

/-- Identity frames give `MemAgree` at the gap word. -/
theorem memAgree_of_eq {B n i : Nat} {S : Matrix (Fin n) (Fin n) K} {σ τ : Env}
    (hs : Problem18IMPBoundarySweepState20261002.State F B S i σ)
    (hmem : τ.arrs canonical.mem=σ.arrs canonical.mem)
    (hscr : τ.arrs canonical.scratch=σ.arrs canonical.scratch)
    (hregs : ∀x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp,WS],
      τ.vars x=σ.vars x) :
    MemAgree F WS F.e σ τ := by
  refine ⟨by rw [hmem],fun k _=>by rw [hmem],?_,?_,by rw [hscr],
    hregs _ (by simp),hregs _ (by simp),hregs _ (by simp),hregs _ (by simp),
    hregs _ (by simp)⟩
  · rw [hs.workspace];omega
  · rw [hs.modulus];omega

/-- Clearing the gap word keeps the sweep invariant and makes the complete
native bank canonical. -/
theorem zeroGap_run {B n i : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (hs : Problem18IMPBoundarySweepState20261002.State F B S i σ) :
    ∃τ,Run B zeroGap σ τ 3 ∧
      Problem18IMPBoundarySweepState20261002.State F B S i τ ∧
      ValidMemory F B τ ∧
      τ.vars=σ.vars ∧ (∀a,a≠canonical.mem→τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have he : σ.vars canonical.e=F.e := hs.slots.base.degree
  have hB : F.e+1<B := by
    have h1:=hs.slots.base.memory_word
    rw [hs.length] at h1
    omega
  have hlen : F.e<(σ.arrs canonical.mem).length := by rw [hs.length];omega
  let τ:=σ.setArr canonical.mem F.e 0
  have hr : Run B zeroGap σ τ 3 := by
    have h:=Run.store (a:=canonical.mem) (B:=B) (σ:=σ)
      (by rw [evalB_var (by rw [he];omega),he]) (evalB_lit (by omega : 0<B)) hlen
    simpa [zeroGap,Expr.size] using h
  have hagree : MemAgree F WS F.e σ τ := by
    refine ⟨by simp [τ],?_,?_,?_,by simp [τ,show canonical.scratch≠canonical.mem by decide],rfl,rfl,rfl,rfl,rfl⟩
    · intro k hk
      simp only [τ,arrs_setArr,if_pos rfl]
      exact getD_set_ne (Ne.symm hk)
    · rw [hs.workspace];omega
    · rw [hs.modulus];omega
  have hst:=state_transfer F hs hagree rfl rfl
  refine ⟨τ,hr,hst,?_,rfl,?_,rfl,rfl⟩
  · apply validMemory_of_slots F hst.slots hst.workspace hst.modulus hst.length
    · rw [show τ.arrs canonical.mem=(σ.arrs canonical.mem).set F.e 0 by simp [τ]]
      rw [getD_set_self hlen]
      exact Nat.pos_of_ne_zero F.prime.ne_zero
    · have h:=hst.slots.base.scratch_fit
      omega
  · intro a ha
    simp [τ,ha]

end Mathproof.Problem18PairBoundaryPrefix20261004
end

-- Module 1627/1686: Mathproof.Meta.Problem18PairBoundaryPrefixRun20261004
section
/-!
# Pair boundary: the source stage and the move of the target tensor

`firstHalf` runs the source stage, clears the gap word, snapshots the native
bank, keeps a copy of the source coordinates and moves the target coordinates
into the gather buffer. The resulting state is again a complete P36
`BoundaryInput`, now for the target tensor.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryPrefixRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18TensorSorting20261001
open Problem18TensorGatherRefinement20261002
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryTransfer20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight workBank tensorBank externalState
   restoreNativeInvariants)

def snapA : Com := copyBlock canonical.mem pairBank memLenExpr (.lit 0) (.lit 0)
def keepA : Com :=
  copyBlock tensorBank keepBank (.var Problem18IMPTensorGather20261002.total) (.lit 0) (.lit 0)
def moveT : Com :=
  copyBlock targetBank tensorBank (.var Problem18IMPTensorGather20261002.total) (.lit 0) (.lit 0)

noncomputable def firstHalf : Com :=
  .seq stageController (.seq zeroGap (.seq snapA (.seq keepA moveT)))

theorem keep_not_written : keepBank∉arrayWrites stageController := by decide

theorem copyRegs_fresh : ∀x∈stageProtected,x∉copyRegs := by decide

theorem copyRegs_native : ∀x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp,WS,
    dimName,indexName],x∉copyRegs := by decide

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Concrete pre-state of the pair program: the P36 source input, the target
coordinates in `targetBank`, and two zero-initialised banks. -/
structure PairInput (F : FieldPresentation K) (B a b c : Nat) (u : Bool) (q : Nat)
    (A T : RectTensor a b c K) (sigma : Env) : Prop where
  src : BoundaryInput F B a b c u q A sigma
  target_fit : a*b*c*F.e ≤ (sigma.arrs targetBank).length
  target_value : ∀x<a*b*c*F.e,(sigma.arrs targetBank).getD x 0=
    (tensorCoordinates F T).getD x 0
  target_canonical : ∀x<a*b*c*F.e,(sigma.arrs targetBank).getD x 0<F.p
  keep_fit : a*b*c*F.e ≤ (sigma.arrs keepBank).length
  keep_len : (sigma.arrs keepBank).length=a*b*c*F.e
  pair_fit : 2*memLen (boundaryWidth a b c) F.e ≤ (sigma.arrs pairBank).length
  len_word : majorant memLenSize (boundaryWidth a b c) F.e+
    2*memLen (boundaryWidth a b c) F.e<B

theorem snap_of_pair {σ τ : Env} {off n : Nat} {S : Matrix (Fin n) (Fin n) K}
    (F : FieldPresentation K) (h : Snap F σ off S)
    (hp : τ.arrs pairBank=σ.arrs pairBank) : Snap F τ off S := by
  have hs : ∀s,pairSlot F τ off s=pairSlot F σ off s := by
    intro s;unfold pairSlot;rw [hp]
  exact ⟨fun i j=>by rw [hs];exact h.matrix i j,fun j=>by rw [hs];exact h.vector j,
    fun j hj=>by rw [hs];exact h.polynomial j hj,fun k hk=>by rw [hp];exact h.canonical k hk⟩

theorem ext_tensor (σ : Env) : (externalState σ).arrs tensorBank=σ.arrs tensorBank := rfl

theorem ext_vars (σ : Env) : (externalState σ).vars=σ.vars := rfl

theorem loaded_transfer {P : Problem18IMPTensorGather20261002.Parameters} {σ τ : Env}
    (h : P.loaded σ) (hv : ∀x∈stageProtected,τ.vars x=σ.vars x) : P.loaded τ := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  exact ⟨(hv _ (by simp [stageProtected])).trans h0,(hv _ (by simp [stageProtected])).trans h1,
    (hv _ (by simp [stageProtected])).trans h2,(hv _ (by simp [stageProtected])).trans h3,
    (hv _ (by simp [stageProtected])).trans h4,(hv _ (by simp [stageProtected])).trans h5,
    (hv _ (by simp [stageProtected])).trans h6⟩

/-- Output facts of the first half. -/
structure FirstOut (F : FieldPresentation K) (B a b c : Nat) (u : Bool) (q : Nat)
    (A T : RectTensor a b c K) (sigma rho : Env) (hfirst : (shape (sortOrder a b c) a b c).1=1) :
    Prop where
  input : BoundaryInput F B a b c u q T rho
  snap : Snap F rho 0 (stageGram u q A hfirst)
  keep : ∀k<a*b*c*F.e,(rho.arrs keepBank).getD k 0=(tensorCoordinates F A).getD k 0
  keep_len : (rho.arrs keepBank).length=(sigma.arrs keepBank).length
  target : rho.arrs targetBank=sigma.arrs targetBank
  pair_len : (rho.arrs pairBank).length=(sigma.arrs pairBank).length
  regs : ∀x∈stageProtected,rho.vars x=sigma.vars x
  inp : rho.inp=sigma.inp
  out : rho.out=sigma.out

theorem firstHalf_run (F : FieldPresentation K) {B a b c : Nat} {u : Bool} {q : Nat}
    {A T : RectTensor a b c K} {sigma : Env} (h : PairInput F B a b c u q A T sigma) :
    ∃rho t, Run B firstHalf sigma rho t ∧
      t ≤ stageCost F q a b c+3+
        (20*memLen (boundaryWidth a b c) F.e+9+memLenExpr.size+2)+
        2*(20*(a*b*c*F.e)+9+3) ∧
      FirstOut F B a b c u q A T sigma rho h.src.first := by
  have hNB : a*b*c*F.e<B := lt_of_le_of_lt h.src.tensor_fit h.src.tensor_word
  have hLB : memLen (boundaryWidth a b c) F.e<B := by have:=h.len_word;omega
  have hpB : F.p<B := by
    have hh:=h.src.nativeValid.arithmetic_word
    nlinarith
  -- source stage
  obtain ⟨s1,t1,ht1,hr1,hst1,hwork1,hi1,ho1⟩:=stageController_run F sigma h.src
  have hreg1 : ∀x∈stageProtected,s1.vars x=sigma.vars x :=
    fun x hx=>(run_frame hr1).1 x (stage_protected x hx)
  have harr1 : ∀a∈[tensorBank,targetBank,pairBank],s1.arrs a=sigma.arrs a :=
    fun a ha=>(run_frame hr1).2.1 a (stage_arrays a ha)
  have hkeep1 : s1.arrs keepBank=sigma.arrs keepBank := (run_frame hr1).2.1 _ keep_not_written
  -- gap
  obtain ⟨s2,hr2,hst2,hv2,hvars2,harr2,hi2,ho2⟩:=zeroGap_run F hst1
  -- snapshot
  have hcols2 : s2.vars Problem18IMPTensorGather20261002.cols=boundaryWidth a b c := by
    rw [hvars2,hreg1 _ (by simp [stageProtected])];exact h.src.cols_eq
  have he2 : s2.vars canonical.e=F.e := hv2.degree
  have hmemLen2 : (s2.arrs canonical.mem).length=memLen (boundaryWidth a b c) F.e := hst2.length
  have hpair2 : s2.arrs pairBank=sigma.arrs pairBank := by
    rw [harr2 _ (by decide),harr1 _ (by simp)]
  obtain ⟨s3,hr3,hcopy3,-,harr3,hlen3,hvars3,hi3,ho3⟩:=
    copyBlock_run (src:=canonical.mem) (dst:=pairBank) (by decide)
      (cntE:=memLenExpr) (sbE:=.lit 0) (dbE:=.lit 0) (B:=B) (n:=memLen (boundaryWidth a b c) F.e) (sourceBase:=0)
      (targetBase:=0) s2
      (memLenExpr_eval hcols2 he2 (by have:=h.len_word;omega))
      (evalB_lit (by omega)) (evalB_lit (by omega)) hLB (by omega) (by omega)
      (by omega)
      (by rw [hpair2];have:=h.pair_fit;omega)
      (by
        intro k hk
        have := hv2.coefficients (0+k) (by omega)
        omega)
  have hsnap3 : Snap F s3 0 (stageGram u q A h.src.first) :=
    snap_of_state F hst2 hv2 (by intro k hk;simpa using hcopy3 k hk)
  -- keep the source coordinates
  have hreg3 : ∀x∈stageProtected,s3.vars x=sigma.vars x := by
    intro x hx;rw [hvars3 x (copyRegs_fresh x hx),hvars2,hreg1 x hx]
  have htotal3 : s3.vars Problem18IMPTensorGather20261002.total=a*b*c*F.e := by
    rw [hreg3 _ (by simp [stageProtected])]
    simpa [externalState] using h.src.total_eq
  have htensor3 : s3.arrs tensorBank=sigma.arrs tensorBank := by
    rw [harr3 _ (by decide),harr2 _ (by decide),harr1 _ (by simp)]
  have hext : ∀k,(sigma.arrs tensorBank).getD k 0=
      ((externalState sigma).arrs tensorBank).getD k 0 := fun k=>by rw [ext_tensor]
  have hextLen : (sigma.arrs tensorBank).length=((externalState sigma).arrs tensorBank).length := by
    rw [ext_tensor]
  obtain ⟨s4,hr4,hcopy4,-,harr4,hlen4,hvars4,hi4,ho4⟩:=
    copyBlock_run (src:=tensorBank) (dst:=keepBank) (by decide)
      (cntE:=.var Problem18IMPTensorGather20261002.total) (sbE:=.lit 0) (dbE:=.lit 0)
      (B:=B) (n:=a*b*c*F.e) (sourceBase:=0) (targetBase:=0) s3
      (by rw [evalB_var (by rw [htotal3];exact hNB),htotal3])
      (evalB_lit (by omega)) (evalB_lit (by omega)) hNB (by omega) (by omega)
      (by rw [htensor3,hextLen];have:=h.src.tensor_fit;omega)
      (by rw [harr3 _ (by decide),harr2 _ (by decide),hkeep1];have:=h.keep_fit;omega)
      (by
        intro k hk
        rw [htensor3,hext]
        have := h.src.tensor_coefficients (0+k) (by rw [← hextLen];have:=h.src.tensor_fit;rw [hextLen] at *;omega)
        omega)
  -- move the target coordinates
  have hreg4 : ∀x∈stageProtected,s4.vars x=sigma.vars x := by
    intro x hx;rw [hvars4 x (copyRegs_fresh x hx),hreg3 x hx]
  have htotal4 : s4.vars Problem18IMPTensorGather20261002.total=a*b*c*F.e := by
    rw [hvars4 _ (by decide),htotal3]
  have htarget4 : s4.arrs targetBank=sigma.arrs targetBank := by
    rw [harr4 _ (by decide),harr3 _ (by decide),harr2 _ (by decide),harr1 _ (by simp)]
  have htensor4 : s4.arrs tensorBank=sigma.arrs tensorBank := by
    rw [harr4 _ (by decide),htensor3]
  obtain ⟨s5,hr5,hcopy5,hout5,harr5,hlen5,hvars5,hi5,ho5⟩:=
    copyBlock_run (src:=targetBank) (dst:=tensorBank) (by decide)
      (cntE:=.var Problem18IMPTensorGather20261002.total) (sbE:=.lit 0) (dbE:=.lit 0)
      (B:=B) (n:=a*b*c*F.e) (sourceBase:=0) (targetBase:=0) s4
      (by rw [evalB_var (by rw [htotal4];exact hNB),htotal4])
      (evalB_lit (by omega)) (evalB_lit (by omega)) hNB (by omega) (by omega)
      (by rw [htarget4];simpa using h.target_fit)
      (by rw [htensor4,hextLen];have:=h.src.tensor_fit;omega)
      (by
        intro k hk
        rw [htarget4]
        have := h.target_canonical (0+k) (by omega)
        omega)
  -- the target input
  have hreg5 : ∀x∈stageProtected,s5.vars x=sigma.vars x := by
    intro x hx;rw [hvars5 x (copyRegs_fresh x hx),hreg4 x hx]
  have hmem5 : s5.arrs canonical.mem=s2.arrs canonical.mem := by
    rw [harr5 _ (by decide),harr4 _ (by decide),harr3 _ (by decide)]
  have hscr5 : s5.arrs canonical.scratch=s2.arrs canonical.scratch := by
    rw [harr5 _ (by decide),harr4 _ (by decide),harr3 _ (by decide)]
  have hnat5 : ∀x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp,WS,
      dimName,indexName],s5.vars x=s2.vars x := by
    intro x hx
    rw [hvars5 x (copyRegs_native x hx),hvars4 x (copyRegs_native x hx),
      hvars3 x (copyRegs_native x hx)]
  obtain ⟨hv5,hs5⟩:=restoreNativeInvariants F hv2 hst2.slots hmem5
    (by rw [hscr5];exact hst2.slots.base.scratch_word)
    (by rw [hscr5];exact hst2.slots.base.scratch_fit)
    (hnat5 _ (by simp)) (hnat5 _ (by simp)) (hnat5 _ (by simp)) (hnat5 _ (by simp))
    (by rw [hnat5 _ (by simp)];exact hst2.slots.base.exp_word)
  have htensorLen5 : (s5.arrs tensorBank).length=((externalState sigma).arrs tensorBank).length := by
    rw [hlen5,htensor4,hextLen]
  have hworkS5 : s5.arrs workBank=s1.arrs workBank := by
    rw [harr5 _ (by decide),harr4 _ (by decide),harr3 _ (by decide),harr2 _ (by decide)]
  have hext5 : ∀k,(s5.arrs tensorBank).getD k 0=((externalState s5).arrs tensorBank).getD k 0 :=
    fun k=>by rw [ext_tensor]
  have hextLen5 : (s5.arrs tensorBank).length=((externalState s5).arrs tensorBank).length := by
    rw [ext_tensor]
  have hin : BoundaryInput F B a b c u q T s5 := {
    a_pos:=h.src.a_pos
    b_pos:=h.src.b_pos
    c_pos:=h.src.c_pos
    first:=h.src.first
    width_pos:=h.src.width_pos
    height_pos:=h.src.height_pos
    cells_eq:=h.src.cells_eq
    nativeValid:=hv5
    nativeSlots:=hs5
    workspace_eq:=by rw [hnat5 _ (by simp)];exact hst2.workspace
    modBase_zero:=by rw [hnat5 _ (by simp)];exact hst2.modulus
    native_length:=by rw [hmem5,hst2.length]
    unitary_reg:=by rw [hreg5 _ (by simp [stageProtected])];exact h.src.unitary_reg
    q_reg:=by rw [hreg5 _ (by simp [stageProtected])];exact h.src.q_reg
    exponent_word:=hs5.base.exp_word
    q_word:=h.src.q_word
    cols_eq:=by rw [hreg5 _ (by simp [stageProtected])];exact h.src.cols_eq
    dimC_eq:=by rw [hreg5 _ (by simp [stageProtected])];exact h.src.dimC_eq
    total_eq:=(hreg5 Problem18IMPTensorGather20261002.total (by simp [stageProtected])).trans h.src.total_eq
    gather_loaded:=loaded_transfer h.src.gather_loaded (fun x hx=>hreg5 x hx)
    gather_bounded:=h.src.gather_bounded
    tensor_fit:=by rw [← hextLen5,htensorLen5];exact h.src.tensor_fit
    tensor_word:=by rw [← hextLen5,htensorLen5];exact h.src.tensor_word
    tensor_coefficients:=by
      intro x hx
      rw [← hext5]
      rw [← hextLen5] at hx
      by_cases hxN : x<a*b*c*F.e
      · rw [show (s5.arrs tensorBank).getD x 0=(s4.arrs targetBank).getD x 0 by
          simpa using hcopy5 x hxN,htarget4]
        exact h.target_canonical x hxN
      · rw [hout5 x (Or.inr (by omega)),htensor4,hext]
        exact h.src.tensor_coefficients x (by rw [← hextLen];have hx2:=hx;rw [hlen5,htensor4] at hx2;exact hx2)
    tensor_value:=by
      intro x hx
      rw [← hext5,show (s5.arrs tensorBank).getD x 0=(s4.arrs targetBank).getD x 0 by
          simpa using hcopy5 x hx,htarget4]
      exact h.target_value x hx
    work_word:=by
      rw [hworkS5,(run_frame hr1).2.2.1 workBank];exact h.src.work_word
    work_fit:=by
      rw [hworkS5,(run_frame hr1).2.2.1 workBank];exact h.src.work_fit
    work_coefficients:=by rw [hworkS5];exact hwork1
    degree_word:=h.src.degree_word
    height_word:=h.src.height_word
    width_word:=h.src.width_word
    height_width_word:=h.src.height_width_word
    rectangular_word:=h.src.rectangular_word
    plain_word:=h.src.plain_word
    powered_word:=h.src.powered_word
    gathered_word:=h.src.gathered_word
    square_word:=h.src.square_word
    square_cells_word:=h.src.square_cells_word
    gram_word:=h.src.gram_word
    scratch_word:=h.src.scratch_word
    source_segment_word:=h.src.source_segment_word
    native_segment_word:=h.src.native_segment_word
    native_base_majorant:=h.src.native_base_majorant
    boundary_words:=h.src.boundary_words
    terminal_word:=h.src.terminal_word }
  refine ⟨s5,_,(hr1.seq (hr2.seq (hr3.seq (hr4.seq hr5)))),?_,?_⟩
  · simp only [Expr.size] at *
    omega
  refine ⟨hin,snap_of_pair F hsnap3 (by rw [harr5 _ (by decide),harr4 _ (by decide)]),?_,?_,?_,?_,
    hreg5,?_,?_⟩
  · intro k hk
    rw [harr5 _ (by decide),show (s4.arrs keepBank).getD k 0=(s3.arrs tensorBank).getD k 0 by
      simpa using hcopy4 k hk,htensor3,hext]
    exact h.src.tensor_value k hk
  · rw [harr5 _ (by decide),hlen4,harr3 _ (by decide),harr2 _ (by decide),hkeep1]
  · rw [harr5 _ (by decide),htarget4]
  · rw [harr5 _ (by decide),harr4 _ (by decide),hlen3,hpair2]
  · rw [hi5,hi4,hi3,hi2,hi1]
  · rw [ho5,ho4,ho3,ho2,ho1]

end Mathproof.Problem18PairBoundaryPrefixRun20261004
end

-- Module 1628/1686: Mathproof.Meta.Problem18PairBoundaryPrefixFull20261004
section
/-!
# Pair boundary: the complete two-tensor prefix

After `firstHalf`, the target stage runs, its native bank is snapshotted at
offset `memLen`, and the fixed P36 decision tail computes the guarded
recognizer bit of the target Gram matrix.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryPrefixFull20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18TensorSorting20261001
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryTransfer20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight workBank tensorBank)

def snapB : Com := copyBlock canonical.mem pairBank memLenExpr (.lit 0) memLenExpr

noncomputable def decisionProgram : Com := Problem18P36BoundaryDecision20261002.program
abbrev resultReg : String := Problem18P36BoundaryDecision20261002.resultReg

noncomputable def secondHalf : Com :=
  .seq stageController (.seq zeroGap (.seq snapB decisionProgram))

noncomputable def prefixProgram : Com := .seq firstHalf secondHalf

theorem decision_result_bit {B t : Nat} {sigma tau : Env}
    (h : Run B decisionProgram sigma tau t) :
    tau.vars resultReg=0 ∨ tau.vars resultReg=1 := by
  obtain ⟨k,hk,hstep⟩:=h
  unfold decisionProgram Problem18P36BoundaryDecision20261002.program at hstep
  cases hstep with
  | seq _ h1 =>
    cases h1 with
    | seq _ h2 =>
      cases h2 with
      | seq _ hfinish =>
        exact Problem18P36BoundaryRoutedController20261003.finishProgram_result_bit
          ⟨_,le_rfl,hfinish⟩

theorem decision_protected : ∀x∈stageProtected,x∉scalarWrites decisionProgram := by decide

theorem stage_keep : ∀a∈[keepBank],a∉arrayWrites stageController := by decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable def prefixCost (F : FieldPresentation K) (q a b c : Nat) : Nat :=
  2*stageCost F q a b c+6+
    2*(20*memLen (boundaryWidth a b c) F.e+9+2*memLenExpr.size+2)+
    2*(20*(a*b*c*F.e)+9+3)+
    Problem18P36BoundaryDecision20261002.cost F (boundaryWidth a b c)

/-- Everything the mode tails consume. -/
structure PrefixOut (F : FieldPresentation K) (B a b c : Nat) (u : Bool) (q : Nat)
    (A T : RectTensor a b c K) (sigma tau : Env)
    (hfirst : (shape (sortOrder a b c) a b c).1=1) : Prop where
  snapA : Snap F tau 0 (stageGram u q A hfirst)
  snapB : Snap F tau (memLen (boundaryWidth a b c) F.e) (stageGram u q T hfirst)
  bit : tau.vars resultReg=0 ∨ tau.vars resultReg=1
  result : tau.vars resultReg=1 ↔
    Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck (stageGram u q T hfirst)=true
  slots : Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
    (slots (boundaryWidth a b c)) B tau
  keep : ∀k<a*b*c*F.e,(tau.arrs keepBank).getD k 0=(tensorCoordinates F A).getD k 0
  target : tau.arrs targetBank=sigma.arrs targetBank
  pair_len : (tau.arrs pairBank).length=(sigma.arrs pairBank).length
  keep_len : (tau.arrs keepBank).length=(sigma.arrs keepBank).length
  regs : ∀x∈stageProtected,tau.vars x=sigma.vars x
  inp : tau.inp=sigma.inp
  out : tau.out=sigma.out
  mem_len : (tau.arrs canonical.mem).length=memLen (boundaryWidth a b c) F.e
  tensor_canon : ∀x<(tau.arrs tensorBank).length,(tau.arrs tensorBank).getD x 0<F.p
  tensor_word : (tau.arrs tensorBank).length<B
  keep_canon : ∀x<(tau.arrs keepBank).length,(tau.arrs keepBank).getD x 0<F.p
  keep_word : (tau.arrs keepBank).length<B
  tensor_value : ∀x<a*b*c*F.e,(tau.arrs tensorBank).getD x 0=(tensorCoordinates F T).getD x 0
  tensor_len : (tau.arrs tensorBank).length=(sigma.arrs tensorBank).length

theorem prefix_run (F : FieldPresentation K) {B a b c : Nat} {u : Bool} {q : Nat}
    {A T : RectTensor a b c K} {sigma : Env} (h : PairInput F B a b c u q A T sigma) :
    ∃tau t, Run B prefixProgram sigma tau t ∧ t ≤ prefixCost F q a b c ∧
      PrefixOut F B a b c u q A T sigma tau h.src.first := by
  obtain ⟨rho,t0,hr0,ht0,ho⟩:=firstHalf_run F h
  have hLB : memLen (boundaryWidth a b c) F.e<B := by have:=h.len_word;omega
  have hpB : F.p<B := by
    have hh:=h.src.nativeValid.arithmetic_word
    nlinarith
  -- target stage
  obtain ⟨s6,t6,ht6,hr6,hst6,-,hi6,ho6⟩:=stageController_run F rho ho.input
  have hreg6 : ∀x∈stageProtected,s6.vars x=rho.vars x :=
    fun x hx=>(run_frame hr6).1 x (stage_protected x hx)
  have harr6 : ∀a∈[tensorBank,targetBank,pairBank],s6.arrs a=rho.arrs a :=
    fun a ha=>(run_frame hr6).2.1 a (stage_arrays a ha)
  have hkeep6 : s6.arrs keepBank=rho.arrs keepBank :=
    (run_frame hr6).2.1 _ (stage_keep _ (by simp))
  obtain ⟨s7,hr7,hst7,hv7,hvars7,harr7,hi7,ho7⟩:=zeroGap_run F hst6
  have hcols7 : s7.vars Problem18IMPTensorGather20261002.cols=boundaryWidth a b c := by
    rw [hvars7,hreg6 _ (by simp [stageProtected]),ho.regs _ (by simp [stageProtected])]
    exact h.src.cols_eq
  have he7 : s7.vars canonical.e=F.e := hv7.degree
  have hpair7 : s7.arrs pairBank=rho.arrs pairBank := by
    rw [harr7 _ (by decide),harr6 _ (by simp)]
  have hL : memLenExpr.evalB B s7=some (memLen (boundaryWidth a b c) F.e) :=
    memLenExpr_eval hcols7 he7 (by have:=h.len_word;omega)
  obtain ⟨s8,hr8,hcopy8,hout8,harr8,hlen8,hvars8,hi8,ho8⟩:=
    copyBlock_run (src:=canonical.mem) (dst:=pairBank) (by decide)
      (cntE:=memLenExpr) (sbE:=.lit 0) (dbE:=memLenExpr) (B:=B)
      (n:=memLen (boundaryWidth a b c) F.e) (sourceBase:=0)
      (targetBase:=memLen (boundaryWidth a b c) F.e) s7 hL
      (evalB_lit (by omega))
      (by
        have h1 : ((s7.setVar cntReg (memLen (boundaryWidth a b c) F.e)).setVar sbReg 0).vars
            Problem18IMPTensorGather20261002.cols=boundaryWidth a b c := by
          rw [vars_setVar,vars_setVar,if_neg (by decide),if_neg (by decide)];exact hcols7
        have h2 : ((s7.setVar cntReg (memLen (boundaryWidth a b c) F.e)).setVar sbReg 0).vars
            canonical.e=F.e := by
          rw [vars_setVar,vars_setVar,if_neg (by decide),if_neg (by decide)];exact he7
        exact memLenExpr_eval h1 h2 (by have:=h.len_word;omega))
      hLB (by omega) (by have:=h.len_word;omega)
      (by rw [hst7.length];simp [memLen])
      (by rw [hpair7,ho.pair_len];have:=h.pair_fit;omega)
      (by
        intro k hk
        have := hv7.coefficients (0+k) (by rw [hst7.length];simpa [memLen] using hk)
        omega)
  have hsnapB : Snap F s8 (memLen (boundaryWidth a b c) F.e) (stageGram u q T h.src.first) :=
    snap_of_state F hst7 hv7 (by intro k hk;simpa using hcopy8 k hk)
  have hsnapA : Snap F s8 0 (stageGram u q A h.src.first) := by
    have hs:=ho.snap
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      rw [← hs.matrix i j]
      unfold pairSlot
      congr 1;funext t
      rw [hout8 _ (Or.inl ?_),hpair7]
      have := slot_lt (n:=boundaryWidth a b c) (e:=F.e)
        (s:=matrix (boundaryWidth a b c)+i.val*(boundaryWidth a b c)+j.val) (i:=t.val)
        (by
          obtain ⟨_,_,_,_,_,_,_,_,_,_,hm,ha,_,_,_,_,_⟩:=allocation (boundaryWidth a b c)
          have h1:=Nat.mul_le_mul_right (boundaryWidth a b c) (Nat.succ_le_of_lt i.isLt)
          have h2:=j.isLt
          simp only [Nat.succ_mul] at h1
          unfold slots orbitWork orbit productWork product temp action at *
          omega) t.isLt
      omega
    · intro j
      rw [← hs.vector j]
      unfold pairSlot
      congr 1;funext t
      rw [hout8 _ (Or.inl ?_),hpair7]
      have := slot_lt (n:=boundaryWidth a b c) (e:=F.e)
        (s:=candidate (boundaryWidth a b c)+j.val) (i:=t.val)
        (by
          obtain ⟨_,_,_,_,_,_,_,_,hc,hsd,hm,ha,_,_,_,_,_⟩:=allocation (boundaryWidth a b c)
          have h2:=j.isLt
          unfold slots orbitWork orbit productWork product temp action at *
          omega) t.isLt
      omega
    · intro j hj
      rw [← hs.polynomial j hj]
      unfold pairSlot
      congr 1;funext t
      rw [hout8 _ (Or.inl ?_),hpair7]
      have := slot_lt (n:=boundaryWidth a b c) (e:=F.e)
        (s:=first (boundaryWidth a b c)+j) (i:=t.val)
        (by
          obtain ⟨_,_,_,_,_,hf,hg,hd,hc,hsd,hm,ha,_,_,_,_,_⟩:=allocation (boundaryWidth a b c)
          unfold slots orbitWork orbit productWork product temp action at *
          omega) t.isLt
      omega
    · intro k hk
      rw [hout8 _ (Or.inl (by simpa using hk)),hpair7]
      exact hs.canonical k hk
  -- decision
  have hst8 : Problem18IMPBoundarySweepState20261002.State F B
      (stageGram u q T h.src.first) (boundaryWidth a b c) s8 := by
    apply state_transfer F hst7
      (memAgree_of_eq F hst7 (harr8 _ (by decide)) (harr8 _ (by decide))
        (fun x hx=>hvars8 x (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide)))
    · exact hvars8 _ (by decide)
    · exact hvars8 _ (by decide)
  obtain ⟨s9,hr9,hslots9,hres9,hi9,ho9⟩:=
    Problem18P36BoundaryDecision20261002.program_run F hst8 h.src.boundary_words h.src.terminal_word
  have hbit:=decision_result_bit (t:=Problem18P36BoundaryDecision20261002.cost F (boundaryWidth a b c)) hr9
  have hpair9 : s9.arrs pairBank=s8.arrs pairBank := (run_frame hr9).2.1 _ (by decide)
  have hkeep9 : s9.arrs keepBank=s8.arrs keepBank := (run_frame hr9).2.1 _ (by decide)
  have htarget9 : s9.arrs targetBank=s8.arrs targetBank := (run_frame hr9).2.1 _ (by decide)
  refine ⟨s9,_,hr0.seq (hr6.seq (hr7.seq (hr8.seq hr9))),?_,?_⟩
  · unfold prefixCost
    simp only [Expr.size] at *
    omega
  refine ⟨snap_of_pair F hsnapA hpair9,snap_of_pair F hsnapB hpair9,hbit,hres9,hslots9,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    rw [hkeep9,harr8 _ (by decide),harr7 _ (by decide),hkeep6]
    exact ho.keep k hk
  · rw [htarget9,harr8 _ (by decide),harr7 _ (by decide),harr6 _ (by simp),ho.target]
  · rw [hpair9,hlen8,hpair7,ho.pair_len]
  · rw [hkeep9,harr8 _ (by decide),harr7 _ (by decide),hkeep6,ho.keep_len]
  · intro x hx
    rw [(run_frame hr9).1 x (decision_protected x hx),hvars8 x (copyRegs_fresh x hx),hvars7,
      hreg6 x hx,ho.regs x hx]
  · rw [hi9,hi8,hi7,hi6,ho.inp]
  · rw [ho9,ho8,ho7,ho6,ho.out]
  · rw [(run_frame hr9).2.2.1 canonical.mem,harr8 _ (by decide),hst7.length];rfl
  · have ht : s9.arrs tensorBank=rho.arrs tensorBank := by
      rw [(run_frame hr9).2.1 _ (by decide),harr8 _ (by decide),harr7 _ (by decide),
        harr6 _ (by simp)]
    rw [ht];exact ho.input.tensor_coefficients
  · have ht : s9.arrs tensorBank=rho.arrs tensorBank := by
      rw [(run_frame hr9).2.1 _ (by decide),harr8 _ (by decide),harr7 _ (by decide),
        harr6 _ (by simp)]
    rw [ht];exact ho.input.tensor_word
  · have hk : s9.arrs keepBank=rho.arrs keepBank := by
      rw [hkeep9,harr8 _ (by decide),harr7 _ (by decide),hkeep6]
    rw [hk,ho.keep_len,h.keep_len]
    intro x hx
    rw [ho.keep x hx,← h.src.tensor_value x hx]
    exact h.src.tensor_coefficients x (lt_of_lt_of_le hx h.src.tensor_fit)
  · have hk : s9.arrs keepBank=rho.arrs keepBank := by
      rw [hkeep9,harr8 _ (by decide),harr7 _ (by decide),hkeep6]
    rw [hk,ho.keep_len,h.keep_len]
    exact lt_of_le_of_lt h.src.tensor_fit h.src.tensor_word
  · have ht : s9.arrs tensorBank=rho.arrs tensorBank := by
      rw [(run_frame hr9).2.1 _ (by decide),harr8 _ (by decide),harr7 _ (by decide),
        harr6 _ (by simp)]
    rw [ht];exact ho.input.tensor_value
  · have ht : s9.arrs tensorBank=rho.arrs tensorBank := by
      rw [(run_frame hr9).2.1 _ (by decide),harr8 _ (by decide),harr7 _ (by decide),
        harr6 _ (by simp)]
    rw [ht];exact (run_frame hr0).2.2.1 tensorBank

end Mathproof.Problem18PairBoundaryPrefixFull20261004
end

-- Module 1633/1686: Mathproof.Meta.Problem18PairBoundaryModeUnitary20261004
section
/-!
# Pair boundary modes: the unitary mode tail

In the unitary mode the pair bit is `rT && decide (fA = fB)`, where `fA`, `fB`
are the final sweep polynomials held in the two pairBank snapshots and `rT` is
the guarded recognizer bit of the target Gram matrix (in `resultReg`). Both
polynomials have degree `≤ n*n < capacity n`, so their equality is equality of
the `capacity n` coefficient slots, i.e. (canonical words) of
`capacity n * e` raw words. The program reads `n` and `e` from registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Mathproof.Problem18PairBoundaryModeUnitary20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002
open Mathproof.Problem18PairBoundaryModeCompare20261004
open Mathproof.Problem18PairBoundaryStage20261004 (pairBank)
open Mathproof.Problem18PairBoundaryPrefix20261004

def modeResult : String := "P18.pairBoundary.mode.result"
def cntR : String := "P18.pairBoundary.mode.cnt"
def o1R : String := "P18.pairBoundary.mode.o1"
def o2R : String := "P18.pairBoundary.mode.o2"
def idxR : String := "P18.pairBoundary.mode.idx"
def flagR : String := "P18.pairBoundary.mode.flag"
abbrev rTReg : String := Problem18P36BoundaryDecision20261002.resultReg
abbrev colsReg : String := Problem18IMPTensorGather20261002.cols

/-- Registers written by the unitary tail. -/
def unitaryRegs : List String := [modeResult,cntR,o1R,o2R,idxR,flagR]

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul

def cntSize : SizeExpr :=
  Problem18IMPBoundaryPhaseMetadata20261002.S.capacity *ₛ SizeExpr.degree
def o1Size : SizeExpr :=
  Problem18IMPBoundaryPhaseMetadata20261002.S.byte Problem18IMPBoundaryPhaseMetadata20261002.S.first
def o2Size : SizeExpr := memLenSize +ₛ o1Size

def offset (n e : Nat) : Nat := e+1+first n*e

theorem cntSize_value (n e : Nat) : value cntSize n e=capacity n*e := by
  simp [cntSize,value,Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,capacity]

theorem o1Size_value (n e : Nat) : value o1Size n e=offset n e := by
  simp [o1Size,offset,value,Problem18IMPBoundaryPhaseMetadata20261002.S.byte,
    Problem18IMPBoundaryPhaseMetadata20261002.S.workspace,
    Problem18IMPBoundaryPhaseMetadata20261002.S.first,
    Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
    Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
    first,scratchEnd,capacity,Problem18IMPBoundaryDependence20261001.maxLength,
    Problem18ClaudeIMPPivot20261001.rowStart]
  try ring

theorem o2Size_value (n e : Nat) : value o2Size n e=memLen n e+offset n e := by
  simp only [o2Size,value]
  rw [memLenSize_value,o1Size_value]

def ex (s : SizeExpr) : Expr := expression colsReg canonical.e s

/-- The fixed unitary tail. -/
noncomputable def unitaryMode : Com :=
  .seq (.assign modeResult (.lit 0))
    (.ite (.eq (.var rTReg) (.lit 1))
      (.seq (.assign cntR (ex cntSize)) <| .seq (.assign o1R (ex o1Size)) <|
        .seq (.assign o2R (ex o2Size)) <|
        .seq (segEq pairBank idxR cntR o1R o2R flagR) (.assign modeResult (.var flagR)))
      .skip)

def unitaryCost (n e : Nat) : Nat :=
  20*(capacity n*e)+30+(ex cntSize).size+(ex o1Size).size+(ex o2Size).size

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem slot_index {n s i : Nat} (hs : s< slots n) (hi : i<F.e) :
    F.e+1+s*F.e+i< memLen n F.e := slot_lt hs hi

theorem first_add_lt {n j : Nat} (hj : j<capacity n) : first n+j< slots n := by
  obtain ⟨_,_,_,_,_,hf,hg,hd,hcand,hseed,hm,ha,ht,hp,hw,hor,hsl⟩:=allocation n
  omega

/-- Word equality of the two polynomial regions is equality of the final
sweep polynomials. -/
theorem words_iff_poly {σ : Env} {n : Nat} {SA SB : Matrix (Fin n) (Fin n) K}
    (hA : Snap F σ 0 SA) (hB : Snap F σ (memLen n F.e) SB) :
    (∀k<capacity n*F.e,(σ.arrs pairBank).getD (offset n F.e+k) 0=
        (σ.arrs pairBank).getD (memLen n F.e+offset n F.e+k) 0) ↔
      (Problem18PairBoundarySemantics20261004.sweepOf SA).2=
        (Problem18PairBoundarySemantics20261004.sweepOf SB).2 := by
  have he : 0<F.e := F.degree_pos
  have hslot : ∀ j<capacity n,
      ((∀i<F.e,(σ.arrs pairBank).getD (offset n F.e+(j*F.e+i)) 0=
        (σ.arrs pairBank).getD (memLen n F.e+offset n F.e+(j*F.e+i)) 0) ↔
       pairSlot F σ 0 (first n+j)=pairSlot F σ (memLen n F.e) (first n+j)) := by
    intro j hj
    have hidx : ∀ i<F.e, F.e+1+(first n+j)*F.e+i< memLen n F.e :=
      fun i hi=>slot_index F (first_add_lt hj) hi
    have hoff : ∀ i, offset n F.e+(j*F.e+i)=F.e+1+(first n+j)*F.e+i := by
      intro i;unfold offset;ring
    have h1 : ∀ i, offset n F.e+(j*F.e+i)=0+(F.e+1)+(first n+j)*F.e+i := by
      intro i;unfold offset;ring
    have h2 : ∀ i, memLen n F.e+offset n F.e+(j*F.e+i)=memLen n F.e+(F.e+1)+(first n+j)*F.e+i := by
      intro i;unfold offset;ring
    have hv : Problem18IMPFieldPresentation20261001.Canonical F
        (fun i : Fin F.e=>(σ.arrs pairBank).getD (0+(F.e+1)+(first n+j)*F.e+i.val) 0) := by
      intro i
      have := hA.canonical _ (hidx i.val i.isLt)
      dsimp only
      convert this using 2
      ring
    have hw : Problem18IMPFieldPresentation20261001.Canonical F
        (fun i : Fin F.e=>(σ.arrs pairBank).getD (memLen n F.e+(F.e+1)+(first n+j)*F.e+i.val) 0) := by
      intro i
      have := hB.canonical _ (hidx i.val i.isLt)
      dsimp only
      convert this using 2
      ring
    unfold pairSlot
    rw [Problem18IMPFieldPresentation20261001.decode_injective F hv hw]
    constructor
    · intro h
      funext i
      have := h i.val i.isLt
      rwa [h1,h2] at this
    · intro h i hi
      have := congrFun h ⟨i,hi⟩
      rw [h1,h2]
      exact this
  have hdeg : ∀ (S : Matrix (Fin n) (Fin n) K),
      (Problem18PairBoundarySemantics20261004.sweepOf S).2.natDegree<capacity n := by
    intro S
    have:=Problem18DeterministicCyclicSweep20261001.sweep_degree_le S.toLin' n
    unfold capacity
    unfold Problem18PairBoundarySemantics20261004.sweepOf
    nlinarith
  constructor
  · intro h
    ext m
    by_cases hm : m<capacity n
    · have hj : capacity n-1-m<capacity n := by omega
      have hs:=(hslot _ hj).mp (fun i hi=>h _ (by
        have : (capacity n-1-m)*F.e+i<(capacity n-1-m+1)*F.e := by nlinarith
        have h2 : (capacity n-1-m+1)*F.e≤ capacity n*F.e :=
          Nat.mul_le_mul_right _ (by omega)
        omega))
      rw [hA.polynomial _ hj,hB.polynomial _ hj] at hs
      have hm' : capacity n-1-(capacity n-1-m)=m := by omega
      rwa [hm'] at hs
    · rw [coeff_eq_zero_of_natDegree_lt (by have:=hdeg SA;omega),
        coeff_eq_zero_of_natDegree_lt (by have:=hdeg SB;omega)]
  · intro h k hk
    have hj : k/F.e<capacity n := by
      rw [Nat.div_lt_iff_lt_mul he];exact hk
    have hk' : k=k/F.e*F.e+k%F.e := by
      have:=Nat.div_add_mod k F.e;rw [Nat.mul_comm] at this;omega
    have hs:=(hslot _ hj).mpr (by
      rw [hA.polynomial _ hj,hB.polynomial _ hj,h])
    rw [hk']
    exact hs _ (Nat.mod_lt _ he)

theorem vars_set_ne {σ : Env} {x y : String} {v : Nat} (h : y≠x) :
    (σ.setVar x v).vars y=σ.vars y := by simp [h]

/-- The unitary tail. -/
theorem unitaryMode_run {B n : Nat} {SA SB : Matrix (Fin n) (Fin n) K} {σ : Env}
    (hA : Snap F σ 0 SA) (hB : Snap F σ (memLen n F.e) SB)
    (hcols : σ.vars colsReg=n) (he : σ.vars canonical.e=F.e)
    (hbit : σ.vars rTReg=0 ∨ σ.vars rTReg=1)
    (hlen : 2*memLen n F.e≤(σ.arrs pairBank).length)
    (hpB : F.p<B) (hB1 : 1<B)
    (hwc : majorant cntSize n F.e<B) (hwo : majorant o2Size n F.e<B)
    (hwl : 2*memLen n F.e<B) :
    ∃τ,Run B unitaryMode σ τ (unitaryCost n F.e) ∧
      (τ.vars modeResult=0 ∨ τ.vars modeResult=1) ∧
      (τ.vars modeResult=1 ↔ (σ.vars rTReg=1 ∧
        (Problem18PairBoundarySemantics20261004.sweepOf SA).2=
          (Problem18PairBoundarySemantics20261004.sweepOf SB).2)) ∧
      τ.arrs=σ.arrs ∧ (∀x,x∉unitaryRegs→τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let L:=memLen n F.e
  let o:=offset n F.e
  let c:=capacity n*F.e
  have hcl : first n+capacity n≤ slots n := by
    obtain ⟨_,_,_,_,_,hf,hg,hd,hcand,hseed,hm,ha,ht,hp,hw,hor,hsl⟩:=allocation n
    omega
  have hoc : o+c≤L := by
    have : (first n+capacity n)*F.e≤ slots n*F.e := Nat.mul_le_mul_right _ hcl
    simp only [o,c,L,offset,memLen]
    nlinarith
  let s0:=σ.setVar modeResult 0
  have hr0 : Run B (.assign modeResult (.lit 0)) σ s0 2 :=
    (Run.assign (evalB_lit (by omega : 0<B)))
  have hrT0 : s0.vars rTReg=σ.vars rTReg := vars_set_ne (by decide)
  rcases hbit with hz|hone
  · -- rejected target: result stays 0
    have hc : (Cond.eq (.var rTReg) (.lit 1)).evalB B s0=some false := by
      have:=evalB_condEq (evalB_var (σ:=s0) (x:=rTReg) (B:=B) (by rw [hrT0,hz];omega))
        (evalB_lit (σ:=s0) (B:=B) (n:=1) hB1)
      rw [this,hrT0,hz];rfl
    have hr:=hr0.seq (Run.ite_false (c:=(.seq (.assign cntR (ex cntSize)) <|
        .seq (.assign o1R (ex o1Size)) <| .seq (.assign o2R (ex o2Size)) <|
        .seq (segEq pairBank idxR cntR o1R o2R flagR) (.assign modeResult (.var flagR))))
      hc Run.skip)
    refine ⟨s0,hr.mono (by simp [unitaryCost,Cond.size,Expr.size];omega),
      Or.inl (by simp [s0]),?_,rfl,?_,rfl,rfl⟩
    · rw [show s0.vars modeResult=0 by simp [s0],hz];simp
    · intro x hx
      have : x≠modeResult := fun h=>hx (by simp [unitaryRegs,h])
      simp [s0,this]
  · have hc : (Cond.eq (.var rTReg) (.lit 1)).evalB B s0=some true := by
      have:=evalB_condEq (evalB_var (σ:=s0) (x:=rTReg) (B:=B) (by rw [hrT0,hone];omega))
        (evalB_lit (σ:=s0) (B:=B) (n:=1) hB1)
      rw [this,hrT0,hone];rfl
    have hs0c : s0.vars colsReg=n := (vars_set_ne (by decide)).trans hcols
    have hs0e : s0.vars canonical.e=F.e := (vars_set_ne (by decide)).trans he
    have hmo1 : majorant o1Size n F.e<B := by
      have := hwo;simp only [o2Size,majorant] at this;omega
    let s1:=s0.setVar cntR c
    have hr1 : Run B (.assign cntR (ex cntSize)) s0 s1 (1+(ex cntSize).size) :=
      Run.assign (by
        rw [show c=value cntSize n F.e from (cntSize_value _ _).symm]
        exact expression_eval cntSize _ _ hs0c hs0e hwc)
    let s2:=s1.setVar o1R o
    have hr2 : Run B (.assign o1R (ex o1Size)) s1 s2 (1+(ex o1Size).size) :=
      Run.assign (by
        rw [show o=value o1Size n F.e from (o1Size_value _ _).symm]
        exact expression_eval o1Size _ _ ((vars_set_ne (by decide)).trans hs0c)
          ((vars_set_ne (by decide)).trans hs0e) hmo1)
    let s3:=s2.setVar o2R (L+o)
    have hr3 : Run B (.assign o2R (ex o2Size)) s2 s3 (1+(ex o2Size).size) :=
      Run.assign (by
        rw [show L+o=value o2Size n F.e from (o2Size_value _ _).symm]
        exact expression_eval o2Size _ _ ((vars_set_ne (by decide)).trans ((vars_set_ne (by decide)).trans hs0c))
          ((vars_set_ne (by decide)).trans ((vars_set_ne (by decide)).trans hs0e)) hwo)
    have hs3arr : s3.arrs=σ.arrs := rfl
    obtain ⟨s4,hr4,hfl,hflag,harr4,hvars4,hi4,ho4⟩:=
      segEq_run (arr:=pairBank) (idx:=idxR) (cnt:=cntR) (o1:=o1R) (o2:=o2R) (flag:=flagR)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (B:=B) (n:=c) (b1:=o) (b2:=L+o) s3 hB1 (by omega)
        ((vars_set_ne (by decide)).trans ((vars_set_ne (by decide)).trans (by simp [s1]))) ((vars_set_ne (by decide)).trans (by simp [s2])) (by simp [s3])
        (by omega) (by omega) (by rw [hs3arr];omega) (by rw [hs3arr];omega)
        (by
          intro k hk
          rw [hs3arr]
          have h1:=hA.canonical (o+k) (by omega)
          have h2:=hB.canonical (o+k) (by omega)
          simp only [Nat.zero_add] at h1
          constructor
          · omega
          · show (σ.arrs pairBank).getD (memLen n F.e+offset n F.e+k) 0<B
            rw [Nat.add_assoc]
            exact lt_trans h2 hpB)
    let s5:=s4.setVar modeResult (s4.vars flagR)
    have hr5 : Run B (.assign modeResult (.var flagR)) s4 s5 2 :=
      Run.assign (evalB_var (by rcases hfl with h|h <;> rw [h] <;> omega))
    have hr:=hr0.seq (Run.ite_true (d:=.skip) hc
      (hr1.seq (hr2.seq (hr3.seq (hr4.seq hr5)))))
    refine ⟨s5,hr.mono (by simp [unitaryCost,Cond.size,Expr.size,c];omega),?_,?_,?_,?_,?_,?_⟩
    · simpa [s5] using hfl
    · have hwords := words_iff_poly F hA hB
      simp only [s5,vars_setVar,if_pos rfl,ite_true]
      rw [hflag,hs3arr]
      constructor
      · intro h
        refine ⟨hone,hwords.mp ?_⟩
        intro k hk
        have := h k hk
        simpa [Nat.add_assoc] using this
      · rintro ⟨-,h⟩ k hk
        have := hwords.mpr h k hk
        simpa [Nat.add_assoc] using this
    · simp [s5,harr4,hs3arr]
    · intro x hx
      have h1 : x≠modeResult := fun h=>hx (by simp [unitaryRegs,h])
      have h2 : x≠cntR := fun h=>hx (by simp [unitaryRegs,h])
      have h3 : x≠o1R := fun h=>hx (by simp [unitaryRegs,h])
      have h4 : x≠o2R := fun h=>hx (by simp [unitaryRegs,h])
      have h5 : x≠idxR := fun h=>hx (by simp [unitaryRegs,h])
      have h6 : x≠flagR := fun h=>hx (by simp [unitaryRegs,h])
      simp only [s5,vars_setVar,if_neg h1]
      rw [hvars4 x h5 h6]
      simp [s3,s2,s1,s0,h1,h2,h3,h4]
    · exact hi4
    · exact ho4

variable [BEq K] [LawfulBEq K]

/-- The unitary pair bit equals the frozen unitary query on the sorted matrices. -/
theorem modeAnswer_true_eq {n d : Nat} (p q : Nat) (sA sT : RectTensor 1 n d K) (hnd : n ≤ d)
    (hfirst : Problem18BoundaryRawChecks20261001.firstCheck true q sA=true) :
    Problem18PairBoundarySemantics20261004.modeAnswer true p q sA sT=
      Problem18UnitaryRawQuery20261001.queryCheck q
        (Problem18DimensionOneBoundary20260930.matrixOf sA)
        (Problem18DimensionOneBoundary20260930.matrixOf sT) := by
  have h:=Problem18PairBoundarySemantics20261004.trial_eq true p q sA sT hnd hfirst
  simp only [Problem18BoundaryQueryAssembly20261001.trial,if_true,Option.some.injEq] at h
  exact h.symm

/-- The unitary tail decides the frozen unitary query. -/
theorem unitaryMode_query {B n d : Nat} (p q : Nat) {sA sT : RectTensor 1 n d K} {σ : Env}
    (hA : Snap F σ 0 (Problem18PairBoundarySemantics20261004.gramOf true q sA))
    (hB : Snap F σ (memLen n F.e) (Problem18PairBoundarySemantics20261004.gramOf true q sT))
    (hcols : σ.vars colsReg=n) (he : σ.vars canonical.e=F.e)
    (hbit : σ.vars rTReg=0 ∨ σ.vars rTReg=1)
    (hrT : σ.vars rTReg=1 ↔ Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (Problem18PairBoundarySemantics20261004.gramOf true q sT)=true)
    (hlen : 2*memLen n F.e ≤ (σ.arrs pairBank).length)
    (hpB : F.p<B) (hB1 : 1<B)
    (hwc : majorant cntSize n F.e<B) (hwo : majorant o2Size n F.e<B)
    (hwl : 2*memLen n F.e<B)
    (hnd : n ≤ d) (hfirst : Problem18BoundaryRawChecks20261001.firstCheck true q sA=true) :
    ∃τ,Run B unitaryMode σ τ (unitaryCost n F.e) ∧
      (τ.vars modeResult=0 ∨ τ.vars modeResult=1) ∧
      (τ.vars modeResult=1 ↔
        Problem18UnitaryRawQuery20261001.queryCheck q
          (Problem18DimensionOneBoundary20260930.matrixOf sA)
          (Problem18DimensionOneBoundary20260930.matrixOf sT)=true) ∧
      τ.arrs=σ.arrs ∧ (∀x,x∉unitaryRegs→τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hb,hres,ha,hv,hi,ho⟩:=unitaryMode_run F hA hB hcols he hbit hlen hpB hB1 hwc hwo hwl
  refine ⟨τ,hr,hb,?_,ha,hv,hi,ho⟩
  rw [hres,← modeAnswer_true_eq p q sA sT hnd hfirst,hrT]
  simp [Problem18PairBoundarySemantics20261004.modeAnswer]

end Mathproof.Problem18PairBoundaryModeUnitary20261004
end

-- Module 1634/1686: Mathproof.Meta.Problem18PairBoundaryOddMath20261004
section
/-!
# Pair boundary, odd characteristic: a rank formulation of the degree tests

`allChecks` tests, for every degree `d ≤ n`, that the kernel of the
Frobenius-gcd evaluation is contained in the kernel of `D^(q^d/2)-1`. The
Frobenius-gcd kernel equals `ker (S^(q^d)-S)` (Cayley-Hamilton and Bezout), and
kernel containment is a rank equality with the stacked matrix. Thus the machine
only needs matrix powers, subtraction and ranks.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryOddMath20261004

open Matrix Polynomial CompPoly
open Problem18DimensionOneBoundary20260930

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {n : Nat}

theorem aeval_ker_le_of_dvd (S : Module.End K (Fin n → K)) {g h : K[X]} (hgh : g ∣ h) :
    LinearMap.ker (aeval S g) ≤ LinearMap.ker (aeval S h) := by
  obtain ⟨k,rfl⟩:=hgh
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [mul_comm,map_mul,Module.End.mul_apply,hx,map_zero]

/-- The Frobenius gcd kernel is the kernel of `S^(q^d)-S`. -/
theorem ker_frobenius (S : Matrix (Fin n) (Fin n) K) (f : CPolynomial K)
    (hf : f.toPoly=S.charpoly) (q d : Nat) :
    LinearMap.ker (aeval S.toLin'
      (Problem18CompPolyBoundaryTests20260930.frobeniusGcd f q d).toPoly)=
      LinearMap.ker (S^(q^d)-S).toLin' := by
  set g:=(Problem18CompPolyBoundaryTests20260930.frobeniusGcd f q d).toPoly
  have hdvd:=(Problem18CompPolyBoundaryTests20260930.frobeniusGcd_dvd_iff f q d g).mp dvd_rfl
  have hE : ∀M : Matrix (Fin n) (Fin n) K,M.toLin'=Matrix.toLinAlgEquiv' M := fun M=>rfl
  have hh : aeval S.toLin' (X^(q^d)-X : K[X])=(S^(q^d)-S).toLin' := by
    rw [hE (S^(q^d)-S)];simp only [map_sub,map_pow,aeval_X];rfl
  apply le_antisymm
  · rw [← hh]
    exact aeval_ker_le_of_dvd _ hdvd.2
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hh] at hx
    let G:=EuclideanDomain.gcd f.toPoly (X^(q^d)-X : K[X])
    have hG : G ∣ g := ((Problem18CompPolyBoundaryTests20260930.frobeniusGcd_dvd_iff f q d G).mpr
      ⟨EuclideanDomain.gcd_dvd_left _ _,EuclideanDomain.gcd_dvd_right _ _⟩)
    have hzero : aeval S.toLin' G x=0 := by
      have hb:=EuclideanDomain.gcd_eq_gcd_ab f.toPoly (X^(q^d)-X : K[X])
      change aeval S.toLin' (EuclideanDomain.gcd f.toPoly (X^(q^d)-X)) x=0
      rw [hb,mul_comm (X^(q^d)-X : K[X]),map_add,map_mul,map_mul,LinearMap.add_apply,
        Module.End.mul_apply,Module.End.mul_apply]
      have hf0 : aeval S.toLin' f.toPoly=0 := by
        rw [hf,← Matrix.charpoly_toLin']
        exact LinearMap.aeval_self_charpoly _
      rw [hf0,LinearMap.zero_apply,zero_add,hx,map_zero]
    exact (aeval_ker_le_of_dvd _ hG) hzero

/-- The stacked matrix read by the rank machine: rows `0..n-1` are `M`, rows
`n..2n-1` are `N`. -/
def stack (M N : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n+n)) (Fin n) K :=
  Matrix.of fun i j => if h : i.val<n then M ⟨i.val,h⟩ j else N ⟨i.val-n,by omega⟩ j

theorem stack_mulVec (M N : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (stack M N).mulVec x=0 ↔ M.mulVec x=0 ∧ N.mulVec x=0 := by
  constructor
  · intro h
    constructor
    · funext i
      have := congrFun h ⟨i.val,by omega⟩
      simpa [stack,Matrix.mulVec,dotProduct,i.isLt] using this
    · funext i
      have := congrFun h ⟨n+i.val,by omega⟩
      simpa [stack,Matrix.mulVec,dotProduct] using this
  · rintro ⟨h1,h2⟩
    funext i
    by_cases hi : i.val<n
    · have := congrFun h1 ⟨i.val,hi⟩
      simpa [stack,Matrix.mulVec,dotProduct,hi] using this
    · have := congrFun h2 ⟨i.val-n,by omega⟩
      simpa [stack,Matrix.mulVec,dotProduct,hi] using this

theorem rank_eq_finrank_ker {m : Nat} (M : Matrix (Fin m) (Fin n) K) :
    M.rank+Module.finrank K (LinearMap.ker M.mulVecLin)=n := by
  have h:=LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simpa [Matrix.rank] using h

/-- Kernel containment is the rank equality with the stacked matrix. -/
theorem ker_le_iff_rank (M N : Matrix (Fin n) (Fin n) K) :
    LinearMap.ker M.toLin' ≤ LinearMap.ker N.toLin' ↔ M.rank=(stack M N).rank := by
  have hker : LinearMap.ker (stack M N).mulVecLin=
      LinearMap.ker M.mulVecLin ⊓ LinearMap.ker N.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_inf,Matrix.mulVecLin_apply]
    exact stack_mulVec M N x
  have h1:=rank_eq_finrank_ker M
  have h2:=rank_eq_finrank_ker (stack M N)
  rw [hker] at h2
  rw [Matrix.toLin'_apply' M,Matrix.toLin'_apply' N]
  constructor
  · intro h
    rw [inf_eq_left.mpr h] at h2
    omega
  · intro h
    have hf : Module.finrank K (LinearMap.ker M.mulVecLin ⊓ LinearMap.ker N.mulVecLin : Submodule K _)=
        Module.finrank K (LinearMap.ker M.mulVecLin) := by omega
    have he:=Submodule.eq_of_le_of_finrank_eq inf_le_left hf
    exact inf_eq_left.mp he

/-- The objects computed by the odd tail. -/
noncomputable def candidateQ (SA SB : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Problem18KrylovCandidate20260930.krylovMatrix SB.toLin' w*
    (Problem18KrylovCandidate20260930.krylovMatrix SA.toLin' v)⁻¹

noncomputable def formD (SA SB : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  (candidateQ SA SB v w).transpose*candidateQ SA SB v w

/-- One machine degree test. -/
noncomputable def rankTest (SA D : Matrix (Fin n) (Fin n) K) (q d : Nat) : Bool :=
  decide ((SA^(q^d)-SA).rank=(stack (SA^(q^d)-SA) (D^(q^d/2)-1)).rank)

theorem degreeCheck_eq_rankTest (SA D : Matrix (Fin n) (Fin n) K)
    (hs : Squarefree SA.charpoly) (q d : Nat) :
    Problem18ArrayBoundaryProducts20260930.degreeCheck n
      (Problem18ArrayBirdCharpoly20260930.arrayOf SA)
      (Problem18ArrayBirdCharpoly20260930.arrayOf D)
      (Problem18BoundaryBooleanChecks20260930.matrixCharacteristic SA) q d=
      rankTest SA D q d := by
  have hf : (Problem18BoundaryBooleanChecks20260930.matrixCharacteristic SA).toPoly=
      (Problem18ArrayPolynomialEval20260930.matrix n
        (Problem18ArrayBirdCharpoly20260930.arrayOf SA)).charpoly := by
    rw [Problem18ArrayPolynomialEval20260930.matrix_arrayOf]
    exact Problem18BoundaryBooleanChecks20260930.matrixCharacteristic_correct SA
  apply Bool.eq_iff_iff.mpr
  rw [Problem18ArrayBoundaryProducts20260930.degreeCheck_correct n _ _ _ hf
    (by rwa [Problem18ArrayPolynomialEval20260930.matrix_arrayOf]) q d]
  simp only [Problem18ArrayPolynomialEval20260930.matrix_arrayOf]
  rw [ker_frobenius SA _ (Problem18BoundaryBooleanChecks20260930.matrixCharacteristic_correct SA)]
  rw [rankTest,decide_eq_true_iff,← ker_le_iff_rank]
  have hE : ∀M : Matrix (Fin n) (Fin n) K,M.toLin'=Matrix.toLinAlgEquiv' M := fun M=>rfl
  have hD : (D.toLin'^(q^d/2)-1 : Module.End K (Fin n → K))=(D^(q^d/2)-1).toLin' := by
    rw [hE (D^(q^d/2)-1)];simp only [map_sub,map_pow,map_one];rfl
  rw [hD]

/-- The odd passed check is the conjunction of the `n` rank tests. -/
theorem passedCheck_eq {c : Nat} (q : Nat) (MA MT : Matrix (Fin c) (Fin n) K) (v w : Fin n → K)
    (hs : Squarefree (MA.transpose*MA).charpoly) :
    Problem18OddBooleanTrial20261001.passedCheck q MA MT v w=
      (List.range n).all (fun i => rankTest (MA.transpose*MA)
        (formD (MA.transpose*MA) (MT.transpose*MT) v w) q (i+1)) := by
  unfold Problem18OddBooleanTrial20261001.passedCheck
  rw [Problem18OddBooleanTrial20261001.explicitCandidate_correct]
  unfold Problem18ArrayBoundaryProducts20260930.allChecks
  simp only [degreeCheck_eq_rankTest _ _ hs]
  rfl

end Mathproof.Problem18PairBoundaryOddMath20261004
end

-- Module 1639/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Calls20261004
section
/-!
# Pair boundary modes, characteristic two: argument installation and machine calls

Every call installs its arguments from fixed `Sz` size syntax (reading only
`n`, `d`, `e` and the side base) and then runs an audited uniform routine:
the P33 rectangular product, the P33 transpose and the boundary Krylov table.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Mathproof.Problem18PairBoundaryModeC2Calls20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldAddition20261001
open Mathproof.Problem18PairBoundaryModeC2Base20261004

/-! ## Installing arguments -/

def asg (xs : List (String × Sz)) : Com :=
  Problem18IMPAssignments20261002.program (xs.map fun p => (p.1, Sz.expr p.2))

def asgCost (xs : List (String × Sz)) : Nat :=
  Problem18IMPAssignments20261002.cost (xs.map fun p => (p.1, Sz.expr p.2))

/-- Installing a list of size expressions into distinct fresh registers. -/
theorem asg_run {B n d e b : Nat} (xs : List (String × Sz)) (σ : Env)
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hb : σ.vars sbR = b)
    (hfresh : ∀ p ∈ xs, p.1 ∉ Sz.reads) (hnodup : (xs.map Prod.fst).Nodup)
    (hB : ∀ p ∈ xs, Sz.majorant p.2 n d e b < B) :
    ∃ τ, Run B (asg xs) σ τ (asgCost xs) ∧
      (∀ p ∈ xs, τ.vars p.1 = Sz.value p.2 n d e b) ∧
      (∀ x, x ∉ xs.map Prod.fst → τ.vars x = σ.vars x) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  induction xs generalizing σ with
  | nil => exact ⟨σ, Run.skip, by simp, fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons p xs ih =>
    have hp := Sz.expr_eval p.2 hn hd he hb (hB p (by simp))
    let σ1 := σ.setVar p.1 (Sz.value p.2 n d e b)
    have hp1 : p.1 ∉ Sz.reads := hfresh p (by simp)
    have hne : ∀ y ∈ Sz.reads, y ≠ p.1 := fun y hy h => hp1 (h ▸ hy)
    have hv : ∀ y ∈ Sz.reads, σ1.vars y = σ.vars y := by
      intro y hy; simp [σ1, hne y hy]
    obtain ⟨τ, hr, hvals, hrest, harr, hi, ho⟩ := ih σ1
      (by rw [hv _ (by simp [Sz.reads])]; exact hn)
      (by rw [hv _ (by simp [Sz.reads])]; exact hd)
      (by rw [hv _ (by simp [Sz.reads])]; exact he)
      (by rw [hv _ (by simp [Sz.reads])]; exact hb)
      (fun q hq => hfresh q (by simp [hq]))
      (by simp only [List.map_cons, List.nodup_cons] at hnodup; exact hnodup.2)
      (fun q hq => hB q (by simp [hq]))
    have hnot : p.1 ∉ xs.map Prod.fst := by
      simp only [List.map_cons, List.nodup_cons] at hnodup; exact hnodup.1
    refine ⟨τ, ?_, ?_, ?_, harr, hi, ho⟩
    · have h1 := Run.assign (x:=p.1) hp
      have := h1.seq hr
      simpa [asg, asgCost, Problem18IMPAssignments20261002.program,
        Problem18IMPAssignments20261002.cost, Nat.add_assoc] using this
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hrest _ hnot]; simp [σ1]
      · exact hvals q hq
    · intro x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [hrest x hx.2]
      simp [σ1, hx.1]

/-! ## Validity transfer -/

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem valid_of_words {B : Nat} {σ τ : Env} (h : ValidMemory F B σ)
    (he : τ.vars canonical.e = σ.vars canonical.e) (hp : τ.vars canonical.p = σ.vars canonical.p)
    (hm : τ.vars canonical.modBase = σ.vars canonical.modBase)
    (hlen : (τ.arrs canonical.mem).length = (σ.arrs canonical.mem).length)
    (hscr : (τ.arrs canonical.scratch).length = (σ.arrs canonical.scratch).length)
    (hmod : ∀ i < F.e, (τ.arrs canonical.mem).getD (σ.vars canonical.modBase + i) 0 =
      (σ.arrs canonical.mem).getD (σ.vars canonical.modBase + i) 0)
    (hcoef : ∀ j < (τ.arrs canonical.mem).length, (τ.arrs canonical.mem).getD j 0 < F.p) :
    ValidMemory F B τ := by
  refine ⟨he.trans h.degree, hp.trans h.prime, h.arithmetic_word, h.inverse_word,
    by rw [hlen]; exact h.memory_word, by rw [hscr]; exact h.scratch_word,
    by rw [hscr]; exact h.scratch_fit, by rw [hm, hlen]; exact h.modulus_fit, ?_, hcoef⟩
  intro i
  have := h.modulus_value i
  unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at this ⊢
  rw [hm, hmod i.val i.isLt]
  exact this

theorem valid_of_vars {B : Nat} {σ τ : Env} (h : ValidMemory F B σ) (harr : τ.arrs = σ.arrs)
    (he : τ.vars canonical.e = σ.vars canonical.e) (hp : τ.vars canonical.p = σ.vars canonical.p)
    (hm : τ.vars canonical.modBase = σ.vars canonical.modBase) : ValidMemory F B τ :=
  valid_of_words F h he hp hm (by rw [harr]) (by rw [harr]) (fun i _ => by rw [harr])
    (fun j hj => by rw [harr] at hj ⊢; exact h.coefficients j hj)

/-! ## Product call -/

abbrev pRows : String := Problem18IMPMatrixProductLoop20261001.rows
abbrev pCount : String := Problem18IMPMatrixDot20261001.count
abbrev pCols : String := Problem18IMPMatrixProductLoop20261001.columns
abbrev pWork : String := Problem18IMPMatrixProductLoop20261001.workBase

def prodArgs (a b o w r k c : Sz) : List (String × Sz) :=
  [(canonical.aBase,a),(canonical.bBase,b),(canonical.outBase,o),(pWork,w),(pRows,r),(pCount,k),(pCols,c)]

noncomputable def prodCall (a b o w r k c : Sz) : Com :=
  .seq (asg (prodArgs a b o w r k c)) Problem18IMPMatrixProductLoop20261001.routine

theorem prodArgs_fresh (a b o w r k c : Sz) :
    ∀ p ∈ prodArgs a b o w r k c, p.1 ∉ Sz.reads := by
  intro p hp; simp only [prodArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)

theorem prodArgs_nodup (a b o w r k c : Sz) : ((prodArgs a b o w r k c).map Prod.fst).Nodup := by
  simp only [prodArgs, List.map_cons, List.map_nil]; decide

theorem prodArgs_safe (a b o w r k c : Sz) :
    ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp],
      x ∉ (prodArgs a b o w r k c).map Prod.fst := by
  simp only [prodArgs, List.map_cons, List.map_nil]; decide

/-- A rectangular product with arguments installed from size syntax. -/
theorem prodCall_run {B n d e sb : Nat} (a b o w r k c : Sz) {A Bv O W m q p : Nat} (σ : Env)
    (hv : ValidMemory F B σ)
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hsb : σ.vars sbR = sb)
    (hexp : σ.vars canonical.exp < B)
    (hB : ∀ s ∈ [a,b,o,w,r,k,c], Sz.majorant s n d e sb < B)
    (ha : Sz.value a n d e sb = A) (hb : Sz.value b n d e sb = Bv)
    (ho : Sz.value o n d e sb = O) (hw : Sz.value w n d e sb = W)
    (hr : Sz.value r n d e sb = m) (hk : Sz.value k n d e sb = q) (hc : Sz.value c n d e sb = p)
    (hm0 : 0 < m) (hq0 : 0 < q) (hp0 : 0 < p) (hmp : m*p < B)
    (h1 : σ.vars canonical.modBase + F.e ≤ A) (h2 : A + F.e*(m*q) ≤ Bv)
    (h3 : Bv + F.e*(q*p) ≤ O) (h4 : O + F.e*(m*p) ≤ W)
    (h5 : W + 3*F.e ≤ (σ.arrs canonical.mem).length) :
    ∃ τ, Run B (prodCall a b o w r k c) σ τ
        (asgCost (prodArgs a b o w r k c) + Problem18IMPMatrixProductLoop20261001.cost F.e m q p) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ O m p =
        Problem18IMPMatrixMemory20261001.matrix F σ A m q *
          Problem18IMPMatrixMemory20261001.matrix F σ Bv q p ∧
      (∀ j, (j < O ∨ O + F.e*(m*p) ≤ j) → (j < W ∨ W + 3*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) := by
  obtain ⟨σ1, hr1, hvals, hrest, harr, hi, hout⟩ := asg_run (prodArgs a b o w r k c) σ hn hd he hsb
    (prodArgs_fresh a b o w r k c) (prodArgs_nodup a b o w r k c)
    (by intro x hx; simp only [prodArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hB _ (by simp))
  have hval : ∀ x s, (x, s) ∈ prodArgs a b o w r k c → σ1.vars x = Sz.value s n d e sb :=
    fun x s h => hvals (x, s) h
  have va : σ1.vars canonical.aBase = A := (hval _ _ (by simp [prodArgs])).trans ha
  have vb : σ1.vars canonical.bBase = Bv := (hval _ _ (by simp [prodArgs])).trans hb
  have vo : σ1.vars canonical.outBase = O := (hval _ _ (by simp [prodArgs])).trans ho
  have vw : σ1.vars pWork = W := (hval _ _ (by simp [prodArgs])).trans hw
  have vr : σ1.vars pRows = m := (hval _ _ (by simp [prodArgs])).trans hr
  have vk : σ1.vars pCount = q := (hval _ _ (by simp [prodArgs])).trans hk
  have vc : σ1.vars pCols = p := (hval _ _ (by simp [prodArgs])).trans hc
  have hsafe := prodArgs_safe a b o w r k c
  have ve : σ1.vars canonical.e = σ.vars canonical.e := hrest _ (hsafe _ (by simp))
  have vp : σ1.vars canonical.p = σ.vars canonical.p := hrest _ (hsafe _ (by simp))
  have vm : σ1.vars canonical.modBase = σ.vars canonical.modBase := hrest _ (hsafe _ (by simp))
  have vx : σ1.vars canonical.exp = σ.vars canonical.exp := hrest _ (hsafe _ (by simp))
  have hv1 : ValidMemory F B σ1 := valid_of_vars F hv harr ve vp vm
  have hlt : ∀ s ∈ [a,b,o,w,r,k,c], Sz.value s n d e sb < B :=
    fun s hs => (Sz.value_lt s n d e sb).trans (hB s hs)
  have hmB : m < B := hr ▸ hlt r (by simp)
  have hqB : q < B := hk ▸ hlt k (by simp)
  have hpB : p < B := hc ▸ hlt c (by simp)
  have hpk : Problem18IMPRectangularProductLayout20261002.Packed F B m q p σ1 := by
    refine ⟨hv1, vr, vk, vc, hm0, hq0, hp0, hmB, hqB, hpB, hmp, by rw [vx]; exact hexp,
      by rw [vm, va]; exact h1, by rw [va, vb]; exact h2, by rw [vb, vo]; exact h3,
      by rw [vo, vw]; exact h4, by rw [vw, harr]; exact h5⟩
  obtain ⟨τ, hr2, hv2, hprod⟩ := Problem18IMPRectangularProductLayout20261002.packed_mul_run F hpk
  refine ⟨τ, hr1.seq hr2, hv2, ?_, ?_⟩
  · rw [vo, va, vb] at hprod
    rw [hprod]
    congr 1 <;> exact Problem18PairBoundaryModeC2Base20261004.matrix_congr F
      (fun j _ _ => by rw [harr])
  · intro j hj1 hj2
    by_cases hjl : j < (σ1.arrs canonical.mem).length
    · have hm : (σ.arrs canonical.mem).length < B := by rw [← harr]; exact hv1.memory_word
      have hfr := Problem18IMPMatrixProductFrame20261001.routine_memory_frame F
        hv1.degree (by rw [va]; omega) (by rw [vb]; omega) (by rw [vo]; omega)
        (by rw [vw]; omega)
        (by rw [vr]; exact hmB) (by rw [vc]; exact hpB) (by rw [vr, vc]; exact hmp)
        (Problem18IMPRectangularProductLayout20261002.packed_loopInput F hpk) hr2 j hjl
        (by rw [vo, vr, vc]; exact hj1) (by rw [vw]; exact hj2)
      rw [hfr, harr]
    · have hl := (run_frame hr2).2.2.1 canonical.mem
      have h1' : (σ.arrs canonical.mem).length ≤ j := by rw [← harr]; omega
      have h2' : (τ.arrs canonical.mem).length ≤ j := by rw [hl, harr]; exact h1'
      simp [List.getD, List.getElem?_eq_none h1', List.getElem?_eq_none h2']

/-! ## Transpose call -/

abbrev tTotal : String := Problem18IMPMatrixTranspose20261001.total

def trArgs (a o r c : Sz) : List (String × Sz) :=
  [(canonical.aBase,a),(canonical.outBase,o),(pRows,r),(pCols,c),(tTotal,Sz.mul Sz.ve (Sz.mul r c))]

def trCall (a o r c : Sz) : Com :=
  .seq (asg (trArgs a o r c)) Problem18IMPMatrixTranspose20261001.routine

theorem trArgs_fresh (a o r c : Sz) : ∀ p ∈ trArgs a o r c, p.1 ∉ Sz.reads := by
  intro p hp; simp only [trArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)

theorem trArgs_nodup (a o r c : Sz) : ((trArgs a o r c).map Prod.fst).Nodup := by
  simp only [trArgs, List.map_cons, List.map_nil]; decide

theorem trArgs_safe (a o r c : Sz) :
    ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp],
      x ∉ (trArgs a o r c).map Prod.fst := by
  simp only [trArgs, List.map_cons, List.map_nil]; decide

theorem e_lt_of_valid {B : Nat} {σ : Env} (hv : ValidMemory F B σ) : F.e < B := by
  have := hv.inverse_word
  have h2 : F.e < (F.p+1)^(F.e+1) := by
    have hp2 := F.prime.two_le
    calc F.e < F.e+1 := Nat.lt_succ_self _
      _ < 2^(F.e+1) := Nat.lt_two_pow_self
      _ ≤ (F.p+1)^(F.e+1) := Nat.pow_le_pow_left (by omega) _
  omega

theorem p_lt_of_valid {B : Nat} {σ : Env} (hv : ValidMemory F B σ) : F.p < B := by
  have := hv.arithmetic_word; nlinarith

/-- A transpose with arguments installed from size syntax. -/
theorem trCall_run {B n d e sb : Nat} (a o r c : Sz) {A O m q : Nat} (σ : Env)
    (hv : ValidMemory F B σ)
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hsb : σ.vars sbR = sb)
    (hB : ∀ s ∈ [a,o,r,c,Sz.mul Sz.ve (Sz.mul r c)], Sz.majorant s n d e sb < B)
    (ha : Sz.value a n d e sb = A) (ho : Sz.value o n d e sb = O)
    (hr : Sz.value r n d e sb = m) (hc : Sz.value c n d e sb = q)
    (h1 : σ.vars canonical.modBase + F.e ≤ O)
    (hin : A + F.e*(m*q) ≤ (σ.arrs canonical.mem).length)
    (hout : O + F.e*(m*q) ≤ (σ.arrs canonical.mem).length)
    (hsep : A + F.e*(m*q) ≤ O ∨ O + F.e*(m*q) ≤ A) :
    ∃ τ, Run B (trCall a o r c) σ τ (asgCost (trArgs a o r c) + 1010*(F.e*(m*q)+1)) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ O q m =
        (Problem18IMPMatrixMemory20261001.matrix F σ A m q).transpose ∧
      (∀ j, (j < O ∨ O + F.e*(m*q) ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) := by
  obtain ⟨σ1, hr1, hvals, hrest, harr, hi, hout1⟩ := asg_run (trArgs a o r c) σ hn hd he hsb
    (trArgs_fresh a o r c) (trArgs_nodup a o r c)
    (by intro x hx; simp only [trArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact hB _ (by simp))
  have hval : ∀ x s, (x, s) ∈ trArgs a o r c → σ1.vars x = Sz.value s n d e sb :=
    fun x s h => hvals (x, s) h
  have hsafe := trArgs_safe a o r c
  have ve : σ1.vars canonical.e = σ.vars canonical.e := hrest _ (hsafe _ (by simp))
  have vp : σ1.vars canonical.p = σ.vars canonical.p := hrest _ (hsafe _ (by simp))
  have vm : σ1.vars canonical.modBase = σ.vars canonical.modBase := hrest _ (hsafe _ (by simp))
  have hv1 : ValidMemory F B σ1 := valid_of_vars F hv harr ve vp vm
  have he1 : σ1.vars canonical.e = F.e := hv1.degree
  have heF : e = F.e := by rw [← he, ← hv.degree]
  have va : σ1.vars canonical.aBase = A := (hval _ _ (by simp [trArgs])).trans ha
  have vo : σ1.vars canonical.outBase = O := (hval _ _ (by simp [trArgs])).trans ho
  have vr : σ1.vars pRows = m := (hval pRows r (by simp [trArgs])).trans hr
  have vc : σ1.vars pCols = q := (hval pCols c (by simp [trArgs])).trans hc
  have vt : σ1.vars tTotal = F.e*(m*q) := by
    rw [hval tTotal (Sz.mul Sz.ve (Sz.mul r c)) (by simp [trArgs])]
    simp only [Sz.value]; rw [hr, hc, heF]
  have hlt : ∀ s ∈ [a,o,r,c,Sz.mul Sz.ve (Sz.mul r c)], Sz.value s n d e sb < B :=
    fun s hs => (Sz.value_lt s n d e sb).trans (hB s hs)
  have hmB : m < B := hr ▸ hlt r (by simp)
  have hqB : q < B := hc ▸ hlt c (by simp)
  have hNB : F.e*(m*q) < B := by
    have := hlt _ (by simp : Sz.mul Sz.ve (Sz.mul r c) ∈ [a,o,r,c,Sz.mul Sz.ve (Sz.mul r c)])
    simp only [Sz.value] at this; rw [hr, hc, heF] at this; exact this
  have heB : F.e < B := e_lt_of_valid F hv1
  have hmem : (σ1.arrs canonical.mem).length < B := hv1.memory_word
  have hwords : ∀ k < (σ1.arrs canonical.mem).length, (σ1.arrs canonical.mem).getD k 0 < B := by
    intro k hk
    have := hv1.coefficients k hk
    have hp : F.p < B := p_lt_of_valid F hv1
    omega
  have hr2 := Problem18IMPMatrixTranspose20261001.routine_run σ1 he1 vr vc vt F.degree_pos
    heB hmB hqB hNB (by rw [va, harr]; exact hin) (by rw [vo, harr]; exact hout) hmem hwords
    (by rw [va, vo]; exact hsep)
  let τ := Problem18IMPMatrixTranspose20261001.state σ1 F.e m q (F.e*(m*q))
  have hmemτ : τ.arrs canonical.mem =
      writeValues (σ1.arrs canonical.mem) (σ1.vars canonical.outBase)
        (Problem18IMPMatrixTranspose20261001.value σ1 F.e m q) (F.e*(m*q)) := by
    simp [τ, Problem18IMPMatrixTranspose20261001.state, pointState,
      Problem18IMPMatrixTranspose20261001.names]
  have hlenτ : (τ.arrs canonical.mem).length = (σ.arrs canonical.mem).length := by
    rw [hmemτ, writeValues_length, harr]
  have hframe : ∀ j, (j < O ∨ O + F.e*(m*q) ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj
    by_cases hjl : j < (σ1.arrs canonical.mem).length
    · rw [hmemτ, writeValues_outside _ _ _ _ _ hjl (by rw [vo]; exact hj), harr]
    · have h1' : (σ.arrs canonical.mem).length ≤ j := by rw [← harr]; omega
      have h2' : (τ.arrs canonical.mem).length ≤ j := by rw [hlenτ]; exact h1'
      simp [List.getD, List.getElem?_eq_none h1', List.getElem?_eq_none h2']
  have hvarsτ : ∀ x, x ≠ Problem18IMPMatrixTranspose20261001.index → τ.vars x = σ1.vars x := by
    intro x hx
    simp [τ, Problem18IMPMatrixTranspose20261001.state, pointState,
      Problem18IMPMatrixTranspose20261001.names, hx]
  refine ⟨τ, hr1.seq hr2, ?_, ?_, hframe⟩
  · refine valid_of_words F hv ((hvarsτ _ (by decide)).trans ve)
      ((hvarsτ _ (by decide)).trans vp) ((hvarsτ _ (by decide)).trans vm) hlenτ ?_ ?_ ?_
    · have : τ.arrs canonical.scratch = σ1.arrs canonical.scratch := by
        simp [τ, Problem18IMPMatrixTranspose20261001.state, pointState,
          Problem18IMPMatrixTranspose20261001.names, show canonical.scratch ≠ canonical.mem by decide]
      rw [this, harr]
    · intro i hi; exact hframe _ (Or.inl (by omega))
    · intro j hj
      rw [hlenτ] at hj
      by_cases hin' : O ≤ j ∧ j < O + F.e*(m*q)
      · obtain ⟨k, rfl⟩ : ∃ k, j = O + k := ⟨j - O, by omega⟩
        rw [hmemτ, vo, writeValues_inside _ _ _ _ _ (by rw [harr]; exact hout) (by omega)]
        unfold Problem18IMPMatrixTranspose20261001.value
        apply hv1.coefficients
        rw [va, harr]
        have := Problem18IMPMatrixTranspose20261001.sourceIndex_lt (base:=A) (m:=m) (n:=q)
          F.degree_pos (show k < F.e*(m*q) by omega)
        omega
      · rw [hframe j (by omega)]
        exact hv.coefficients j hj
  · have hm := Problem18IMPMatrixTranspose20261001.state_matrix F σ1 m q (by rw [vo, harr]; exact hout)
    rw [vo, va] at hm
    change Problem18IMPMatrixMemory20261001.matrix F τ O q m = _
    rw [hm]
    congr 1
    exact Problem18PairBoundaryModeC2Base20261004.matrix_congr F (fun j _ _ => by rw [harr])

/-! ## Krylov table call -/

abbrev kSize : String := Problem18IMPBoundaryKrylov20261001.sizeReg
abbrev kLimit : String := Problem18IMPBoundaryKrylov20261001.limitReg
abbrev kMatrix : String := Problem18IMPBoundaryKrylov20261001.matrixReg
abbrev kTable : String := Problem18IMPBoundaryKrylov20261001.tableReg

def krArgs (mat tab work : Sz) : List (String × Sz) :=
  [(kSize,Sz.vn),(kLimit,Sz.vn),(kMatrix,mat),(kTable,tab),(pWork,work)]

noncomputable def krCall (mat tab work : Sz) : Com :=
  .seq (asg (krArgs mat tab work)) Problem18IMPBoundaryKrylov20261001.routine

theorem krArgs_fresh (mat tab work : Sz) : ∀ p ∈ krArgs mat tab work, p.1 ∉ Sz.reads := by
  intro p hp; simp only [krArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)

theorem krArgs_nodup (mat tab work : Sz) : ((krArgs mat tab work).map Prod.fst).Nodup := by
  simp only [krArgs, List.map_cons, List.map_nil]; decide

theorem krArgs_safe (mat tab work : Sz) :
    ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp],
      x ∉ (krArgs mat tab work).map Prod.fst := by
  simp only [krArgs, List.map_cons, List.map_nil]; decide

/-- The Krylov table `S^k 1`, `k ≤ n`, from the all-ones first row. -/
theorem krCall_run {B n d e sb : Nat} (mat tab work : Sz) {M T W : Nat} (σ : Env)
    (hv : ValidMemory F B σ)
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hsb : σ.vars sbR = sb)
    (hexp : σ.vars canonical.exp < B)
    (hB : ∀ s ∈ [Sz.vn,mat,tab,work], Sz.majorant s n d e sb < B)
    (hm : Sz.value mat n d e sb = M) (ht : Sz.value tab n d e sb = T)
    (hw : Sz.value work n d e sb = W)
    (h1 : σ.vars canonical.modBase + F.e ≤ M) (h2 : M + F.e*(n*n) ≤ T)
    (h3 : T + F.e*((n+1)*n) ≤ W) (h4 : W + 3*F.e ≤ (σ.arrs canonical.mem).length)
    (hone : Problem18IMPMatrixMemory20261001.matrix F σ T 1 n = fun _ _ => 1) :
    ∃ τ, Run B (krCall mat tab work) σ τ
        (asgCost (krArgs mat tab work) + Problem18IMPBoundaryKrylov20261001.loopCost F.e n n) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ T (n+1) n =
        Matrix.of (fun k : Fin (n+1) =>
          ((Problem18IMPMatrixMemory20261001.matrix F σ M n n)^(k:ℕ)).mulVec (fun _ => (1:K))) ∧
      (∀ j < T + F.e*n, (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) := by
  obtain ⟨σ1, hr1, hvals, hrest, harr, hi, hout1⟩ := asg_run (krArgs mat tab work) σ hn hd he hsb
    (krArgs_fresh mat tab work) (krArgs_nodup mat tab work)
    (by intro x hx; simp only [krArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact hB _ (by simp))
  have hval : ∀ x s, (x, s) ∈ krArgs mat tab work → σ1.vars x = Sz.value s n d e sb :=
    fun x s h => hvals (x, s) h
  have hsafe := krArgs_safe mat tab work
  have ve : σ1.vars canonical.e = σ.vars canonical.e := hrest _ (hsafe _ (by simp))
  have vp : σ1.vars canonical.p = σ.vars canonical.p := hrest _ (hsafe _ (by simp))
  have vm : σ1.vars canonical.modBase = σ.vars canonical.modBase := hrest _ (hsafe _ (by simp))
  have vx : σ1.vars canonical.exp = σ.vars canonical.exp := hrest _ (hsafe _ (by simp))
  have hv1 : ValidMemory F B σ1 := valid_of_vars F hv harr ve vp vm
  have vs : σ1.vars kSize = n := hval kSize Sz.vn (by simp [krArgs])
  have vl : σ1.vars kLimit = n := hval kLimit Sz.vn (by simp [krArgs])
  have vM : σ1.vars kMatrix = M := (hval kMatrix mat (by simp [krArgs])).trans hm
  have vT : σ1.vars kTable = T := (hval kTable tab (by simp [krArgs])).trans ht
  have vW : σ1.vars pWork = W := (hval pWork work (by simp [krArgs])).trans hw
  have hnB : n < B := by
    have := (Sz.value_lt Sz.vn n d e sb).trans (hB _ (by simp)); simpa [Sz.value] using this
  have hin : Problem18IMPBoundaryKrylov20261001.Input F B σ1 := by
    refine ⟨hv1, by rw [vs]; exact hnB, by rw [vl, vs], by rw [vx]; exact hexp,
      by rw [vm, vM]; exact h1, by rw [vM, vs, vT]; exact h2,
      by rw [vT, vl, vs, vW]; exact h3, by rw [vW, harr]; exact h4⟩
  obtain ⟨τ, hr2, hI, hidx⟩ := Problem18IMPBoundaryKrylov20261001.routine_run F hin
  refine ⟨τ, ?_, hI.valid, ?_, ?_⟩
  · have := hr1.seq hr2
    rw [vs, vl] at this
    exact this
  · have hmat : Problem18IMPMatrixMemory20261001.matrix F σ1 M n n =
        Problem18IMPMatrixMemory20261001.matrix F σ M n n :=
      Problem18PairBoundaryModeC2Base20261004.matrix_congr F (fun j _ _ => by rw [harr])
    subst vs; subst vT; subst vM
    funext k i
    have horb := hI.orbits k.val (by rw [hidx, vl]; omega) i
    have hv0 : (fun x : Fin (σ1.vars kSize) =>
        Problem18IMPBoundaryKrylov20261001.value F σ1 (σ1.vars kTable) (σ1.vars kSize) x.val 0) =
        fun _ => (1:K) := by
      funext x
      have h0 := congrFun (congrFun hone ⟨0, by omega⟩) x
      change decode F (slice F σ canonical (σ1.vars kTable + F.e*(0*σ1.vars kSize + x.val))) = 1 at h0
      change decode F (slice F σ1 canonical (σ1.vars kTable + F.e*(0*σ1.vars kSize + x.val))) = 1
      have hs : slice F σ1 canonical = slice F σ canonical := by
        funext b t; simp [slice, harr]
      rw [hs]; exact h0
    rw [hv0, hmat] at horb
    exact horb
  · intro j hj
    have := hI.memory_prefix j (by rw [vT, vs]; exact hj)
    rw [this, harr]

/-! ## Fill call -/

open Mathproof.Problem18PairBoundaryModeC2Fill20261004 in
def fillArgs (base cnt : Sz) : List (String × Sz) := [(fbase, base), (fcnt, cnt)]

open Mathproof.Problem18PairBoundaryModeC2Fill20261004 in
def fillCall (base cnt : Sz) : Com := .seq (asg (fillArgs base cnt)) fill

open Mathproof.Problem18PairBoundaryModeC2Fill20261004 in
/-- Writing an `r × c` block of field ones. -/
theorem fillCall_run {B n d e sb : Nat} (base : Sz) (r c : Sz) {Bs m q : Nat} (σ : Env)
    (hv : ValidMemory F B σ)
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hsb : σ.vars sbR = sb)
    (hB : ∀ s ∈ [base, Sz.mul Sz.ve (Sz.mul r c)], Sz.majorant s n d e sb < B)
    (hbase : Sz.value base n d e sb = Bs) (hr : Sz.value r n d e sb = m)
    (hc : Sz.value c n d e sb = q)
    (h1 : σ.vars canonical.modBase + F.e ≤ Bs)
    (hfit : Bs + F.e*(m*q) ≤ (σ.arrs canonical.mem).length) :
    ∃ τ, Run B (fillCall base (Sz.mul Sz.ve (Sz.mul r c))) σ τ
        (asgCost (fillArgs base (Sz.mul Sz.ve (Sz.mul r c))) + (30*(F.e*(m*q))+8)) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ Bs m q = (fun _ _ => 1) ∧
      (∀ j, (j < Bs ∨ Bs + F.e*(m*q) ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) := by
  obtain ⟨σ1, hr1, hvals, hrest, harr, hi, hout1⟩ :=
    asg_run (fillArgs base (Sz.mul Sz.ve (Sz.mul r c))) σ hn hd he hsb
    (by intro p hp; simp only [fillArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl <;> (dsimp only; decide))
    (by simp only [fillArgs, List.map_cons, List.map_nil]; decide)
    (by intro x hx; simp only [fillArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl <;> exact hB _ (by simp))
  have heF : e = F.e := by rw [← he, ← hv.degree]
  have vb : σ1.vars fbase = Bs := (hvals (fbase, base) (by simp [fillArgs])).trans hbase
  have vc : σ1.vars fcnt = F.e*(m*q) := by
    rw [hvals (fcnt, Sz.mul Sz.ve (Sz.mul r c)) (by simp [fillArgs])]
    simp only [Sz.value]; rw [hr, hc, heF]
  have ve1 : σ1.vars eR = F.e := by
    rw [hrest eR (by simp only [fillArgs, List.map_cons, List.map_nil]; decide), he, heF]
  have hNB : F.e*(m*q) < B := by
    have := (Sz.value_lt _ n d e sb).trans (hB (Sz.mul Sz.ve (Sz.mul r c)) (by simp))
    simp only [Sz.value] at this; rw [hr, hc, heF] at this; exact this
  have hmem : (σ.arrs canonical.mem).length < B := hv.memory_word
  obtain ⟨τ, hr2, hdig, hframe, hlen, harr2, hvars2, hi2, ho2⟩ :=
    fill_run (B:=B) (N:=F.e*(m*q)) (b:=Bs) (e:=F.e) σ1 F.degree_pos
      (by have := p_lt_of_valid F hv; have := F.prime.two_le; omega) vc vb ve1 hNB
      (by omega) (e_lt_of_valid F hv) (by rw [harr]; exact hfit)
  have hfr : ∀ j, (j < Bs ∨ Bs + F.e*(m*q) ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj; rw [hframe j hj, harr]
  refine ⟨τ, hr1.seq hr2, ?_, fill_matrix F hdig, hfr⟩
  have hsafe : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase],
      x ∉ (fillArgs base (Sz.mul Sz.ve (Sz.mul r c))).map Prod.fst ∧
        x ≠ Mathproof.Problem18PairBoundaryModeC2Fill20261004.fj := by
    simp only [fillArgs, List.map_cons, List.map_nil]; decide
  refine valid_of_words F hv ?_ ?_ ?_ (by rw [hlen, harr]) ?_ ?_ ?_
  · rw [hvars2 _ (hsafe _ (by simp)).2, hrest _ (hsafe _ (by simp)).1]
  · rw [hvars2 _ (hsafe _ (by simp)).2, hrest _ (hsafe _ (by simp)).1]
  · rw [hvars2 _ (hsafe _ (by simp)).2, hrest _ (hsafe _ (by simp)).1]
  · rw [harr2 _ (by decide), harr]
  · intro i hi; exact hfr _ (Or.inl (by omega))
  · intro j hj
    rw [hlen, harr] at hj
    by_cases hin : Bs ≤ j ∧ j < Bs + F.e*(m*q)
    · obtain ⟨k, rfl⟩ : ∃ k, j = Bs + k := ⟨j - Bs, by omega⟩
      rw [hdig k (by omega)]
      unfold unitDigit
      have := F.prime.two_le
      split_ifs <;> omega
    · rw [hfr j (by omega)]; exact hv.coefficients j hj

/-! ## Gather call -/

open Problem18OrthogonalAssembly Problem18TensorSorting20261001 Problem18TensorGatherRefinement20261002

abbrev gDest : String := Problem18IMPTensorGatherStore20261002.dest

def gatherCall (dst : Sz) : Com :=
  .seq (.assign gDest (Sz.expr dst)) Problem18IMPTensorGatherStore20261002.routine

/-- Gathering the sorted boundary matrix of a source tensor in `tensorBank`. -/
theorem gatherCall_run [DecidableEq K] {B n d e sb a b c : Nat} (dst : Sz) {X : Nat} (σ : Env)
    (hv : ValidMemory F B σ)
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hsb : σ.vars sbR = sb)
    (hB : Sz.majorant dst n d e sb < B) (hX : Sz.value dst n d e sb = X)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : RectTensor a b c K)
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1)
    (hl : (parameters 0 (sortOrder a b c) a b c F.e).loaded σ)
    (hp : (parameters 0 (sortOrder a b c) a b c F.e).bounded B)
    (hNB : a*b*c*F.e < B) (hN : σ.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e)
    (h1 : σ.vars canonical.modBase + F.e ≤ X)
    (hdest : X + a*b*c*F.e ≤ (σ.arrs canonical.mem).length)
    (hfit : a*b*c*F.e ≤ (σ.arrs Problem18IMPTensorGather20261002.memory).length)
    (hsw : (σ.arrs Problem18IMPTensorGather20261002.memory).length < B)
    (hcan : ∀ x < (σ.arrs Problem18IMPTensorGather20261002.memory).length,
      (σ.arrs Problem18IMPTensorGather20261002.memory).getD x 0 < F.p)
    (hmem : ∀ x < a*b*c*F.e,
      (σ.arrs Problem18IMPTensorGather20261002.memory).getD x 0 = (tensorCoordinates F A).getD x 0) :
    ∃ τ, Run B (gatherCall dst) σ τ (1 + (Sz.expr dst).size + 210*(a*b*c*F.e+1)) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ X
          (shape (sortOrder a b c) a b c).2.2 (shape (sortOrder a b c) a b c).2.1 =
        Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) A hfirst) ∧
      (∀ j, (j < X ∨ X + a*b*c*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) := by
  have hev := Sz.expr_eval dst hn hd he hsb hB
  rw [hX] at hev
  let σ1 := σ.setVar gDest X
  have hr1 : Run B (.assign gDest (Sz.expr dst)) σ σ1 (1 + (Sz.expr dst).size) := Run.assign hev
  let p := parameters 0 (sortOrder a b c) a b c F.e
  have hl1 : p.loaded σ1 := by
    obtain ⟨h0,h1',h2,h3,h4,h5,h6⟩ := hl
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (simp only [σ1, vars_setVar]; rw [if_neg (by decide)]; assumption)
  have hN1 : σ1.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e := by
    simp only [σ1, vars_setVar]; rw [if_neg (by decide)]; exact hN
  have hd1 : σ1.vars gDest = X := by simp [σ1]
  have hpB : F.p < B := p_lt_of_valid F hv
  have hwords : ∀ x < (σ1.arrs Problem18IMPTensorGather20261002.memory).length,
      (σ1.arrs Problem18IMPTensorGather20261002.memory).getD x 0 < B :=
    fun x hx => (hcan x hx).trans hpB
  obtain ⟨hr2, hcells, hsrc, hother, hi2, ho2⟩ :=
    Problem18IMPTensorGatherStore20261002.routine_run p σ1 hl1 hp hNB hN1
      (by rw [hd1]; exact hdest)
      (fun x hx => (parameters_at_lt 0 (sortOrder a b c) ha hb hc F.degree_pos hx).trans_le
        (by simpa [σ1] using hfit))
      hsw hv.memory_word hwords
  obtain ⟨τ', hr', hmat, -, -⟩ :=
    Problem18IMPTensorGatherStoreRefinement20261002.boundary_matrix_after_gather F σ1 0 X
      ha hb hc A hfirst hl1 hp hNB hN1 hd1 hdest (by simpa [σ1] using hfit) hsw hv.memory_word hwords
      (by intro x hx; simpa [σ1] using hmem x hx)
  have heq : τ' = Problem18IMPTensorGatherStore20261002.state p σ1 (a*b*c*F.e) := by
    obtain ⟨k1, -, hb1⟩ := hr'.bigStep
    obtain ⟨k2, -, hb2⟩ := hr2.bigStep
    exact (Lax13Proofs.Imp.BigStep.unique hb1 hb2).1
  subst heq
  set τ := Problem18IMPTensorGatherStore20261002.state p σ1 (a*b*c*F.e) with hτ
  have hmemτ : τ.arrs canonical.mem =
      Problem18IMPFieldAddition20261001.writeValues (σ1.arrs canonical.mem) (σ1.vars gDest)
        (Problem18IMPTensorGatherStore20261002.value p σ1) (a*b*c*F.e) := by
    simp [hτ, Problem18IMPTensorGatherStore20261002.state, pointState,
      Problem18IMPTensorGatherStore20261002.names]
  have hlenτ : (τ.arrs canonical.mem).length = (σ.arrs canonical.mem).length := by
    rw [hmemτ, writeValues_length]; rfl
  have hframe : ∀ j, (j < X ∨ X + a*b*c*F.e ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj
    by_cases hjl : j < (σ1.arrs canonical.mem).length
    · rw [hmemτ, writeValues_outside _ _ _ _ _ hjl (by rw [hd1]; exact hj)]; rfl
    · have h1' : (σ.arrs canonical.mem).length ≤ j := by simpa [σ1] using hjl
      have h2' : (τ.arrs canonical.mem).length ≤ j := by rw [hlenτ]; exact h1'
      simp [List.getD, List.getElem?_eq_none h1', List.getElem?_eq_none h2']
  have hvarsτ : ∀ x, x ≠ Problem18IMPTensorGather20261002.index → τ.vars x = σ1.vars x := by
    intro x hx
    simp [hτ, Problem18IMPTensorGatherStore20261002.state, pointState,
      Problem18IMPTensorGatherStore20261002.names, hx]
  have hsafe : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase],
      x ≠ Problem18IMPTensorGather20261002.index ∧ x ≠ gDest := by decide
  refine ⟨τ, hr1.seq hr2, ?_, hmat, hframe⟩
  refine valid_of_words F hv ?_ ?_ ?_ hlenτ ?_ ?_ ?_
  · rw [hvarsτ _ (by decide)]; simp only [σ1, vars_setVar]; rw [if_neg (by decide)]
  · rw [hvarsτ _ (by decide)]; simp only [σ1, vars_setVar]; rw [if_neg (by decide)]
  · rw [hvarsτ _ (by decide)]; simp only [σ1, vars_setVar]; rw [if_neg (by decide)]
  · simp [hτ, Problem18IMPTensorGatherStore20261002.state, pointState,
      Problem18IMPTensorGatherStore20261002.names, σ1, show canonical.scratch ≠ canonical.mem by decide]
  · intro i hi; exact hframe _ (Or.inl (by omega))
  · intro j hj
    rw [hlenτ] at hj
    by_cases hin : X ≤ j ∧ j < X + a*b*c*F.e
    · obtain ⟨k, rfl⟩ : ∃ k, j = X + k := ⟨j - X, by omega⟩
      rw [← hd1, hcells k (by omega)]
      unfold Problem18IMPTensorGatherStore20261002.value
      by_cases hk : p.at k < (σ1.arrs Problem18IMPTensorGather20261002.memory).length
      · exact hcan _ hk
      · have : (σ1.arrs Problem18IMPTensorGather20261002.memory).length ≤ p.at k := by omega
        simp [List.getD, List.getElem?_eq_none this]; exact F.prime.pos
    · rw [hframe j (by omega)]; exact hv.coefficients j hj

end Mathproof.Problem18PairBoundaryModeC2Calls20261004
end

-- Module 1640/1686: Mathproof.Meta.Problem18PairBoundaryModeCharTwoMath20261004
section
/-!
# Pair boundary modes: an inverse-free form of the characteristic-two query

For `X : Matrix (Fin c) (Fin b) K` put `S_X = XᵀX`, `u_k = S_X^k 1` (`k ≤ b`),
`G_X = U_X U_Xᵀ` (the `(b+1)×(b+1)` Gram matrix of the `u_k`),
`t_X = U_X (Xᵀ 1)` and `mem_X = ∃ z, X z = 1`. On an accepted source,

  `queryCheck A B = true ↔ orthogonalSourceCheck B ∧ G_A = G_B ∧ (mem_A ↔ mem_B) ∧ (mem_A → t_A = t_B)`.

Everything on the right is computed by products, a span test and word
comparisons; no inverse is formed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryModeCharTwoMath20261004

open Matrix
open Mathproof.Problem18BoundaryBooleanChecks20260930
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18KrylovCandidate20260930
open Mathproof.Problem18CharTwoBooleanQuery20261001

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {b c : ℕ}

/-- Rows `S^k 1`, `k ≤ b`. -/
def krRows (S : Matrix (Fin b) (Fin b) K) : Matrix (Fin (b+1)) (Fin b) K :=
  Matrix.of fun k => (S^(k:ℕ)) *ᵥ (fun _ => (1:K))

def gramOf (X : Matrix (Fin c) (Fin b) K) : Matrix (Fin (b+1)) (Fin (b+1)) K :=
  krRows (X.transpose*X) * (krRows (X.transpose*X)).transpose

def tvec (X : Matrix (Fin c) (Fin b) K) : Fin (b+1) → K :=
  krRows (X.transpose*X) *ᵥ (X.transpose *ᵥ (fun _ => (1:K)))

def Mem (X : Matrix (Fin c) (Fin b) K) : Prop := ∃ z, X *ᵥ z = fun _ => (1:K)

noncomputable def kr (S : Matrix (Fin b) (Fin b) K) : Matrix (Fin b) (Fin b) K :=
  krylovMatrix S.toLin' (fun _ => 1)

theorem toLin'_pow_apply (S : Matrix (Fin b) (Fin b) K) (j : ℕ) (v : Fin b → K) :
    ((S.toLin')^j) v = (S^j) *ᵥ v := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Module.End.mul_apply,ih,Matrix.toLin'_apply,Matrix.mulVec_mulVec,pow_succ]

theorem kr_apply (S : Matrix (Fin b) (Fin b) K) (i j : Fin b) :
    kr S i j = ((S^(j:ℕ)) *ᵥ (fun _ => (1:K))) i := by
  rw [kr,krylovMatrix_apply,toLin'_pow_apply]

theorem kr_entry (S : Matrix (Fin b) (Fin b) K) (i j : Fin b) :
    kr S i j = krRows S (Fin.castSucc j) i := by
  rw [kr_apply];rfl

theorem kr_transpose_mulVec (S : Matrix (Fin b) (Fin b) K) (w : Fin b → K) (j : Fin b) :
    ((kr S).transpose *ᵥ w) j = krRows S (Fin.castSucc j) ⬝ᵥ w := by
  simp only [mulVec,dotProduct,transpose_apply,kr_entry]

theorem gram_apply (S : Matrix (Fin b) (Fin b) K) (k l : Fin (b+1)) :
    (krRows S * (krRows S).transpose) k l = krRows S k ⬝ᵥ krRows S l := by
  simp only [Matrix.mul_apply,transpose_apply,dotProduct]

theorem krRows_succ (S : Matrix (Fin b) (Fin b) K) (j : Fin b) :
    krRows S (Fin.succ j) = S *ᵥ krRows S (Fin.castSucc j) := by
  change (S^((Fin.succ j : Fin (b+1)):ℕ)) *ᵥ (fun _ => (1:K)) =
    S *ᵥ ((S^((Fin.castSucc j : Fin (b+1)):ℕ)) *ᵥ (fun _ => (1:K)))
  rw [Fin.val_succ,Fin.coe_castSucc,pow_succ',← mulVec_mulVec]

theorem ktk (S : Matrix (Fin b) (Fin b) K) (i j : Fin b) :
    ((kr S).transpose * kr S) i j = (krRows S * (krRows S).transpose) (Fin.castSucc i) (Fin.castSucc j) := by
  rw [gram_apply]
  simp only [Matrix.mul_apply,transpose_apply,kr_entry,dotProduct]

theorem ktsk (S : Matrix (Fin b) (Fin b) K) (i j : Fin b) :
    ((kr S).transpose * S * kr S) i j = (krRows S * (krRows S).transpose) (Fin.castSucc i) (Fin.succ j) := by
  rw [gram_apply,krRows_succ,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,kr_entry,dotProduct,mulVec]

theorem kr_det_ne_zero [CharP K 2] (X : Matrix (Fin c) (Fin b) K) (h : OrthogonalGood X) :
    (kr (X.transpose*X)).det ≠ 0 := by
  have hc := Problem18CharTwoBoundaryDecision20260930.symmetric_ones_cyclic (X.transpose*X)
    (by simp [Matrix.IsSymm,Matrix.transpose_mul]) h.2
  exact (isUnit_iff_ne_zero.mp (krylovMatrix_isUnit_det _ _ hc))

theorem candidate_eq (A B : Matrix (Fin c) (Fin b) K) :
    explicitCandidate A B = kr (A.transpose*A) * (kr (B.transpose*B))⁻¹ := by
  rw [explicitCandidate_correct];rfl

theorem leftInverse_eq (C : Matrix (Fin c) (Fin b) K) :
    leftInverseMatrix C = (C.transpose*C)⁻¹ * C.transpose := by
  rw [leftInverseMatrix,Problem18ArrayKrylov20261001.matrix_inverse _ _
    (Problem18ArrayBirdCharpoly20260930.arrayOf_size _),
    Problem18ArrayPolynomialEval20260930.matrix_arrayOf]

theorem residual_iff (C : Matrix (Fin c) (Fin b) K) (hC : (C.transpose*C).det ≠ 0)
    (e : Fin c → K) :
    (e - C *ᵥ (((C.transpose*C)⁻¹ * C.transpose) *ᵥ e) = 0) ↔ ∃ z, C *ᵥ z = e := by
  constructor
  · intro h
    exact ⟨_,(sub_eq_zero.mp h).symm⟩
  · rintro ⟨z,rfl⟩
    have hu : IsUnit (C.transpose*C).det := isUnit_iff_ne_zero.mpr hC
    have hx : ((C.transpose*C)⁻¹ * C.transpose) *ᵥ (C *ᵥ z) = z := by
      rw [mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mulVec]
    rw [hx,sub_self]

theorem dot_mulVec (Q : Matrix (Fin b) (Fin b) K) (x y : Fin b → K) :
    (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Q.transpose *ᵥ y) := by
  rw [dotProduct_comm,dotProduct_mulVec,mulVec_transpose,dotProduct_comm]

theorem mulVec_cancel {M : Matrix (Fin b) (Fin b) K} (hM : M.det ≠ 0) {x y : Fin b → K}
    (h : M *ᵥ x = M *ᵥ y) : x = y := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have := congrArg (fun v => M⁻¹ *ᵥ v) h
  simpa only [mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,one_mulVec] using this

/-- Inverse-free characterisation of the characteristic-two query. -/
theorem queryCheck_iff [CharP K 2] (A B : Matrix (Fin c) (Fin b) K)
    (hA : orthogonalSourceCheck A = true) :
    queryCheck A B = true ↔
      (orthogonalSourceCheck B = true ∧ gramOf A = gramOf B ∧ (Mem A ↔ Mem B) ∧
        (Mem A → tvec A = tvec B)) := by
  have hAg := (orthogonalSourceCheck_correct A).mp hA
  let SA := A.transpose*A
  let SB := B.transpose*B
  let e : Fin c → K := fun _ => 1
  have hKA := kr_det_ne_zero A hAg
  have huA : IsUnit (kr SA).det := isUnit_iff_ne_zero.mpr hKA
  by_cases hB : orthogonalSourceCheck B = true
  swap
  · constructor
    · intro h
      simp only [queryCheck,Bool.and_eq_true] at h
      exact absurd h.1.1.1 hB
    · rintro ⟨h,-⟩;exact absurd h hB
  have hBg := (orthogonalSourceCheck_correct B).mp hB
  have hKB := kr_det_ne_zero B hBg
  have huB : IsUnit (kr SB).det := isUnit_iff_ne_zero.mpr hKB
  have huSB : IsUnit SB.det := isUnit_iff_ne_zero.mpr hBg.1
  let Q := explicitCandidate A B
  have hQ : Q = kr SA * (kr SB)⁻¹ := candidate_eq A B
  have hQKB : Q * kr SB = kr SA := by
    rw [hQ,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ huB,Matrix.mul_one]
  -- the AQ Gram
  have hCgram : (A*Q).transpose*(A*Q) = Q.transpose*SA*Q := by
    simp only [SA,Matrix.transpose_mul,Matrix.mul_assoc]
  -- marker in terms of Mem and coordinates
  have hmark : ∀ (hG : Q.transpose*SA*Q = SB),
      (markerCheck (A*Q) B e = true ↔
        ((Mem A ↔ Mem B) ∧ (Mem A → Q.transpose *ᵥ (A.transpose *ᵥ e) = B.transpose *ᵥ e))) := by
    intro hG
    have hC : ((A*Q).transpose*(A*Q)).det ≠ 0 := by rw [hCgram,hG];exact hBg.1
    have hQu : IsUnit Q.det := by
      have hdet : (Q.transpose*SA*Q).det = SB.det := by rw [hG]
      rw [det_mul,det_mul,det_transpose] at hdet
      apply isUnit_iff_ne_zero.mpr
      intro h0;rw [h0] at hdet
      exact hBg.1 (by rw [← hdet];ring)
    have hmemAQ : (∃ z, (A*Q) *ᵥ z = e) ↔ Mem A := by
      constructor
      · rintro ⟨z,hz⟩;exact ⟨Q *ᵥ z,by rw [mulVec_mulVec];exact hz⟩
      · rintro ⟨z,hz⟩
        refine ⟨Q⁻¹ *ᵥ z,?_⟩
        rw [mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hQu,Matrix.mul_one];exact hz
    rw [markerCheck,decide_eq_true_eq,leftInverse_eq,leftInverse_eq,
      residual_iff _ hC,residual_iff _ hBg.1,hmemAQ]
    change ((Mem A ↔ Mem B) ∧ (Mem A → _ = _)) ↔ _
    rw [hCgram,hG]
    refine and_congr Iff.rfl (imp_congr Iff.rfl ?_)
    change ((B.transpose*B)⁻¹ * (A*Q).transpose) *ᵥ e = ((B.transpose*B)⁻¹ * B.transpose) *ᵥ e ↔ _
    rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.transpose_mul,← mulVec_mulVec]
    have huSB' : IsUnit (B.transpose*B).det := huSB
    constructor
    · intro h
      have := congrArg (fun v => (B.transpose*B) *ᵥ v) h
      simpa only [mulVec_mulVec,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ huSB',Matrix.one_mul] using this
    · intro h;rw [h]
  constructor
  · intro h
    simp only [queryCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨-,hQQ⟩,hM⟩,hG⟩ := h
    change Q.transpose*Q = 1 at hQQ
    change markerCheck (A*Q) B e = true at hM
    change Q.transpose*SA*Q = SB at hG
    have hQQ' : Q*Q.transpose = 1 := mul_eq_one_comm.mp hQQ
    have hcomm : SA*Q = Q*SB := by
      rw [← hG,← Matrix.mul_assoc,← Matrix.mul_assoc,hQQ',Matrix.one_mul]
    have hpow : ∀ k : ℕ, SA^k*Q = Q*SB^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,Matrix.mul_assoc,hcomm,← Matrix.mul_assoc,ih,
          Matrix.mul_assoc,← pow_succ]
    have hone : Q *ᵥ (fun _ => (1:K)) = fun _ => 1 := by
      funext i
      have := congrFun (congrFun hQKB i) ⟨0,i.pos⟩
      simp only [Matrix.mul_apply,kr_apply] at this
      simp only [pow_zero,one_mulVec,mul_one] at this
      simpa [mulVec,dotProduct] using this
    have hu : ∀ k : Fin (b+1), krRows SA k = Q *ᵥ krRows SB k := by
      intro k
      change SA^(k:ℕ) *ᵥ (fun _ => (1:K)) = Q *ᵥ (SB^(k:ℕ) *ᵥ fun _ => (1:K))
      calc SA^(k:ℕ) *ᵥ (fun _ => (1:K)) = SA^(k:ℕ) *ᵥ (Q *ᵥ fun _ => (1:K)) := by rw [hone]
        _ = Q *ᵥ (SB^(k:ℕ) *ᵥ fun _ => (1:K)) := by rw [mulVec_mulVec,hpow,← mulVec_mulVec]
    have hmk := (hmark hG).mp hM
    refine ⟨hB,?_,hmk.1,?_⟩
    · ext k l
      change (krRows SA * (krRows SA).transpose) k l = (krRows SB * (krRows SB).transpose) k l
      rw [gram_apply,gram_apply,hu,hu,dot_mulVec,mulVec_mulVec,hQQ,one_mulVec]
    · intro hmA
      have hx := hmk.2 hmA
      funext k
      change (krRows SA *ᵥ (A.transpose *ᵥ e)) k = (krRows SB *ᵥ (B.transpose *ᵥ e)) k
      simp only [mulVec]
      change krRows SA k ⬝ᵥ _ = krRows SB k ⬝ᵥ _
      rw [hu,dot_mulVec,hx]
  · rintro ⟨-,hGr,hMem,ht⟩
    have hgA : ∀ k l, (krRows SA * (krRows SA).transpose) k l =
        (krRows SB * (krRows SB).transpose) k l := fun k l => congrFun (congrFun hGr k) l
    have hH : (kr SA).transpose * kr SA = (kr SB).transpose * kr SB := by
      ext i j;rw [ktk,ktk];exact hgA _ _
    have hH' : (kr SA).transpose * SA * kr SA = (kr SB).transpose * SB * kr SB := by
      ext i j;rw [ktsk,ktsk];exact hgA _ _
    have hinvT : ((kr SB)⁻¹).transpose * (kr SB).transpose = 1 := by
      rw [← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ huB,Matrix.transpose_one]
    have hQQ : Q.transpose*Q = 1 := by
      rw [hQ,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (kr SA).transpose,hH,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,hinvT,Matrix.one_mul,
        Matrix.mul_nonsing_inv _ huB]
    have hG : Q.transpose*SA*Q = SB := by
      rw [hQ,Matrix.transpose_mul]
      calc ((kr SB)⁻¹).transpose * (kr SA).transpose * SA * (kr SA * (kr SB)⁻¹)
          = ((kr SB)⁻¹).transpose * ((kr SA).transpose * SA * kr SA) * (kr SB)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = ((kr SB)⁻¹).transpose * ((kr SB).transpose * SB * kr SB) * (kr SB)⁻¹ := by rw [hH']
        _ = (((kr SB)⁻¹).transpose * (kr SB).transpose) * SB * (kr SB * (kr SB)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = SB := by rw [hinvT,Matrix.mul_nonsing_inv _ huB,Matrix.one_mul,Matrix.mul_one]
    have hQtKA : Q.transpose * kr SA = kr SB := by
      rw [hQ,Matrix.transpose_mul,Matrix.mul_assoc,hH,← Matrix.mul_assoc,hinvT,Matrix.one_mul]
    simp only [queryCheck,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨hB,hQQ⟩,(hmark hG).mpr ⟨hMem,fun hmA => ?_⟩⟩,hG⟩
    have htt := ht hmA
    -- Kᵀ_A a = Kᵀ_B β
    have hk : (kr SA).transpose *ᵥ (A.transpose *ᵥ e) =
        (kr SB).transpose *ᵥ (B.transpose *ᵥ e) := by
      funext j
      rw [kr_transpose_mulVec,kr_transpose_mulVec]
      have := congrFun htt (Fin.castSucc j)
      simpa only [tvec,mulVec] using this
    have hKBt : (kr SB).transpose = (kr SA).transpose * Q := by
      rw [← hQtKA,Matrix.transpose_mul,Matrix.transpose_transpose]
    rw [hKBt,← mulVec_mulVec] at hk
    have hKAt : ((kr SA).transpose).det ≠ 0 := by rw [det_transpose];exact hKA
    have ha := mulVec_cancel hKAt hk
    rw [ha,mulVec_mulVec,hQQ,one_mulVec]

end Mathproof.Problem18PairBoundaryModeCharTwoMath20261004
end

-- Module 1641/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Side20261004
section
/-!
# Pair boundary modes, characteristic two: one side

For one sorted matrix `X : d × n` (installed by a gather command `g`), the side
program computes in the bank viewed as `P18.mem`, from the side base `sb`:
the all-ones row, `Xᵀ`, `S = XᵀX`, `w = 1ᵀX`, the Krylov table
`U = (S^k 1)_{k ≤ n}`, `Uᵀ`, `G = U Uᵀ` and `t = w Uᵀ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Mathproof.Problem18PairBoundaryModeC2Side20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

def n1 : Sz := Sz.vn +ₛ Cₛ 1

noncomputable def stepOne : Com := fillCall (atW oOne) (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vd))
noncomputable def stepU0 : Com := fillCall (atW oU) (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vn))
noncomputable def stepXT : Com := trCall (atW oX) (atW oXT) Sz.vd Sz.vn
noncomputable def stepS : Com := prodCall (atW oXT) (atW oX) (atW oS) (atW oK2) Sz.vn Sz.vd Sz.vn
noncomputable def stepW : Com := prodCall (atW oOne) (atW oX) (atW oW) (atW oK2) (Cₛ 1) Sz.vd Sz.vn
noncomputable def stepK : Com := krCall (atW oS) (atW oU) (atW oK1)
noncomputable def stepUT : Com := trCall (atW oU) (atW oUT) n1 Sz.vn
noncomputable def stepG : Com := prodCall (atW oU) (atW oUT) (atW oG) (atW oK2) n1 Sz.vn n1
noncomputable def stepT : Com := prodCall (atW oW) (atW oUT) (atW oT) (atW oK2) (Cₛ 1) Sz.vn n1

/-- One side, with gather command `g`. -/
noncomputable def side (g : Com) : Com :=
  .seq stepOne <| .seq stepU0 <| .seq g <| .seq stepXT <| .seq stepS <| .seq stepW <|
    .seq stepK <| .seq stepUT <| .seq stepG stepT

/-- Registers every side step leaves alone. -/
def sideRegs : List String :=
  [nR, dR, eR, sbR, canonical.p, canonical.modBase, canonical.exp,
   Problem18IMPTensorGather20261002.base, Problem18IMPTensorGather20261002.degree,
   Problem18IMPTensorGather20261002.rows, Problem18IMPTensorGather20261002.strideK,
   Problem18IMPTensorGather20261002.strideI, Problem18IMPTensorGather20261002.strideJ,
   Problem18IMPTensorGather20261002.total]

theorem one_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepOne := by
  unfold stepOne fillCall fillArgs asg; simp [Problem18IMPAssignments20261002.program,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fill,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fillBody, scalarWrites]; decide
theorem u0_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepU0 := by
  unfold stepU0 fillCall fillArgs asg; simp [Problem18IMPAssignments20261002.program,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fill,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fillBody, scalarWrites]; decide
theorem xt_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepXT := by
  unfold stepXT trCall trArgs asg; simp [Problem18IMPAssignments20261002.program,
    Problem18IMPMatrixTranspose20261001.routine, Problem18IMPMatrixTranspose20261001.body, scalarWrites]
  decide
theorem s_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepS := by
  unfold stepS prodCall prodArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide

theorem xw_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepW := by
  unfold stepW prodCall prodArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide
theorem k_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepK := by
  unfold stepK krCall krArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide
theorem ut_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepUT := by
  unfold stepUT trCall trArgs asg; simp [Problem18IMPAssignments20261002.program,
    Problem18IMPMatrixTranspose20261001.routine, Problem18IMPMatrixTranspose20261001.body, scalarWrites]
  decide
theorem g_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepG := by
  unfold stepG prodCall prodArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide
theorem t_safe : ∀ x ∈ sideRegs, x ∉ scalarWrites stepT := by
  unfold stepT prodCall prodArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide

theorem steps_noRead : noRead stepOne ∧ noRead stepU0 ∧ noRead stepXT ∧ noRead stepS ∧
    noRead stepW ∧ noRead stepK ∧ noRead stepUT ∧ noRead stepG ∧ noRead stepT := by
  simp only [stepOne, stepU0, stepXT, stepS, stepW, stepK, stepUT, stepG, stepT, fillCall,
    trCall, prodCall, krCall]
  repeat' constructor

theorem steps_noWrite : stepOne.NoWrite ∧ stepU0.NoWrite ∧ stepXT.NoWrite ∧ stepS.NoWrite ∧
    stepW.NoWrite ∧ stepK.NoWrite ∧ stepUT.NoWrite ∧ stepG.NoWrite ∧ stepT.NoWrite := by
  simp only [stepOne, stepU0, stepXT, stepS, stepW, stepK, stepUT, stepG, stepT, fillCall,
    trCall, prodCall, krCall]
  repeat' constructor

theorem steps_arrays : ∀ c ∈ [stepOne, stepU0, stepXT, stepS, stepW, stepK, stepUT, stepG, stepT],
    arrayWrites c ⊆ {canonical.mem, canonical.scratch} := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## Memory bookkeeping -/

def Keep (σ τ : Env) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0

theorem keep_trans {σ ρ τ : Env} {lo hi : Nat} (h1 : Keep σ ρ lo hi) (h2 : Keep ρ τ lo hi) :
    Keep σ τ lo hi := fun j a b => (h2 j a b).trans (h1 j a b)

theorem keep_mono {σ τ : Env} {lo hi lo' hi' : Nat} (h : Keep σ τ lo hi)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Keep σ τ lo' hi' :=
  fun j a b => h j (by omega) (by omega)

theorem keep_of1 {σ τ : Env} {O L : Nat}
    (hf : ∀ j, (j < O ∨ O + L ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0)
    (lo hi : Nat) (h : hi ≤ O ∨ O + L ≤ lo) : Keep σ τ lo hi :=
  fun j a b => hf j (by omega)

theorem keep_of2 {σ τ : Env} {O L W M : Nat}
    (hf : ∀ j, (j < O ∨ O + L ≤ j) → (j < W ∨ W + M ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0)
    (lo hi : Nat) (h : hi ≤ O ∨ O + L ≤ lo) (h' : hi ≤ W ∨ W + M ≤ lo) : Keep σ τ lo hi :=
  fun j a b => hf j (by omega) (by omega)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem matrix_keep {σ τ : Env} {base m n : Nat} (h : Keep σ τ base (base + F.e*(m*n))) :
    Problem18IMPMatrixMemory20261001.matrix F τ base m n =
      Problem18IMPMatrixMemory20261001.matrix F σ base m n :=
  matrix_congr F (fun j a b => h j a b)

theorem lay (E sb a b c : Nat) (h : a + b ≤ c) : sb + E*a + E*b ≤ sb + E*c := by
  have := Nat.mul_le_mul_left E h; rw [Nat.mul_add] at this; omega

/-- The `t` row: `(1ᵀX) Uᵀ` is `U (Xᵀ 1)`. -/
theorem trow_eq {b c : Nat} (X : Matrix (Fin c) (Fin b) K) :
    ((Matrix.of fun (_ : Fin 1) (_ : Fin c) => (1:K)) * X) *
      (Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.krRows (X.transpose * X)).transpose =
    Matrix.of (fun _ k => Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.tvec X k) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.tvec, Matrix.mulVec, dotProduct,
    one_mul, mul_one]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm]

structure Inv (ρ0 ρ : Env) : Prop where
  regs : ∀ x ∈ sideRegs, ρ.vars x = ρ0.vars x
  arrs : ∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → ρ.arrs a = ρ0.arrs a
  len : (ρ.arrs canonical.mem).length = (ρ0.arrs canonical.mem).length
  inp : ρ.inp = ρ0.inp
  out : ρ.out = ρ0.out

theorem inv_refl (ρ0 : Env) : Inv ρ0 ρ0 := ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem inv_step {B K' : Nat} {c : Com} {ρ0 ρ τ : Env} (h : Inv ρ0 ρ) (hr : Run B c ρ τ K')
    (hs : ∀ x ∈ sideRegs, x ∉ scalarWrites c)
    (ha : arrayWrites c ⊆ {canonical.mem, canonical.scratch})
    (hnr : noRead c) (hnw : c.NoWrite) : Inv ρ0 τ := by
  have hf := run_frame hr
  refine ⟨fun x hx => (hf.1 x (hs x hx)).trans (h.regs x hx), fun a h1 h2 => ?_,
    (hf.2.2.1 _).trans h.len, (hf.2.2.2.1 hnr).trans h.inp, (hf.2.2.2.2 hnw).trans h.out⟩
  have : a ∉ arrayWrites c := by
    intro hm; have := ha hm; simp at this; tauto
  exact (hf.2.1 a this).trans (h.arrs a h1 h2)

theorem mem_sideRegs : nR ∈ sideRegs ∧ dR ∈ sideRegs ∧ eR ∈ sideRegs ∧ sbR ∈ sideRegs ∧
    canonical.modBase ∈ sideRegs ∧ canonical.exp ∈ sideRegs := by decide

/-! ## The side theorem -/

/-- Word bounds for all size syntax used by one side. -/
structure SideWords (B n d e sb : Nat) : Prop where
  one : Sz.majorant (atW oOne) n d e sb < B
  xt : Sz.majorant (atW oXT) n d e sb < B
  x : Sz.majorant (atW oX) n d e sb < B
  s : Sz.majorant (atW oS) n d e sb < B
  w : Sz.majorant (atW oW) n d e sb < B
  u : Sz.majorant (atW oU) n d e sb < B
  k1 : Sz.majorant (atW oK1) n d e sb < B
  ut : Sz.majorant (atW oUT) n d e sb < B
  g : Sz.majorant (atW oG) n d e sb < B
  t : Sz.majorant (atW oT) n d e sb < B
  k2 : Sz.majorant (atW oK2) n d e sb < B
  vn : Sz.majorant Sz.vn n d e sb < B
  vd : Sz.majorant Sz.vd n d e sb < B
  lit1 : Sz.majorant (Cₛ 1) n d e sb < B
  nn1 : Sz.majorant n1 n d e sb < B
  c1 : Sz.majorant (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vd)) n d e sb < B
  c2 : Sz.majorant (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vn)) n d e sb < B
  c3 : Sz.majorant (Sz.ve *ₛ (Sz.vd *ₛ Sz.vn)) n d e sb < B
  c4 : Sz.majorant (Sz.ve *ₛ (n1 *ₛ Sz.vn)) n d e sb < B
  sq : (n+1)*(n+1) < B

noncomputable def sideCost (F : FieldPresentation K) (n d cg : Nat) : Nat :=
  (asgCost (fillArgs (atW oOne) (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vd))) + (30*(F.e*(1*d))+8)) +
  ((asgCost (fillArgs (atW oU) (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vn))) + (30*(F.e*(1*n))+8)) +
  (cg +
  ((asgCost (trArgs (atW oX) (atW oXT) Sz.vd Sz.vn) + 1010*(F.e*(d*n)+1)) +
  ((asgCost (prodArgs (atW oXT) (atW oX) (atW oS) (atW oK2) Sz.vn Sz.vd Sz.vn) +
      Problem18IMPMatrixProductLoop20261001.cost F.e n d n) +
  ((asgCost (prodArgs (atW oOne) (atW oX) (atW oW) (atW oK2) (Cₛ 1) Sz.vd Sz.vn) +
      Problem18IMPMatrixProductLoop20261001.cost F.e 1 d n) +
  ((asgCost (krArgs (atW oS) (atW oU) (atW oK1)) + Problem18IMPBoundaryKrylov20261001.loopCost F.e n n) +
  ((asgCost (trArgs (atW oU) (atW oUT) n1 Sz.vn) + 1010*(F.e*((n+1)*n)+1)) +
  ((asgCost (prodArgs (atW oU) (atW oUT) (atW oG) (atW oK2) n1 Sz.vn n1) +
      Problem18IMPMatrixProductLoop20261001.cost F.e (n+1) n (n+1)) +
  (asgCost (prodArgs (atW oW) (atW oUT) (atW oT) (atW oK2) (Cₛ 1) Sz.vn n1) +
      Problem18IMPMatrixProductLoop20261001.cost F.e 1 n (n+1))))))))))

/-- Gather contract consumed by one side. -/
def GatherSpec (F : FieldPresentation K) (B n d sb cg : Nat) (g : Com) (ρ0 : Env)
    (MX : Matrix (Fin d) (Fin n) K) : Prop :=
  ∀ ρ : Env, ValidMemory F B ρ → ρ.vars nR = n → ρ.vars dR = d → ρ.vars eR = F.e →
    ρ.vars sbR = sb → (∀ x ∈ sideRegs, ρ.vars x = ρ0.vars x) →
    (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → ρ.arrs a = ρ0.arrs a) →
    (ρ.arrs canonical.mem).length = (ρ0.arrs canonical.mem).length →
    ∃ τ, Run B g ρ τ cg ∧ ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*xN n d) d n = MX ∧
      (∀ j, (j < sb + F.e*xN n d ∨ sb + F.e*xN n d + F.e*(d*n) ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (ρ.arrs canonical.mem).getD j 0)

open Mathproof.Problem18PairBoundaryModeCharTwoMath20261004 (gramOf tvec)

theorem side_run [DecidableEq K] {B n d sb cg : Nat} (g : Com) (ρ0 : Env)
    (MX : Matrix (Fin d) (Fin n) K)
    (hv : ValidMemory F B ρ0)
    (hn : ρ0.vars nR = n) (hd : ρ0.vars dR = d) (he : ρ0.vars eR = F.e) (hsb : ρ0.vars sbR = sb)
    (hexp : ρ0.vars canonical.exp < B)
    (hmod : ρ0.vars canonical.modBase + F.e ≤ sb)
    (hlen : sb + F.e * sideN n d ≤ (ρ0.arrs canonical.mem).length)
    (hn0 : 0 < n) (hd0 : 0 < d)
    (hW : SideWords B n d F.e sb)
    (hg : GatherSpec F B n d sb cg g ρ0 MX)
    (hgs : ∀ x ∈ sideRegs, x ∉ scalarWrites g) (hgr : noRead g) (hgw : g.NoWrite)
    (hga : arrayWrites g ⊆ {canonical.mem, canonical.scratch}) :
    ∃ τ, Run B (side g) ρ0 τ (sideCost F n d cg) ∧ ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*gN n d) (n+1) (n+1) = gramOf MX ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*tN n d) 1 (n+1) =
        Matrix.of (fun _ k => tvec MX k) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*0) 1 d = (fun _ _ => 1) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*xtN n d) n d = MX.transpose ∧
      Keep ρ0 τ 0 sb ∧ (∀ x ∈ sideRegs, τ.vars x = ρ0.vars x) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = ρ0.arrs a) ∧
      τ.inp = ρ0.inp ∧ τ.out = ρ0.out := by
  have hE := F.degree_pos
  obtain ⟨mn, md, me, msb, mmod, mexp⟩ := mem_sideRegs
  have hdn : d*n = n*d := Nat.mul_comm d n
  have hnn : (n+1)*n = n*(n+1) := Nat.mul_comm (n+1) n
  -- region facts (slot level)
  have Lone : sb + F.e*0 + F.e*(1*d) ≤ sb + F.e*xtN n d := lay _ _ _ _ _ (by simp [xtN])
  have Lxt : sb + F.e*xtN n d + F.e*(n*d) ≤ sb + F.e*xN n d := lay _ _ _ _ _ (by simp [xtN, xN])
  have Lxt' : sb + F.e*xtN n d + F.e*(d*n) ≤ sb + F.e*xN n d := by rw [hdn]; exact Lxt
  have Lx : sb + F.e*xN n d + F.e*(d*n) ≤ sb + F.e*sN n d := lay _ _ _ _ _ (by simp [sN])
  have Ls : sb + F.e*sN n d + F.e*(n*n) ≤ sb + F.e*wN n d := lay _ _ _ _ _ (by simp [wN])
  have Lw : sb + F.e*wN n d + F.e*(1*n) ≤ sb + F.e*uN n d := lay _ _ _ _ _ (by simp [uN])
  have Lu : sb + F.e*uN n d + F.e*((n+1)*n) ≤ sb + F.e*k1N n d := lay _ _ _ _ _ (by simp [k1N])
  have Lk1 : sb + F.e*k1N n d + F.e*3 ≤ sb + F.e*utN n d := lay _ _ _ _ _ (by simp [utN])
  have Lut : sb + F.e*utN n d + F.e*(n*(n+1)) ≤ sb + F.e*gN n d := lay _ _ _ _ _ (by simp [gN])
  have Lg : sb + F.e*gN n d + F.e*((n+1)*(n+1)) ≤ sb + F.e*tN n d := lay _ _ _ _ _ (by simp [tN])
  have Lt : sb + F.e*tN n d + F.e*(1*(n+1)) ≤ sb + F.e*k2N n d := lay _ _ _ _ _ (by simp [k2N])
  have Lk2 : sb + F.e*k2N n d + F.e*3 ≤ sb + F.e*sideN n d := lay _ _ _ _ _ (by simp [sideN])
  have Lu1 : sb + F.e*uN n d + F.e*(1*n) ≤ sb + F.e*k1N n d := lay _ _ _ _ _ (by
    simp only [k1N]; nlinarith)
  have hk1n : F.e*3 = 3*F.e := Nat.mul_comm _ _
  have Lxtx : sb + F.e*xtN n d ≤ sb + F.e*xN n d := by omega
  have L0 : sb ≤ sb + F.e*0 := by omega
  -- step 1: ones row
  obtain ⟨s1, r1, v1, m1, f1⟩ := fillCall_run F (atW oOne) (Cₛ 1) Sz.vd (Bs:=sb + F.e*0) (m:=1) (q:=d) ρ0 hv hn hd he hsb
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl; exact hW.one; exact hW.c1) rfl rfl rfl
    (by simpa using hmod) (by simpa using (show sb + F.e*0 + F.e*(1*d) ≤ (ρ0.arrs canonical.mem).length by omega))
  have i1 := inv_step (inv_refl ρ0) r1 one_safe (steps_arrays stepOne (by simp)) steps_noRead.1
    steps_noWrite.1
  -- step 2: first Krylov row
  obtain ⟨s2, r2, v2, m2, f2⟩ := fillCall_run F (atW oU) (Cₛ 1) Sz.vn (Bs:=sb + F.e*uN n d) (m:=1) (q:=n) s1 v1
    ((i1.regs _ mn).trans hn) ((i1.regs _ md).trans hd) ((i1.regs _ me).trans he)
    ((i1.regs _ msb).trans hsb)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl; exact hW.u; exact hW.c2) rfl rfl rfl
    (by rw [i1.regs _ mmod]; omega) (by rw [i1.len]; omega)
  have i2 := inv_step i1 r2 u0_safe (steps_arrays stepU0 (by simp)) steps_noRead.2.1
    steps_noWrite.2.1
  -- step 3: gather
  obtain ⟨s3, r3, v3, m3, f3⟩ := hg s2 v2 ((i2.regs _ mn).trans hn) ((i2.regs _ md).trans hd)
    ((i2.regs _ me).trans he) ((i2.regs _ msb).trans hsb) i2.regs i2.arrs i2.len
  have i3 := inv_step i2 r3 hgs hga hgr hgw
  -- step 4: transpose of X
  obtain ⟨s4, r4, v4, m4, f4⟩ := trCall_run F (atW oX) (atW oXT) Sz.vd Sz.vn (A:=sb + F.e*xN n d) (O:=sb + F.e*xtN n d) (m:=d) (q:=n) s3 v3
    ((i3.regs _ mn).trans hn) ((i3.regs _ md).trans hd) ((i3.regs _ me).trans he)
    ((i3.regs _ msb).trans hsb)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl
        exacts [hW.x, hW.xt, hW.vd, hW.vn, hW.c3]) rfl rfl rfl rfl
    (by rw [i3.regs _ mmod]; omega) (by rw [i3.len]; omega) (by rw [i3.len]; omega)
    (Or.inr Lxt')
  have i4 := inv_step i3 r4 xt_safe (steps_arrays stepXT (by simp)) steps_noRead.2.2.1
    steps_noWrite.2.2.1
  -- step 5: S = Xᵀ X
  obtain ⟨s5, r5, v5, m5, f5⟩ := prodCall_run F (atW oXT) (atW oX) (atW oS) (atW oK2)
    Sz.vn Sz.vd Sz.vn (A:=sb + F.e*xtN n d) (Bv:=sb + F.e*xN n d) (O:=sb + F.e*sN n d)
    (W:=sb + F.e*k2N n d) (m:=n) (q:=d) (p:=n) s4 v4
    ((i4.regs _ mn).trans hn) ((i4.regs _ md).trans hd) ((i4.regs _ me).trans he)
    ((i4.regs _ msb).trans hsb) (by rw [i4.regs _ mexp]; exact hexp)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [hW.xt, hW.x, hW.s, hW.k2, hW.vn, hW.vd, hW.vn]) rfl rfl rfl rfl rfl rfl rfl
    hn0 hd0 hn0 (by nlinarith [hW.sq])
    (by rw [i4.regs _ mmod]; omega) Lxt Lx (by omega) (by rw [i4.len]; omega)
  have i5 := inv_step i4 r5 s_safe (steps_arrays stepS (by simp)) steps_noRead.2.2.2.1
    steps_noWrite.2.2.2.1
  -- step 6: w = 1ᵀ X
  obtain ⟨s6, r6, v6, m6, f6⟩ := prodCall_run F (atW oOne) (atW oX) (atW oW) (atW oK2)
    (Cₛ 1) Sz.vd Sz.vn (A:=sb + F.e*0) (Bv:=sb + F.e*xN n d) (O:=sb + F.e*wN n d)
    (W:=sb + F.e*k2N n d) (m:=1) (q:=d) (p:=n) s5 v5
    ((i5.regs _ mn).trans hn) ((i5.regs _ md).trans hd) ((i5.regs _ me).trans he)
    ((i5.regs _ msb).trans hsb) (by rw [i5.regs _ mexp]; exact hexp)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [hW.one, hW.x, hW.w, hW.k2, hW.lit1, hW.vd, hW.vn]) rfl rfl rfl rfl rfl rfl rfl
    (by decide) hd0 hn0 (by nlinarith [hW.sq])
    (by rw [i5.regs _ mmod]; simpa using hmod) (by omega) (by omega) (by omega)
    (by rw [i5.len]; omega)
  have i6 := inv_step i5 r6 xw_safe (steps_arrays stepW (by simp)) steps_noRead.2.2.2.2.1
    steps_noWrite.2.2.2.2.1
  -- step 7: Krylov table
  have hU0 : Problem18IMPMatrixMemory20261001.matrix F s6 (sb + F.e*uN n d) 1 n =
      fun _ _ => 1 := by
    rw [← m2]
    apply matrix_keep F
    refine keep_trans (keep_trans (keep_trans (keep_of1 f3 _ _ ?_) (keep_of1 f4 _ _ ?_))
      (keep_of2 f5 _ _ ?_ ?_)) (keep_of2 f6 _ _ ?_ ?_) <;> omega
  obtain ⟨s7, r7, v7, m7, f7⟩ := krCall_run F (atW oS) (atW oU) (atW oK1) (M:=sb + F.e*sN n d) (T:=sb + F.e*uN n d) (W:=sb + F.e*k1N n d) s6 v6
    ((i6.regs _ mn).trans hn) ((i6.regs _ md).trans hd) ((i6.regs _ me).trans he)
    ((i6.regs _ msb).trans hsb) (by rw [i6.regs _ mexp]; exact hexp)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl
        exacts [hW.vn, hW.s, hW.u, hW.k1]) rfl rfl rfl
    (by rw [i6.regs _ mmod]; omega) (by omega) Lu (by rw [i6.len]; omega) hU0
  have i7 := inv_step i6 r7 k_safe (steps_arrays stepK (by simp)) steps_noRead.2.2.2.2.2.1
    steps_noWrite.2.2.2.2.2.1
  -- step 8: Uᵀ
  obtain ⟨s8, r8, v8, m8, f8⟩ := trCall_run F (atW oU) (atW oUT) n1 Sz.vn (A:=sb + F.e*uN n d) (O:=sb + F.e*utN n d) (m:=n+1) (q:=n) s7 v7
    ((i7.regs _ mn).trans hn) ((i7.regs _ md).trans hd) ((i7.regs _ me).trans he)
    ((i7.regs _ msb).trans hsb)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl
        exacts [hW.u, hW.ut, hW.nn1, hW.vn, hW.c4]) rfl rfl rfl rfl
    (by rw [i7.regs _ mmod]; omega) (by rw [i7.len]; omega) (by rw [i7.len, hnn]; omega)
    (Or.inl (by omega))
  have i8 := inv_step i7 r8 ut_safe (steps_arrays stepUT (by simp)) steps_noRead.2.2.2.2.2.2.1
    steps_noWrite.2.2.2.2.2.2.1
  -- step 9: G = U Uᵀ
  obtain ⟨s9, r9, v9, m9, f9⟩ := prodCall_run F (atW oU) (atW oUT) (atW oG) (atW oK2)
    n1 Sz.vn n1 (A:=sb + F.e*uN n d) (Bv:=sb + F.e*utN n d) (O:=sb + F.e*gN n d)
    (W:=sb + F.e*k2N n d) (m:=n+1) (q:=n) (p:=n+1) s8 v8
    ((i8.regs _ mn).trans hn) ((i8.regs _ md).trans hd) ((i8.regs _ me).trans he)
    ((i8.regs _ msb).trans hsb) (by rw [i8.regs _ mexp]; exact hexp)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [hW.u, hW.ut, hW.g, hW.k2, hW.nn1, hW.vn, hW.nn1]) rfl rfl rfl rfl rfl rfl rfl
    (by omega) hn0 (by omega) hW.sq
    (by rw [i8.regs _ mmod]; omega) (by omega) Lut (by omega)
    (by rw [i8.len]; omega)
  have i9 := inv_step i8 r9 g_safe (steps_arrays stepG (by simp)) steps_noRead.2.2.2.2.2.2.2.1
    steps_noWrite.2.2.2.2.2.2.2.1
  -- step 10: t = w Uᵀ
  obtain ⟨s10, r10, v10, m10, f10⟩ := prodCall_run F (atW oW) (atW oUT) (atW oT) (atW oK2)
    (Cₛ 1) Sz.vn n1 (A:=sb + F.e*wN n d) (Bv:=sb + F.e*utN n d) (O:=sb + F.e*tN n d)
    (W:=sb + F.e*k2N n d) (m:=1) (q:=n) (p:=n+1) s9 v9
    ((i9.regs _ mn).trans hn) ((i9.regs _ md).trans hd) ((i9.regs _ me).trans he)
    ((i9.regs _ msb).trans hsb) (by rw [i9.regs _ mexp]; exact hexp)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [hW.w, hW.ut, hW.t, hW.k2, hW.lit1, hW.vn, hW.nn1]) rfl rfl rfl rfl rfl rfl rfl
    (by decide) hn0 (by omega) (by nlinarith [hW.sq])
    (by rw [i9.regs _ mmod]; omega) (by omega) (by omega) (by omega)
    (by rw [i9.len]; omega)
  have i10 := inv_step i9 r10 t_safe (steps_arrays stepT (by simp)) steps_noRead.2.2.2.2.2.2.2.2
    steps_noWrite.2.2.2.2.2.2.2.2
  -- keeps for each step on the regions we read later
  have k7 : ∀ lo hi, hi ≤ sb + F.e*uN n d + F.e*n → Keep s6 s7 lo hi :=
    fun lo hi h j _ b => f7 j (by omega)
  -- matrices
  have eX3 : Problem18IMPMatrixMemory20261001.matrix F s3 (sb + F.e*xN n d) d n = MX := m3
  have eX4 : Problem18IMPMatrixMemory20261001.matrix F s4 (sb + F.e*xN n d) d n = MX := by
    rw [← eX3]; exact matrix_keep F (keep_of1 f4 _ _ (Or.inr (by omega)))
  have eX5 : Problem18IMPMatrixMemory20261001.matrix F s5 (sb + F.e*xN n d) d n = MX := by
    rw [← eX4]; exact matrix_keep F (keep_of2 f5 _ _ (Or.inl (by omega)) (Or.inl (by omega)))
  have eXT4 : Problem18IMPMatrixMemory20261001.matrix F s4 (sb + F.e*xtN n d) n d = MX.transpose := by
    rw [m4, eX3]
  have eS5 : Problem18IMPMatrixMemory20261001.matrix F s5 (sb + F.e*sN n d) n n =
      MX.transpose * MX := by
    rw [m5, eXT4, eX4]
  have eS6 : Problem18IMPMatrixMemory20261001.matrix F s6 (sb + F.e*sN n d) n n =
      MX.transpose * MX := by
    rw [← eS5]; exact matrix_keep F (keep_of2 f6 _ _ (Or.inl (by omega)) (Or.inl (by omega)))
  have eOne1 : Problem18IMPMatrixMemory20261001.matrix F s1 (sb + F.e*0) 1 d = fun _ _ => 1 := m1
  have kOne : Keep s1 s10 (sb + F.e*0) (sb + F.e*0 + F.e*(1*d)) := by
    refine keep_trans (keep_trans (keep_trans (keep_trans (keep_trans (keep_trans (keep_trans
      (keep_trans (keep_of1 f2 _ _ ?_) (keep_of1 f3 _ _ ?_)) (keep_of1 f4 _ _ ?_))
      (keep_of2 f5 _ _ ?_ ?_)) (keep_of2 f6 _ _ ?_ ?_)) (k7 _ _ ?_)) (keep_of1 f8 _ _ ?_))
      (keep_of2 f9 _ _ ?_ ?_)) (keep_of2 f10 _ _ ?_ ?_) <;> first | omega | (left; omega)
  have eOne5 : Problem18IMPMatrixMemory20261001.matrix F s5 (sb + F.e*0) 1 d = fun _ _ => 1 := by
    rw [← eOne1]
    apply matrix_keep F
    refine keep_trans (keep_trans (keep_trans (keep_of1 f2 _ _ ?_) (keep_of1 f3 _ _ ?_))
      (keep_of1 f4 _ _ ?_)) (keep_of2 f5 _ _ ?_ ?_) <;> omega
  have eW6 : Problem18IMPMatrixMemory20261001.matrix F s6 (sb + F.e*wN n d) 1 n =
      (Matrix.of fun (_ : Fin 1) (_ : Fin d) => (1:K)) * MX := by
    rw [m6, eOne5, eX5]; rfl
  have eW9 : Problem18IMPMatrixMemory20261001.matrix F s9 (sb + F.e*wN n d) 1 n =
      (Matrix.of fun (_ : Fin 1) (_ : Fin d) => (1:K)) * MX := by
    rw [← eW6]
    apply matrix_keep F
    refine keep_trans (keep_trans (k7 _ _ ?_) (keep_of1 f8 _ _ ?_)) (keep_of2 f9 _ _ ?_ ?_) <;> omega
  have eU7 : Problem18IMPMatrixMemory20261001.matrix F s7 (sb + F.e*uN n d) (n+1) n =
      Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.krRows (MX.transpose * MX) := by
    rw [m7, eS6]; rfl
  have eU8 : Problem18IMPMatrixMemory20261001.matrix F s8 (sb + F.e*uN n d) (n+1) n =
      Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.krRows (MX.transpose * MX) := by
    rw [← eU7]; exact matrix_keep F (keep_of1 f8 _ _ (Or.inl (by omega)))
  have eUT8 : Problem18IMPMatrixMemory20261001.matrix F s8 (sb + F.e*utN n d) n (n+1) =
      (Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.krRows (MX.transpose * MX)).transpose := by
    rw [m8, eU7]
  have eUT9 : Problem18IMPMatrixMemory20261001.matrix F s9 (sb + F.e*utN n d) n (n+1) =
      (Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.krRows (MX.transpose * MX)).transpose := by
    rw [← eUT8]; exact matrix_keep F (keep_of2 f9 _ _ (Or.inl (by omega)) (Or.inl (by omega)))
  have eG9 : Problem18IMPMatrixMemory20261001.matrix F s9 (sb + F.e*gN n d) (n+1) (n+1) = gramOf MX := by
    rw [m9, eU8, eUT8]; rfl
  refine ⟨s10, ?_, v10, ?_, ?_, ?_, ?_, ?_, i10.regs, i10.arrs, i10.inp, i10.out⟩
  · exact r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq r10))))))))
  · rw [← eG9]; exact matrix_keep F (keep_of2 f10 _ _ (Or.inl (by omega)) (Or.inl (by omega)))
  · rw [m10, eW9, eUT9]; exact trow_eq MX
  · rw [← eOne1]; exact matrix_keep F (by simpa using kOne)
  · rw [← eXT4]
    apply matrix_keep F
    have a5 : Keep s4 s5 (sb + F.e*xtN n d) (sb + F.e*xtN n d + F.e*(n*d)) :=
      keep_of2 f5 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    have a6 : Keep s5 s6 (sb + F.e*xtN n d) (sb + F.e*xtN n d + F.e*(n*d)) :=
      keep_of2 f6 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    have a7 : Keep s6 s7 (sb + F.e*xtN n d) (sb + F.e*xtN n d + F.e*(n*d)) := k7 _ _ (by omega)
    have a8 : Keep s7 s8 (sb + F.e*xtN n d) (sb + F.e*xtN n d + F.e*(n*d)) :=
      keep_of1 f8 _ _ (Or.inl (by omega))
    have a9 : Keep s8 s9 (sb + F.e*xtN n d) (sb + F.e*xtN n d + F.e*(n*d)) :=
      keep_of2 f9 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    have a10 : Keep s9 s10 (sb + F.e*xtN n d) (sb + F.e*xtN n d + F.e*(n*d)) :=
      keep_of2 f10 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    exact keep_trans (keep_trans (keep_trans (keep_trans (keep_trans a5 a6) a7) a8) a9) a10
  · have b1 : Keep ρ0 s1 0 sb := keep_of1 f1 _ _ (Or.inl (by omega))
    have b2 : Keep s1 s2 0 sb := keep_of1 f2 _ _ (Or.inl (by omega))
    have b3 : Keep s2 s3 0 sb := keep_of1 f3 _ _ (Or.inl (by omega))
    have b4 : Keep s3 s4 0 sb := keep_of1 f4 _ _ (Or.inl (by omega))
    have b5 : Keep s4 s5 0 sb := keep_of2 f5 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    have b6 : Keep s5 s6 0 sb := keep_of2 f6 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    have b7 : Keep s6 s7 0 sb := k7 _ _ (by omega)
    have b8 : Keep s7 s8 0 sb := keep_of1 f8 _ _ (Or.inl (by omega))
    have b9 : Keep s8 s9 0 sb := keep_of2 f9 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    have b10 : Keep s9 s10 0 sb := keep_of2 f10 _ _ (Or.inl (by omega)) (Or.inl (by omega))
    exact keep_trans (keep_trans (keep_trans (keep_trans (keep_trans (keep_trans (keep_trans
      (keep_trans (keep_trans b1 b2) b3) b4) b5) b6) b7) b8) b9) b10

end Mathproof.Problem18PairBoundaryModeC2Side20261004
end

-- Module 1642/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Zero20261004
section
/-!
# Pair boundary modes, characteristic two: zeroing a block of words

`zfill` stores `0` into `cnt` consecutive words of `P18.mem` from `base`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryModeC2Zero20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001
open Mathproof.Problem18PairBoundaryModeC2Fill20261004 (vsn)

def zj : String := "P18.pairBoundary.mode.zero.j"
def zcnt : String := "P18.pairBoundary.mode.zero.cnt"
def zbase : String := "P18.pairBoundary.mode.zero.base"

def zbody : Com :=
  .seq (.store canonical.mem (.bin .add (.var zbase) (.var zj)) (.lit 0))
    (.assign zj (.bin .add (.var zj) (.lit 1)))

def zfill : Com := .seq (.assign zj (.lit 0)) (.while (.lt (.var zj) (.var zcnt)) zbody)

theorem zfill_run {B N b : Nat} (σ : Env) (hB1 : 1 < B) (hN : σ.vars zcnt = N)
    (hb : σ.vars zbase = b) (hNB : N < B) (hbB : b + N < B)
    (hfit : b + N ≤ (σ.arrs canonical.mem).length) :
    ∃ τ, Run B zfill σ τ (20*N+6) ∧
      (∀ k < N, (τ.arrs canonical.mem).getD (b+k) 0 = 0) ∧
      (∀ j, (j < b ∨ b + N ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (τ.arrs canonical.mem).length = (σ.arrs canonical.mem).length ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧
      (∀ x, x ≠ zj → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let I : Env → Prop := fun ρ => ρ.vars zj ≤ N ∧ ρ.vars zcnt = N ∧ ρ.vars zbase = b ∧
    (ρ.arrs canonical.mem).length = (σ.arrs canonical.mem).length ∧
    (∀ a, a ≠ canonical.mem → ρ.arrs a = σ.arrs a) ∧
    (∀ k < ρ.vars zj, (ρ.arrs canonical.mem).getD (b+k) 0 = 0) ∧
    (∀ j, (j < b ∨ b + ρ.vars zj ≤ j) →
      (ρ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0)
  let V : Env → Nat := fun ρ => N - ρ.vars zj
  have hdef : ∀ ρ, I ρ → ∃ v, (Cond.lt (.var zj) (.var zcnt)).evalB B ρ = some v := by
    intro ρ h
    exact evalB_condLt_vars (by have := h.1; omega) (by rw [h.2.1]; exact hNB)
  have hstep : ∀ ρ, I ρ → (Cond.lt (.var zj) (.var zcnt)).evalB B ρ = some true →
      ∃ τ, Run B zbody ρ τ 16 ∧ I τ ∧ V τ < V ρ := by
    intro ρ h hc
    obtain ⟨hj,hcnt,hbase,hlen,harr,hin,hout⟩ := h
    have htest := evalB_condLt (evalB_var (by omega : ρ.vars zj < B))
      (evalB_var (by rw [hcnt]; exact hNB : ρ.vars zcnt < B))
    rw [hc,hcnt] at htest
    have hi : ρ.vars zj < N := by simpa using htest.symm
    obtain ⟨j,hjeq⟩ : ∃ j, ρ.vars zj = j := ⟨_,rfl⟩
    rw [hjeq] at hi hj
    have haddr : (Expr.bin .add (.var zbase) (.var zj)).evalB B ρ = some (b + j) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=ρ) (x:=zbase) (B:=B) (by rw [hbase]; omega))
        (evalB_var (σ:=ρ) (x:=zj) (B:=B) (by rw [hjeq]; omega))
        (by simp only [Bop.apply, hbase, hjeq]; omega)
      simpa [Bop.apply, hbase, hjeq] using this
    have hidx : b + j < (ρ.arrs canonical.mem).length := by rw [hlen]; omega
    let ρ1 := ρ.setArr canonical.mem (b + j) 0
    have hr1 : Run B (.store canonical.mem (.bin .add (.var zbase) (.var zj)) (.lit 0)) ρ ρ1 10 :=
      (Run.store haddr (evalB_lit (σ:=ρ) (B:=B) (n:=0) (by omega)) hidx).mono (by simp)
    have hinc : (Expr.bin .add (.var zj) (.lit 1)).evalB B ρ1 = some (j + 1) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=ρ1) (x:=zj) (B:=B) (by simp [ρ1, hjeq]; omega))
        (evalB_lit (σ:=ρ1) (B:=B) (n:=1) hB1) (by simp [Bop.apply, ρ1, hjeq]; omega)
      simpa [Bop.apply, ρ1, hjeq] using this
    refine ⟨ρ1.setVar zj (j+1), (hr1.seq (Run.assign (x:=zj) hinc)).mono (by simp), ?_, ?_⟩
    · refine ⟨by simp; omega, (vsn (by decide)).trans hcnt, (vsn (by decide)).trans hbase,
        by simp [ρ1, hlen], ?_, ?_, ?_⟩
      · intro a ha; simp [ρ1, ha, harr a ha]
      · intro k hk
        simp only [vars_setVar, ↓reduceIte] at hk
        simp only [ρ1, arrs_setVar, arrs_setArr, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj; exact Mathproof.Problem18PairBoundaryCopy20261004.getD_set_self hidx
        · rw [Mathproof.Problem18PairBoundaryCopy20261004.getD_set_ne (by omega)]
          exact hin k (by rw [hjeq]; omega)
      · intro i hi'
        simp only [vars_setVar, ↓reduceIte] at hi'
        simp only [ρ1, arrs_setVar, arrs_setArr, ↓reduceIte]
        rw [Mathproof.Problem18PairBoundaryCopy20261004.getD_set_ne (by omega)]
        exact hout i (by rw [hjeq]; omega)
    · show N - (ρ1.setVar zj (j+1)).vars zj < N - ρ.vars zj
      simp; omega
  have hI : I (σ.setVar zj 0) := by
    refine ⟨by simp, (vsn (by decide)).trans hN, (vsn (by decide)).trans hb,
      rfl, fun _ _ => rfl, by simp, fun _ _ => rfl⟩
  obtain ⟨τ, hr, hτ, hfalse⟩ := Run.while_count I V 16 hdef hstep hI
  obtain ⟨hj, hcnt, -, hlen, harr, hin, hout⟩ := hτ
  have ht := evalB_condLt (evalB_var (by omega : τ.vars zj < B))
    (evalB_var (by rw [hcnt]; exact hNB : τ.vars zcnt < B))
  rw [hfalse, hcnt] at ht
  have hjN : τ.vars zj = N := by
    have hh : ¬ τ.vars zj < N := by simpa using ht.symm
    omega
  have hrun : Run B zfill σ τ (20*N+6) := by
    have hh := (Run.assign (σ:=σ) (x:=zj) (evalB_lit (by omega : 0 < B))).seq hr
    apply hh.mono
    simp [V, Cond.size, Expr.size]
    omega
  refine ⟨τ, hrun, fun k hk => hin k (by omega), fun j hj' => hout j (by omega), hlen, harr, ?_, ?_, ?_⟩
  · intro x hx
    apply (run_frame hrun).1 x
    simp [zfill, zbody, scalarWrites, hx]
  · exact (run_frame hrun).2.2.2.1 (by simp [zfill, zbody, noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [zfill, zbody, Com.NoWrite])

end Mathproof.Problem18PairBoundaryModeC2Zero20261004
end

-- Module 1643/1686: Mathproof.Meta.Problem18PairBoundaryModeC2SpanMath20261004
section
/-!
# Pair boundary modes, characteristic two: the span test decides `Mem`

The span program tests whether its target row lies in the span of its stored
rows. With the all-ones target and the rows of `Xᵀ`, this is exactly
`Mem X = ∃ z, X z = 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryModeC2SpanMath20261004

open Matrix
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPReduce20261001 Problem18Elimination20260929

variable {K : Type} [Field K]

theorem span_cols_iff {d n : Nat} (X : Matrix (Fin d) (Fin n) K) (L : List (Fin d → K))
    (hL : ∀ v, v ∈ L ↔ ∃ u : Fin n, v = fun i => X i u) :
    (fun _ => (1:K)) ∈ rowSpan (K := K) L ↔ ∃ z, X *ᵥ z = fun _ => (1:K) := by
  have hset : {v | v ∈ L} = Set.range (fun (u : Fin n) (i : Fin d) => X i u) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_range, hL]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
  unfold rowSpan
  rw [hset, Submodule.mem_span_range_iff_exists_fun]
  have hsum : ∀ c : Fin n → K, (∑ u, c u • fun i => X i u) = X *ᵥ c := by
    intro c
    funext i
    simp [Finset.sum_apply, mulVec, dotProduct, mul_comm]
  simp only [hsum]

theorem restRows_mem {d n : Nat} (g : Nat → K) (X : Matrix (Fin d) (Fin n) K)
    (hg : ∀ t (ht : t < n) (i : Fin d), g (rowStart d t + i.val) = X i ⟨t, ht⟩)
    (v : Fin d → K) :
    v ∈ restRows g d n 0 ↔ ∃ u : Fin n, v = fun i => X i u := by
  unfold restRows
  simp only [List.mem_map, List.mem_range, Nat.sub_zero, Nat.zero_add]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    funext i
    unfold rowVec
    exact hg t ht i
  · rintro ⟨u, rfl⟩
    refine ⟨u.val, u.isLt, ?_⟩
    funext i
    unfold rowVec
    exact hg u.val u.isLt i

end Mathproof.Problem18PairBoundaryModeC2SpanMath20261004
end

-- Module 1644/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Span20261004
section
/-!
# Pair boundary modes, characteristic two: the span call

Viewed with the private span bank as `P18.mem` and the matrix bank as
`spanMem`, `spanInner` zeroes slot 0, copies the all-ones row and the rows of
`Xᵀ` into the span slots and runs the P33 span-membership program. Its flag is
`0` exactly when `1 ∈ colspace X`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeC2Span20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Zero20261004

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

def q : RNames := ⟨"P18.pairBoundary.mode.span.WS","P18.pairBoundary.mode.span.N",
  "P18.pairBoundary.mode.span.c","P18.pairBoundary.mode.span.n",
  "P18.pairBoundary.mode.span.u","P18.pairBoundary.mode.span.w",
  "P18.pairBoundary.mode.span.j","P18.pairBoundary.mode.span.i",
  "P18.pairBoundary.mode.span.pv","P18.pairBoundary.mode.span.f"⟩
def zR : String := "P18.pairBoundary.mode.span.z"
def kR : String := "P18.pairBoundary.mode.span.k"

theorem q_valid : q.Valid canonical := by constructor <;> decide

def cpIdx : String := "P18.pairBoundary.mode.cp.idx"
def cpCnt : String := "P18.pairBoundary.mode.cp.cnt"
def cpSb : String := "P18.pairBoundary.mode.cp.sb"
def cpDb : String := "P18.pairBoundary.mode.cp.db"

def wsSz : Sz := Sz.ve +ₛ Cₛ 1
def dataSz : Sz := Sz.ve *ₛ (Sz.vd +ₛ Sz.vn *ₛ Sz.vd)
def dstSz : Sz := (Sz.ve +ₛ Cₛ 1) +ₛ Sz.ve *ₛ Cₛ 5

def z5 : Sz := Sz.ve *ₛ Cₛ 5
def zArgs : List (String × Sz) := [(zbase, wsSz), (zcnt, z5)]
def cArgs : List (String × Sz) := [(cpCnt, dataSz), (cpSb, atW oOne), (cpDb, dstSz)]
def qArgs : List (String × Sz) := [(q.WS, wsSz), (q.N, Sz.vd), (q.n, Sz.vd), (q.c, Sz.vn)]

noncomputable def spanInner : Com :=
  .seq (asg zArgs) <| .seq zfill <| .seq (asg cArgs) <|
  .seq (Mathproof.Problem18PairBoundaryCopy20261004.segCopy spanMem canonical.mem
      cpIdx cpCnt cpSb cpDb) <|
  .seq (asg qArgs) (Problem18IMPSpanMembership20261001.program q zR kR)

/-- Slot count of the span workspace. -/
def spanSlots (n d : Nat) : Nat := 5 + d + n*d

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Word bounds for the span call. -/
structure SpanWords (B n d e sb : Nat) : Prop where
  ws : Sz.majorant wsSz n d e sb < B
  ve : Sz.majorant z5 n d e sb < B
  data : Sz.majorant dataSz n d e sb < B
  one : Sz.majorant (atW oOne) n d e sb < B
  dst : Sz.majorant dstSz n d e sb < B
  vd : Sz.majorant Sz.vd n d e sb < B
  vn : Sz.majorant Sz.vn n d e sb < B
  sn : spanSlots n d < B
  top : sb + e*(d + n*d) + (e+1+e*5) + e*(d+n*d) < B

noncomputable def spanCost (F : FieldPresentation K) (n d : Nat) : Nat :=
  asgCost zArgs + ((20*(F.e*5)+6) + (asgCost cArgs + ((20*(F.e*(d+n*d))+6) +
    (asgCost qArgs + (reduceCost (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F) q d d n +
      Problem18ClaudeIMPZero20261001.zeroCost (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F) d)))))

/-- The span call in the span-bank view. -/
theorem spanInner_run [DecidableEq K] {B n d sb : Nat} (ν : Env) (MX : Matrix (Fin d) (Fin n) K)
    (hb : Base F canonical B ν)
    (hn : ν.vars nR = n) (hd : ν.vars dR = d) (he : ν.vars eR = F.e) (hsb : ν.vars sbR = sb)
    (hmod0 : ν.vars canonical.modBase = 0)
    (hlen : F.e + 1 + F.e*spanSlots n d ≤ (ν.arrs canonical.mem).length)
    (hW : SpanWords B n d F.e sb)
    (hMlen : sb + F.e*(d + n*d) ≤ (ν.arrs spanMem).length)
    (hMcan : ∀ k < F.e*(d+n*d), (ν.arrs spanMem).getD (sb+k) 0 < F.p)
    (hone : ∀ t < d, decode F (fun i => (ν.arrs spanMem).getD (sb + F.e*t + i.val) 0) = 1)
    (hxt : ∀ u (hu : u < n) (t : Fin d),
      decode F (fun i => (ν.arrs spanMem).getD (sb + F.e*(d + u*d + t.val) + i.val) 0) =
        MX t ⟨u, hu⟩) :
    ∃ τ, Run B spanInner ν τ (spanCost F n d) ∧ τ.vars zR ≤ 1 ∧
      (τ.vars zR = 0 ↔ Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.Mem MX) ∧
      Slots F canonical q.WS (spanSlots n d) B τ ∧ τ.vars q.WS = F.e + 1 ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = ν.arrs a) ∧
      τ.inp = ν.inp ∧ τ.out = ν.out := by
  have hE := F.degree_pos
  have hpB : F.p < B := by have := hb.arithmetic_word; nlinarith
  have hB1 : 1 < B := by have := F.prime.two_le; omega
  have hSn : 1 ≤ spanSlots n d := by unfold spanSlots; omega
  have hlenE : F.e*spanSlots n d = F.e*5 + F.e*(d+n*d) := by unfold spanSlots; ring
  have hEle : F.e ≤ F.e*spanSlots n d := Nat.le_mul_of_pos_right _ (by omega)
  have htop := hW.top
  -- 1. zero slot 0
  obtain ⟨ν1, r1, vals1, rest1, arr1, i1, o1⟩ := asg_run zArgs ν hn hd he hsb
    (by intro p hp; simp only [zArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl <;> (dsimp only; decide))
    (by simp only [zArgs, List.map_cons, List.map_nil]; decide)
    (by intro x hx; simp only [zArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl; exact hW.ws; exact hW.ve)
  have hzb : ν1.vars zbase = F.e + 1 := vals1 (zbase, wsSz) (by simp [zArgs])
  have hzc : ν1.vars zcnt = F.e*5 := vals1 (zcnt, z5) (by simp [zArgs])
  obtain ⟨ν2, r2, z2, f2, l2, a2, v2, i2, o2⟩ := zfill_run (N := F.e*5) (b := F.e+1) ν1 hB1 hzc hzb
    (by omega) (by omega) (by rw [arr1]; omega)
  have rv2 : ∀ x, x ∉ zArgs.map Prod.fst → x ≠ zj → ν2.vars x = ν.vars x :=
    fun x h1 h2 => (v2 x h2).trans (rest1 x h1)
  have hz12 : ∀ x ∈ [nR, dR, eR, sbR, canonical.e, canonical.p, canonical.modBase, canonical.exp],
      x ∉ zArgs.map Prod.fst ∧ x ≠ zj := by
    simp only [zArgs, List.map_cons, List.map_nil]; decide
  -- 2. copy the data rows
  obtain ⟨ν3, r3, vals3, rest3, arr3, i3, o3⟩ := asg_run cArgs ν2
    ((rv2 _ (hz12 _ (by simp)).1 (hz12 _ (by simp)).2).trans hn)
    ((rv2 _ (hz12 _ (by simp)).1 (hz12 _ (by simp)).2).trans hd)
    ((rv2 _ (hz12 _ (by simp)).1 (hz12 _ (by simp)).2).trans he)
    ((rv2 _ (hz12 _ (by simp)).1 (hz12 _ (by simp)).2).trans hsb)
    (by intro p hp; simp only [cArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl <;> (dsimp only; decide))
    (by simp only [cArgs, List.map_cons, List.map_nil]; decide)
    (by intro x hx; simp only [cArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl; exact hW.data; exact hW.one; exact hW.dst)
  have hcc : ν3.vars cpCnt = F.e*(d+n*d) := vals3 (cpCnt, dataSz) (by simp [cArgs])
  have hcs : ν3.vars cpSb = sb + F.e*0 := vals3 (cpSb, atW oOne) (by simp [cArgs])
  have hcd : ν3.vars cpDb = F.e+1+F.e*5 := vals3 (cpDb, dstSz) (by simp [cArgs])
  have hM3 : ν3.arrs spanMem = ν.arrs spanMem := by
    rw [arr3, a2 _ (by decide), arr1]
  have hP3len : (ν3.arrs canonical.mem).length = (ν.arrs canonical.mem).length := by
    rw [arr3, l2, arr1]
  obtain ⟨ν4, r4, c4, f4, a4, l4, v4, i4, o4⟩ :=
    Mathproof.Problem18PairBoundaryCopy20261004.segCopy_run (src := spanMem) (dst := canonical.mem)
      (idx := cpIdx) (cnt := cpCnt) (sb := cpSb) (db := cpDb) (by decide) (by decide) (by decide)
      (by decide) (n := F.e*(d+n*d)) (sourceBase := sb + F.e*0) (targetBase := F.e+1+F.e*5) ν3
      (show F.e*(d+n*d) < B by omega) hcc hcs hcd
      (show sb + F.e*0 + F.e*(d+n*d) < B by simp only [Nat.mul_zero, Nat.add_zero]; omega)
      (show F.e+1+F.e*5 + F.e*(d+n*d) < B by omega)
      (by rw [hM3]; simpa using hMlen)
      (by rw [hP3len]; omega)
      (by intro k hk; rw [hM3]; have := hMcan k hk; simp only [Nat.mul_zero, Nat.add_zero]; omega)
  -- registers so far
  have hregs4 : ∀ x ∈ [nR, dR, eR, sbR, canonical.e, canonical.p, canonical.modBase, canonical.exp],
      ν4.vars x = ν.vars x := by
    intro x hx
    have h1 : x ≠ cpIdx := by revert x; decide
    have h2 : x ∉ cArgs.map Prod.fst := by revert x; simp only [cArgs, List.map_cons, List.map_nil]; decide
    rw [v4 x h1, rest3 x h2]
    exact rv2 x (hz12 x hx).1 (hz12 x hx).2
  -- 3. span registers
  obtain ⟨ν5, r5, vals5, rest5, arr5, i5, o5⟩ := asg_run qArgs ν4
    ((hregs4 _ (by simp)).trans hn) ((hregs4 _ (by simp)).trans hd)
    ((hregs4 _ (by simp)).trans he) ((hregs4 _ (by simp)).trans hsb)
    (by intro p hp; simp only [qArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl <;> (dsimp only; decide))
    (by simp only [qArgs, List.map_cons, List.map_nil]; decide)
    (by intro x hx; simp only [qArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl; exact hW.ws; exact hW.vd; exact hW.vd; exact hW.vn)
  have hWS : ν5.vars q.WS = F.e + 1 := vals5 (q.WS, wsSz) (by simp [qArgs])
  have hqN : ν5.vars q.N = d := vals5 (q.N, Sz.vd) (by simp [qArgs])
  have hqn : ν5.vars q.n = d := vals5 (q.n, Sz.vd) (by simp [qArgs])
  have hqc : ν5.vars q.c = n := vals5 (q.c, Sz.vn) (by simp [qArgs])
  have hregs5 : ∀ x ∈ [nR, dR, eR, sbR, canonical.e, canonical.p, canonical.modBase, canonical.exp],
      ν5.vars x = ν.vars x := by
    intro x hx
    have h2 : x ∉ qArgs.map Prod.fst := by revert x; simp only [qArgs, List.map_cons, List.map_nil]; decide
    rw [rest5 x h2]; exact hregs4 x hx
  -- the memory of the span bank
  have hP5 : ν5.arrs canonical.mem = ν4.arrs canonical.mem := by rw [arr5]
  have hlen5 : (ν5.arrs canonical.mem).length = (ν.arrs canonical.mem).length := by
    rw [hP5, l4, hP3len]
  have hscr5 : ν5.arrs canonical.scratch = ν.arrs canonical.scratch := by
    rw [arr5, a4 _ (by decide), arr3, a2 _ (by decide), arr1]
  have hM5 : ν5.arrs spanMem = ν.arrs spanMem := by
    rw [arr5, a4 _ (by decide), hM3]
  have hP2 : ν3.arrs canonical.mem = ν2.arrs canonical.mem := by rw [arr3]
  have wlow : ∀ j < F.e + 1, (ν5.arrs canonical.mem).getD j 0 = (ν.arrs canonical.mem).getD j 0 := by
    intro j hj
    rw [hP5, f4 j (Or.inl (by omega)), hP2, f2 j (Or.inl (by omega)), arr1]
  have wzero : ∀ k < F.e*5, (ν5.arrs canonical.mem).getD (F.e+1+k) 0 = 0 := by
    intro k hk
    rw [hP5, f4 _ (Or.inl (by omega)), hP2, z2 k hk]
  have wdata : ∀ k < F.e*(d+n*d), (ν5.arrs canonical.mem).getD (F.e+1+F.e*5+k) 0 =
      (ν.arrs spanMem).getD (sb+k) 0 := by
    intro k hk
    rw [hP5, c4 k hk, hM3]; simp
  have hbase : Base F canonical B ν5 := by
    refine ⟨hb.names, ?_, ?_, hb.arithmetic_word, hb.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_, hb.priv⟩
    · rw [hregs5 _ (by simp)]; exact hb.degree
    · rw [hregs5 _ (by simp)]; exact hb.prime
    · rw [hlen5]; exact hb.memory_word
    · rw [hscr5]; exact hb.scratch_word
    · rw [hscr5]; exact hb.scratch_fit
    · rw [hregs5 _ (by simp), hlen5]; exact hb.modulus_fit
    · intro i
      rw [hregs5 canonical.modBase (by simp), hmod0, wlow _ (by omega)]
      have := hb.modulus_value i
      rwa [hmod0] at this
    · rw [hregs5 _ (by simp)]; exact hb.exp_word
  have hslots5 : Slots F canonical q.WS (spanSlots n d) B ν5 := by
    refine ⟨hbase, by decide, ?_, ?_, ?_, hW.sn⟩
    · rw [hWS, hlen5]
      have : spanSlots n d * F.e = F.e*spanSlots n d := Nat.mul_comm _ _
      omega
    · left; rw [hregs5 _ (by simp), hmod0, hWS]; omega
    · intro s hs i
      unfold slice
      rw [hWS]
      by_cases h5 : s < 5
      · rw [show F.e+1+s*F.e+i.val = F.e+1+(s*F.e+i.val) by ring, wzero _ (by
          have := i.isLt; have : s*F.e + F.e ≤ 5*F.e := by nlinarith
          omega)]
        exact F.prime.pos
      · obtain ⟨t, rfl⟩ : ∃ t, s = 5 + t := ⟨s - 5, by omega⟩
        have ht : t < d + n*d := by unfold spanSlots at hs; omega
        have hk : F.e*t + i.val < F.e*(d+n*d) := by
          have := i.isLt; have : F.e*t + F.e ≤ F.e*(d+n*d) := by nlinarith
          omega
        rw [show F.e+1+(5+t)*F.e+i.val = F.e+1+F.e*5+(F.e*t+i.val) by ring, wdata _ hk]
        exact hMcan _ hk
  have hz0 : val F canonical q.WS ν5 0 = 0 := by
    unfold val slice
    rw [hWS]
    have : (fun i : Fin F.e => (ν5.arrs canonical.mem).getD (F.e + 1 + 0*F.e + i.val) 0) =
        fun _ => 0 := by
      funext i; rw [show F.e+1+0*F.e+i.val = F.e+1+i.val by ring]; exact wzero _ (by omega)
    rw [this]; exact decode_zero_digits F
  -- 4. the span program
  obtain ⟨τ, r6, hτS, hzle, hzero, harr6, i6, o6⟩ :=
    Problem18IMPSpanMembership20261001.program_run F q q_valid zR kR (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hslots5 hqN hqn hqc
      (by unfold rowStart spanSlots; omega) hz0 (by have := (Sz.value_lt _ _ _ _ _).trans hW.vn; simpa [Sz.value] using this)
  have hval : ∀ s, 5 ≤ s → s < spanSlots n d → val F canonical q.WS ν5 s =
      decode F (fun i => (ν.arrs spanMem).getD (sb + F.e*(s-5) + i.val) 0) := by
    intro s h1 h2
    unfold val slice
    rw [hWS]
    congr 1; funext i
    obtain ⟨t, rfl⟩ : ∃ t, s = 5 + t := ⟨s - 5, by omega⟩
    have hk : F.e*t + i.val < F.e*(d+n*d) := by
      have := i.isLt; have : F.e*t + F.e ≤ F.e*(d+n*d) := by
        unfold spanSlots at h2; nlinarith
      omega
    rw [show F.e+1+(5+t)*F.e+i.val = F.e+1+F.e*5+(F.e*t+i.val) by ring, wdata _ hk,
      show 5 + t - 5 = t by omega]
    congr 1; ring
  have hrow : rowVec (val F canonical q.WS ν5) 5 d = fun _ => (1:K) := by
    funext t
    unfold rowVec
    rw [hval _ (by omega) (by unfold spanSlots; have := t.isLt; omega)]
    simpa using hone t.val t.isLt
  have hrest : ∀ v, v ∈ restRows (val F canonical q.WS ν5) d n 0 ↔ ∃ u : Fin n, v = fun i => MX i u := by
    apply Mathproof.Problem18PairBoundaryModeC2SpanMath20261004.restRows_mem
    intro t ht i
    unfold rowStart
    rw [hval _ (by omega) (by
      unfold spanSlots; have := i.isLt
      have : t*d + d ≤ n*d := by nlinarith
      omega)]
    rw [← hxt t ht i, show 5 + d + t*d + i.val - 5 = d + t*d + i.val by omega]
  have hmem := Mathproof.Problem18PairBoundaryModeC2SpanMath20261004.span_cols_iff MX _ hrest
  have hfr6 := run_frame r6
  have hall := ((r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))))
  refine ⟨τ, hall, hzle, ?_, hτS, ?_, ?_, ?_, ?_⟩
  · rw [hzero, hrow]; exact hmem
  · rw [hfr6.1 _ (by unfold Problem18IMPSpanMembership20261001.program; decide)]; exact hWS
  · intro a h1 h2
    rw [harr6 a h1 h2, arr5, a4 a h1, arr3, a2 a h1, arr1]
  · rw [i6, i5, i4, i3, i2, i1]
  · rw [o6, o5, o4, o3, o2, o1]

end Mathproof.Problem18PairBoundaryModeC2Span20261004
end

-- Module 1645/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Glue20261004
section
/-!
# Pair boundary modes, characteristic two: glue

Word comparison of canonical matrices, the span call seen from the matrix bank,
and register frames of renamed commands.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeC2Glue20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003 (renameCom renameEnv rename_run
  renameEnv_symm)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Span20261004

theorem scalarWrites_rename (ρ : String ≃ String) : ∀ c : Com,
    scalarWrites (renameCom ρ c) = scalarWrites c
  | .skip => rfl
  | .assign _ _ => rfl
  | .store _ _ _ => rfl
  | .seq c d => by simp [renameCom, scalarWrites, scalarWrites_rename ρ c, scalarWrites_rename ρ d]
  | .ite _ c d => by simp [renameCom, scalarWrites, scalarWrites_rename ρ c, scalarWrites_rename ρ d]
  | .while _ c => by simp [renameCom, scalarWrites, scalarWrites_rename ρ c]
  | .read _ => rfl
  | .write _ => rfl

theorem noRead_rename (ρ : String ≃ String) : ∀ c : Com, noRead (renameCom ρ c) ↔ noRead c
  | .skip => Iff.rfl
  | .assign _ _ => Iff.rfl
  | .store _ _ _ => Iff.rfl
  | .seq c d => by simp [renameCom, noRead, noRead_rename ρ c, noRead_rename ρ d]
  | .ite _ c d => by simp [renameCom, noRead, noRead_rename ρ c, noRead_rename ρ d]
  | .while _ c => by simp [renameCom, noRead, noRead_rename ρ c]
  | .read _ => Iff.rfl
  | .write _ => Iff.rfl

theorem noWrite_rename (ρ : String ≃ String) : ∀ c : Com, (renameCom ρ c).NoWrite ↔ c.NoWrite
  | .skip => Iff.rfl
  | .assign _ _ => Iff.rfl
  | .store _ _ _ => Iff.rfl
  | .seq c d => by simp [renameCom, Com.NoWrite, noWrite_rename ρ c, noWrite_rename ρ d]
  | .ite _ c d => by simp [renameCom, Com.NoWrite, noWrite_rename ρ c, noWrite_rename ρ d]
  | .while _ c => by simp [renameCom, Com.NoWrite, noWrite_rename ρ c]
  | .read _ => Iff.rfl
  | .write _ => Iff.rfl

theorem swap_involutive (a b : String) (σ : Env) :
    renameEnv (Equiv.swap a b) (renameEnv (Equiv.swap a b) σ) = σ := by
  have := renameEnv_symm (Equiv.swap a b) σ
  rwa [Equiv.symm_swap] at this

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Equality of two canonical matrices is equality of their words. -/
theorem matrix_eq_iff_words {B : Nat} {σ : Env} (hv : ValidMemory F B σ) {b1 b2 m c : Nat}
    (h1 : b1 + F.e*(m*c) ≤ (σ.arrs canonical.mem).length)
    (h2 : b2 + F.e*(m*c) ≤ (σ.arrs canonical.mem).length) :
    Problem18IMPMatrixMemory20261001.matrix F σ b1 m c =
        Problem18IMPMatrixMemory20261001.matrix F σ b2 m c ↔
      ∀ k < F.e*(m*c), (σ.arrs canonical.mem).getD (b1+k) 0 = (σ.arrs canonical.mem).getD (b2+k) 0 := by
  have hE := F.degree_pos
  have entry : ∀ (i : Fin m) (j : Fin c) (t : Fin F.e) (b : Nat),
      b + F.e*(m*c) ≤ (σ.arrs canonical.mem).length →
      Problem18IMPMatrixMemory20261001.address F b c i.val j.val + t.val < (σ.arrs canonical.mem).length := by
    intro i j t b hb
    unfold Problem18IMPMatrixMemory20261001.address
    have h := Problem18IMPMatrixMemory20261001.index_lt i j
    have : F.e*(i.val*c+j.val) + F.e ≤ F.e*(m*c) := by nlinarith
    have := t.isLt
    omega
  constructor
  · intro h k hk
    have hq : k / F.e < m*c := by rw [Nat.div_lt_iff_lt_mul hE]; rw [Nat.mul_comm]; exact hk
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hq
      · exact h0
    let i : Fin m := ⟨k / F.e / c, by rw [Nat.div_lt_iff_lt_mul hc]; exact hq⟩
    let j : Fin c := ⟨k / F.e % c, Nat.mod_lt _ hc⟩
    let t : Fin F.e := ⟨k % F.e, Nat.mod_lt _ hE⟩
    have hk' : k = F.e*(i.val*c+j.val) + t.val := by
      simp only [i, j, t]
      have h1 := Nat.div_add_mod k F.e
      have h2 := Nat.div_add_mod (k / F.e) c
      conv_lhs => rw [← h1, ← h2]
      ring
    have he := congrFun (congrFun h i) j
    unfold Problem18IMPMatrixMemory20261001.matrix slice at he
    rw [decode_injective F (fun s => hv.coefficients _ (entry i j s b1 h1))
      (fun s => hv.coefficients _ (entry i j s b2 h2))] at he
    have := congrFun he t
    unfold Problem18IMPMatrixMemory20261001.address at this
    rw [hk']
    simpa [Nat.add_assoc] using this
  · intro h
    funext i j
    unfold Problem18IMPMatrixMemory20261001.matrix
    congr 1
    funext t
    unfold slice Problem18IMPMatrixMemory20261001.address
    have h' := h (F.e*(i.val*c+j.val) + t.val) (by
      have := entry i j t 0 (by omega)
      unfold Problem18IMPMatrixMemory20261001.address at this
      have hh := Problem18IMPMatrixMemory20261001.index_lt i j
      have : F.e*(i.val*c+j.val) + F.e ≤ F.e*(m*c) := by nlinarith
      have := t.isLt
      omega)
    simpa [Nat.add_assoc] using h'

/-! ## The span call seen from the matrix bank -/

def spanSwap : String ≃ String := Equiv.swap canonical.mem spanMem

noncomputable def spanBlock : Com := renameCom spanSwap spanInner

theorem spanInner_safe : ∀ x ∈ [nR, dR, eR, sbR, canonical.e, canonical.p, canonical.modBase,
    canonical.exp], x ∉ scalarWrites spanInner := by
  unfold spanInner asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites,
    zArgs, cArgs, qArgs, Mathproof.Problem18PairBoundaryModeC2Zero20261004.zfill,
    Mathproof.Problem18PairBoundaryModeC2Zero20261004.zbody,
    Mathproof.Problem18PairBoundaryCopy20261004.segCopy,
    Mathproof.Problem18PairBoundaryCopy20261004.segBody,
    Problem18IMPSpanMembership20261001.program]
  decide

theorem spanBlock_run [DecidableEq K] {B n d sb : Nat} (ρ : Env) (MX : Matrix (Fin d) (Fin n) K)
    (hv : ValidMemory F B ρ)
    (hscr : 16*(F.e+1) ≤ (ρ.arrs canonical.scratch).length)
    (hexp : ρ.vars canonical.exp < B)
    (hn : ρ.vars nR = n) (hd : ρ.vars dR = d) (he : ρ.vars eR = F.e) (hsb : ρ.vars sbR = sb)
    (hmod0 : ρ.vars canonical.modBase = 0)
    (hPlen : F.e + 1 + F.e*spanSlots n d ≤ (ρ.arrs spanMem).length)
    (hPB : (ρ.arrs spanMem).length < B)
    (hPmod : ∀ i (hi : i < F.e), (ρ.arrs spanMem).getD i 0 = (F.modulus ⟨i, hi⟩).val)
    (hW : SpanWords B n d F.e sb)
    (hMlen : sb + F.e*(d + n*d) ≤ (ρ.arrs canonical.mem).length)
    (hone : Problem18IMPMatrixMemory20261001.matrix F ρ (sb + F.e*0) 1 d = fun _ _ => 1)
    (hxt : Problem18IMPMatrixMemory20261001.matrix F ρ (sb + F.e*xtN n d) n d = MX.transpose) :
    ∃ τ, Run B spanBlock ρ τ (spanCost F n d) ∧ τ.vars zR ≤ 1 ∧
      (τ.vars zR = 0 ↔ Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.Mem MX) ∧
      τ.arrs canonical.mem = ρ.arrs canonical.mem ∧
      (∀ a, a ≠ spanMem → a ≠ canonical.scratch → τ.arrs a = ρ.arrs a) ∧
      (∀ i (hi : i < F.e), (τ.arrs spanMem).getD i 0 = (F.modulus ⟨i, hi⟩).val) ∧
      (τ.arrs spanMem).length = (ρ.arrs spanMem).length ∧
      (τ.arrs canonical.scratch).length = (ρ.arrs canonical.scratch).length ∧
      (∀ x, x ∉ scalarWrites spanInner → τ.vars x = ρ.vars x) ∧
      τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  let ν := renameEnv spanSwap ρ
  have hνmem : ν.arrs canonical.mem = ρ.arrs spanMem := by
    show ρ.arrs (spanSwap.symm canonical.mem) = _
    simp [spanSwap]
  have hνspan : ν.arrs spanMem = ρ.arrs canonical.mem := by
    show ρ.arrs (spanSwap.symm spanMem) = _
    simp [spanSwap]
  have hνscr : ν.arrs canonical.scratch = ρ.arrs canonical.scratch := by
    show ρ.arrs (spanSwap.symm canonical.scratch) = _
    simp [spanSwap, Equiv.swap_apply_of_ne_of_ne (show canonical.scratch ≠ canonical.mem by decide)
      (show canonical.scratch ≠ spanMem by decide)]
  have hb : Base F canonical B ν := by
    refine ⟨canonical_valid, hv.degree, hv.prime, hv.arithmetic_word, hv.inverse_word, ?_, ?_, ?_, ?_,
      ?_, hexp, by decide⟩
    · rw [hνmem]; exact hPB
    · rw [hνscr]; exact hv.scratch_word
    · rw [hνscr]; exact hscr
    · show ρ.vars canonical.modBase + F.e + 1 ≤ _
      rw [hνmem, hmod0]; omega
    · intro i
      show (ν.arrs canonical.mem).getD (ρ.vars canonical.modBase + i.val) 0 = _
      rw [hνmem, hmod0, Nat.zero_add]; exact hPmod i.val i.isLt
  have hMcan : ∀ k < F.e*(d+n*d), (ν.arrs spanMem).getD (sb+k) 0 < F.p := by
    intro k hk; rw [hνspan]
    exact hv.coefficients _ (lt_of_lt_of_le (Nat.add_lt_add_left hk sb) hMlen)
  have hone' : ∀ t < d, decode F (fun i => (ν.arrs spanMem).getD (sb + F.e*t + i.val) 0) = 1 := by
    intro t ht
    have := congrFun (congrFun hone ⟨0, by omega⟩) ⟨t, ht⟩
    unfold Problem18IMPMatrixMemory20261001.matrix slice Problem18IMPMatrixMemory20261001.address at this
    rw [hνspan]
    simpa using this
  have hxt' : ∀ u (hu : u < n) (t : Fin d),
      decode F (fun i => (ν.arrs spanMem).getD (sb + F.e*(d + u*d + t.val) + i.val) 0) =
        MX t ⟨u, hu⟩ := by
    intro u hu t
    have := congrFun (congrFun hxt ⟨u, hu⟩) t
    unfold Problem18IMPMatrixMemory20261001.matrix slice Problem18IMPMatrixMemory20261001.address at this
    rw [hνspan]
    simp only [Matrix.transpose_apply] at this
    rw [← this]
    congr 1; funext i; congr 1; unfold xtN; ring
  obtain ⟨τv, r, hz, hzero, hS, hws, harr, hi, ho⟩ :=
    spanInner_run F ν MX hb hn hd he hsb hmod0 (by rw [hνmem]; exact hPlen) hW
      (by rw [hνspan]; exact hMlen) hMcan hone' hxt'
  have hfr := run_frame r
  let τ := renameEnv spanSwap τv
  have hrun : Run B spanBlock ρ τ (spanCost F n d) := by
    have := rename_run spanSwap r
    have h2 : renameEnv spanSwap ν = ρ := swap_involutive _ _ ρ
    rwa [h2] at this
  have hτmem : τ.arrs canonical.mem = τv.arrs spanMem := by
    show τv.arrs (spanSwap.symm canonical.mem) = _; simp [spanSwap]
  have hτspan : τ.arrs spanMem = τv.arrs canonical.mem := by
    show τv.arrs (spanSwap.symm spanMem) = _; simp [spanSwap]
  have hmodτ : τv.vars canonical.modBase = 0 := by
    rw [hfr.1 _ (spanInner_safe _ (by simp))]; exact hmod0
  refine ⟨τ, hrun, hz, hzero, ?_, ?_, ?_, ?_, ?_, hfr.1, hi, ho⟩
  · rw [hτmem, harr _ (by decide) (by decide)]; exact hνspan
  · intro a h1 h2
    by_cases hm : a = canonical.mem
    · subst hm; rw [hτmem, harr _ (by decide) (by decide)]; exact hνspan
    · show τv.arrs (spanSwap.symm a) = ρ.arrs a
      have : spanSwap.symm a = a := by
        simp [spanSwap, Equiv.swap_apply_of_ne_of_ne hm h1]
      rw [this, harr a hm h2]
      show ρ.arrs (spanSwap.symm a) = ρ.arrs a
      rw [this]
  · intro i hi'
    rw [hτspan]
    have := hS.base.modulus_value ⟨i, hi'⟩
    rwa [hmodτ, Nat.zero_add] at this
  · rw [hτspan, hfr.2.2.1, hνmem]
  · show (τv.arrs (spanSwap.symm canonical.scratch)).length = _
    have : spanSwap.symm canonical.scratch = canonical.scratch := by
      simp [spanSwap, Equiv.swap_apply_of_ne_of_ne (show canonical.scratch ≠ canonical.mem by decide)
        (show canonical.scratch ≠ spanMem by decide)]
    rw [this, hfr.2.2.1, hνscr]

end Mathproof.Problem18PairBoundaryModeC2Glue20261004
end

-- Module 1646/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Gather20261004
section
/-!
# Pair boundary modes, characteristic two: the two gathers

`gatherT` gathers the sorted target matrix from `tensorBank`; `gatherA` is the
same command with `tensorBank` and `keepBank` exchanged, gathering the sorted
source matrix from `keepBank`. Both satisfy the side's `GatherSpec`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeC2Gather20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18TensorSorting20261001 Problem18TensorGatherRefinement20261002
open Mathproof.Problem18P36BoundaryRoutedController20261003 (renameCom renameEnv rename_run
  boundaryWidth boundaryHeight)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Side20261004
open Mathproof.Problem18PairBoundaryModeC2Glue20261004

abbrev tBank : String := Problem18IMPTensorGather20261002.memory
abbrev kBank : String := Mathproof.Problem18PairBoundaryPrefix20261004.keepBank

def swapK : String ≃ String := Equiv.swap tBank kBank

def gatherT : Com := gatherCall (atW oX)
def gatherA : Com := renameCom swapK (gatherCall (atW oX))

theorem gatherT_facts : (∀ x ∈ sideRegs, x ∉ scalarWrites gatherT) ∧ noRead gatherT ∧
    gatherT.NoWrite ∧ arrayWrites gatherT ⊆ {canonical.mem, canonical.scratch} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gatherT gatherCall; simp only [Problem18IMPTensorGatherStore20261002.routine,
      Problem18IMPTensorGatherStore20261002.body, scalarWrites]; decide
  · unfold gatherT gatherCall; repeat' constructor
  · unfold gatherT gatherCall; repeat' constructor
  · unfold gatherT gatherCall; decide

theorem gatherA_facts : (∀ x ∈ sideRegs, x ∉ scalarWrites gatherA) ∧ noRead gatherA ∧
    gatherA.NoWrite ∧ arrayWrites gatherA ⊆ {canonical.mem, canonical.scratch} := by
  obtain ⟨h1, h2, h3, -⟩ := gatherT_facts
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gatherA; rw [scalarWrites_rename]; exact h1
  · unfold gatherA; rw [noRead_rename]; exact h2
  · unfold gatherA; rw [noWrite_rename]; exact h3
  · unfold gatherA gatherCall swapK; decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Gather facts available at the start of the mode tail, for a source bank `src`. -/
structure GatherInput (B a b c : Nat) (src : String) (A : RectTensor a b c K) (ρ0 : Env) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  first : (shape (sortOrder a b c) a b c).1 = 1
  loaded : (parameters 0 (sortOrder a b c) a b c F.e).loaded ρ0
  bounded : (parameters 0 (sortOrder a b c) a b c F.e).bounded B
  cells_word : a*b*c*F.e < B
  total : ρ0.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e
  cells : a*b*c = boundaryHeight a b c * boundaryWidth a b c
  fit : a*b*c*F.e ≤ (ρ0.arrs src).length
  len_word : (ρ0.arrs src).length < B
  canon : ∀ x < (ρ0.arrs src).length, (ρ0.arrs src).getD x 0 < F.p
  value : ∀ x < a*b*c*F.e, (ρ0.arrs src).getD x 0 = (tensorCoordinates F A).getD x 0

theorem loaded_of_regs {a b c : Nat} {ρ ρ0 : Env}
    (h : (parameters 0 (sortOrder a b c) a b c F.e).loaded ρ0)
    (hr : ∀ x ∈ sideRegs, ρ.vars x = ρ0.vars x) :
    (parameters 0 (sortOrder a b c) a b c F.e).loaded ρ := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (rw [hr _ (by decide)]; assumption)

theorem gatherT_spec {B a b c sb : Nat} (T : RectTensor a b c K) (ρ0 : Env)
    (hg : GatherInput F B a b c tBank T ρ0)
    (hx : Sz.majorant (atW oX) (boundaryWidth a b c) (boundaryHeight a b c) F.e sb < B)
    (hmod : ρ0.vars canonical.modBase + F.e ≤ sb + F.e*xN (boundaryWidth a b c) (boundaryHeight a b c))
    (hfitX : sb + F.e*xN (boundaryWidth a b c) (boundaryHeight a b c) +
      F.e*(boundaryHeight a b c * boundaryWidth a b c) ≤ (ρ0.arrs canonical.mem).length) :
    GatherSpec F B (boundaryWidth a b c) (boundaryHeight a b c) sb
      (1 + (Sz.expr (atW oX)).size + 210*(a*b*c*F.e+1)) gatherT ρ0
      (Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) T hg.first)) := by
  intro ρ hv hn hd he hsb hr harr hlen
  have hsrc : ρ.arrs tBank = ρ0.arrs tBank := harr _ (by decide) (by decide)
  have hN : a*b*c*F.e = F.e*(boundaryHeight a b c * boundaryWidth a b c) := by
    rw [hg.cells, Nat.mul_comm]
  obtain ⟨τ, r, v, m, f⟩ := gatherCall_run F (atW oX)
    (X := sb + F.e*xN (boundaryWidth a b c) (boundaryHeight a b c)) ρ hv hn hd he hsb hx rfl
    hg.a_pos hg.b_pos hg.c_pos T hg.first (loaded_of_regs F hg.loaded hr) hg.bounded hg.cells_word
    (by rw [hr _ (by decide)]; exact hg.total) (by rw [hr _ (by decide)]; exact hmod)
    (by rw [hlen, hN]; exact hfitX) (by rw [hsrc]; exact hg.fit) (by rw [hsrc]; exact hg.len_word)
    (by rw [hsrc]; exact hg.canon) (by rw [hsrc]; exact hg.value)
  refine ⟨τ, r, v, m, ?_⟩
  intro j hj
  exact f j (by rw [hN]; exact hj)

theorem gatherA_spec {B a b c sb : Nat} (A : RectTensor a b c K) (ρ0 : Env)
    (hg : GatherInput F B a b c kBank A ρ0)
    (hx : Sz.majorant (atW oX) (boundaryWidth a b c) (boundaryHeight a b c) F.e sb < B)
    (hmod : ρ0.vars canonical.modBase + F.e ≤ sb + F.e*xN (boundaryWidth a b c) (boundaryHeight a b c))
    (hfitX : sb + F.e*xN (boundaryWidth a b c) (boundaryHeight a b c) +
      F.e*(boundaryHeight a b c * boundaryWidth a b c) ≤ (ρ0.arrs canonical.mem).length) :
    GatherSpec F B (boundaryWidth a b c) (boundaryHeight a b c) sb
      (1 + (Sz.expr (atW oX)).size + 210*(a*b*c*F.e+1)) gatherA ρ0
      (Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A hg.first)) := by
  intro ρ hv hn hd he hsb hr harr hlen
  let ρ' := renameEnv swapK ρ
  have hmem' : ∀ x : Env, (renameEnv swapK x).arrs canonical.mem = x.arrs canonical.mem := by
    intro x; show x.arrs (swapK.symm canonical.mem) = _
    simp [swapK, Equiv.swap_apply_of_ne_of_ne (show canonical.mem ≠ tBank by decide)
      (show canonical.mem ≠ kBank by decide)]
  have hscr' : ∀ x : Env, (renameEnv swapK x).arrs canonical.scratch = x.arrs canonical.scratch := by
    intro x; show x.arrs (swapK.symm canonical.scratch) = _
    simp [swapK, Equiv.swap_apply_of_ne_of_ne (show canonical.scratch ≠ tBank by decide)
      (show canonical.scratch ≠ kBank by decide)]
  have hsrc' : ρ'.arrs tBank = ρ0.arrs kBank := by
    show ρ.arrs (swapK.symm tBank) = _
    simp [swapK]
    exact harr _ (by decide) (by decide)
  have hv' : ValidMemory F B ρ' :=
    Mathproof.Problem18PairBoundaryModeC2Calls20261004.valid_of_words F hv rfl rfl rfl
      (by rw [hmem']) (by rw [hscr']) (fun i _ => by rw [hmem'])
      (fun j hj => by rw [hmem'] at hj ⊢; exact hv.coefficients j hj)
  have hN : a*b*c*F.e = F.e*(boundaryHeight a b c * boundaryWidth a b c) := by
    rw [hg.cells, Nat.mul_comm]
  obtain ⟨τ', r, v, m, f⟩ := gatherCall_run F (atW oX)
    (X := sb + F.e*xN (boundaryWidth a b c) (boundaryHeight a b c)) ρ' hv' hn hd he hsb hx rfl
    hg.a_pos hg.b_pos hg.c_pos A hg.first (loaded_of_regs F hg.loaded hr) hg.bounded hg.cells_word
    (by show ρ.vars _ = _; rw [hr _ (by decide)]; exact hg.total)
    (by show ρ.vars _ + _ ≤ _; rw [hr _ (by decide)]; exact hmod)
    (by rw [hmem', hlen, hN]; exact hfitX) (by rw [hsrc']; exact hg.fit)
    (by rw [hsrc']; exact hg.len_word) (by rw [hsrc']; exact hg.canon)
    (by rw [hsrc']; exact hg.value)
  refine ⟨renameEnv swapK τ', ?_, ?_, ?_, ?_⟩
  · have := rename_run swapK r
    have h2 : renameEnv swapK ρ' = ρ := swap_involutive _ _ ρ
    rw [h2] at this
    exact this
  · exact Mathproof.Problem18PairBoundaryModeC2Calls20261004.valid_of_words F v rfl rfl rfl
      (by rw [hmem']) (by rw [hscr']) (fun i _ => by rw [hmem'])
      (fun j hj => by rw [hmem'] at hj ⊢; exact v.coefficients j hj)
  · rw [← m]
    exact Mathproof.Problem18PairBoundaryModeC2Base20261004.matrix_congr F
      (fun j _ _ => by rw [hmem'])
  · intro j hj
    rw [hmem', f j (by rw [hN]; exact hj), hmem']

end Mathproof.Problem18PairBoundaryModeC2Gather20261004
end

-- Module 1647/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Core20261004
section
/-!
# Pair boundary modes, characteristic two: the core program

Viewed with the private matrix bank as `P18.mem` (the native bank is then
called `modeMem`), the core copies the modulus into both private banks, runs
the source side and the target side, compares their Gram matrices and
`t`-rows word by word, runs both span tests and combines the bits with the
target's guarded recognizer bit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeC2Core20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003 (renameCom renameEnv rename_run
  boundaryWidth boundaryHeight)
open Mathproof.Problem18PairBoundaryCopy20261004 (segCopy segCopy_run)
open Mathproof.Problem18PairBoundaryModeCompare20261004 (segEq segEq_run)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Side20261004
open Mathproof.Problem18PairBoundaryModeC2Span20261004
open Mathproof.Problem18PairBoundaryModeC2Glue20261004
open Mathproof.Problem18PairBoundaryModeC2Gather20261004

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

def mcIdx : String := "P18.pairBoundary.mode.mc.idx"
def mcCnt : String := "P18.pairBoundary.mode.mc.cnt"
def mcSb : String := "P18.pairBoundary.mode.mc.sb"
def mcDb : String := "P18.pairBoundary.mode.mc.db"
def ci : String := "P18.pairBoundary.mode.cmp.idx"
def cc : String := "P18.pairBoundary.mode.cmp.cnt"
def c1 : String := "P18.pairBoundary.mode.cmp.o1"
def c2 : String := "P18.pairBoundary.mode.cmp.o2"
def gF : String := "P18.pairBoundary.mode.eqG"
def tF : String := "P18.pairBoundary.mode.eqT"
def zA : String := "P18.pairBoundary.mode.zA"
abbrev result : String := Mathproof.Problem18PairBoundaryModeUnitary20261004.modeResult
abbrev rTReg : String := Problem18P36BoundaryDecision20261002.resultReg
abbrev nativeMem : String := modeMem

def mcArgs : List (String × Sz) := [(mcCnt, Sz.ve), (mcSb, Cₛ 0), (mcDb, Cₛ 0)]

def setup : Com :=
  .seq (asg mcArgs) <| .seq (segCopy nativeMem canonical.mem mcIdx mcCnt mcSb mcDb)
    (segCopy nativeMem spanMem mcIdx mcCnt mcSb mcDb)

def sbA : Sz := Sz.ve +ₛ Cₛ 1
def sbB : Sz := (Sz.ve +ₛ Cₛ 1) +ₛ Sz.ve *ₛ sideLen

noncomputable def sides : Com :=
  .seq (.assign sbR (Sz.expr sbA)) <| .seq (side gatherA) <|
    .seq (.assign sbR (Sz.expr sbB)) (side gatherT)

def cmpArgs (o cnt : Sz) : List (String × Sz) :=
  [(cc, cnt), (c1, sbA +ₛ Sz.ve *ₛ o), (c2, sbB +ₛ Sz.ve *ₛ o)]

def cmp (o cnt : Sz) (flag : String) : Com :=
  .seq (asg (cmpArgs o cnt)) (segEq canonical.mem ci cc c1 c2 flag)

def cmps : Com := .seq (cmp oG (Sz.ve *ₛ (n1 *ₛ n1)) gF) (cmp oT (Sz.ve *ₛ (Cₛ 1 *ₛ n1)) tF)

noncomputable def spans : Com :=
  .seq (.assign sbR (Sz.expr sbA)) <| .seq spanBlock <| .seq (.assign zA (.var zR)) <|
    .seq (.assign sbR (Sz.expr sbB)) spanBlock

def combine : Com :=
  .seq (.assign result (.lit 0))
    (.ite (.eq (.var rTReg) (.lit 1))
      (.ite (.eq (.var gF) (.lit 1))
        (.ite (.eq (.var zA) (.var zR))
          (.ite (.eq (.var zA) (.lit 0)) (.assign result (.var tF)) (.assign result (.lit 1)))
          .skip)
        .skip)
      .skip)

noncomputable def core : Com := .seq setup <| .seq sides <| .seq cmps <| .seq spans combine

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Static facts of the core-view start state. -/
structure CoreStart (B n d : Nat) (ρ : Env) : Prop where
  vn : ρ.vars nR = n
  vd : ρ.vars dR = d
  ve : ρ.vars eR = F.e
  vp : ρ.vars canonical.p = F.p
  vmod : ρ.vars canonical.modBase = 0
  vexp : ρ.vars canonical.exp < B
  arith : (F.p+1)^2 < B
  inv : (F.p+1)^(F.e+1) < B
  scr_word : (ρ.arrs canonical.scratch).length < B
  scr_fit : 16*(F.e+1) ≤ (ρ.arrs canonical.scratch).length
  nat_len : F.e ≤ (ρ.arrs nativeMem).length
  nat_mod : ∀ i (hi : i < F.e), (ρ.arrs nativeMem).getD i 0 = (F.modulus ⟨i, hi⟩).val
  m_len : charTwoMemLen n d F.e ≤ (ρ.arrs canonical.mem).length
  m_word : (ρ.arrs canonical.mem).length < B
  m_zero : ∀ j, (ρ.arrs canonical.mem).getD j 0 = 0
  p_len : charTwoSpanLen n d F.e ≤ (ρ.arrs spanMem).length
  p_word : (ρ.arrs spanMem).length < B

theorem mcArgs_facts : (∀ p ∈ mcArgs, p.1 ∉ Sz.reads) ∧ (mcArgs.map Prod.fst).Nodup := by
  refine ⟨?_, by simp only [mcArgs, List.map_cons, List.map_nil]; decide⟩
  intro p hp; simp only [mcArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl <;> (dsimp only; decide)

theorem setup_run {B n d : Nat} (ρ : Env) (h : CoreStart F B n d ρ) (sb : Nat)
    (hsb : ρ.vars sbR = sb) :
    ∃ τ, Run B setup ρ τ (asgCost mcArgs + (20*F.e+6) + (20*F.e+6)) ∧
      ValidMemory F B τ ∧
      (∀ i (hi : i < F.e), (τ.arrs spanMem).getD i 0 = (F.modulus ⟨i, hi⟩).val) ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      (τ.arrs spanMem).length = (ρ.arrs spanMem).length ∧
      (∀ a, a ≠ canonical.mem → a ≠ spanMem → τ.arrs a = ρ.arrs a) ∧
      (∀ x, x ∉ scalarWrites setup → τ.vars x = ρ.vars x) ∧
      τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  have hE := F.degree_pos
  have hpB : F.p < B := by have := h.arith; nlinarith
  have heB1 : F.e + 1 < B := by
    have := h.inv
    have h2 : F.e + 1 < (F.p+1)^(F.e+1) := by
      have hp2 := F.prime.two_le
      calc F.e+1 < 2^(F.e+1) := Nat.lt_two_pow_self
        _ ≤ (F.p+1)^(F.e+1) := Nat.pow_le_pow_left (by omega) _
    omega
  have heB : F.e < B := by omega
  have hnatlen := h.nat_len
  have hMe : F.e ≤ (ρ.arrs canonical.mem).length := by
    have := h.m_len; unfold charTwoMemLen at this; omega
  have hPe : F.e ≤ (ρ.arrs spanMem).length := by
    have := h.p_len; unfold charTwoSpanLen at this; omega
  obtain ⟨ρ1, r1, vals1, rest1, arr1, i1, o1⟩ := asg_run mcArgs ρ h.vn h.vd h.ve hsb
    mcArgs_facts.1 mcArgs_facts.2
    (by intro x hx; simp only [mcArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl <;> simp [Sz.majorant] <;> omega)
  have hcnt : ρ1.vars mcCnt = F.e := vals1 (mcCnt, Sz.ve) (by simp [mcArgs])
  have hs : ρ1.vars mcSb = 0 := vals1 (mcSb, Cₛ 0) (by simp [mcArgs])
  have hdb : ρ1.vars mcDb = 0 := vals1 (mcDb, Cₛ 0) (by simp [mcArgs])
  have hnatw : ∀ k < F.e, (ρ1.arrs nativeMem).getD (0+k) 0 < B := by
    intro k hk; rw [arr1, Nat.zero_add, h.nat_mod k hk]
    exact lt_trans (F.modulus ⟨k, hk⟩).isLt hpB
  obtain ⟨ρ2, r2, c2', f2, a2, l2, v2, i2, o2⟩ :=
    segCopy_run (src := nativeMem) (dst := canonical.mem) (idx := mcIdx) (cnt := mcCnt)
      (sb := mcSb) (db := mcDb) (by decide) (by decide) (by decide) (by decide)
      (n := F.e) (sourceBase := 0) (targetBase := 0) ρ1 heB hcnt hs hdb (by omega) (by omega)
      (by rw [arr1]; omega) (by rw [arr1]; omega) hnatw
  obtain ⟨ρ3, r3, c3, f3, a3, l3, v3, i3, o3⟩ :=
    segCopy_run (src := nativeMem) (dst := spanMem) (idx := mcIdx) (cnt := mcCnt)
      (sb := mcSb) (db := mcDb) (by decide) (by decide) (by decide) (by decide)
      (n := F.e) (sourceBase := 0) (targetBase := 0) ρ2 heB
      ((v2 _ (by decide)).trans hcnt) ((v2 _ (by decide)).trans hs) ((v2 _ (by decide)).trans hdb)
      (by omega) (by omega)
      (by rw [a2 _ (by decide), arr1]; omega) (by rw [a2 _ (by decide), arr1]; omega)
      (by intro k hk; rw [a2 _ (by decide)]; exact hnatw k hk)
  have hregs : ∀ x, x ∉ mcArgs.map Prod.fst → x ≠ mcIdx → ρ3.vars x = ρ.vars x :=
    fun x h1 h2 => (v3 x h2).trans ((v2 x h2).trans (rest1 x h1))
  have hM3 : ρ3.arrs canonical.mem = ρ2.arrs canonical.mem := a3 _ (by decide)
  have hlenM : (ρ3.arrs canonical.mem).length = (ρ.arrs canonical.mem).length := by
    rw [hM3, l2, arr1]
  have hscr : ρ3.arrs canonical.scratch = ρ.arrs canonical.scratch := by
    rw [a3 _ (by decide), a2 _ (by decide), arr1]
  have hword : ∀ j, (ρ3.arrs canonical.mem).getD j 0 =
      if h : j < F.e then (F.modulus ⟨j, h⟩).val else 0 := by
    intro j
    rw [hM3]
    split_ifs with hj
    · have := c2' j hj; simp only [Nat.zero_add] at this
      rw [this, arr1, h.nat_mod j hj]
    · rw [f2 j (Or.inr (by omega)), arr1, h.m_zero]
  have hv : ValidMemory F B ρ3 := by
    refine ⟨?_, ?_, h.arith, h.inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hregs _ (by simp only [mcArgs, List.map_cons, List.map_nil]; decide) (by decide)]; exact h.ve
    · rw [hregs _ (by simp only [mcArgs, List.map_cons, List.map_nil]; decide) (by decide)]; exact h.vp
    · rw [hlenM]; exact h.m_word
    · rw [hscr]; exact h.scr_word
    · rw [hscr]; have := h.scr_fit; omega
    · rw [hregs _ (by simp only [mcArgs, List.map_cons, List.map_nil]; decide) (by decide), h.vmod,
        hlenM]; omega
    · intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      rw [hregs _ (by simp only [mcArgs, List.map_cons, List.map_nil]; decide) (by decide), h.vmod,
        Nat.zero_add, hword, dif_pos i.isLt]
    · intro j _
      rw [hword]
      split_ifs
      · exact (F.modulus _).isLt
      · exact F.prime.pos
  refine ⟨ρ3, (r1.seq (r2.seq r3)).mono (by omega), hv, ?_, hlenM, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := c3 i hi; simp only [Nat.zero_add] at this
    rw [this, a2 _ (by decide), arr1, h.nat_mod i hi]
  · rw [l3, a2 _ (by decide), arr1]
  · intro a h1 h2
    rw [a3 a h2, a2 a h1, arr1]
  · exact (run_frame (show Run B setup ρ ρ3 _ from r1.seq (r2.seq r3))).1
  · rw [i3, i2, i1]
  · rw [o3, o2, o1]

theorem gatherInput_transport {B a b c : Nat} {src : String} {A : RectTensor a b c K} {ρ ρ' : Env}
    (h : GatherInput F B a b c src A ρ) (hv : ∀ x ∈ sideRegs, x ≠ sbR → ρ'.vars x = ρ.vars x)
    (ha : ρ'.arrs src = ρ.arrs src) : GatherInput F B a b c src A ρ' := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h.loaded
  refine ⟨h.a_pos, h.b_pos, h.c_pos, h.first, ?_, h.bounded,
    h.cells_word, by rw [hv _ (by decide) (by decide)]; exact h.total, h.cells, by rw [ha]; exact h.fit,
    by rw [ha]; exact h.len_word, by rw [ha]; exact h.canon, by rw [ha]; exact h.value⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (rw [hv _ (by decide) (by decide)]; assumption)

theorem gatherInput_setSb {B a b c : Nat} {src : String} {A : RectTensor a b c K} {ρ : Env}
    (h : GatherInput F B a b c src A ρ) (v : Nat) :
    GatherInput F B a b c src A (ρ.setVar sbR v) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h.loaded
  have vs : ∀ x, x ≠ sbR → (ρ.setVar sbR v).vars x = ρ.vars x := fun x hx => by simp [hx]
  refine ⟨h.a_pos, h.b_pos, h.c_pos, h.first, ?_, h.bounded, h.cells_word,
    by rw [vs _ (by decide)]; exact h.total, h.cells, h.fit, h.len_word, h.canon, h.value⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (rw [vs _ (by decide)]; assumption)

open Mathproof.Problem18PairBoundaryModeCharTwoMath20261004 (gramOf tvec)

noncomputable def sidesCost (F : FieldPresentation K) (n d a b c : Nat) : Nat :=
  (1 + (Sz.expr sbA).size) + (sideCost F n d (1 + (Sz.expr (atW oX)).size + 210*(a*b*c*F.e+1)) +
  ((1 + (Sz.expr sbB).size) + sideCost F n d (1 + (Sz.expr (atW oX)).size + 210*(a*b*c*F.e+1))))

/-- Facts about one side's results at word base `sb`. -/
structure SideOut (F : FieldPresentation K) (n d sb : Nat) (X : Matrix (Fin d) (Fin n) K) (τ : Env) : Prop where
  gram : Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*gN n d) (n+1) (n+1) = gramOf X
  trow : Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*tN n d) 1 (n+1) =
    Matrix.of (fun _ k => tvec X k)
  ones : Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*0) 1 d = (fun _ _ => 1)
  xt : Problem18IMPMatrixMemory20261001.matrix F τ (sb + F.e*xtN n d) n d = X.transpose

theorem sideOut_keep {n d sb : Nat} {X : Matrix (Fin d) (Fin n) K} {τ τ' : Env}
    (h : SideOut F n d sb X τ) (hk : Keep τ τ' sb (sb + F.e*sideN n d)) : SideOut F n d sb X τ' := by
  have L := fun a b c (hh : a + b ≤ c) => lay F.e sb a b c hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h.gram]; apply matrix_keep F
    exact keep_mono hk (by omega) (L _ _ _ (by simp only [tN, k2N, sideN]; omega))
  · rw [← h.trow]; apply matrix_keep F
    exact keep_mono hk (by omega) (L _ _ _ (by simp only [k2N, sideN]; omega))
  · rw [← h.ones]; apply matrix_keep F
    exact keep_mono hk (by omega) (L _ _ _ (by
      simp only [sideN, k2N, tN, gN, utN, k1N, uN, wN, sN, xN]; omega))
  · rw [← h.xt]; apply matrix_keep F
    exact keep_mono hk (by omega) (L _ _ _ (by
      simp only [sideN, k2N, tN, gN, utN, k1N, uN, wN, sN, xN, xtN]; omega))

theorem sides_run {B a b c : Nat} (A T : RectTensor a b c K) (ρ : Env)
    (hv : ValidMemory F B ρ)
    (hn : ρ.vars nR = boundaryWidth a b c) (hd : ρ.vars dR = boundaryHeight a b c)
    (he : ρ.vars eR = F.e) (hmod0 : ρ.vars canonical.modBase = 0) (hexp : ρ.vars canonical.exp < B)
    (hlen : charTwoMemLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ (ρ.arrs canonical.mem).length)
    (hn0 : 0 < boundaryWidth a b c) (hd0 : 0 < boundaryHeight a b c)
    (hA : GatherInput F B a b c kBank A ρ) (hT : GatherInput F B a b c tBank T ρ)
    (hWA : SideWords B (boundaryWidth a b c) (boundaryHeight a b c) F.e (F.e+1))
    (hWB : SideWords B (boundaryWidth a b c) (boundaryHeight a b c) F.e
      (F.e+1+F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c)))
    (hsA : Sz.majorant sbA (boundaryWidth a b c) (boundaryHeight a b c) F.e 0 < B)
    (hsB : Sz.majorant sbB (boundaryWidth a b c) (boundaryHeight a b c) F.e 0 < B) :
    ∃ τ, Run B sides ρ τ (sidesCost F (boundaryWidth a b c) (boundaryHeight a b c) a b c) ∧
      ValidMemory F B τ ∧
      SideOut F (boundaryWidth a b c) (boundaryHeight a b c) (F.e+1)
        (Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) A hA.first)) τ ∧
      SideOut F (boundaryWidth a b c) (boundaryHeight a b c)
        (F.e+1+F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c))
        (Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) T hA.first)) τ ∧
      (∀ x ∈ sideRegs, x ≠ sbR → τ.vars x = ρ.vars x) ∧
      (∀ a', a' ≠ canonical.mem → a' ≠ canonical.scratch → τ.arrs a' = ρ.arrs a') ∧
      (τ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
      (∀ x, x ∉ scalarWrites sides → τ.vars x = ρ.vars x) ∧
      τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  set n := boundaryWidth a b c with hndef
  set d := boundaryHeight a b c with hddef
  have hE := F.degree_pos
  have hsbA : Sz.value sbA n d F.e 0 = F.e + 1 := rfl
  have hsbB : Sz.value sbB n d F.e 0 = F.e + 1 + F.e*sideN n d := rfl
  -- assign the source side base
  have ev1 := Sz.expr_eval sbA hn hd he (b := ρ.vars sbR) rfl
    (by have := hsA; simp only [sbA, Sz.majorant] at this ⊢; omega)
  have vs : ∀ (σ : Env) (v : Nat) (x : String), x ≠ sbR → (σ.setVar sbR v).vars x = σ.vars x :=
    fun σ v x hx => by simp [hx]
  let ρa := ρ.setVar sbR (F.e+1)
  have ra : Run B (.assign sbR (Sz.expr sbA)) ρ ρa (1 + (Sz.expr sbA).size) := Run.assign ev1
  have hva : ValidMemory F B ρa :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F hv sbR _ (by decide) (by decide) (by decide)
  have Lx : ∀ sb : Nat, sb + F.e*xN n d + F.e*(d*n) ≤ sb + F.e*sideN n d := fun sb =>
    lay _ _ _ _ _ (by simp only [sideN, k2N, tN, gN, utN, k1N, uN, wN, sN]; omega)
  have hlenS : F.e + 1 + F.e*sideN n d + F.e*sideN n d ≤ (ρ.arrs canonical.mem).length := by
    have := hlen; unfold charTwoMemLen at this; omega
  have hgA := gatherA_spec F (sb := F.e+1) A ρa (gatherInput_setSb F hA _) hWA.x
    (by show ρ.vars canonical.modBase + F.e ≤ _; rw [hmod0]; omega)
    (by simp only [← hndef, ← hddef]; have := Lx (F.e+1); show _ ≤ (ρ.arrs canonical.mem).length; omega)
  obtain ⟨gs, gr, gw, ga⟩ := gatherA_facts
  obtain ⟨τA, rA, vA, gA', tA', oA', xA', kA, regA, arrA, iA, oA⟩ :=
    side_run F gatherA ρa _ hva ((vs _ _ _ (by decide)).trans hn) ((vs _ _ _ (by decide)).trans hd)
    ((vs _ _ _ (by decide)).trans he) (by simp [ρa]) (by rw [vs _ _ _ (by decide)]; exact hexp)
    (by rw [vs _ _ _ (by decide), hmod0]; omega)
    (by show _ ≤ (ρ.arrs canonical.mem).length; omega) hn0 hd0 hWA hgA gs gr gw ga
  have sideA : SideOut F n d (F.e+1) _ τA := ⟨gA', tA', oA', xA'⟩
  have hlenA : (τA.arrs canonical.mem).length = (ρ.arrs canonical.mem).length :=
    (run_frame rA).2.2.1 _
  -- the target side
  have ev2 := Sz.expr_eval sbB (σ := τA) ((regA _ (by decide)).trans ((vs _ _ _ (by decide)).trans hn))
    ((regA _ (by decide)).trans ((vs _ _ _ (by decide)).trans hd))
    ((regA _ (by decide)).trans ((vs _ _ _ (by decide)).trans he)) (b := τA.vars sbR) rfl
    (by rw [show Sz.majorant sbB n d F.e (τA.vars sbR) = Sz.majorant sbB n d F.e 0 from rfl]
        exact hsB)
  let ρb := τA.setVar sbR (F.e + 1 + F.e*sideN n d)
  have rb : Run B (.assign sbR (Sz.expr sbB)) τA ρb (1 + (Sz.expr sbB).size) := Run.assign ev2
  have hvb : ValidMemory F B ρb :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F vA sbR _ (by decide) (by decide) (by decide)
  have hregB : ∀ x ∈ sideRegs, x ≠ sbR → ρb.vars x = ρ.vars x := by
    intro x hx hx'
    rw [vs _ _ _ hx', regA x hx, vs _ _ _ hx']
  have hTb : GatherInput F B a b c tBank T ρb := by
    refine gatherInput_setSb F (gatherInput_transport F hT (fun x hx h' => ?_) ?_) _
    · rw [regA x hx, vs _ _ _ h']
    · rw [arrA _ (by decide) (by decide)]; rfl
  have hgT := gatherT_spec F (sb := F.e + 1 + F.e*sideN n d) T ρb hTb hWB.x
    (by rw [hregB _ (by decide) (by decide), hmod0]; omega)
    (by simp only [← hndef, ← hddef]; have := Lx (F.e + 1 + F.e*sideN n d)
        show _ ≤ (τA.arrs canonical.mem).length; omega)
  obtain ⟨gs', gr', gw', ga'⟩ := gatherT_facts
  obtain ⟨τB, rB, vB, gB', tB', oB', xB', kB, regB, arrB, iB, oB⟩ :=
    side_run F gatherT ρb _ hvb ((hregB _ (by decide) (by decide)).trans hn)
    ((hregB _ (by decide) (by decide)).trans hd) ((hregB _ (by decide) (by decide)).trans he)
    (by simp [ρb]) (by rw [hregB _ (by decide) (by decide)]; exact hexp)
    (by rw [hregB _ (by decide) (by decide), hmod0]; omega)
    (by show _ ≤ (τA.arrs canonical.mem).length; omega)
    hn0 hd0 hWB hgT gs' gr' gw' ga'
  have hrun : Run B sides ρ τB (sidesCost F n d a b c) := ra.seq (rA.seq (rb.seq rB))
  refine ⟨τB, hrun, vB, sideOut_keep F sideA (keep_mono kB (by omega) (by simp only [← hndef, ← hddef]; omega)),
    ⟨gB', tB', oB', xB'⟩, ?_, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · intro x hx hx'
    rw [regB x hx]; exact hregB x hx hx'
  · intro a' h1 h2
    rw [arrB a' h1 h2]; show τA.arrs a' = _; rw [arrA a' h1 h2]; rfl
  · exact (run_frame hrun).2.2.1 _
  · rw [iB]; show τA.inp = _; rw [iA]; rfl
  · rw [oB]; show τA.out = _; rw [oA]; rfl

end Mathproof.Problem18PairBoundaryModeC2Core20261004
end

-- Module 1663/1686: Mathproof.Meta.Problem18PairBoundaryOddLayout20261004
section
/-!
# Pair boundary, odd characteristic: the slot layout of the odd tail

All blocks live in the native bank `canonical.mem` with workspace register
`P34.WS = e+1`; slot `s` occupies words `[e+1+s*e, e+1+(s+1)*e)`. Every slot number
is a fixed polynomial in the runtime dimension `n`, evaluated from the register
holding `n` by fixed `SizeExpr` syntax.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryOddLayout20261004

open Problem18IMPBoundarySizeExpressions20261002

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Cₛ"=>SizeExpr.lit
local notation "Dₛ"=>SizeExpr.dim

def nnS : SizeExpr := Dₛ *ₛ Dₛ
/-- End of the shared coordinate/rank workspace. -/
def r0S : SizeExpr := Cₛ 5 +ₛ Cₛ 2 *ₛ Dₛ +ₛ Cₛ 4 *ₛ nnS
def sSAS : SizeExpr := r0S
def sSBS : SizeExpr := r0S +ₛ nnS
def sCnS : SizeExpr := r0S +ₛ Cₛ 2 *ₛ nnS
def sTAS : SizeExpr := r0S +ₛ Cₛ 3 *ₛ nnS
def sTBS : SizeExpr := r0S +ₛ Cₛ 4 *ₛ nnS
def sKWS : SizeExpr := r0S +ₛ Cₛ 5 *ₛ nnS
def sZS : SizeExpr := r0S +ₛ Cₛ 5 *ₛ nnS +ₛ Cₛ 3
def sW1S : SizeExpr := r0S +ₛ Cₛ 6 *ₛ nnS +ₛ Cₛ 3
def sZtS : SizeExpr := r0S +ₛ Cₛ 6 *ₛ nnS +ₛ Cₛ 6
def sDS : SizeExpr := r0S +ₛ Cₛ 7 *ₛ nnS +ₛ Cₛ 6
def sW2S : SizeExpr := r0S +ₛ Cₛ 8 *ₛ nnS +ₛ Cₛ 6
def sAccS : SizeExpr := r0S +ₛ Cₛ 8 *ₛ nnS +ₛ Cₛ 9
def sBaseS : SizeExpr := r0S +ₛ Cₛ 9 *ₛ nnS +ₛ Cₛ 9
def sCopyS : SizeExpr := r0S +ₛ Cₛ 10 *ₛ nnS +ₛ Cₛ 9
def sOutS : SizeExpr := r0S +ₛ Cₛ 11 *ₛ nnS +ₛ Cₛ 9
def sWorkS : SizeExpr := r0S +ₛ Cₛ 12 *ₛ nnS +ₛ Cₛ 9
def sIS : SizeExpr := r0S +ₛ Cₛ 12 *ₛ nnS +ₛ Cₛ 12
def endS : SizeExpr := r0S +ₛ Cₛ 13 *ₛ nnS +ₛ Cₛ 12
/-- Rank inputs: the rows of `M` and of `N`. -/
def sMS : SizeExpr := Cₛ 5 +ₛ Dₛ +ₛ Cₛ 2 *ₛ nnS
def sNS : SizeExpr := Cₛ 5 +ₛ Dₛ +ₛ Cₛ 3 *ₛ nnS

def r0 (n : Nat) : Nat := 5+2*n+4*(n*n)
def sSA (n : Nat) : Nat := r0 n
def sSB (n : Nat) : Nat := r0 n+n*n
def sCn (n : Nat) : Nat := r0 n+2*(n*n)
def sTA (n : Nat) : Nat := r0 n+3*(n*n)
def sTB (n : Nat) : Nat := r0 n+4*(n*n)
def sKW (n : Nat) : Nat := r0 n+5*(n*n)
def sZ (n : Nat) : Nat := r0 n+5*(n*n)+3
def sW1 (n : Nat) : Nat := r0 n+6*(n*n)+3
def sZt (n : Nat) : Nat := r0 n+6*(n*n)+6
def sD (n : Nat) : Nat := r0 n+7*(n*n)+6
def sW2 (n : Nat) : Nat := r0 n+8*(n*n)+6
def sAcc (n : Nat) : Nat := r0 n+8*(n*n)+9
def sBase (n : Nat) : Nat := r0 n+9*(n*n)+9
def sCopy (n : Nat) : Nat := r0 n+10*(n*n)+9
def sOut (n : Nat) : Nat := r0 n+11*(n*n)+9
def sWork (n : Nat) : Nat := r0 n+12*(n*n)+9
def sI (n : Nat) : Nat := r0 n+12*(n*n)+12
def oddEnd (n : Nat) : Nat := r0 n+13*(n*n)+12
def sM (n : Nat) : Nat := 5+n+2*(n*n)
def sN (n : Nat) : Nat := 5+n+3*(n*n)

macro "vsimp" : tactic => `(tactic| simp [value,nnS,r0S,sSAS,sSBS,sCnS,sTAS,sTBS,sKWS,sZS,sW1S,
  sZtS,sDS,sW2S,sAccS,sBaseS,sCopyS,sOutS,sWorkS,sIS,endS,sMS,sNS,r0,sSA,sSB,sCn,sTA,sTB,sKW,
  sZ,sW1,sZt,sD,sW2,sAcc,sBase,sCopy,sOut,sWork,sI,oddEnd,sM,sN])

theorem v_sSA (n e : Nat) : value sSAS n e=sSA n := by vsimp
theorem v_sSB (n e : Nat) : value sSBS n e=sSB n := by vsimp
theorem v_sCn (n e : Nat) : value sCnS n e=sCn n := by vsimp
theorem v_sTA (n e : Nat) : value sTAS n e=sTA n := by vsimp
theorem v_sTB (n e : Nat) : value sTBS n e=sTB n := by vsimp
theorem v_sKW (n e : Nat) : value sKWS n e=sKW n := by vsimp
theorem v_sZ (n e : Nat) : value sZS n e=sZ n := by vsimp
theorem v_sW1 (n e : Nat) : value sW1S n e=sW1 n := by vsimp
theorem v_sZt (n e : Nat) : value sZtS n e=sZt n := by vsimp
theorem v_sD (n e : Nat) : value sDS n e=sD n := by vsimp
theorem v_sW2 (n e : Nat) : value sW2S n e=sW2 n := by vsimp
theorem v_sAcc (n e : Nat) : value sAccS n e=sAcc n := by vsimp
theorem v_sBase (n e : Nat) : value sBaseS n e=sBase n := by vsimp
theorem v_sCopy (n e : Nat) : value sCopyS n e=sCopy n := by vsimp
theorem v_sOut (n e : Nat) : value sOutS n e=sOut n := by vsimp
theorem v_sWork (n e : Nat) : value sWorkS n e=sWork n := by vsimp
theorem v_sI (n e : Nat) : value sIS n e=sI n := by vsimp

theorem v_sM (n e : Nat) : value sMS n e=sM n := by vsimp
theorem v_sN (n e : Nat) : value sNS n e=sN n := by vsimp

/-- The odd tail fits in the native bank of the sweep. -/
theorem oddEnd_le_slots (n : Nat) :
    oddEnd n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := by
  obtain ⟨_,_,h3,h4,_,hf,hg,hd,hc,hs,hm,ha,ht,hp,hw,hor,hsl⟩:=
    Problem18IMPBoundaryCyclicLayout20261002.allocation n
  have hcap : n*n+n+1=Problem18IMPBoundaryCyclicLayout20261002.capacity n := rfl
  have hrow : Problem18ClaudeIMPPivot20261001.rowStart (3*Problem18IMPBoundaryCyclicLayout20261002.capacity n)
      (Problem18IMPBoundaryCyclicLayout20261002.capacity n)=
      5+3*Problem18IMPBoundaryCyclicLayout20261002.capacity n+
        Problem18IMPBoundaryCyclicLayout20261002.capacity n*
          (3*Problem18IMPBoundaryCyclicLayout20261002.capacity n) := rfl
  rw [hrow,← hcap] at h4
  unfold oddEnd r0
  nlinarith

end Mathproof.Problem18PairBoundaryOddLayout20261004
end

-- Module 1664/1686: Mathproof.Meta.Problem18PairBoundaryOddSetup20261004
section
/-!
# Pair boundary, odd characteristic: workspace setup

Clear the native bank above the modulus, then load `S_A`, `S_B`, and the two
sweep vectors (as row 0 of the two Krylov tables) from the snapshots.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryOddSetup20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18TensorSorting20261001
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryOddTools20261004
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth)

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul

abbrev wsR : String := Problem18P34AssemblyMatrixGramSetup20261003.ws
abbrev colsR : String := Problem18IMPTensorGather20261002.cols
def fzI : String := "P18.pairBoundary.odd.fz.i"
def fzC : String := "P18.pairBoundary.odd.fz.c"
def fzD : String := "P18.pairBoundary.odd.fz.d"

/-- Physical word address of slot `s` (with workspace `e+1`). -/
def phys (e s : Nat) : Nat := e+1+s*e

def byteS (s : SizeExpr) : SizeExpr := Problem18IMPBoundaryPhaseMetadata20261002.S.byte s
def byteE (s : SizeExpr) : Expr := expression colsR canonical.e (byteS s)
def nnWS : SizeExpr := SizeExpr.dim *ₛ SizeExpr.dim *ₛ SizeExpr.degree
def nWS : SizeExpr := SizeExpr.dim *ₛ SizeExpr.degree
def nnE : Expr := expression colsR canonical.e nnWS
def nE : Expr := expression colsR canonical.e nWS

theorem byteS_value (s : SizeExpr) (n e : Nat) : value (byteS s) n e=phys e (value s n e) := by
  simp [byteS,Problem18IMPBoundaryPhaseMetadata20261002.S.byte,
    Problem18IMPBoundaryPhaseMetadata20261002.S.workspace,value,phys]
  try ring

theorem matrixS_value (n e : Nat) :
    value Problem18IMPBoundaryPhaseMetadata20261002.S.matrix n e=
      Problem18IMPBoundaryCyclicLayout20261002.matrix n := by
  simp [value,Problem18IMPBoundaryPhaseMetadata20261002.S.matrix,
    Problem18IMPBoundaryPhaseMetadata20261002.S.seed,
    Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
    Problem18IMPBoundaryPhaseMetadata20261002.S.divisor,
    Problem18IMPBoundaryPhaseMetadata20261002.S.factor,
    Problem18IMPBoundaryPhaseMetadata20261002.S.first,
    Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
    Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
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
  try ring

theorem candidateS_value (n e : Nat) :
    value Problem18IMPBoundaryPhaseMetadata20261002.S.candidate n e=
      Problem18IMPBoundaryCyclicLayout20261002.candidate n := by
  simp [value,Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
    Problem18IMPBoundaryPhaseMetadata20261002.S.divisor,
    Problem18IMPBoundaryPhaseMetadata20261002.S.factor,
    Problem18IMPBoundaryPhaseMetadata20261002.S.first,
    Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
    Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
    Problem18IMPBoundaryCyclicLayout20261002.candidate,
    Problem18IMPBoundaryCyclicLayout20261002.divisor,
    Problem18IMPBoundaryCyclicLayout20261002.factor,
    Problem18IMPBoundaryCyclicLayout20261002.first,
    Problem18IMPBoundaryCyclicLayout20261002.scratchEnd,
    Problem18IMPBoundaryCyclicLayout20261002.capacity,
    Problem18IMPBoundaryDependence20261001.maxLength,
    Problem18ClaudeIMPPivot20261001.rowStart]
  try ring

noncomputable def oddSetup : Com :=
  .seq (.assign wsR (.bin .add (.var canonical.e) (.lit 1))) <|
  .seq (.assign fzD (.var canonical.e)) <|
  .seq (.assign fzC (.bin .sub memLenExpr (.var canonical.e))) <|
  .seq (fillWords canonical.mem fzI fzC fzD 0) <|
  .seq (copyBlock pairBank canonical.mem nnE
    (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.matrix) (byteE sSAS)) <|
  .seq (copyBlock pairBank canonical.mem nnE
    (.bin .add memLenExpr (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.matrix))
    (byteE sSBS)) <|
  .seq (copyBlock pairBank canonical.mem nE
    (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.candidate) (byteE sTAS))
    (copyBlock pairBank canonical.mem nE
      (.bin .add memLenExpr (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.candidate))
      (byteE sTBS))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Word bounds for the setup expressions. -/
structure SetupWords (B n e : Nat) : Prop where
  memLen : majorant memLenSize n e+2*memLen n e<B
  nnW : majorant nnWS n e<B
  nW : majorant nWS n e<B
  bMat : majorant (byteS Problem18IMPBoundaryPhaseMetadata20261002.S.matrix) n e<B
  bCand : majorant (byteS Problem18IMPBoundaryPhaseMetadata20261002.S.candidate) n e<B
  bSA : majorant (byteS sSAS) n e<B
  bSB : majorant (byteS sSBS) n e<B
  bTA : majorant (byteS sTAS) n e<B
  bTB : majorant (byteS sTBS) n e<B

/-- The state after setup. -/
structure OddReady (B n : Nat) (SA SB : Matrix (Fin n) (Fin n) K) (vA vB : Fin n → K)
    (τ : Env) : Prop where
  valid : ValidMemory F B τ
  slots : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ
  ws : τ.vars wsR=F.e+1
  len : (τ.arrs canonical.mem).length=memLen n F.e
  zero : ∀k<F.e,(τ.arrs canonical.mem).getD (F.e+1+k) 0=0
  matA : Problem18IMPMatrixMemory20261001.matrix F τ (phys F.e (sSA n)) n n=SA
  matB : Problem18IMPMatrixMemory20261001.matrix F τ (phys F.e (sSB n)) n n=SB
  vecA : ∀i:Fin n,Problem18IMPBoundaryKrylov20261001.value F τ (phys F.e (sTA n)) n i.val 0=vA i
  vecB : ∀i:Fin n,Problem18IMPBoundaryKrylov20261001.value F τ (phys F.e (sTB n)) n i.val 0=vB i

def setupRegs : List String := [wsR,fzI,fzC,fzD]++copyRegs

noncomputable def setupCost (n e : Nat) : Nat :=
  20*memLen n e+200+4*(20*memLen n e)+
    (nnE.size+nE.size+memLenExpr.size+
      (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.matrix).size+
      (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.candidate).size+
      (byteE sSAS).size+(byteE sSBS).size+(byteE sTAS).size+(byteE sTBS).size)*4

/-- Evaluate a fixed size expression in a state whose `cols` and `e` registers are known. -/
theorem sizeEval {B n e : Nat} {σ : Env} (s : SizeExpr)
    (hc : σ.vars colsR=n) (he : σ.vars canonical.e=e) (hb : majorant s n e<B) :
    (expression colsR canonical.e s).evalB B σ=some (value s n e) :=
  expression_eval s _ _ hc he hb

theorem byteEval {B n e : Nat} {σ : Env} (s : SizeExpr)
    (hc : σ.vars colsR=n) (he : σ.vars canonical.e=e) (hb : majorant (byteS s) n e<B) :
    (byteE s).evalB B σ=some (phys e (value s n e)) := by
  rw [← byteS_value];exact expression_eval _ _ _ hc he hb

theorem setVar_cols {σ : Env} {x : String} {v : Nat} (h : x≠colsR) :
    (σ.setVar x v).vars colsR=σ.vars colsR := by
  rw [vars_setVar,if_neg (Ne.symm h)]

theorem setVar_e {σ : Env} {x : String} {v : Nat} (h : x≠canonical.e) :
    (σ.setVar x v).vars canonical.e=σ.vars canonical.e := by
  rw [vars_setVar,if_neg (Ne.symm h)]

theorem layout_facts (n : Nat) :
    Problem18IMPBoundaryCyclicLayout20261002.matrix n+n*n ≤
      Problem18IMPBoundaryCyclicLayout20261002.slots n ∧
    Problem18IMPBoundaryCyclicLayout20261002.candidate n+n ≤
      Problem18IMPBoundaryCyclicLayout20261002.slots n ∧
    oddEnd n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := by
  obtain ⟨_,_,_,_,_,hf,hg,hd,hc,hs,hm,ha,ht,hp,hw,hor,hsl⟩:=
    Problem18IMPBoundaryCyclicLayout20261002.allocation n
  refine ⟨by pomega,by pomega,oddEnd_le_slots n⟩

theorem oddSetup_run {B n : Nat} {SA SB : Matrix (Fin n) (Fin n) K} {τ0 : Env} {W' : String}
    (hS : Slots F canonical W' (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ0)
    (hmod : τ0.vars canonical.modBase=0)
    (hlen : (τ0.arrs canonical.mem).length=memLen n F.e) (hcols : τ0.vars colsR=n)
    (hA : Snap F τ0 0 SA) (hB : Snap F τ0 (memLen n F.e) SB)
    (hpair : 2*memLen n F.e ≤ (τ0.arrs pairBank).length)
    (hw : SetupWords B n F.e) :
    ∃τ t, Run B oddSetup τ0 τ t ∧ t ≤ setupCost n F.e ∧
      OddReady F B n SA SB (Problem18PairBoundarySemantics20261004.sweepOf SA).1
        (Problem18PairBoundarySemantics20261004.sweepOf SB).1 τ ∧
      (∀x,x∉setupRegs → τ.vars x=τ0.vars x) ∧
      (∀a,a≠canonical.mem → τ.arrs a=τ0.arrs a) ∧ τ.inp=τ0.inp ∧ τ.out=τ0.out := by
  have hE := F.degree_pos
  have he0 : τ0.vars canonical.e=F.e := hS.base.degree
  have hL : memLen n F.e=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := rfl
  have hLB : memLen n F.e<B := by have:=hw.memLen;pomega
  have hEB : F.e+1<B := by have:=hLB;rw [hL] at this;pomega
  obtain ⟨hM,hC,hEnd⟩:=layout_facts n
  have hsl := Nat.mul_le_mul_right F.e hM
  have hsc := Nat.mul_le_mul_right F.e hC
  have hse := Nat.mul_le_mul_right F.e hEnd
  simp only [Nat.add_mul] at hsl hsc
  have hpe : ∀s t,s+t ≤ oddEnd n → phys F.e s+t*F.e ≤ memLen n F.e := by
    intro s t hst
    have := Nat.mul_le_mul_right F.e (hst.trans hEnd)
    rw [Nat.add_mul] at this
    unfold phys memLen
    pomega
  have hsA : phys F.e (sSA n)+n*n*F.e ≤ memLen n F.e :=
    hpe _ _ (by unfold sSA oddEnd r0;pomega)
  have hsB : phys F.e (sSB n)+n*n*F.e ≤ memLen n F.e :=
    hpe _ _ (by unfold sSB oddEnd r0;pomega)
  have hsTA : phys F.e (sTA n)+n*F.e ≤ memLen n F.e :=
    hpe _ _ (by unfold sTA oddEnd r0;nlinarith)
  have hsTB : phys F.e (sTB n)+n*F.e ≤ memLen n F.e :=
    hpe _ _ (by unfold sTB oddEnd r0;nlinarith)
  have hmM : phys F.e (Problem18IMPBoundaryCyclicLayout20261002.matrix n)+n*n*F.e ≤
      memLen n F.e := by unfold phys memLen;pomega
  have hmC : phys F.e (Problem18IMPBoundaryCyclicLayout20261002.candidate n)+n*F.e ≤
      memLen n F.e := by unfold phys memLen;pomega
  have hord : phys F.e (sSA n)+n*n*F.e ≤ phys F.e (sSB n) ∧
      phys F.e (sSB n)+n*n*F.e ≤ phys F.e (sTA n) ∧
      phys F.e (sTA n)+n*F.e ≤ phys F.e (sTB n) ∧ F.e+1+F.e ≤ phys F.e (sSA n) := by
    have h1 : sSA n+n*n ≤ sSB n := by unfold sSA sSB;pomega
    have h2 : sSB n+n*n ≤ sTA n := by unfold sSB sTA;pomega
    have h3 : sTA n+n ≤ sTB n := by unfold sTA sTB;nlinarith
    have h4 : 1 ≤ sSA n := by unfold sSA r0;pomega
    have m1:=Nat.mul_le_mul_right F.e h1
    have m2:=Nat.mul_le_mul_right F.e h2
    have m3:=Nat.mul_le_mul_right F.e h3
    have m4:=Nat.mul_le_mul_right F.e h4
    simp only [Nat.add_mul,Nat.one_mul] at m1 m2 m3 m4
    unfold phys
    pomega
  obtain ⟨o1,o2,o3,o4⟩:=hord
  have hpLen : 2*memLen n F.e ≤ (τ0.arrs pairBank).length := hpair
  -- step 1: workspace register
  let s1:=τ0.setVar wsR (F.e+1)
  have hev0 : (Expr.var canonical.e).evalB B τ0=some F.e := by
    rw [← he0];exact evalB_var (by rw [he0];pomega)
  have r1 : Run B (.assign wsR (.bin .add (.var canonical.e) (.lit 1))) τ0 s1 4 :=
    Run.assign (evalB_bin (op:=.add) hev0 (evalB_lit (by pomega : 1<B)) (by show F.e+1<B;pomega))
  -- steps 2/3: fill parameters
  let s2:=s1.setVar fzD F.e
  let s3:=s2.setVar fzC (memLen n F.e-F.e)
  have hc1 : s1.vars colsR=n := by simp only [s1];rw [setVar_cols (by decide)];exact hcols
  have he1 : s1.vars canonical.e=F.e := by simp only [s1];rw [setVar_e (by decide)];exact he0
  have hc2 : s2.vars colsR=n := by simp only [s2];rw [setVar_cols (by decide)];exact hc1
  have he2 : s2.vars canonical.e=F.e := by simp only [s2];rw [setVar_e (by decide)];exact he1
  have hv1 : (Expr.var canonical.e).evalB B s1=some F.e := by
    rw [← he1];exact evalB_var (by rw [he1];pomega)
  have r2 : Run B (.assign fzD (.var canonical.e)) s1 s2 2 := Run.assign hv1
  have hv2 : (Expr.var canonical.e).evalB B s2=some F.e := by
    rw [← he2];exact evalB_var (by rw [he2];pomega)
  have r3 : Run B (.assign fzC (.bin .sub memLenExpr (.var canonical.e))) s2 s3
      (1+(Expr.bin .sub memLenExpr (.var canonical.e)).size) :=
    Run.assign (evalB_bin (op:=.sub) (memLenExpr_eval hc2 he2 (by have:=hw.memLen;pomega))
      hv2 (by show memLen n F.e-F.e<B;pomega))
  -- step 4: clear
  have hfzC : s3.vars fzC=memLen n F.e-F.e := by simp [s3]
  have hfzD : s3.vars fzD=F.e := by
    simp only [s3];rw [vars_setVar,if_neg (by decide)];simp [s2]
  obtain ⟨s4,r4,hz4,ho4,ha4,hl4,hv4,hi4,hou4⟩:=fillWords_run (a:=canonical.mem) (idx:=fzI)
    (cnt:=fzC) (db:=fzD) (by decide) (by decide) (B:=B) (n:=memLen n F.e-F.e)
    (targetBase:=F.e) (v:=0) s3 (by pomega) (by pomega) hfzC hfzD (by pomega)
    (by simp only [s3,s2,s1,arrs_setVar];pomega)
  have hl4' : (s4.arrs canonical.mem).length=memLen n F.e := by
    rw [hl4];simp only [s3,s2,s1,arrs_setVar];exact hlen
  have hpair4 : s4.arrs pairBank=τ0.arrs pairBank := by
    rw [ha4 _ (by decide)];simp [s3,s2,s1]
  have hc4 : s4.vars colsR=n := by
    rw [hv4 _ (by decide)];simp only [s3];rw [setVar_cols (by decide)];exact hc2
  have he4 : s4.vars canonical.e=F.e := by
    rw [hv4 _ (by decide)];simp only [s3];rw [setVar_e (by decide)];exact he2
  have hmem4 : ∀k,k<F.e → (s4.arrs canonical.mem).getD k 0=(τ0.arrs canonical.mem).getD k 0 := by
    intro k hk;rw [ho4 k (Or.inl hk)];simp [s3,s2,s1]
  -- generic register facts across a copy's argument installation
  have hsetc : ∀(σ : Env) (x y : Nat),σ.vars colsR=n →
      ((σ.setVar cntReg x).setVar sbReg y).vars colsR=n ∧ (σ.setVar cntReg x).vars colsR=n := by
    intro σ x y h
    exact ⟨by rw [setVar_cols (by decide),setVar_cols (by decide)];exact h,
      by rw [setVar_cols (by decide)];exact h⟩
  have hsete : ∀(σ : Env) (x y : Nat),σ.vars canonical.e=F.e →
      ((σ.setVar cntReg x).setVar sbReg y).vars canonical.e=F.e ∧
        (σ.setVar cntReg x).vars canonical.e=F.e := by
    intro σ x y h
    exact ⟨by rw [setVar_e (by decide),setVar_e (by decide)];exact h,
      by rw [setVar_e (by decide)];exact h⟩
  have vnn : value nnWS n F.e=n*n*F.e := by simp [nnWS,value]
  have vn : value nWS n F.e=n*F.e := by simp [nWS,value]
  have vM := matrixS_value n F.e
  have vC := candidateS_value n F.e
  have vSA := v_sSA n F.e
  have vSB := v_sSB n F.e
  have vTA := v_sTA n F.e
  have vTB := v_sTB n F.e
  have hpA : ∀k < memLen n F.e,(τ0.arrs pairBank).getD k 0<F.p := by
    intro k hk;have:=hA.canonical k hk;simpa using this
  have hpBk : ∀k < memLen n F.e,(τ0.arrs pairBank).getD (memLen n F.e+k) 0<F.p :=
    fun k hk=>hB.canonical k hk
  have hpBB : F.p<B := by have h:=hS.base.arithmetic_word;nlinarith
  -- copy 1
  obtain ⟨s5,r5,hcp5,ho5,ha5,hl5,hv5,hi5,hou5⟩:=copyBlock_run (src:=pairBank) (dst:=canonical.mem)
    (by decide) (cntE:=nnE) (sbE:=byteE Problem18IMPBoundaryPhaseMetadata20261002.S.matrix)
    (dbE:=byteE sSAS) (B:=B) (n:=n*n*F.e)
    (sourceBase:=phys F.e (Problem18IMPBoundaryCyclicLayout20261002.matrix n))
    (targetBase:=phys F.e (sSA n)) s4
    (by rw [← vnn];exact sizeEval nnWS hc4 he4 hw.nnW)
    (by rw [← vM];exact byteEval _ (hsetc s4 _ 0 hc4).2 (hsete s4 _ 0 he4).2 hw.bMat)
    (by rw [← vSA];exact byteEval _ (hsetc s4 _ _ hc4).1 (hsete s4 _ _ he4).1 hw.bSA)
    (by pomega) (by pomega) (by pomega) (by rw [hpair4];pomega) (by rw [hl4'];exact hsA)
    (by intro k hk;rw [hpair4];have:=hpA _ (show phys F.e
          (Problem18IMPBoundaryCyclicLayout20261002.matrix n)+k < memLen n F.e by pomega);pomega)
  have hpair5 : s5.arrs pairBank=τ0.arrs pairBank := by rw [ha5 _ (by decide),hpair4]
  have hc5 : s5.vars colsR=n := by rw [hv5 _ (by decide)];exact hc4
  have he5 : s5.vars canonical.e=F.e := by rw [hv5 _ (by decide)];exact he4
  have hl5' : (s5.arrs canonical.mem).length=memLen n F.e := by rw [hl5];exact hl4'
  -- copy 2
  obtain ⟨s6,r6,hcp6,ho6,ha6,hl6,hv6,hi6,hou6⟩:=copyBlock_run (src:=pairBank) (dst:=canonical.mem)
    (by decide) (cntE:=nnE)
    (sbE:=.bin .add memLenExpr (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.matrix))
    (dbE:=byteE sSBS) (B:=B) (n:=n*n*F.e)
    (sourceBase:=memLen n F.e+phys F.e (Problem18IMPBoundaryCyclicLayout20261002.matrix n))
    (targetBase:=phys F.e (sSB n)) s5
    (by rw [← vnn];exact sizeEval nnWS hc5 he5 hw.nnW)
    (evalB_bin (op:=.add)
      (memLenExpr_eval (hsetc s5 _ 0 hc5).2 (hsete s5 _ 0 he5).2 (by have:=hw.memLen;pomega))
      (by rw [← vM];exact byteEval _ (hsetc s5 _ 0 hc5).2 (hsete s5 _ 0 he5).2 hw.bMat)
      (by show memLen n F.e+phys F.e (Problem18IMPBoundaryCyclicLayout20261002.matrix n)<B
          have:=hw.memLen;pomega))
    (by rw [← vSB];exact byteEval _ (hsetc s5 _ _ hc5).1 (hsete s5 _ _ he5).1 hw.bSB)
    (by pomega) (by have:=hw.memLen;pomega) (by pomega) (by rw [hpair5];pomega)
    (by rw [hl5'];exact hsB)
    (by intro k hk;rw [hpair5,Nat.add_assoc];have:=hpBk _ (show phys F.e
          (Problem18IMPBoundaryCyclicLayout20261002.matrix n)+k < memLen n F.e by pomega);pomega)
  have hpair6 : s6.arrs pairBank=τ0.arrs pairBank := by rw [ha6 _ (by decide),hpair5]
  have hc6 : s6.vars colsR=n := by rw [hv6 _ (by decide)];exact hc5
  have he6 : s6.vars canonical.e=F.e := by rw [hv6 _ (by decide)];exact he5
  have hl6' : (s6.arrs canonical.mem).length=memLen n F.e := by rw [hl6];exact hl5'
  -- copy 3
  obtain ⟨s7,r7,hcp7,ho7,ha7,hl7,hv7,hi7,hou7⟩:=copyBlock_run (src:=pairBank) (dst:=canonical.mem)
    (by decide) (cntE:=nE) (sbE:=byteE Problem18IMPBoundaryPhaseMetadata20261002.S.candidate)
    (dbE:=byteE sTAS) (B:=B) (n:=n*F.e)
    (sourceBase:=phys F.e (Problem18IMPBoundaryCyclicLayout20261002.candidate n))
    (targetBase:=phys F.e (sTA n)) s6
    (by rw [← vn];exact sizeEval nWS hc6 he6 hw.nW)
    (by rw [← vC];exact byteEval _ (hsetc s6 _ 0 hc6).2 (hsete s6 _ 0 he6).2 hw.bCand)
    (by rw [← vTA];exact byteEval _ (hsetc s6 _ _ hc6).1 (hsete s6 _ _ he6).1 hw.bTA)
    (by pomega) (by pomega) (by pomega) (by rw [hpair6];pomega) (by rw [hl6'];exact hsTA)
    (by intro k hk;rw [hpair6];have:=hpA _ (show phys F.e
          (Problem18IMPBoundaryCyclicLayout20261002.candidate n)+k < memLen n F.e by pomega);pomega)
  have hpair7 : s7.arrs pairBank=τ0.arrs pairBank := by rw [ha7 _ (by decide),hpair6]
  have hc7 : s7.vars colsR=n := by rw [hv7 _ (by decide)];exact hc6
  have he7 : s7.vars canonical.e=F.e := by rw [hv7 _ (by decide)];exact he6
  have hl7' : (s7.arrs canonical.mem).length=memLen n F.e := by rw [hl7];exact hl6'
  -- copy 4
  obtain ⟨s8,r8,hcp8,ho8,ha8,hl8,hv8,hi8,hou8⟩:=copyBlock_run (src:=pairBank) (dst:=canonical.mem)
    (by decide) (cntE:=nE)
    (sbE:=.bin .add memLenExpr (byteE Problem18IMPBoundaryPhaseMetadata20261002.S.candidate))
    (dbE:=byteE sTBS) (B:=B) (n:=n*F.e)
    (sourceBase:=memLen n F.e+phys F.e (Problem18IMPBoundaryCyclicLayout20261002.candidate n))
    (targetBase:=phys F.e (sTB n)) s7
    (by rw [← vn];exact sizeEval nWS hc7 he7 hw.nW)
    (evalB_bin (op:=.add)
      (memLenExpr_eval (hsetc s7 _ 0 hc7).2 (hsete s7 _ 0 he7).2 (by have:=hw.memLen;pomega))
      (by rw [← vC];exact byteEval _ (hsetc s7 _ 0 hc7).2 (hsete s7 _ 0 he7).2 hw.bCand)
      (by show memLen n F.e+phys F.e (Problem18IMPBoundaryCyclicLayout20261002.candidate n)<B
          have:=hw.memLen;pomega))
    (by rw [← vTB];exact byteEval _ (hsetc s7 _ _ hc7).1 (hsete s7 _ _ he7).1 hw.bTB)
    (by pomega) (by have:=hw.memLen;pomega) (by pomega) (by rw [hpair7];pomega)
    (by rw [hl7'];exact hsTB)
    (by intro k hk;rw [hpair7,Nat.add_assoc];have:=hpBk _ (show phys F.e
          (Problem18IMPBoundaryCyclicLayout20261002.candidate n)+k < memLen n F.e by pomega);pomega)
  have hc8 : s8.vars colsR=n := by rw [hv8 _ (by decide)];exact hc7
  have hl8' : (s8.arrs canonical.mem).length=memLen n F.e := by rw [hl8];exact hl7'
  -- register frame
  have hvars : ∀x,x∉setupRegs → s8.vars x=τ0.vars x := by
    intro x hx
    have h1 : x∉copyRegs := fun h=>hx (by simp only [setupRegs,List.mem_append];exact Or.inr h)
    have h2 : x≠wsR := fun h=>hx (by simp [setupRegs,h])
    have h3 : x≠fzI := fun h=>hx (by simp [setupRegs,h])
    have h4 : x≠fzC := fun h=>hx (by simp [setupRegs,h])
    have h5 : x≠fzD := fun h=>hx (by simp [setupRegs,h])
    rw [hv8 x h1,hv7 x h1,hv6 x h1,hv5 x h1,hv4 x h3]
    simp only [s3,s2,s1,vars_setVar,if_neg h2,if_neg h4,if_neg h5]
  have harr : ∀a,a≠canonical.mem → s8.arrs a=τ0.arrs a := by
    intro a ha
    rw [ha8 a ha,ha7 a ha,ha6 a ha,ha5 a ha,ha4 a ha]
    simp [s3,s2,s1]
  -- memory: the four copied blocks and the cleared remainder
  have hmem8 : ∀j,(j<phys F.e (sTB n) ∨ phys F.e (sTB n)+n*F.e ≤ j) →
      (s8.arrs canonical.mem).getD j 0=(s7.arrs canonical.mem).getD j 0 := fun j hj=>ho8 j hj
  have hmem7 : ∀j,(j<phys F.e (sTA n) ∨ phys F.e (sTA n)+n*F.e ≤ j) →
      (s7.arrs canonical.mem).getD j 0=(s6.arrs canonical.mem).getD j 0 := fun j hj=>ho7 j hj
  have hmem6 : ∀j,(j<phys F.e (sSB n) ∨ phys F.e (sSB n)+n*n*F.e ≤ j) →
      (s6.arrs canonical.mem).getD j 0=(s5.arrs canonical.mem).getD j 0 := fun j hj=>ho6 j hj
  have hmem5 : ∀j,(j<phys F.e (sSA n) ∨ phys F.e (sSA n)+n*n*F.e ≤ j) →
      (s5.arrs canonical.mem).getD j 0=(s4.arrs canonical.mem).getD j 0 := fun j hj=>ho5 j hj
  have hlow : ∀j,j<phys F.e (sSA n) →
      (s8.arrs canonical.mem).getD j 0=(s4.arrs canonical.mem).getD j 0 := by
    intro j hj
    rw [hmem8 j (Or.inl (by pomega)),hmem7 j (Or.inl (by pomega)),hmem6 j (Or.inl (by pomega)),
      hmem5 j (Or.inl hj)]
  have hmodw : ∀i:Fin F.e,(s8.arrs canonical.mem).getD i.val 0=(F.modulus i).val := by
    intro i
    have hk:=i.isLt
    rw [hlow i.val (by pomega),hmem4 i.val hk]
    have := hS.base.modulus_value i
    rw [hmod,Nat.zero_add] at this
    exact this
  have hcoef : ∀j<(s8.arrs canonical.mem).length,(s8.arrs canonical.mem).getD j 0<F.p := by
    intro j hj
    rw [hl8'] at hj
    by_cases d4 : phys F.e (sTB n) ≤ j ∧ j<phys F.e (sTB n)+n*F.e
    · obtain ⟨k,rfl⟩ : ∃k,j=phys F.e (sTB n)+k := ⟨j-phys F.e (sTB n),by pomega⟩
      rw [hcp8 k (by pomega),hpair7,Nat.add_assoc]
      exact hpBk _ (by pomega)
    rw [hmem8 j (by pomega)]
    by_cases d3 : phys F.e (sTA n) ≤ j ∧ j<phys F.e (sTA n)+n*F.e
    · obtain ⟨k,rfl⟩ : ∃k,j=phys F.e (sTA n)+k := ⟨j-phys F.e (sTA n),by pomega⟩
      rw [hcp7 k (by pomega),hpair6]
      exact hpA _ (by pomega)
    rw [hmem7 j (by pomega)]
    by_cases d2 : phys F.e (sSB n) ≤ j ∧ j<phys F.e (sSB n)+n*n*F.e
    · obtain ⟨k,rfl⟩ : ∃k,j=phys F.e (sSB n)+k := ⟨j-phys F.e (sSB n),by pomega⟩
      rw [hcp6 k (by pomega),hpair5,Nat.add_assoc]
      exact hpBk _ (by pomega)
    rw [hmem6 j (by pomega)]
    by_cases d1 : phys F.e (sSA n) ≤ j ∧ j<phys F.e (sSA n)+n*n*F.e
    · obtain ⟨k,rfl⟩ : ∃k,j=phys F.e (sSA n)+k := ⟨j-phys F.e (sSA n),by pomega⟩
      rw [hcp5 k (by pomega),hpair4]
      exact hpA _ (by pomega)
    rw [hmem5 j (by pomega)]
    by_cases d0 : j<F.e
    · rw [hmem4 j d0]
      have := hS.base.modulus_value ⟨j,d0⟩
      rw [hmod,Nat.zero_add] at this
      rw [this];exact (F.modulus ⟨j,d0⟩).isLt
    · obtain ⟨k,rfl⟩ : ∃k,j=F.e+k := ⟨j-F.e,by pomega⟩
      rw [hz4 k (by pomega)]
      exact F.prime.pos
  have he8 : s8.vars canonical.e=F.e := by rw [hvars _ (by decide)];exact he0
  have hp8 : s8.vars canonical.p=F.p := by rw [hvars _ (by decide)];exact hS.base.prime
  have hm8 : s8.vars canonical.modBase=0 := by rw [hvars _ (by decide)];exact hmod
  have hx8 : s8.vars canonical.exp<B := by rw [hvars _ (by decide)];exact hS.base.exp_word
  have hscr : s8.arrs canonical.scratch=τ0.arrs canonical.scratch := harr _ (by decide)
  have hv : ValidMemory F B s8 := {
    degree:=he8
    prime:=hp8
    arithmetic_word:=hS.base.arithmetic_word
    inverse_word:=hS.base.inverse_word
    memory_word:=by rw [hl8'];exact hLB
    scratch_word:=by rw [hscr];exact hS.base.scratch_word
    scratch_fit:=by rw [hscr];have:=hS.base.scratch_fit;pomega
    modulus_fit:=by rw [hm8,hl8',hL];pomega
    modulus_value:=by
      intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      rw [hm8,Nat.zero_add]
      exact hmodw i
    coefficients:=hcoef }
  have hws8 : s8.vars wsR=F.e+1 := by
    have h1 : wsR∉copyRegs := by decide
    rw [hv8 _ h1,hv7 _ h1,hv6 _ h1,hv5 _ h1,hv4 _ (by decide)]
    simp only [s3,s2,s1,vars_setVar,if_neg (show wsR≠fzC by decide),if_neg (show wsR≠fzD by decide)]
    simp
  have hbase : Base F canonical B s8 := {
    names:=hS.base.names
    degree:=he8
    prime:=hp8
    arithmetic_word:=hS.base.arithmetic_word
    inverse_word:=hS.base.inverse_word
    memory_word:=by rw [hl8'];exact hLB
    scratch_word:=by rw [hscr];exact hS.base.scratch_word
    scratch_fit:=by rw [hscr];exact hS.base.scratch_fit
    modulus_fit:=by rw [hm8,hl8',hL];pomega
    modulus_value:=by
      intro i
      rw [hm8,Nat.zero_add]
      exact hmodw i
    exp_word:=hx8
    priv:=hS.base.priv }
  have hslots : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B s8 :=
    Problem18IMPSlotsMemory20261001.slots_of_valid F hv hbase (by decide)
      (by rw [hws8,hl8',hL]) (Or.inl (by simp [hm8,hws8])) hS.slots_word
  refine ⟨s8,_,r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8)))))),?_,?_,hvars,harr,?_,?_⟩
  · unfold setupCost
    simp only [Expr.size]
    have : n*n*F.e ≤ memLen n F.e := by pomega
    have : n*F.e ≤ memLen n F.e := by pomega
    pomega
  · refine ⟨hv,hslots,hws8,hl8',?_,?_,?_,?_,?_⟩
    · intro k hk
      have hS1 : 1 ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := by
        unfold oddEnd r0 at hEnd;pomega
      have hS2:=Nat.mul_le_mul_right F.e hS1
      rw [hlow _ (by pomega),show F.e+1+k=F.e+(1+k) by pomega,hz4 (1+k) (by rw [hL];pomega)]
    · funext i j
      rw [← hA.matrix i j]
      unfold Problem18IMPMatrixMemory20261001.matrix pairSlot
      congr 1;funext t
      have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
      have hle:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at hle
      have ht:=t.isLt
      have hcomm : F.e*(n*n)=n*n*F.e := by ring
      unfold slice Problem18IMPMatrixMemory20261001.address
      rw [hmem8 _ (Or.inl (by pomega)),hmem7 _ (Or.inl (by pomega)),hmem6 _ (Or.inl (by pomega))]
      rw [show phys F.e (sSA n)+F.e*(i.val*n+j.val)+t.val=
        phys F.e (sSA n)+(F.e*(i.val*n+j.val)+t.val) by pomega,
        hcp5 _ (by pomega),hpair4]
      congr 1
      unfold phys;ring
    · funext i j
      rw [← hB.matrix i j]
      unfold Problem18IMPMatrixMemory20261001.matrix pairSlot
      congr 1;funext t
      have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
      have hle:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at hle
      have ht:=t.isLt
      have hcomm : F.e*(n*n)=n*n*F.e := by ring
      unfold slice Problem18IMPMatrixMemory20261001.address
      rw [hmem8 _ (Or.inl (by pomega)),hmem7 _ (Or.inl (by pomega))]
      rw [show phys F.e (sSB n)+F.e*(i.val*n+j.val)+t.val=
        phys F.e (sSB n)+(F.e*(i.val*n+j.val)+t.val) by pomega,
        hcp6 _ (by pomega),hpair5]
      congr 1
      unfold phys;ring
    · intro i
      rw [← hA.vector i]
      unfold Problem18IMPBoundaryKrylov20261001.value pairSlot
      congr 1;funext t
      have hi:=i.isLt
      have hle:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at hle
      have ht:=t.isLt
      have hcm : F.e*n=n*F.e := by ring
      unfold slice
      rw [hmem8 _ (Or.inl (by simp;pomega))]
      rw [show phys F.e (sTA n)+F.e*(0*n+i.val)+t.val=
        phys F.e (sTA n)+(F.e*i.val+t.val) by simp;pomega,
        hcp7 _ (by pomega),hpair6]
      congr 1
      unfold phys;ring
    · intro i
      rw [← hB.vector i]
      unfold Problem18IMPBoundaryKrylov20261001.value pairSlot
      congr 1;funext t
      have hi:=i.isLt
      have hle:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at hle
      have ht:=t.isLt
      have hcm : F.e*n=n*F.e := by ring
      unfold slice
      rw [show phys F.e (sTB n)+F.e*(0*n+i.val)+t.val=
        phys F.e (sTB n)+(F.e*i.val+t.val) by simp;pomega,
        hcp8 _ (by pomega),hpair7]
      congr 1
      unfold phys;ring
  · rw [hi8,hi7,hi6,hi5,hi4];simp [s3,s2,s1]
  · rw [hou8,hou7,hou6,hou5,hou4];simp [s3,s2,s1]

end Mathproof.Problem18PairBoundaryOddSetup20261004
end

