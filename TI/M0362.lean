/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0277
public import TI.M0322

@[expose] public section
set_option linter.all false

-- Module 349/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullMultiplyMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev ClosedMulLabel := MulPipelineLabel Unit

noncomputable local instance : DecidableEq ClosedMulLabel := Classical.decEq _

def closedMulProgram : ClosedMulLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) ClosedMulLabel
      InterpreterMacroState :=
  mulPipelineProgram () (fun _ => .halt)

def closedMulDone : ClosedMulLabel :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))

@[simp] theorem closedMulProgram_done :
    closedMulProgram closedMulDone = .halt := rfl

abbrev FullMulFinishLabel (R : Type) := Sum DiscardLabel R
abbrev FullMulLabel (R : Type) := Sum ClosedMulLabel (FullMulFinishLabel R)

def fullMulFinishProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work7)
      FullInterpreterState.moveLens discardProgram .done returnLabel)
    right

noncomputable def fullMulProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram
    (lensPhaseLeft coreIdentityRenaming FullInterpreterState.macroLens
      closedMulProgram closedMulDone (Sum.inl DiscardLabel.loop))
    (fullMulFinishProgram returnLabel right)

def mulInitialLocal (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) ClosedMulLabel
      InterpreterMacroState :=
  lensRenamedCfg (Λx := MulZeroLabel Unit)
    (symbolMoveCoreRenaming .work0 .work1 (by decide))
    InterpreterMacroState.moveLens
    (symbolMoveLocalCfg .loop
      ((fixedBits w b).reverse.map SparseSymbol.bit) [])
    default (mulPipelineBase w a (operandBoundaryBase w a m base))

def mulFinalLocal (w a b : Nat) (final : List Bool)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) ClosedMulLabel
      InterpreterMacroState :=
  mulPipelineFinalCfg () final (fixedBits w (a * b))
    (operandBoundaryBase w a m base)

theorem mul_discard_bridge {N : Nat} {R : Type}
    (w a b : Nat) (final : List Bool) (hfinal : final.length = w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N)
    (ambientStacks : CoreStack -> List SparseSymbol) :
    phaseReturnCfg coreIdentityRenaming FullInterpreterState.macroLens
      (Sum.inl DiscardLabel.loop : FullMulFinishLabel R)
      (mulFinalLocal w a b final m base) ambient ambientStacks =
    lensRenamedCfg (discardCoreRenaming .work7)
      FullInterpreterState.moveLens
      (discardCfg .loop (final.reverse.map SparseSymbol.bit))
      (FullInterpreterState.macroLens.put ambient
        (mulFinalLocal w a b final m base).var)
      (operandBoundaryBase w ((a * b) % 2 ^ w) m base) := by
  dsimp [mulFinalLocal, mulPipelineFinalCfg]
  simp [phaseReturnCfg, lensRenamedCfg, coreIdentityRenaming,
    discardCoreRenaming, discardCfg, discardStacks, mulClearedBase,
    operandBoundaryBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, renamedStacks,
    fixedBits_mod_word]
  constructor
  · rfl
  · funext k
    cases k <;> simp [mulClearedBase, operandBoundaryBase,
      discardCoreRenaming, discardCfg, discardStacks,
      symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
      symbolMoveStacks, renamedStacks, fixedBits_mod_word, hfinal]
      <;> rfl

theorem fullMul_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (hw : 0 < w) (hb : b < 2 ^ w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (ambient : FullInterpreterState N) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step (fullMulProgram returnLabel right)))^[
        mulRunTime (fixedBits w b) w + 7 * w + 15])
        (some (lensRenamedCfg coreIdentityRenaming
          FullInterpreterState.macroLens (mulInitialLocal w a b m base)
          ambient (operandResultBase w a b m base))) =
      some (mapLabelCfg (fun l : FullMulFinishLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
          (cleanReturnCfg returnLabel finalState
            (operandBoundaryBase w ((a * b) % 2 ^ w) m base)))) := by
  rcases mulPipeline_correct () (fun _ => .halt) w a b hw hb
      (operandBoundaryBase w a m base) with ⟨final, hfinal, hsmall⟩
  change _ = some (mulFinalLocal w a b final m base) at hsmall
  have hmul := run_lensPhase_to_right coreIdentityRenaming
    FullInterpreterState.macroLens closedMulProgram closedMulDone
    closedMulProgram_done (Sum.inl DiscardLabel.loop)
    (fullMulFinishProgram returnLabel right) hsmall rfl ambient
    (operandResultBase w a b m base)
  rw [mul_discard_bridge (R := R) w a b final hfinal m base ambient
    (operandResultBase w a b m base)] at hmul
  let stateAfterMul := FullInterpreterState.macroLens.put ambient
    (mulFinalLocal w a b final m base).var
  have hdiscard := run_lensPhase_to_right (discardCoreRenaming .work7)
    FullInterpreterState.moveLens discardProgram .done (by rfl)
    returnLabel right
    (discard_correct (final.reverse.map SparseSymbol.bit)) rfl
    stateAfterMul (operandBoundaryBase w ((a * b) % 2 ^ w) m base)
  simp only [List.length_map, List.length_reverse, hfinal] at hdiscard
  rw [discard_loadReturn_bridge returnLabel w a
    ((a * b) % 2 ^ w) m base stateAfterMul] at hdiscard
  have hchain := chain_liftRightProgram
    (lensPhaseLeft coreIdentityRenaming FullInterpreterState.macroLens
      closedMulProgram closedMulDone (Sum.inl DiscardLabel.loop))
    (fullMulFinishProgram returnLabel right) hmul hdiscard
  refine ⟨FullInterpreterState.moveLens.put stateAfterMul default, ?_⟩
  have htime : mulRunTime (fixedBits w b) w + 7 * w + 15 =
      (mulRunTime (fixedBits w b) w + 6 * w + 12 + 1) +
        (w + 1 + 1) := by omega
  rw [htime]
  simpa [fullMulProgram, mulInitialLocal, stateAfterMul] using hchain

end Lax51Proofs.RamToTM
end

-- Module 350/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMultiplyInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive MulResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev MulInstructionTailLabel (R : Type) :=
  Sum MulResetLabel (FullMulLabel R)

abbrev MulInstructionLabel (o : Op) (R : Type) :=
  OperandEvalLabel o (MulInstructionTailLabel R)

def mulResetProgram {N : Nat} {R : Type} : MulResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulInstructionTailLabel R) (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.macroLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl (Sum.inl SymbolMoveLabel.loop))

noncomputable def mulInstructionTailProgram {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram mulResetProgram (fullMulProgram returnLabel right)

noncomputable def mulInstructionProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  operandEvalProgram o (Sum.inl MulResetLabel.reset)
    (mulInstructionTailProgram returnLabel right)

theorem mulReset_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (mulInstructionTailProgram returnLabel right)
      (cleanReturnCfg (Sum.inl MulResetLabel.reset)
        state (operandResultBase w a b m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
        (mulInitialLocal w a b m base) state
        (operandResultBase w a b m base))) := by
  simp [mulInstructionTailProgram, mulResetProgram, cleanReturnCfg,
    mapLabelCfg, liftRightProgram, TM2.step, lensRenamedCfg,
    mulInitialLocal, coreIdentityRenaming]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [mulInitialLocal, lensRenamedCfg, renamedStacks,
        coreIdentityRenaming, mulPipelineBase, operandBoundaryBase,
        operandResultBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
        symbolMoveLocalCfg, symbolMoveStacks, List.map_reverse]

def mulInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + w * (5 * w + 8) + 7 * w + 17

theorem mulInstruction_correct {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (hw : 0 < w)
    (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= mulInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (mulInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := MulInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullMulLabel R => Sum.inr l)
          (mapLabelCfg (fun l : FullMulFinishLabel R => Sum.inr l)
            (mapLabelCfg (fun l : R => Sum.inr l)
              (cleanReturnCfg returnLabel finalState
                (operandBoundaryBase w
                  ((a * operandWordValue w o m) % 2 ^ w) m base)))))) := by
  have hb := operandWordValue_lt w o m
  rcases operandEval_correct o hN w a m hm
      (Sum.inl MulResetLabel.reset)
      (mulInstructionTailProgram returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  have hresetStep := mulReset_step returnLabel right w a
    (operandWordValue w o m) m base operandState
  have hreset :
      ((fun x => x.bind (TM2.step
        (mulInstructionTailProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl MulResetLabel.reset)
          operandState
          (operandResultBase w a (operandWordValue w o m) m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg coreIdentityRenaming FullInterpreterState.macroLens
          (mulInitialLocal w a (operandWordValue w o m) m base)
          operandState
          (operandResultBase w a (operandWordValue w o m) m base))) := by
    simpa using hresetStep
  rcases fullMul_correct returnLabel right w a (operandWordValue w o m)
      hw hb m base operandState with ⟨mulState, hmul⟩
  have htail := chain_liftRightProgram mulResetProgram
    (fullMulProgram returnLabel right) hreset hmul
  have hlift := transport_iterate_operand_right o
    (Sum.inl MulResetLabel.reset)
    (mulInstructionTailProgram returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (MulInstructionLabel o R) (FullInterpreterState N)) =>
      x.bind (TM2.step (mulInstructionProgram o returnLabel right)))
    hoperand hlift
  let mulSteps := mulRunTime (fixedBits w (operandWordValue w o m)) w +
    7 * w + 15
  refine ⟨operandSteps + (1 + mulSteps), ?_, mulState, ?_⟩
  · have hrun := mulMachine_fixed_time_le w (operandWordValue w o m)
    simp [mulInstructionBound, mulSteps]
    omega
  · simpa [mulInstructionProgram, mulInstructionTailProgram, mulSteps]
      using hchain

end Lax51Proofs.RamToTM
end

-- Module 351/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMWriteInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive WriteResetLabel | reset
  deriving DecidableEq, Fintype, Inhabited
inductive WriteFinishLabel | finish
  deriving DecidableEq, Fintype, Inhabited

abbrev WriteAfterLabel (R : Type) := Sum WriteFinishLabel R
abbrev WriteMove2Label (R : Type) := Sum SymbolMoveLabel (WriteAfterLabel R)
abbrev WriteMove1Label (R : Type) := Sum SymbolMoveLabel (WriteMove2Label R)
abbrev WriteTailLabel (R : Type) := Sum WriteResetLabel (WriteMove1Label R)
abbrev WriteInstructionLabel (o : Op) (R : Type) :=
  OperandEvalLabel o (WriteTailLabel R)

def writeResultBase (w accumulator value : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .output => .wordEnd ::
      (fixedBits w value).reverse.map SparseSymbol.bit ++ base .output
  | .work0 | .work1 | .work2 | .work3
  | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def writeFinishProgram {N : Nat} {R : Type} (returnLabel : R) :
    WriteFinishLabel -> TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (WriteAfterLabel R) (FullInterpreterState N)
  | .finish => .push .output (fun _ => .wordEnd) <|
      .goto fun _ => Sum.inr returnLabel

def writeAfterProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram (writeFinishProgram returnLabel) right

def writeMove2Program {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram
    (lensPhaseLeft (symbolMoveCoreRenaming .work1 .output (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl WriteFinishLabel.finish))
    (writeAfterProgram returnLabel right)

def writeMove1Program {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram
    (lensPhaseLeft (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (writeMove2Program returnLabel right)

def writeResetProgram {N : Nat} {R : Type} : WriteResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (WriteTailLabel R) (FullInterpreterState N)
  | .reset => .load (fun s => FullInterpreterState.moveLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl SymbolMoveLabel.loop)

def writeTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  liftRightProgram writeResetProgram (writeMove1Program returnLabel right)

def writeInstructionProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :=
  operandEvalProgram o (Sum.inl WriteResetLabel.reset)
    (writeTailProgram returnLabel right)

def writeMove1Base (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :=
  operandResultBase w accumulator value m base

def writeMove2Base (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work1 => (fixedBits w value).map SparseSymbol.bit
  | .work0 | .work2 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def writeBeforeFinishBase (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .output => (fixedBits w value).reverse.map SparseSymbol.bit ++ base .output
  | .work0 | .work1 | .work2 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

theorem writeReset_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    ((fun o => o.bind (TM2.step (writeTailProgram returnLabel right)))^[1])
      (some (cleanReturnCfg (Sum.inl WriteResetLabel.reset) state
        (operandResultBase w accumulator value m base))) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg
        (symbolMoveCoreRenaming .work0 .work1 (by decide))
        FullInterpreterState.moveLens
        (symbolMoveLocalCfg .loop
          ((fixedBits w value).reverse.map SparseSymbol.bit) [])
        (FullInterpreterState.moveLens.put state default)
        (writeMove1Base w accumulator value m base))) := by
  simp [writeTailProgram, writeResetProgram, cleanReturnCfg, liftRightProgram,
    mapLabelCfg, TM2.step, lensRenamedCfg, writeMove1Base,
    operandResultBase, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks]
  constructor
  · rfl
  · funext k
    cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
      operandResultBase, writeMove1Base]

theorem writeMove1_bridge {N : Nat} {R : Type}
    (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl SymbolMoveLabel.loop : WriteMove2Label R)
      (symbolMoveLocalCfg .done []
        ((fixedBits w value).map SparseSymbol.bit))
      state (writeMove1Base w accumulator value m base) =
    lensRenamedCfg (symbolMoveCoreRenaming .work1 .output (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((fixedBits w value).map SparseSymbol.bit) (base .output))
      (FullInterpreterState.moveLens.put state default)
      (writeMove2Base w accumulator value m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, writeMove1Base, writeMove2Base,
    operandResultBase, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks]
  constructor
  · rfl
  · funext k
    cases k <;> simp [writeMove1Base, writeMove2Base, operandResultBase,
      renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      symbolMoveLocalCfg, symbolMoveStacks]

theorem writeMove2_finish_bridge {N : Nat} {R : Type}
    (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg (symbolMoveCoreRenaming .work1 .output (by decide))
      FullInterpreterState.moveLens
      (Sum.inl WriteFinishLabel.finish : WriteAfterLabel R)
      (symbolMoveLocalCfg .done []
        (((fixedBits w value).map SparseSymbol.bit).reverse ++ base .output))
      state (writeMove2Base w accumulator value m base) =
    cleanReturnCfg (Sum.inl WriteFinishLabel.finish)
      (FullInterpreterState.moveLens.put state default)
      (writeBeforeFinishBase w accumulator value m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    writeMove2Base, writeBeforeFinishBase, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks]
  funext k
  cases k <;> simp [writeMove2Base, writeBeforeFinishBase,
    renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks]

theorem writeFinish_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    TM2.step (writeAfterProgram returnLabel right)
      (cleanReturnCfg (Sum.inl WriteFinishLabel.finish) state
        (writeBeforeFinishBase w accumulator value m base)) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel state
        (writeResultBase w accumulator value m base))) := by
  simp [writeAfterProgram, writeFinishProgram, cleanReturnCfg,
    liftRightProgram, TM2.step, mapLabelCfg, writeBeforeFinishBase,
    writeResultBase, Function.update]
  congr 2
  funext k
  cases k <;> simp [writeBeforeFinishBase, writeResultBase, Function.update]

theorem writeTail_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step (writeTailProgram returnLabel right)))^[
        2 * w + 6])
        (some (cleanReturnCfg (Sum.inl WriteResetLabel.reset) state
          (operandResultBase w accumulator value m base))) =
      some (mapLabelCfg (fun l : WriteMove1Label R => Sum.inr l)
        (mapLabelCfg (fun l : WriteMove2Label R => Sum.inr l)
          (mapLabelCfg (fun l : WriteAfterLabel R => Sum.inr l)
            (mapLabelCfg (fun l : R => Sum.inr l)
              (cleanReturnCfg returnLabel finalState
                (writeResultBase w accumulator value m base)))))) := by
  have h0 := writeReset_correct returnLabel right w accumulator value m base state
  simp only [List.map_reverse] at h0
  let state0 := FullInterpreterState.moveLens.put state default
  have h1 := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work0 .work1 (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (writeMove2Program returnLabel right)
    (symbolMoveLocal_correct
      ((fixedBits w value).reverse.map SparseSymbol.bit) []) rfl
    state0 (writeMove1Base w accumulator value m base)
  simp only [List.length_map, List.length_reverse, fixedBits_length,
    List.append_nil, List.map_reverse, List.reverse_reverse] at h1
  rw [writeMove1_bridge (R := R) w accumulator value m base state0] at h1
  let state1 := FullInterpreterState.moveLens.put state0 default
  have h2 := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work1 .output (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl WriteFinishLabel.finish) (writeAfterProgram returnLabel right)
    (symbolMoveLocal_correct ((fixedBits w value).map SparseSymbol.bit)
      (base .output)) rfl
    state1 (writeMove2Base w accumulator value m base)
  simp only [List.length_map, fixedBits_length, List.map_reverse] at h2
  rw [writeMove2_finish_bridge (R := R) w accumulator value m base state1] at h2
  have h3 :
      ((fun o => o.bind (TM2.step (writeAfterProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl WriteFinishLabel.finish)
          (FullInterpreterState.moveLens.put state1 default)
          (writeBeforeFinishBase w accumulator value m base))) =
      some (mapLabelCfg Sum.inr
        (cleanReturnCfg returnLabel
          (FullInterpreterState.moveLens.put state1 default)
          (writeResultBase w accumulator value m base))) := by
    simpa using writeFinish_step returnLabel right w accumulator value m base
      (FullInterpreterState.moveLens.put state1 default)
  have h23 := chain_liftRightProgram
    (lensPhaseLeft (symbolMoveCoreRenaming .work1 .output (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl WriteFinishLabel.finish))
    (writeAfterProgram returnLabel right) h2 h3
  have h123 := chain_liftRightProgram
    (lensPhaseLeft (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (writeMove2Program returnLabel right) h1 h23
  have h := chain_liftRightProgram writeResetProgram
    (writeMove1Program returnLabel right) h0 h123
  refine ⟨FullInterpreterState.moveLens.put state1 default, ?_⟩
  have htime : 2 * w + 6 = 1 + ((w + 2) + ((w + 2) + 1)) := by omega
  rw [htime]
  simpa [writeTailProgram, writeMove1Program, writeMove2Program,
    state0, state1] using h

def writeInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 2 * w + 6

theorem writeInstruction_correct {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= writeInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (writeInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg (R := WriteTailLabel R)
          o hN w accumulator m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : WriteMove1Label R => Sum.inr l)
          (mapLabelCfg (fun l : WriteMove2Label R => Sum.inr l)
            (mapLabelCfg (fun l : WriteAfterLabel R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel finalState
                  (writeResultBase w accumulator
                    (operandWordValue w o m) m base))))))) := by
  rcases operandEval_correct o hN w accumulator m hm
      (Sum.inl WriteResetLabel.reset) (writeTailProgram returnLabel right)
      state base with ⟨operandSteps, operandBound, operandState, hoperand⟩
  rcases writeTail_correct returnLabel right w accumulator
      (operandWordValue w o m) m base operandState with
    ⟨writeState, hwrite⟩
  have hlift := transport_iterate_operand_right o
    (Sum.inl WriteResetLabel.reset) (writeTailProgram returnLabel right) hwrite
  have hchain := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (WriteInstructionLabel o R) (FullInterpreterState N)) =>
      x.bind (TM2.step (writeInstructionProgram o returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (2 * w + 6), ?_, writeState, ?_⟩
  · simp [writeInstructionBound]
    omega
  · simpa [writeInstructionProgram] using hchain

theorem encodeOutputStack_append_one (w : Nat) (out : List Nat) (value : Nat) :
    encodeOutputStack w (out ++ [value]) =
      .wordEnd :: (fixedBits w value).reverse.map SparseSymbol.bit ++
        encodeOutputStack w out := by
  simp [encodeOutputStack, encodeWordList, encodeFixedWord,
    List.reverse_append, List.map_reverse, List.append_assoc]

theorem writeResultBase_coreStacks (w value : Nat) (s : SparseState) :
    writeResultBase w s.acc value s.mem (coreStacks w s) =
      coreStacks w { s with out := s.out ++ [value] } := by
  funext k
  cases k <;> simp [writeResultBase, coreStacks, encodeMemoryStack,
    encodeAccumulator, encodeOutputStack_append_one]

end Lax51Proofs.RamToTM
end

-- Module 352/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCopyStackMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive CopyStack | source | destination | backup
  deriving DecidableEq, Fintype, Inhabited

inductive CopyLabel | scan | restore | done
  deriving DecidableEq, Fintype, Inhabited

def copyProgram : CopyLabel ->
    TM2.Stmt (fun _ : CopyStack => SparseSymbol) CopyLabel SymbolMoveControl
  | .scan =>
      .pop .source (fun s a => { s with held := a }) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .restore)
        (.push .destination (fun s => s.held.getD default) <|
          .push .backup (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .scan)
  | .restore =>
      .pop .backup (fun s a => { s with held := a }) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .done)
        (.push .source (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .restore)
  | .done => .halt

def copyStacks (source destination backup : List SparseSymbol) :
    CopyStack -> List SparseSymbol
  | .source => source
  | .destination => destination
  | .backup => backup

def copyCfgState (label : CopyLabel) (state : SymbolMoveControl)
    (source destination backup : List SparseSymbol) :
    TM2.Cfg (fun _ : CopyStack => SparseSymbol) CopyLabel SymbolMoveControl where
  l := some label
  var := state
  stk := copyStacks source destination backup

def copyCfg (label : CopyLabel)
    (source destination backup : List SparseSymbol) :=
  copyCfgState label default source destination backup

@[simp] theorem copy_step_scan_cons (a : SparseSymbol) (xs ys bs : List SparseSymbol) :
    TM2.step copyProgram (copyCfg .scan (a :: xs) ys bs) =
      some (copyCfg .scan xs (a :: ys) (a :: bs)) := by
  simp [copyProgram, copyCfg, copyCfgState, copyStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem copy_step_scan_nil (ys bs : List SparseSymbol) :
    TM2.step copyProgram (copyCfg .scan [] ys bs) =
      some (copyCfg .restore [] ys bs) := by
  simp [copyProgram, copyCfg, copyCfgState, copyStacks]

@[simp] theorem copy_step_restore_cons (a : SparseSymbol) (xs ys bs : List SparseSymbol) :
    TM2.step copyProgram (copyCfg .restore xs ys (a :: bs)) =
      some (copyCfg .restore (a :: xs) ys bs) := by
  simp [copyProgram, copyCfg, copyCfgState, copyStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem copy_step_restore_nil (xs ys : List SparseSymbol) :
    TM2.step copyProgram (copyCfg .restore xs ys []) =
      some (copyCfg .done xs ys []) := by
  simp [copyProgram, copyCfg, copyCfgState, copyStacks]

private theorem chain_copy {X : Type} (step : X -> X)
    {a b c : X} {m n : Nat} (h1 : (step^[m]) a = b)
    (h2 : (step^[n]) b = c) : (step^[m + n]) a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

theorem copy_scan_iterate (xs : List SparseSymbol) (ys bs : List SparseSymbol) :
    ((fun o => o.bind (TM2.step copyProgram))^[xs.length])
      (some (copyCfg .scan xs ys bs)) =
    some (copyCfg .scan [] (xs.reverse ++ ys) (xs.reverse ++ bs)) := by
  induction xs generalizing ys bs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, copy_step_scan_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem copy_restore_iterate (xs ys bs : List SparseSymbol) :
    ((fun o => o.bind (TM2.step copyProgram))^[bs.length])
      (some (copyCfg .restore xs ys bs)) =
    some (copyCfg .restore (bs.reverse ++ xs) ys []) := by
  induction bs generalizing xs with
  | nil => rfl
  | cons a bs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, copy_step_restore_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem copy_correct (xs ys : List SparseSymbol) :
    ((fun o => o.bind (TM2.step copyProgram))^[2 * xs.length + 2])
      (some (copyCfg .scan xs ys [])) =
    some (copyCfg .done xs (xs.reverse ++ ys) []) := by
  have h0 := copy_scan_iterate xs ys []
  simp only [List.append_nil] at h0
  have h1 : ((fun o => o.bind (TM2.step copyProgram))^[1])
      (some (copyCfg .scan [] (xs.reverse ++ ys) xs.reverse)) =
      some (copyCfg .restore [] (xs.reverse ++ ys) xs.reverse) := by
    simpa using copy_step_scan_nil (xs.reverse ++ ys) xs.reverse
  have h2 := copy_restore_iterate [] (xs.reverse ++ ys) xs.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
  have h3 : ((fun o => o.bind (TM2.step copyProgram))^[1])
      (some (copyCfg .restore xs (xs.reverse ++ ys) [])) =
      some (copyCfg .done xs (xs.reverse ++ ys) []) := by
    simpa using copy_step_restore_nil xs (xs.reverse ++ ys)
  have h := chain_copy _ (chain_copy _ (chain_copy _ h0 h1) h2) h3
  have ht : 2 * xs.length + 2 = xs.length + 1 + xs.length + 1 := by omega
  rw [ht]
  exact h

def copyCoreRenaming (source destination backup : CoreStack)
    (hsd : source ≠ destination) (hsb : source ≠ backup)
    (hdb : destination ≠ backup) : StackRenaming CopyStack CoreStack where
  encode
    | .source => source
    | .destination => destination
    | .backup => backup
  decode := fun k => if k = source then some .source
    else if k = destination then some .destination
    else if k = backup then some .backup else none
  decode_encode := by
    intro k
    cases k <;> simp [hsd, hsb, hdb, Ne.symm hsd, Ne.symm hsb, Ne.symm hdb]
  encode_decode := by
    intro k' k h
    cases k <;> simp only at h ⊢
    all_goals
      split at h <;> simp_all
    all_goals
      split at h <;> simp_all
    all_goals
      split at h <;> simp_all

end Lax51Proofs.RamToTM
end

-- Module 353/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullCopyMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev FullCopyLabel (R : Type) := Sum CopyLabel R

def fullCopyProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullCopyLabel R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (FullCopyLabel R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (copyCoreRenaming .accumulator .work1 .work7 (by decide) (by decide)
        (by decide))
      FullInterpreterState.moveLens copyProgram .done returnLabel)
    right

def copyAccumulatorStacks (xs : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator => xs
  | .work1 => xs.reverse
  | .work7 => []
  | k => base k

theorem fullCopy_generic_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (xs : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg
      (copyCoreRenaming .accumulator .work1 .work7 (by decide) (by decide)
        (by decide))
      FullInterpreterState.moveLens returnLabel
      (copyCfg .done xs xs.reverse []) state base =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (copyAccumulatorStacks xs base) := by
  simp only [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg, copyCfg,
    copyCfgState]
  have hs :
      renamedStacks
        (copyCoreRenaming .accumulator .work1 .work7 (by decide) (by decide)
          (by decide))
        (copyStacks xs xs.reverse []) base = copyAccumulatorStacks xs base := by
    funext k
    cases k <;> simp [renamedStacks, copyCoreRenaming, copyStacks,
      copyAccumulatorStacks]
  rw [hs]

theorem fullCopyAccumulator_generic_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (xs : List SparseSymbol) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ((fun o => o.bind (TM2.step (fullCopyProgram returnLabel right)))^[
      2 * xs.length + 3])
      (some (lensRenamedCfg
        (copyCoreRenaming .accumulator .work1 .work7 (by decide) (by decide)
          (by decide))
        FullInterpreterState.moveLens (copyCfg .scan xs [] []) state base)) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel
        (FullInterpreterState.moveLens.put state default)
        (copyAccumulatorStacks xs base))) := by
  have h := run_lensPhase_to_right
    (copyCoreRenaming .accumulator .work1 .work7 (by decide) (by decide)
      (by decide))
    FullInterpreterState.moveLens copyProgram .done (by rfl) returnLabel right
    (copy_correct xs []) rfl state base
  simp only [List.append_nil] at h
  rw [fullCopy_generic_return_bridge returnLabel xs base state] at h
  simpa [fullCopyProgram] using h

end Lax51Proofs.RamToTM
end

-- Module 354/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullPrependMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev FullPrependLabel (R : Type) := Sum PrependCellLabel R

def fullPrependProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullPrependLabel R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (FullPrependLabel R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft prependCoreRenaming FullInterpreterState.prependLens
      prependCoreProgram .done returnLabel)
    right

def prependResultStacks (w a v : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .work0 | .work1 => []
  | .memory => encodeSparseMemory w (m.write w a v) ++ [.memoryEnd]
  | k => base k

theorem encodeSparseMemory_write (w : Nat) (m : SparseMemory) (a v : Nat) :
    encodeSparseMemory w (m.write w a v) =
      encodeSparseCell w (a, v) ++ encodeSparseMemory w m := by
  simp [SparseMemory.write, encodeSparseMemory]
  simp [encodeSparseCell, encodeFixedWord, fixedBits_mod_word]

theorem fullPrepend_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w a v : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg prependCoreRenaming FullInterpreterState.prependLens
      returnLabel
      (prependLocalCfg .done [] []
        (encodeSparseCell w (a, v) ++ (encodeSparseMemory w m ++ [.memoryEnd])))
      state
      (fun
        | .work0 => (fixedBits w a).reverse.map SparseSymbol.bit
        | .work1 => (fixedBits w v).reverse.map SparseSymbol.bit
        | .memory => encodeSparseMemory w m ++ [.memoryEnd]
        | k => base k) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.prependLens.put state default)
      (prependResultStacks w a v m base) := by
  simp only [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg, prependLocalCfg]
  have hs : renamedStacks prependCoreRenaming
      (prependCellStacks [] []
        (encodeSparseCell w (a, v) ++ (encodeSparseMemory w m ++ [.memoryEnd])))
      (fun
        | .work0 => (fixedBits w a).reverse.map SparseSymbol.bit
        | .work1 => (fixedBits w v).reverse.map SparseSymbol.bit
        | .memory => encodeSparseMemory w m ++ [.memoryEnd]
        | k => base k) = prependResultStacks w a v m base := by
    funext k
    cases k <;> simp [renamedStacks, prependCoreRenaming, prependCoreDecode,
      prependCoreEncode, prependCellStacks, prependResultStacks,
      encodeSparseMemory_write, List.append_assoc]
  erw [hs]

theorem fullPrepend_fixed_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a v : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    let initialStacks : CoreStack -> List SparseSymbol := fun
      | .work0 => (fixedBits w a).reverse.map SparseSymbol.bit
      | .work1 => (fixedBits w v).reverse.map SparseSymbol.bit
      | .memory => encodeSparseMemory w m ++ [.memoryEnd]
      | k => base k
    ((fun o => o.bind (TM2.step (fullPrependProgram returnLabel right)))^[
      2 * w + 6])
      (some (lensRenamedCfg prependCoreRenaming
        FullInterpreterState.prependLens
        (prependLocalCfg .cellEnd
          ((fixedBits w a).reverse.map SparseSymbol.bit)
          ((fixedBits w v).reverse.map SparseSymbol.bit)
          (encodeSparseMemory w m ++ [.memoryEnd])) state initialStacks)) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel
        (FullInterpreterState.prependLens.put state default)
        (prependResultStacks w a v m base))) := by
  dsimp only
  let initialStacks : CoreStack -> List SparseSymbol := fun
    | .work0 => (fixedBits w a).reverse.map SparseSymbol.bit
    | .work1 => (fixedBits w v).reverse.map SparseSymbol.bit
    | .memory => encodeSparseMemory w m ++ [.memoryEnd]
    | k => base k
  have h := run_lensPhase_to_right prependCoreRenaming
    FullInterpreterState.prependLens prependCoreProgram .done (by rfl)
    returnLabel right
    (prependLocal_fixed_correct w a v
      (encodeSparseMemory w m ++ [.memoryEnd])) rfl state initialStacks
  dsimp [initialStacks] at h
  erw [fullPrepend_return_bridge returnLabel w a v m base state] at h
  simpa only [fullPrependProgram, initialStacks] using! h

end Lax51Proofs.RamToTM
end

-- Module 355/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullStoreMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive StorePrependResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev StorePrependTailLabel (R : Type) :=
  Sum StorePrependResetLabel (FullPrependLabel R)

abbrev FullStoreLabel (R : Type) :=
  FullCopyLabel (StorePrependTailLabel R)

def storePrependResetProgram {N : Nat} {R : Type} :
    StorePrependResetLabel -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (StorePrependTailLabel R)
      (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.prependLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl PrependCellLabel.cellEnd)

def storePrependTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    StorePrependTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (StorePrependTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram storePrependResetProgram
    (fullPrependProgram returnLabel right)

def fullStoreProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullStoreLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullStoreLabel R)
      (FullInterpreterState N) :=
  fullCopyProgram (Sum.inl StorePrependResetLabel.reset)
    (storePrependTailProgram returnLabel right)

def storePreparedStacks (w address accumulator : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .work0 => (fixedBits w address).reverse.map SparseSymbol.bit
  | .work1 => (fixedBits w accumulator).reverse.map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .input => base .input
  | .output => base .output
  | _ => []

theorem copyAccumulatorStacks_operandResult (w address accumulator : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    copyAccumulatorStacks
      ((fixedBits w accumulator).map SparseSymbol.bit)
      (operandResultBase w accumulator address m base) =
    storePreparedStacks w address accumulator m base := by
  funext k
  cases k <;> simp [copyAccumulatorStacks, operandResultBase,
    storePreparedStacks, List.map_reverse]

theorem prependResultStacks_storePrepared (w address accumulator : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    prependResultStacks w address accumulator m
      (storePreparedStacks w address accumulator m base) =
    operandBoundaryBase w accumulator (m.write w address accumulator) base := by
  funext k
  cases k <;> rfl

theorem storePrependReset_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w address accumulator : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (storePrependTailProgram returnLabel right)
      (cleanReturnCfg (Sum.inl StorePrependResetLabel.reset) state
        (storePreparedStacks w address accumulator m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg prependCoreRenaming FullInterpreterState.prependLens
        (prependLocalCfg .cellEnd
          ((fixedBits w address).reverse.map SparseSymbol.bit)
          ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
          (encodeSparseMemory w m ++ [.memoryEnd])) state
        (storePreparedStacks w address accumulator m base))) := by
  simp [storePrependTailProgram, storePrependResetProgram, cleanReturnCfg,
    liftRightProgram, mapLabelCfg, TM2.step, lensRenamedCfg,
    prependLocalCfg]
  have hs : renamedStacks prependCoreRenaming
      (prependCellStacks
        ((fixedBits w address).reverse.map SparseSymbol.bit)
        ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
        (encodeSparseMemory w m ++ [.memoryEnd]))
      (storePreparedStacks w address accumulator m base) =
      storePreparedStacks w address accumulator m base := by
    funext k
    cases k <;> simp [renamedStacks, prependCoreRenaming,
      prependCoreDecode, prependCellStacks, storePreparedStacks]
  rw [← List.map_reverse, ← List.map_reverse]
  exact hs.symm

theorem fullStore_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w address accumulator : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step (fullStoreProgram returnLabel right)))^[
        4 * w + 10])
        (some (lensRenamedCfg
          (copyCoreRenaming .accumulator .work1 .work7
            (by decide) (by decide) (by decide))
          FullInterpreterState.moveLens
          (copyCfg .scan ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          state (operandResultBase w accumulator address m base))) =
      some (mapLabelCfg (fun l : StorePrependTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : FullPrependLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w accumulator
                (m.write w address accumulator) base))))) := by
  have hcopy := fullCopyAccumulator_generic_correct
    (Sum.inl StorePrependResetLabel.reset)
    (storePrependTailProgram returnLabel right)
    ((fixedBits w accumulator).map SparseSymbol.bit)
    (operandResultBase w accumulator address m base) state
  simp only [List.length_map, fixedBits_length] at hcopy
  rw [copyAccumulatorStacks_operandResult w address accumulator m base] at hcopy
  let copyState := FullInterpreterState.moveLens.put state default
  have hresetStep := storePrependReset_step returnLabel right
    w address accumulator m base copyState
  have hreset :
      ((fun o => o.bind (TM2.step
        (storePrependTailProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl StorePrependResetLabel.reset)
          copyState (storePreparedStacks w address accumulator m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg prependCoreRenaming FullInterpreterState.prependLens
          (prependLocalCfg .cellEnd
            ((fixedBits w address).reverse.map SparseSymbol.bit)
            ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
            (encodeSparseMemory w m ++ [.memoryEnd])) copyState
          (storePreparedStacks w address accumulator m base))) := by
    simpa using hresetStep
  have hprepend := fullPrepend_fixed_correct returnLabel right
    w address accumulator m
    (storePreparedStacks w address accumulator m base) copyState
  rw [prependResultStacks_storePrepared w address accumulator m base] at hprepend
  dsimp only at hprepend
  have hstacks :
      (fun
        | .work0 => (fixedBits w address).reverse.map SparseSymbol.bit
        | .work1 => (fixedBits w accumulator).reverse.map SparseSymbol.bit
        | .memory => encodeSparseMemory w m ++ [.memoryEnd]
        | k => storePreparedStacks w address accumulator m base k) =
      storePreparedStacks w address accumulator m base := by
    funext k
    cases k <;> rfl
  have hcfg :
      lensRenamedCfg (Λx := R) prependCoreRenaming FullInterpreterState.prependLens
        (prependLocalCfg .cellEnd
          ((fixedBits w address).reverse.map SparseSymbol.bit)
          ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
          (encodeSparseMemory w m ++ [.memoryEnd])) copyState
        (fun
          | .work0 => (fixedBits w address).reverse.map SparseSymbol.bit
          | .work1 => (fixedBits w accumulator).reverse.map SparseSymbol.bit
          | .memory => encodeSparseMemory w m ++ [.memoryEnd]
          | k => storePreparedStacks w address accumulator m base k) =
      lensRenamedCfg (Λx := R) prependCoreRenaming FullInterpreterState.prependLens
        (prependLocalCfg .cellEnd
          ((fixedBits w address).reverse.map SparseSymbol.bit)
          ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
          (encodeSparseMemory w m ++ [.memoryEnd])) copyState
        (storePreparedStacks w address accumulator m base) := by
    rw [hstacks]
  have hprepend' :
      ((fun o => o.bind (TM2.step
        (fullPrependProgram returnLabel right)))^[2 * w + 6])
        (some (lensRenamedCfg (Λx := R) prependCoreRenaming
          FullInterpreterState.prependLens
          (prependLocalCfg .cellEnd
            ((fixedBits w address).reverse.map SparseSymbol.bit)
            ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
            (encodeSparseMemory w m ++ [.memoryEnd])) copyState
          (storePreparedStacks w address accumulator m base))) =
      some (mapLabelCfg Sum.inr
        (cleanReturnCfg returnLabel
          (FullInterpreterState.prependLens.put copyState default)
          (operandBoundaryBase w accumulator
            (m.write w address accumulator) base))) := by
    calc
      _ = ((fun o => o.bind (TM2.step
          (fullPrependProgram returnLabel right)))^[2 * w + 6])
          (some (lensRenamedCfg (Λx := R) prependCoreRenaming
            FullInterpreterState.prependLens
            (prependLocalCfg .cellEnd
              ((fixedBits w address).reverse.map SparseSymbol.bit)
              ((fixedBits w accumulator).reverse.map SparseSymbol.bit)
              (encodeSparseMemory w m ++ [.memoryEnd])) copyState
            (fun
              | .work0 => (fixedBits w address).reverse.map SparseSymbol.bit
              | .work1 => (fixedBits w accumulator).reverse.map SparseSymbol.bit
              | .memory => encodeSparseMemory w m ++ [.memoryEnd]
              | k => storePreparedStacks w address accumulator m base k))) :=
        congrArg
          (fun c => ((fun o => o.bind (TM2.step
            (fullPrependProgram returnLabel right)))^[2 * w + 6]) (some c))
          hcfg.symm
      _ = _ := hprepend
  have htail := chain_liftRightProgram storePrependResetProgram
    (fullPrependProgram returnLabel right) hreset hprepend'
  have hlift := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (copyCoreRenaming .accumulator .work1 .work7
        (by decide) (by decide) (by decide))
      FullInterpreterState.moveLens copyProgram .done
      (Sum.inl StorePrependResetLabel.reset))
    (storePrependTailProgram returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (FullStoreLabel R) (FullInterpreterState N)) =>
        o.bind (TM2.step (fullStoreProgram returnLabel right)))
    hcopy hlift
  refine ⟨FullInterpreterState.prependLens.put copyState default, ?_⟩
  have htime : 4 * w + 10 = (2 * w + 3) + (1 + (2 * w + 6)) := by omega
  rw [htime]
  simpa [fullStoreProgram, copyState] using hchain

end Lax51Proofs.RamToTM
end

-- Module 356/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMStoreInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive StoreResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev StoreInstructionTailLabel (R : Type) :=
  Sum StoreResetLabel (FullStoreLabel R)

abbrev StoreInstructionLabel (address : Nat) (R : Type) :=
  OperandEvalLabel (.lit address) (StoreInstructionTailLabel R)

def storeResetProgram {N : Nat} {R : Type} : StoreResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (StoreInstructionTailLabel R) (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.moveLens.put s default) <|
      .goto fun _ => Sum.inr (Sum.inl CopyLabel.scan)

def storeInstructionTailProgram {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    StoreInstructionTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (StoreInstructionTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram storeResetProgram (fullStoreProgram returnLabel right)

def storeInstructionProgram {N : Nat} {R : Type} (address : Nat)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    StoreInstructionLabel address R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (StoreInstructionLabel address R)
      (FullInterpreterState N) :=
  operandEvalProgram (.lit address) (Sum.inl StoreResetLabel.reset)
    (storeInstructionTailProgram returnLabel right)

theorem storeReset_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w address accumulator : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (storeInstructionTailProgram returnLabel right)
      (cleanReturnCfg (Sum.inl StoreResetLabel.reset) state
        (operandResultBase w accumulator address m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg
        (copyCoreRenaming .accumulator .work1 .work7
          (by decide) (by decide) (by decide))
        FullInterpreterState.moveLens
        (copyCfg .scan ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
        state (operandResultBase w accumulator address m base))) := by
  simp [storeInstructionTailProgram, storeResetProgram, cleanReturnCfg,
    liftRightProgram, mapLabelCfg, TM2.step, lensRenamedCfg, copyCfg,
    copyCfgState]
  have hs : renamedStacks
      (copyCoreRenaming .accumulator .work1 .work7
        (by decide) (by decide) (by decide))
      (copyStacks ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
      (operandResultBase w accumulator address m base) =
      operandResultBase w accumulator address m base := by
    funext k
    cases k <;> simp [renamedStacks, copyCoreRenaming, copyStacks,
      operandResultBase]
  rw [hs]

theorem SparseMemory.write_mod_address (w : Nat) (m : SparseMemory)
    (address value : Nat) :
    m.write w (address % 2 ^ w) value = m.write w address value := by
  simp [SparseMemory.write, Nat.mod_mod]

def storeInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 4 * w + 11

theorem storeInstruction_correct {N : Nat} {R : Type}
    (address : Nat) (hN : address <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= storeInstructionBound w m ∧ ∃ finalState,
      ((fun o => o.bind (TM2.step
        (storeInstructionProgram address returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := StoreInstructionTailLabel R) (.lit address) hN
          w accumulator m state base)) =
      some (embedOperandReturnCfg (.lit address)
        (mapLabelCfg (fun l : FullStoreLabel R => Sum.inr l)
          (mapLabelCfg (fun l : StorePrependTailLabel R => Sum.inr l)
            (mapLabelCfg (fun l : FullPrependLabel R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel finalState
                  (operandBoundaryBase w accumulator
                    (m.write w address accumulator) base))))))) := by
  rcases operandEval_correct (.lit address) hN w accumulator m hm
      (Sum.inl StoreResetLabel.reset)
      (storeInstructionTailProgram returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  let wordAddress := operandWordValue w (.lit address) m
  have hresetStep := storeReset_step returnLabel right w wordAddress
    accumulator m base operandState
  have hreset :
      ((fun o => o.bind (TM2.step
        (storeInstructionTailProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl StoreResetLabel.reset) operandState
          (operandResultBase w accumulator wordAddress m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg
          (copyCoreRenaming .accumulator .work1 .work7
            (by decide) (by decide) (by decide))
          FullInterpreterState.moveLens
          (copyCfg .scan ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          operandState
          (operandResultBase w accumulator wordAddress m base))) := by
    simpa using hresetStep
  rcases fullStore_correct returnLabel right w wordAddress accumulator m base
      operandState with ⟨storeState, hstore⟩
  have htail := chain_liftRightProgram storeResetProgram
    (fullStoreProgram returnLabel right) hreset hstore
  have hlift := transport_iterate_operand_right (.lit address)
    (Sum.inl StoreResetLabel.reset)
    (storeInstructionTailProgram returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (StoreInstructionLabel address R) (FullInterpreterState N)) =>
        o.bind (TM2.step (storeInstructionProgram address returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (1 + (4 * w + 10)), ?_, storeState, ?_⟩
  · simp [storeInstructionBound]
    omega
  · have hwrite : m.write w wordAddress accumulator =
        m.write w address accumulator := by
      simp [wordAddress, operandWordValue,
        SparseMemory.write_mod_address]
    rw [hwrite] at hchain
    simpa [storeInstructionProgram, storeInstructionTailProgram,
      wordAddress, operandWordValue] using hchain

end Lax51Proofs.RamToTM
end

-- Module 357/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMReadInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive ReadTransferLabel
  | initialize | loop
  deriving DecidableEq, Fintype, Inhabited

abbrev ReadTailLabel (R : Type) := Sum ReadTransferLabel (FullPrependLabel R)

abbrev ReadInstructionLabel (address : Nat) (R : Type) :=
  OperandEvalLabel (.lit address) (ReadTailLabel R)

def readTransferLeftProgram {N : Nat} {R : Type} (exhaustedLabel : R) :
    ReadTransferLabel -> TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (ReadTailLabel R) (FullInterpreterState N)
  | .initialize =>
      .load (fun s => FullInterpreterState.moveLens.put s default) <|
      .goto fun _ => Sum.inl .loop
  | .loop =>
      .pop .input (fun s a => FullInterpreterState.moveLens.put s ⟨a⟩) <|
      .branch
        (fun s => (FullInterpreterState.moveLens.get s).held = some .inputEnd ∨
          (FullInterpreterState.moveLens.get s).held.isNone)
        (.load (fun s => FullInterpreterState.moveLens.put s default) <|
          .goto fun _ => Sum.inr (Sum.inr exhaustedLabel)) <|
      .branch
        (fun s => (FullInterpreterState.moveLens.get s).held = some .wordEnd)
        (.load (fun s => FullInterpreterState.prependLens.put
            (FullInterpreterState.moveLens.put s default) default) <|
          .goto fun _ => Sum.inr (Sum.inl PrependCellLabel.cellEnd))
        (.push .work1
          (fun s => (FullInterpreterState.moveLens.get s).held.getD (.bit false)) <|
          .load (fun s => FullInterpreterState.moveLens.put s default) <|
            .goto fun _ => Sum.inl .loop)

/-- Destructively remove the first encoded input word and place its reversed
bits on `work1`, where the verified prepend-cell macro expects its value. -/
def readTransferProgram {N : Nat} {R : Type} (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ReadTailLabel R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (ReadTailLabel R) (FullInterpreterState N) :=
  liftRightProgram (readTransferLeftProgram exhaustedLabel)
    (fullPrependProgram returnLabel right)

def readInstructionProgram {N : Nat} {R : Type} (address : Nat)
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ReadInstructionLabel address R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ReadInstructionLabel address R)
      (FullInterpreterState N) :=
  operandEvalProgram (.lit address) (Sum.inl ReadTransferLabel.initialize)
    (readTransferProgram exhaustedLabel returnLabel right)

def readTransferStacks (input value : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .input => input
  | .work1 => value
  | k => base k

def readTransferCfg {N : Nat} {R : Type} (state : FullInterpreterState N)
    (input value : List SparseSymbol) (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) (ReadTailLabel R)
      (FullInterpreterState N) :=
  ⟨some (Sum.inl .loop), state, readTransferStacks input value base⟩

theorem readTransfer_initialize {N : Nat} {R : Type}
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator address : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (readTransferProgram exhaustedLabel returnLabel right)
      (cleanReturnCfg (Sum.inl ReadTransferLabel.initialize) state
        (operandResultBase w accumulator address m base)) =
    some (readTransferCfg (FullInterpreterState.moveLens.put state default)
      (base .input) [] (operandResultBase w accumulator address m base)) := by
  simp [readTransferProgram, cleanReturnCfg, readTransferCfg,
    readTransferLeftProgram, readTransferStacks, operandResultBase,
    liftRightProgram, TM2.step]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem readTransfer_step_exhausted {N : Nat} {R : Type}
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N) (value : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (readTransferProgram exhaustedLabel returnLabel right)
      (readTransferCfg state [.inputEnd] value base) =
    some ⟨some (Sum.inr (Sum.inr exhaustedLabel)),
      FullInterpreterState.moveLens.put state default,
      readTransferStacks [] value base⟩ := by
  simp [readTransferProgram, readTransferCfg, readTransferStacks,
    readTransferLeftProgram, liftRightProgram, TM2.step, Function.update,
    FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem readTransfer_step_bit {N : Nat} {R : Type}
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N) (bit : Bool)
    (input value : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (readTransferProgram exhaustedLabel returnLabel right)
      (readTransferCfg state (.bit bit :: input) value base) =
    some (readTransferCfg
      (FullInterpreterState.moveLens.put state default)
      input (.bit bit :: value) base) := by
  simp [readTransferProgram, readTransferCfg, readTransferStacks,
    readTransferLeftProgram, liftRightProgram, TM2.step, Function.update,
    FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem readTransfer_step_end {N : Nat} {R : Type}
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N) (input value : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (readTransferProgram exhaustedLabel returnLabel right)
      (readTransferCfg state (.wordEnd :: input) value base) =
    some (⟨some (Sum.inr (Sum.inl PrependCellLabel.cellEnd)),
      FullInterpreterState.prependLens.put
        (FullInterpreterState.moveLens.put state default) default,
      readTransferStacks input value base⟩) := by
  simp [readTransferProgram, readTransferCfg, readTransferStacks,
    readTransferLeftProgram, liftRightProgram, TM2.step, Function.update,
    FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem readTransfer_fixed_correct {N : Nat} {R : Type}
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w value : Nat) (input : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ((fun o => o.bind (TM2.step
      (readTransferProgram exhaustedLabel returnLabel right)))^[w + 1])
      (some (readTransferCfg (FullInterpreterState.moveLens.put state default)
        (encodeFixedWord w value ++ input) [] base)) =
    some (⟨some (Sum.inr (Sum.inl PrependCellLabel.cellEnd)),
      FullInterpreterState.prependLens.put
        (FullInterpreterState.moveLens.put state default) default,
      readTransferStacks input
        ((fixedBits w value).reverse.map SparseSymbol.bit) base⟩) := by
  let stepO := fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (ReadTailLabel R) (FullInterpreterState N)) =>
    o.bind (TM2.step (readTransferProgram exhaustedLabel returnLabel right))
  let cleanState := FullInterpreterState.moveLens.put state default
  have bitsRun (xs : List Bool) (acc : List SparseSymbol) :
      (stepO^[xs.length])
        (some (readTransferCfg cleanState
          (xs.map SparseSymbol.bit ++ .wordEnd :: input) acc base)) =
      some (readTransferCfg cleanState
        (.wordEnd :: input) (xs.reverse.map SparseSymbol.bit ++ acc) base) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons bit bits ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.map_cons, List.cons_append, stepO, Option.bind_some,
        readTransfer_step_bit, cleanState,
        FullInterpreterState.moveLens.put_put]
      rw [ih]
      change some (readTransferCfg cleanState (.wordEnd :: input)
        ((bits.reverse.map SparseSymbol.bit) ++ .bit bit :: acc) base) = _
      simp [List.reverse_cons, List.map_append, List.append_assoc, cleanState]
  rw [encodeFixedWord, Nat.add_comm, Function.iterate_add_apply]
  simp only [List.append_assoc, List.singleton_append]
  change (stepO^[1]) ((stepO^[w]) _) = _
  have hrun := bitsRun (fixedBits w value) []
  simp only [fixedBits_length] at hrun
  rw [hrun]
  simp [stepO, cleanState, FullInterpreterState.moveLens.put_put]

theorem readTail_correct {N : Nat} {R : Type}
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator address value : Nat) (m : SparseMemory)
    (inputTail : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (hinput : base .input = encodeFixedWord w value ++ inputTail)
    (state : FullInterpreterState N) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step
        (readTransferProgram exhaustedLabel returnLabel right)))^[
        3 * w + 8])
        (some (cleanReturnCfg (Sum.inl ReadTransferLabel.initialize) state
          (operandResultBase w accumulator address m base))) =
      some (mapLabelCfg Sum.inr (mapLabelCfg Sum.inr
        (cleanReturnCfg returnLabel finalState
          (prependResultStacks w address value m
            (readTransferStacks inputTail
              ((fixedBits w value).reverse.map SparseSymbol.bit)
              (operandResultBase w accumulator address m base)))))) := by
  let cleanState := FullInterpreterState.moveLens.put state default
  let transferBase := operandResultBase w accumulator address m base
  have hinit :
      ((fun o => o.bind (TM2.step
        (readTransferProgram exhaustedLabel returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl ReadTransferLabel.initialize) state
          transferBase)) =
      some (readTransferCfg cleanState
        (encodeFixedWord w value ++ inputTail) [] transferBase) := by
    simpa [cleanState, transferBase, hinput] using
      readTransfer_initialize exhaustedLabel returnLabel right w accumulator address m base state
  have htransfer := readTransfer_fixed_correct exhaustedLabel returnLabel right
    w value inputTail transferBase state
  let prependBase := readTransferStacks inputTail
    ((fixedBits w value).reverse.map SparseSymbol.bit) transferBase
  let prependCfg := lensRenamedCfg (Λx := R) prependCoreRenaming
    FullInterpreterState.prependLens
    (prependLocalCfg .cellEnd
      ((fixedBits w address).reverse.map SparseSymbol.bit)
      ((fixedBits w value).reverse.map SparseSymbol.bit)
      (encodeSparseMemory w m ++ [.memoryEnd])) cleanState prependBase
  have hcfg :
      (⟨some (Sum.inr (Sum.inl PrependCellLabel.cellEnd)),
        FullInterpreterState.prependLens.put cleanState default,
        prependBase⟩ : TM2.Cfg (fun _ : CoreStack => SparseSymbol)
          (ReadTailLabel R) (FullInterpreterState N)) =
      mapLabelCfg Sum.inr prependCfg := by
    simp [prependCfg, prependBase, transferBase, lensRenamedCfg,
      prependLocalCfg, mapLabelCfg, renamedStacks, prependCoreRenaming,
      prependCoreDecode, prependCoreEncode, prependCellStacks,
      readTransferStacks, operandResultBase]
    funext k
    cases k <;> simp [renamedStacks, prependCoreRenaming,
      prependCoreDecode, prependCellStacks, prependBase, transferBase,
      readTransferStacks, operandResultBase]
  have hfirst :
      ((fun o => o.bind (TM2.step
        (readTransferProgram exhaustedLabel returnLabel right)))^[
        1 + (w + 1)])
        (some (cleanReturnCfg (Sum.inl ReadTransferLabel.initialize) state
          transferBase)) = some (mapLabelCfg Sum.inr prependCfg) := by
    rw [Nat.add_comm, Function.iterate_add_apply, hinit, htransfer, hcfg]
  have hprepend := fullPrepend_fixed_correct returnLabel right
    w address value m prependBase cleanState
  have hprependCfg : prependCfg =
      lensRenamedCfg (Λx := R) prependCoreRenaming
        FullInterpreterState.prependLens
        (prependLocalCfg .cellEnd
          ((fixedBits w address).reverse.map SparseSymbol.bit)
          ((fixedBits w value).reverse.map SparseSymbol.bit)
          (encodeSparseMemory w m ++ [.memoryEnd])) cleanState
        (fun
          | .work0 => (fixedBits w address).reverse.map SparseSymbol.bit
          | .work1 => (fixedBits w value).reverse.map SparseSymbol.bit
          | .memory => encodeSparseMemory w m ++ [.memoryEnd]
          | k => prependBase k) := by
    simp [prependCfg, lensRenamedCfg]
    funext k
    cases k <;> simp [renamedStacks, prependCoreRenaming,
      prependCoreDecode, prependCellStacks]
  have hprepend' :
      ((fun o => o.bind (TM2.step (fullPrependProgram returnLabel right)))^[
        2 * w + 6]) (some prependCfg) =
      some (mapLabelCfg Sum.inr
        (cleanReturnCfg returnLabel
          (FullInterpreterState.prependLens.put cleanState default)
          (prependResultStacks w address value m prependBase))) := by
    rw [hprependCfg]
    exact hprepend
  have hall := chain_liftRightProgram (readTransferLeftProgram exhaustedLabel)
    (fullPrependProgram returnLabel right) hfirst hprepend'
  refine ⟨FullInterpreterState.prependLens.put cleanState default, ?_⟩
  have htime : 3 * w + 8 = (1 + (w + 1)) + (2 * w + 6) := by omega
  rw [htime]
  simpa [readTransferProgram, transferBase, prependBase, prependCfg] using hall

def readInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + (3 * w + 8)

theorem readResultStacks_coreStacks (w address value : Nat)
    (s : SparseState) (inputTail : List Nat) :
    prependResultStacks w address value s.mem
        (readTransferStacks (encodeInputStack w inputTail)
          ((fixedBits w value).reverse.map SparseSymbol.bit)
          (operandResultBase w s.acc (address % 2 ^ w) s.mem
            (coreStacks w s))) =
      coreStacks w { s with
        mem := s.mem.write w address value
        inp := inputTail } := by
  funext k
  cases k <;> simp [prependResultStacks, readTransferStacks,
    operandResultBase, coreStacks, encodeAccumulator, encodeMemoryStack,
    encodeInputStack]

theorem readInstruction_correct {N : Nat} {R : Type}
    (address : Nat) (hN : address <= N)
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator value : Nat) (inputTail : List SparseSymbol)
    (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (hinput : base .input = encodeFixedWord w value ++ inputTail)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= readInstructionBound w m ∧ ∃ finalState,
      ((fun o => o.bind (TM2.step
        (readInstructionProgram address exhaustedLabel returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := ReadTailLabel R) (.lit address) hN
          w accumulator m state base)) =
      some (embedOperandReturnCfg (.lit address)
        (mapLabelCfg Sum.inr (mapLabelCfg Sum.inr
          (cleanReturnCfg returnLabel finalState
            (prependResultStacks w address value m
              (readTransferStacks inputTail
                ((fixedBits w value).reverse.map SparseSymbol.bit)
                (operandResultBase w accumulator
                  (operandWordValue w (.lit address) m) m base))))))) := by
  rcases operandEval_correct (.lit address) hN w accumulator m hm
      (Sum.inl ReadTransferLabel.initialize)
      (readTransferProgram exhaustedLabel returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  let wordAddress := operandWordValue w (.lit address) m
  rcases readTail_correct exhaustedLabel returnLabel right w accumulator wordAddress value m
      inputTail base hinput operandState with ⟨tailState, htail⟩
  have hlift := transport_iterate_operand_right (.lit address)
    (Sum.inl ReadTransferLabel.initialize)
    (readTransferProgram exhaustedLabel returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (ReadInstructionLabel address R) (FullInterpreterState N)) =>
        o.bind (TM2.step
          (readInstructionProgram address exhaustedLabel returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (3 * w + 8), ?_, tailState, ?_⟩
  · simp [readInstructionBound]
    omega
  · have hwrite : m.write w wordAddress value = m.write w address value := by
      simp [wordAddress, operandWordValue, SparseMemory.write_mod_address]
    have hresult :
        prependResultStacks w wordAddress value m
            (readTransferStacks inputTail
              ((fixedBits w value).reverse.map SparseSymbol.bit)
              (operandResultBase w accumulator wordAddress m base)) =
          prependResultStacks w address value m
            (readTransferStacks inputTail
              ((fixedBits w value).reverse.map SparseSymbol.bit)
              (operandResultBase w accumulator wordAddress m base)) := by
      funext k
      cases k <;> simp [prependResultStacks, hwrite]
    rw [hresult] at hchain
    simpa [readInstructionProgram, wordAddress] using hchain

theorem readInstruction_exhausted {N : Nat} {R : Type}
    (address : Nat) (hN : address <= N)
    (exhaustedLabel returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (hinput : base .input = [.inputEnd])
    (state : FullInterpreterState N) :
    ∃ steps, steps <= operandEvalBound w m + 2 ∧ ∃ finalState,
      ((fun o => o.bind (TM2.step
        (readInstructionProgram address exhaustedLabel returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := ReadTailLabel R) (.lit address) hN
          w accumulator m state base)) =
      some (embedOperandReturnCfg (.lit address)
        ⟨some (Sum.inr (Sum.inr exhaustedLabel)), finalState,
          readTransferStacks [] []
            (operandResultBase w accumulator
              (operandWordValue w (.lit address) m) m base)⟩) := by
  rcases operandEval_correct (.lit address) hN w accumulator m hm
      (Sum.inl ReadTransferLabel.initialize)
      (readTransferProgram exhaustedLabel returnLabel right) state base with
    ⟨operandSteps, hoperandSteps, operandState, hoperand⟩
  have hinit := readTransfer_initialize exhaustedLabel returnLabel right
    w accumulator (operandWordValue w (.lit address) m) m base operandState
  have hexhaust := readTransfer_step_exhausted exhaustedLabel returnLabel right
    (FullInterpreterState.moveLens.put operandState default) []
    (operandResultBase w accumulator
      (operandWordValue w (.lit address) m) m base)
  simp only [hinput] at hinit
  have hinit' :
      ((fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (ReadTailLabel R) (FullInterpreterState N)) =>
          o.bind (TM2.step
            (readTransferProgram exhaustedLabel returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl ReadTransferLabel.initialize)
          operandState (operandResultBase w accumulator
            (operandWordValue w (.lit address) m) m base))) =
      some (readTransferCfg
        (FullInterpreterState.moveLens.put operandState default)
        [.inputEnd] [] (operandResultBase w accumulator
          (operandWordValue w (.lit address) m) m base)) := by
    simpa using hinit
  have hexhaust' :
      ((fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (ReadTailLabel R) (FullInterpreterState N)) =>
          o.bind (TM2.step
            (readTransferProgram exhaustedLabel returnLabel right)))^[1])
        (some (readTransferCfg
          (FullInterpreterState.moveLens.put operandState default)
          [.inputEnd] [] (operandResultBase w accumulator
            (operandWordValue w (.lit address) m) m base))) =
      some ⟨some (Sum.inr (Sum.inr exhaustedLabel)),
        FullInterpreterState.moveLens.put
          (FullInterpreterState.moveLens.put operandState default) default,
        readTransferStacks [] [] (operandResultBase w accumulator
          (operandWordValue w (.lit address) m) m base)⟩ := by
    simpa using hexhaust
  have htail := chain_loadInstruction_iterations
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (ReadTailLabel R) (FullInterpreterState N)) =>
        o.bind (TM2.step
          (readTransferProgram exhaustedLabel returnLabel right)))
    hinit' hexhaust'
  have hlift := transport_iterate_operand_right (.lit address)
    (Sum.inl ReadTransferLabel.initialize)
    (readTransferProgram exhaustedLabel returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (ReadInstructionLabel address R) (FullInterpreterState N)) =>
        o.bind (TM2.step
          (readInstructionProgram address exhaustedLabel returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + 2, by omega,
    FullInterpreterState.moveLens.put operandState default, ?_⟩
  simpa [readInstructionProgram, ReadInstructionLabel, FullInterpreterState.moveLens.put_put] using hchain

end Lax51Proofs.RamToTM
end

-- Module 364/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCappedShiftController20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive CappedShiftLabel
  | countdown (label : CountdownLabel)
  | fuel
  | left (label : ShiftLeftRoundLabel Unit)
  | right (label : ShiftRightRoundLabel Unit)
  | cleanupFuel
  | cleanupCount
  | cleanupTemp
  | done
  deriving DecidableEq, Fintype, Inhabited

def resetShiftControls {N : Nat} (state : FullInterpreterState N) :
    FullInterpreterState N :=
  FullInterpreterState.shiftLens.put
    (FullInterpreterState.countdownLens.put
      (FullInterpreterState.moveLens.put state default) default) default

@[simp] theorem resetShiftControls_move {N : Nat}
    (state : FullInterpreterState N) :
    FullInterpreterState.moveLens.get (resetShiftControls state) = default := by
  cases state <;> rfl

@[simp] theorem resetShiftControls_countdown {N : Nat}
    (state : FullInterpreterState N) :
    FullInterpreterState.countdownLens.get (resetShiftControls state) = default := by
  cases state <;> rfl

@[simp] theorem resetShiftControls_shift {N : Nat}
    (state : FullInterpreterState N) :
    FullInterpreterState.shiftLens.get (resetShiftControls state) = default := by
  cases state <;> rfl

def embedCountdownController : Sum CountdownLabel CappedShiftLabel ->
    CappedShiftLabel
  | .inl label => .countdown label
  | .inr label => label

def cappedShiftCleanupStmt {N : Nat} (stack : CoreStack)
    (again next : CappedShiftLabel) :
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N) :=
  .pop stack
    (fun s a => FullInterpreterState.moveLens.put s ⟨a⟩) <|
  .branch (fun s =>
      (FullInterpreterState.moveLens.get s).held.isNone)
    (.goto fun _ => next)
    (.load (fun s => FullInterpreterState.moveLens.put s default) <|
      .goto fun _ => again)

def cappedShiftProgram {N : Nat} (rightShift : Bool) :
    CappedShiftLabel -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N)
  | .countdown label =>
      mapLabelStmt embedCountdownController <|
        countdownMultiLeft .cleanupFuel .fuel label
  | .fuel =>
      .pop .work1
        (fun s a => FullInterpreterState.moveLens.put s ⟨a⟩) <|
      .branch (fun s =>
          (FullInterpreterState.moveLens.get s).held.isNone)
        (.goto fun _ => .cleanupFuel)
        (.load resetShiftControls <|
          .goto fun _ => if rightShift
            then .right (Sum.inl ShiftRightLabel.discard)
            else .left (Sum.inl ShiftLabel.first))
  | .left (Sum.inr (Sum.inr (Sum.inr ()))) =>
      .load (fun s => FullInterpreterState.countdownLens.put s default) <|
        .goto fun _ => .countdown .scan
  | .left label =>
      mapLabelStmt CappedShiftLabel.left <|
        shiftLeftRoundProgram () (fun _ => .halt) label
  | .right (Sum.inr (Sum.inr (Sum.inr ()))) =>
      .load (fun s => FullInterpreterState.countdownLens.put s default) <|
        .goto fun _ => .countdown .scan
  | .right label =>
      mapLabelStmt CappedShiftLabel.right <|
        shiftRightRoundProgram () (fun _ => .halt) label
  | .cleanupFuel =>
      cappedShiftCleanupStmt .work1 .cleanupFuel .cleanupCount
  | .cleanupCount =>
      cappedShiftCleanupStmt .work3 .cleanupCount .cleanupTemp
  | .cleanupTemp =>
      cappedShiftCleanupStmt .work4 .cleanupTemp .done
  | .done => .halt

def cappedShiftStacks (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol :=
  shiftRoundBase w word count fuel m base

def cappedShiftCfg {N : Nat} (label : CappedShiftLabel)
    (state : FullInterpreterState N) (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N) :=
  cleanReturnCfg label state (cappedShiftStacks w word count fuel m base)

end Lax51Proofs.RamToTM
end

-- Module 365/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCappedShiftCorrect20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def cappedCountdownSource {N : Nat} (rightShift : Bool) :
    Sum CountdownLabel CappedShiftLabel -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol)
      (Sum CountdownLabel CappedShiftLabel) (FullInterpreterState N) :=
  liftRightProgram (countdownMultiLeft .cleanupFuel .fuel)
    (cappedShiftProgram rightShift)

theorem cappedCountdownSource_embeds {N : Nat} (rightShift : Bool)
    (label : Sum CountdownLabel CappedShiftLabel)
    (hn : cappedCountdownSource (N := N) rightShift label ≠ .halt) :
    cappedShiftProgram (N := N) rightShift
        (embedCountdownController label) =
      mapLabelStmt embedCountdownController
        (cappedCountdownSource (N := N) rightShift label) := by
  cases label with
  | inl label => rfl
  | inr label =>
      simp only [cappedCountdownSource, liftRightProgram]
      rw [mapLabelStmt_comp]
      change cappedShiftProgram (N := N) rightShift label =
        mapLabelStmt id (cappedShiftProgram (N := N) rightShift label)
      exact (mapLabelStmt_id _).symm

theorem cappedCountdown_zero_correct {N : Nat} (rightShift : Bool)
    (w : Nat) (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[w + 2])
      (some (mapLabelCfg embedCountdownController
        (lensRenamedCfg countdownCoreRenaming
          FullInterpreterState.countdownLens
          (sparseCountdownCfg .scan default (fixedBits w 0) [])
          state base))) =
    some (mapLabelCfg embedCountdownController
      (mapLabelCfg Sum.inr
        (multiPhaseReturnCfg countdownCoreRenaming
          FullInterpreterState.countdownLens CappedShiftLabel.cleanupFuel id
          (sparseCountdownCfg .zero
            { held := none, borrow := true, positiveSeen := false }
            [] (List.replicate w true)) state base))) := by
  have hrun := globalCountdown_zero_correct
    CappedShiftLabel.cleanupFuel CappedShiftLabel.fuel
    (cappedShiftProgram rightShift) w state base
  apply iterate_mapLabelProgram_until_exit
    (cappedCountdownSource rightShift) (cappedShiftProgram rightShift)
    embedCountdownController (cappedCountdownSource_embeds rightShift)
    hrun
  rfl

theorem cappedCountdown_positive_correct {N : Nat} (rightShift : Bool)
    (w d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ w)
    (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    ∃ localFinal,
      ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[
          2 * w + 3])
        (some (mapLabelCfg embedCountdownController
          (lensRenamedCfg countdownCoreRenaming
            FullInterpreterState.countdownLens
            (sparseCountdownCfg .scan default (fixedBits w d) [])
            state base))) =
      some (mapLabelCfg embedCountdownController
        (mapLabelCfg Sum.inr
          (multiPhaseReturnCfg countdownCoreRenaming
            FullInterpreterState.countdownLens CappedShiftLabel.fuel id
            (sparseCountdownCfg .positive localFinal
              (fixedBits w (d - 1)) []) state base))) := by
  rcases globalCountdown_positive_correct
      CappedShiftLabel.cleanupFuel CappedShiftLabel.fuel
      (cappedShiftProgram rightShift) w d hd0 hd state base with
    ⟨localFinal, hrun⟩
  refine ⟨localFinal, ?_⟩
  apply iterate_mapLabelProgram_until_exit
    (cappedCountdownSource rightShift) (cappedShiftProgram rightShift)
    embedCountdownController (cappedCountdownSource_embeds rightShift)
    hrun
  rfl

def embedLeftController : ShiftLeftRoundLabel Unit -> CappedShiftLabel :=
  CappedShiftLabel.left

theorem cappedLeftSource_embeds {N : Nat}
    (label : ShiftLeftRoundLabel Unit)
    (hn : shiftLeftRoundProgram (N := N) () (fun _ => .halt) label ≠ .halt) :
    cappedShiftProgram (N := N) false (embedLeftController label) =
      mapLabelStmt embedLeftController
        (shiftLeftRoundProgram () (fun _ => .halt) label) := by
  rcases label with label | tail
  · rfl
  rcases tail with label | tail
  · rfl
  rcases tail with label | tail
  · rfl
  cases tail
  exact False.elim (hn rfl)

theorem cappedLeftRound_correct {N : Nat}
    (w word count : Nat) (hw : 0 < w)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram false)))^[4 * w + 8])
        (some (mapLabelCfg embedLeftController
          (lensRenamedCfg shiftRoundRenaming FullInterpreterState.shiftLens
            (sparseShiftLeftLocalCfg .first (fixedBits w word) [] [])
            state (shiftRoundBase w word count fuel m base)))) =
      some (mapLabelCfg embedLeftController
        (mapLabelCfg (fun l : ShiftLeftRoundTailLabel Unit => Sum.inr l)
          (mapLabelCfg (fun l : ShiftRoundFinalLabel Unit => Sum.inr l)
            (mapLabelCfg (fun l : Unit => Sum.inr l)
              (cleanReturnCfg () finalState
                (shiftRoundBase w (2 * word) count fuel m base)))))) := by
  rcases shiftLeftRound_correct () (fun _ => .halt) w word count hw fuel m
      base state hmove with ⟨finalState, hrun⟩
  refine ⟨finalState, ?_⟩
  apply iterate_mapLabelProgram_until_exit
    (shiftLeftRoundProgram () (fun _ => .halt))
    (cappedShiftProgram false) embedLeftController cappedLeftSource_embeds hrun
  rfl

def embedRightController : ShiftRightRoundLabel Unit -> CappedShiftLabel :=
  CappedShiftLabel.right

theorem cappedRightSource_embeds {N : Nat}
    (label : ShiftRightRoundLabel Unit)
    (hn : shiftRightRoundProgram (N := N) () (fun _ => .halt) label ≠ .halt) :
    cappedShiftProgram (N := N) true (embedRightController label) =
      mapLabelStmt embedRightController
        (shiftRightRoundProgram () (fun _ => .halt) label) := by
  rcases label with label | tail
  · rfl
  rcases tail with label | tail
  · rfl
  rcases tail with label | tail
  · rfl
  cases tail
  exact False.elim (hn rfl)

theorem cappedRightRound_correct {N : Nat}
    (w word count : Nat) (hw : 0 < w) (hword : word < 2 ^ w)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram true)))^[4 * w + 7])
        (some (mapLabelCfg embedRightController
          (lensRenamedCfg shiftRoundRenaming FullInterpreterState.shiftLens
            (sparseShiftRightLocalCfg .discard (fixedBits w word) [] [])
            state (shiftRoundBase w word count fuel m base)))) =
      some (mapLabelCfg embedRightController
        (mapLabelCfg (fun l : ShiftLeftRoundTailLabel Unit => Sum.inr l)
          (mapLabelCfg (fun l : ShiftRoundFinalLabel Unit => Sum.inr l)
            (mapLabelCfg (fun l : Unit => Sum.inr l)
              (cleanReturnCfg () finalState
                (shiftRoundBase w (word / 2) count fuel m base)))))) := by
  rcases shiftRightRound_correct () (fun _ => .halt) w word count hw hword
      fuel m base state hmove with ⟨finalState, hrun⟩
  refine ⟨finalState, ?_⟩
  apply iterate_mapLabelProgram_until_exit
    (shiftRightRoundProgram () (fun _ => .halt))
    (cappedShiftProgram true) embedRightController cappedRightSource_embeds hrun
  rfl

theorem cappedShift_fuel_left_step {N : Nat}
    (w word count : Nat) (symbol : SparseSymbol)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (cappedShiftProgram false)
      (cappedShiftCfg .fuel state w word count (symbol :: fuel) m base) =
    some (cappedShiftCfg (.left (Sum.inl .first))
      (resetShiftControls state) w word count fuel m base) := by
  simp [cappedShiftProgram, cappedShiftCfg, cappedShiftStacks,
    cleanReturnCfg, shiftRoundBase, TM2.step, TM2.stepAux,
    resetShiftControls, FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  congr 2
  funext k
  cases k <;> simp [shiftRoundBase, Function.update]

theorem cappedShift_fuel_right_step {N : Nat}
    (w word count : Nat) (symbol : SparseSymbol)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (cappedShiftProgram true)
      (cappedShiftCfg .fuel state w word count (symbol :: fuel) m base) =
    some (cappedShiftCfg (.right (Sum.inl .discard))
      (resetShiftControls state) w word count fuel m base) := by
  simp [cappedShiftProgram, cappedShiftCfg, cappedShiftStacks,
    cleanReturnCfg, shiftRoundBase, TM2.step, TM2.stepAux,
    resetShiftControls, FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  congr 2
  funext k
  cases k <;> simp [shiftRoundBase, Function.update]

theorem cappedShift_fuel_empty_step {N : Nat} (rightShift : Bool)
    (w word count : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (cappedShiftProgram rightShift)
      (cappedShiftCfg .fuel state w word count [] m base) =
    some (cappedShiftCfg .cleanupFuel
      (FullInterpreterState.moveLens.put state ⟨none⟩)
      w word count [] m base) := by
  simp [cappedShiftProgram, cappedShiftCfg, cappedShiftStacks,
    cleanReturnCfg, shiftRoundBase, TM2.step, TM2.stepAux,
    FullInterpreterState.moveLens.get_put]

def controllerCfg {N : Nat} (label : CappedShiftLabel)
    (state : FullInterpreterState N)
    (tapes : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N) :=
  cleanReturnCfg label state tapes

theorem cappedShift_cleanup_cons_step {N : Nat} (rightShift : Bool)
    (stack : CoreStack) (again next : CappedShiftLabel)
    (hprogram : cappedShiftProgram (N := N) rightShift again =
      cappedShiftCleanupStmt stack again next)
    (symbol : SparseSymbol) (rest : List SparseSymbol)
    (state : FullInterpreterState N)
    (tapes : CoreStack -> List SparseSymbol)
    (hstack : tapes stack = symbol :: rest) :
    TM2.step (cappedShiftProgram rightShift)
      (controllerCfg again state tapes) =
    some (controllerCfg again
      (FullInterpreterState.moveLens.put state default)
      (Function.update tapes stack rest)) := by
  simp [controllerCfg, cleanReturnCfg, TM2.step, hprogram,
    cappedShiftCleanupStmt, TM2.stepAux, hstack,
    FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]

theorem cappedShift_cleanup_nil_step {N : Nat} (rightShift : Bool)
    (stack : CoreStack) (again next : CappedShiftLabel)
    (hprogram : cappedShiftProgram (N := N) rightShift again =
      cappedShiftCleanupStmt stack again next)
    (state : FullInterpreterState N)
    (tapes : CoreStack -> List SparseSymbol)
    (hstack : tapes stack = []) :
    TM2.step (cappedShiftProgram rightShift)
      (controllerCfg again state tapes) =
    some (controllerCfg next
      (FullInterpreterState.moveLens.put state ⟨none⟩)
      (Function.update tapes stack [])) := by
  simp [controllerCfg, cleanReturnCfg, TM2.step, hprogram,
    cappedShiftCleanupStmt, TM2.stepAux, hstack,
    FullInterpreterState.moveLens.get_put]

theorem cappedShift_cleanup_drain {N : Nat} (rightShift : Bool)
    (stack : CoreStack) (again next : CappedShiftLabel)
    (hprogram : cappedShiftProgram (N := N) rightShift again =
      cappedShiftCleanupStmt stack again next)
    (data : List SparseSymbol) (state : FullInterpreterState N)
    (tapes : CoreStack -> List SparseSymbol)
    (hstack : tapes stack = data) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[
          data.length + 1])
        (some (controllerCfg again state tapes)) =
      some (controllerCfg next finalState
        (Function.update tapes stack [])) := by
  induction data generalizing state tapes with
  | nil =>
      refine ⟨FullInterpreterState.moveLens.put state ⟨none⟩, ?_⟩
      simpa using cappedShift_cleanup_nil_step rightShift stack again next
        hprogram state tapes hstack
  | cons symbol rest ih =>
      have hfirst := cappedShift_cleanup_cons_step rightShift stack again next
        hprogram symbol rest state tapes hstack
      let tapes' := Function.update tapes stack rest
      have hstack' : tapes' stack = rest := by
        simp [tapes']
      rcases ih (FullInterpreterState.moveLens.put state default)
          tapes' hstack' with ⟨finalState, hrest⟩
      refine ⟨finalState, ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, hfirst]
      simpa [tapes', Function.update_idem] using hrest

theorem cappedShift_cleanup_all {N : Nat} (rightShift : Bool)
    (fuel count temp : List SparseSymbol)
    (state : FullInterpreterState N)
    (tapes : CoreStack -> List SparseSymbol)
    (hfuel : tapes .work1 = fuel) (hcount : tapes .work3 = count)
    (htemp : tapes .work4 = temp) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[
          fuel.length + count.length + temp.length + 3])
        (some (controllerCfg .cleanupFuel state tapes)) =
      some (controllerCfg .done finalState
        (Function.update
          (Function.update (Function.update tapes .work1 []) .work3 [])
          .work4 [])) := by
  rcases cappedShift_cleanup_drain rightShift .work1 .cleanupFuel
      .cleanupCount (by rfl) fuel state tapes hfuel with
    ⟨state₁, h₁⟩
  let tapes₁ := Function.update tapes CoreStack.work1 []
  have hcount₁ : tapes₁ .work3 = count := by
    simp [tapes₁, hcount]
  rcases cappedShift_cleanup_drain rightShift .work3 .cleanupCount
      .cleanupTemp (by rfl) count state₁ tapes₁ hcount₁ with
    ⟨state₂, h₂⟩
  let tapes₂ := Function.update tapes₁ CoreStack.work3 []
  have htemp₂ : tapes₂ .work4 = temp := by
    simp [tapes₂, tapes₁, htemp]
  rcases cappedShift_cleanup_drain rightShift .work4 .cleanupTemp
      .done (by rfl) temp state₂ tapes₂ htemp₂ with
    ⟨state₃, h₃⟩
  refine ⟨state₃, ?_⟩
  let stepO := fun x : Option (TM2.Cfg
      (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N)) =>
    x.bind (TM2.step (cappedShiftProgram rightShift))
  have h₁₂ := chain_iterations stepO h₁ h₂
  have h₁₂₃ := chain_iterations stepO h₁₂ h₃
  simpa [stepO, tapes₂, tapes₁,
    show (fuel.length + 1) + (count.length + 1) + (temp.length + 1) =
      fuel.length + count.length + temp.length + 3 by omega] using h₁₂₃

theorem cappedCountdown_start_bridge {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedCountdownController
      (lensRenamedCfg countdownCoreRenaming
        FullInterpreterState.countdownLens
        (sparseCountdownCfg .scan default (fixedBits w count) [])
        state (shiftRoundBase w word count fuel m base)) =
    cappedShiftCfg (.countdown .scan)
      (FullInterpreterState.countdownLens.put state default)
      w word count fuel m base := by
  simp [mapLabelCfg, lensRenamedCfg, sparseCountdownCfg, countdownCfg,
    mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode,
    cappedShiftCfg, cappedShiftStacks, cleanReturnCfg, shiftRoundBase,
    renamedStacks, countdownCoreRenaming, countdownCoreDecode]
  constructor
  · rfl
  · funext k
    cases k <;> simp [shiftRoundBase, renamedStacks, countdownCoreRenaming,
      countdownCoreDecode, countdownCfg, countdownStacks,
      mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode]

theorem cappedCountdown_positive_bridge {N : Nat}
    (localFinal : CountdownControl) (w word oldCount count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedCountdownController
      (mapLabelCfg Sum.inr
        (multiPhaseReturnCfg countdownCoreRenaming
          FullInterpreterState.countdownLens CappedShiftLabel.fuel id
          (sparseCountdownCfg .positive localFinal
            (fixedBits w count) []) state
          (shiftRoundBase w word oldCount fuel m base))) =
    cappedShiftCfg .fuel
      (FullInterpreterState.countdownLens.put state localFinal)
      w word count fuel m base := by
  simp [mapLabelCfg, multiPhaseReturnCfg, sparseCountdownCfg, countdownCfg,
    mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode,
    cappedShiftCfg, cappedShiftStacks, cleanReturnCfg, shiftRoundBase,
    renamedStacks, countdownCoreRenaming, countdownCoreDecode]
  constructor
  · rfl
  · funext k
    cases k <;> simp [shiftRoundBase, renamedStacks, countdownCoreRenaming,
      countdownCoreDecode, countdownCfg, countdownStacks,
      mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode]

theorem cappedLeft_start_bridge {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedLeftController
      (lensRenamedCfg shiftRoundRenaming FullInterpreterState.shiftLens
        (sparseShiftLeftLocalCfg .first (fixedBits w word) [] [])
        state (shiftRoundBase w word count fuel m base)) =
    cappedShiftCfg (.left (Sum.inl .first))
      (FullInterpreterState.shiftLens.put state default)
      w word count fuel m base := by
  simp [mapLabelCfg, lensRenamedCfg, sparseShiftLeftLocalCfg,
    mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode, shiftCfg, shiftStacks,
    cappedShiftCfg, cappedShiftStacks, cleanReturnCfg, shiftRoundBase,
    renamedStacks, shiftRoundRenaming, shiftRoundDecode]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [shiftRoundBase, renamedStacks, shiftRoundRenaming,
        shiftRoundDecode, sparseShiftLeftLocalCfg, mapAlphabetCfg,
        mapAlphabetStacks, sparseBitEncode, shiftCfg, shiftStacks]

theorem cappedRight_start_bridge {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedRightController
      (lensRenamedCfg shiftRoundRenaming FullInterpreterState.shiftLens
        (sparseShiftRightLocalCfg .discard (fixedBits w word) [] [])
        state (shiftRoundBase w word count fuel m base)) =
    cappedShiftCfg (.right (Sum.inl .discard))
      (FullInterpreterState.shiftLens.put state default)
      w word count fuel m base := by
  simp [mapLabelCfg, lensRenamedCfg, sparseShiftRightLocalCfg,
    mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode,
    shiftRightCfg, shiftStacks, cappedShiftCfg, cappedShiftStacks,
    cleanReturnCfg, shiftRoundBase, renamedStacks, shiftRoundRenaming,
    shiftRoundDecode]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [shiftRoundBase, renamedStacks, shiftRoundRenaming,
        shiftRoundDecode, sparseShiftRightLocalCfg, mapAlphabetCfg,
        mapAlphabetStacks, sparseBitEncode, shiftRightCfg, shiftStacks]

theorem cappedLeft_return_bridge {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedLeftController
      (mapLabelCfg (fun l : ShiftLeftRoundTailLabel Unit => Sum.inr l)
        (mapLabelCfg (fun l : ShiftRoundFinalLabel Unit => Sum.inr l)
          (mapLabelCfg (fun l : Unit => Sum.inr l)
            (cleanReturnCfg () state
              (shiftRoundBase w word count fuel m base))))) =
    cappedShiftCfg (.left (Sum.inr (Sum.inr (Sum.inr ()))))
      state w word count fuel m base := by
  rfl

theorem cappedRight_return_bridge {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedRightController
      (mapLabelCfg (fun l : ShiftLeftRoundTailLabel Unit => Sum.inr l)
        (mapLabelCfg (fun l : ShiftRoundFinalLabel Unit => Sum.inr l)
          (mapLabelCfg (fun l : Unit => Sum.inr l)
            (cleanReturnCfg () state
              (shiftRoundBase w word count fuel m base))))) =
    cappedShiftCfg (.right (Sum.inr (Sum.inr (Sum.inr ()))))
      state w word count fuel m base := by
  rfl

theorem cappedShift_left_return_step {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (cappedShiftProgram false)
      (cappedShiftCfg (.left (Sum.inr (Sum.inr (Sum.inr ()))))
        state w word count fuel m base) =
    some (cappedShiftCfg (.countdown .scan)
      (FullInterpreterState.countdownLens.put state default)
      w word count fuel m base) := by
  rfl

theorem cappedShift_right_return_step {N : Nat}
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (cappedShiftProgram true)
      (cappedShiftCfg (.right (Sum.inr (Sum.inr (Sum.inr ()))))
        state w word count fuel m base) =
    some (cappedShiftCfg (.countdown .scan)
      (FullInterpreterState.countdownLens.put state default)
      w word count fuel m base) := by
  rfl

theorem shiftRoundBase_word_mod (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    shiftRoundBase w word count fuel m base =
      shiftRoundBase w (word % 2 ^ w) count fuel m base := by
  funext k
  cases k <;> simp [shiftRoundBase, fixedBits_mod_word]

theorem cappedShiftCfg_word_mod {N : Nat} (label : CappedShiftLabel)
    (state : FullInterpreterState N) (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) :
    cappedShiftCfg label state w word count fuel m base =
      cappedShiftCfg label state w (word % 2 ^ w) count fuel m base := by
  simp only [cappedShiftCfg, cappedShiftStacks]
  rw [shiftRoundBase_word_mod]

theorem cappedLeft_cycle_correct {N : Nat}
    (w word count : Nat) (hw : 0 < w)
    (hcount0 : 0 < count) (hcount : count < 2 ^ w)
    (symbol : SparseSymbol) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hcountdown : FullInterpreterState.countdownLens.get state = default) :
    ∃ finalState,
      FullInterpreterState.countdownLens.get finalState = default ∧
      ((fun x => x.bind (TM2.step (cappedShiftProgram false)))^[6 * w + 13])
        (some (cappedShiftCfg (.countdown .scan)
          state w word count (symbol :: fuel) m base)) =
      some (cappedShiftCfg (.countdown .scan) finalState w
        ((2 * word) % 2 ^ w) (count - 1) fuel m base) := by
  rcases cappedCountdown_positive_correct false w count hcount0 hcount state
      (shiftRoundBase w word count (symbol :: fuel) m base) with
    ⟨countState, hcountRun⟩
  rw [cappedCountdown_start_bridge w word count (symbol :: fuel) m base state]
    at hcountRun
  rw [cappedCountdown_positive_bridge countState w word count (count - 1)
      (symbol :: fuel) m base state] at hcountRun
  have hstate : FullInterpreterState.countdownLens.put state default = state := by
    rw [← hcountdown]
    exact FullInterpreterState.countdownLens.put_get state
  rw [hstate] at hcountRun
  let afterCount := FullInterpreterState.countdownLens.put state countState
  have hfuel := cappedShift_fuel_left_step w word (count - 1) symbol fuel m
    base afterCount
  let roundState := resetShiftControls afterCount
  rcases cappedLeftRound_correct w word (count - 1) hw fuel m base roundState
      (resetShiftControls_move afterCount) with ⟨afterRound, hround⟩
  rw [cappedLeft_start_bridge w word (count - 1) fuel m base roundState]
    at hround
  rw [show FullInterpreterState.shiftLens.put roundState default = roundState by
      rw [← resetShiftControls_shift afterCount]
      exact FullInterpreterState.shiftLens.put_get roundState] at hround
  rw [cappedLeft_return_bridge w (2 * word) (count - 1) fuel m base afterRound]
    at hround
  have hreturn := cappedShift_left_return_step w (2 * word) (count - 1)
    fuel m base afterRound
  let cycleState := FullInterpreterState.countdownLens.put afterRound default
  let stepO := fun x : Option (TM2.Cfg
      (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N)) =>
    x.bind (TM2.step (cappedShiftProgram false))
  have hfuel' : (stepO^[1])
      (some (cappedShiftCfg .fuel afterCount w word (count - 1)
        (symbol :: fuel) m base)) =
      some (cappedShiftCfg (.left (Sum.inl .first)) roundState
        w word (count - 1) fuel m base) := by
    simpa [stepO, roundState] using hfuel
  have hreturn' : (stepO^[1])
      (some (cappedShiftCfg (.left (Sum.inr (Sum.inr (Sum.inr ()))))
        afterRound w (2 * word) (count - 1) fuel m base)) =
      some (cappedShiftCfg (.countdown .scan) cycleState
        w (2 * word) (count - 1) fuel m base) := by
    simpa [stepO, cycleState] using hreturn
  have h₁ := chain_iterations stepO hcountRun hfuel'
  have h₂ := chain_iterations stepO h₁ hround
  have h₃ := chain_iterations stepO h₂ hreturn'
  rw [cappedShiftCfg_word_mod (.countdown .scan) cycleState w (2 * word)
    (count - 1) fuel m base] at h₃
  refine ⟨cycleState, FullInterpreterState.countdownLens.get_put _ _, ?_⟩
  simpa [stepO, afterCount, roundState,
    show (2 * w + 3) + 1 + (4 * w + 8) + 1 = 6 * w + 13 by omega]
    using h₃

theorem cappedRight_cycle_correct {N : Nat}
    (w word count : Nat) (hw : 0 < w) (hword : word < 2 ^ w)
    (hcount0 : 0 < count) (hcount : count < 2 ^ w)
    (symbol : SparseSymbol) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hcountdown : FullInterpreterState.countdownLens.get state = default) :
    ∃ finalState,
      FullInterpreterState.countdownLens.get finalState = default ∧
      ((fun x => x.bind (TM2.step (cappedShiftProgram true)))^[6 * w + 12])
        (some (cappedShiftCfg (.countdown .scan)
          state w word count (symbol :: fuel) m base)) =
      some (cappedShiftCfg (.countdown .scan) finalState w
        (word / 2) (count - 1) fuel m base) := by
  rcases cappedCountdown_positive_correct true w count hcount0 hcount state
      (shiftRoundBase w word count (symbol :: fuel) m base) with
    ⟨countState, hcountRun⟩
  rw [cappedCountdown_start_bridge w word count (symbol :: fuel) m base state]
    at hcountRun
  rw [cappedCountdown_positive_bridge countState w word count (count - 1)
      (symbol :: fuel) m base state] at hcountRun
  have hstate : FullInterpreterState.countdownLens.put state default = state := by
    rw [← hcountdown]
    exact FullInterpreterState.countdownLens.put_get state
  rw [hstate] at hcountRun
  let afterCount := FullInterpreterState.countdownLens.put state countState
  have hfuel := cappedShift_fuel_right_step w word (count - 1) symbol fuel m
    base afterCount
  let roundState := resetShiftControls afterCount
  rcases cappedRightRound_correct w word (count - 1) hw hword fuel m base
      roundState (resetShiftControls_move afterCount) with
    ⟨afterRound, hround⟩
  rw [cappedRight_start_bridge w word (count - 1) fuel m base roundState]
    at hround
  rw [show FullInterpreterState.shiftLens.put roundState default = roundState by
      rw [← resetShiftControls_shift afterCount]
      exact FullInterpreterState.shiftLens.put_get roundState] at hround
  rw [cappedRight_return_bridge w (word / 2) (count - 1) fuel m base
    afterRound] at hround
  have hreturn := cappedShift_right_return_step w (word / 2) (count - 1)
    fuel m base afterRound
  let cycleState := FullInterpreterState.countdownLens.put afterRound default
  let stepO := fun x : Option (TM2.Cfg
      (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N)) =>
    x.bind (TM2.step (cappedShiftProgram true))
  have hfuel' : (stepO^[1])
      (some (cappedShiftCfg .fuel afterCount w word (count - 1)
        (symbol :: fuel) m base)) =
      some (cappedShiftCfg (.right (Sum.inl .discard)) roundState
        w word (count - 1) fuel m base) := by
    simpa [stepO, roundState] using hfuel
  have hreturn' : (stepO^[1])
      (some (cappedShiftCfg (.right (Sum.inr (Sum.inr (Sum.inr ()))))
        afterRound w (word / 2) (count - 1) fuel m base)) =
      some (cappedShiftCfg (.countdown .scan) cycleState
        w (word / 2) (count - 1) fuel m base) := by
    simpa [stepO, cycleState] using hreturn
  have h₁ := chain_iterations stepO hcountRun hfuel'
  have h₂ := chain_iterations stepO h₁ hround
  have h₃ := chain_iterations stepO h₂ hreturn'
  refine ⟨cycleState, FullInterpreterState.countdownLens.get_put _ _, ?_⟩
  simpa [stepO, afterCount, roundState,
    show (2 * w + 3) + 1 + (4 * w + 7) + 1 = 6 * w + 12 by omega]
    using h₃

theorem cappedShift_cleanup_roundBase {N : Nat} (rightShift : Bool)
    (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[
          fuel.length + w + 3])
        (some (cappedShiftCfg .cleanupFuel state
          w word count fuel m base)) =
      some (controllerCfg .done finalState
        (operandBoundaryBase w word m base)) := by
  rcases cappedShift_cleanup_all rightShift fuel
      ((fixedBits w count).map SparseSymbol.bit) [] state
      (shiftRoundBase w word count fuel m base)
      (by rfl) (by rfl) (by rfl) with ⟨finalState, hrun⟩
  refine ⟨finalState, ?_⟩
  have htapes :
      Function.update
        (Function.update
          (Function.update (shiftRoundBase w word count fuel m base)
            .work1 []) .work3 []) .work4 [] =
      operandBoundaryBase w word m base := by
    funext k
    cases k <;> simp [shiftRoundBase, operandBoundaryBase, Function.update]
  simpa [cappedShiftCfg, cappedShiftStacks, controllerCfg, cleanReturnCfg, List.length_map,
    fixedBits_length, htapes] using hrun

def zeroShiftCleanupBase (w word : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w word).map SparseSymbol.bit
  | .work1 => fuel
  | .work4 => List.replicate w (.bit true)
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work0 | .work2 | .work3 | .work5 | .work6 | .work7 => []
  | k => base k

theorem cappedCountdown_zero_bridge {N : Nat}
    (w word : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    mapLabelCfg embedCountdownController
      (mapLabelCfg Sum.inr
        (multiPhaseReturnCfg countdownCoreRenaming
          FullInterpreterState.countdownLens CappedShiftLabel.cleanupFuel id
          (sparseCountdownCfg .zero
            { held := none, borrow := true, positiveSeen := false }
            [] (List.replicate w true)) state
          (shiftRoundBase w word 0 fuel m base))) =
    controllerCfg .cleanupFuel
      (FullInterpreterState.countdownLens.put state
        { held := none, borrow := true, positiveSeen := false })
      (zeroShiftCleanupBase w word fuel m base) := by
  simp [mapLabelCfg, multiPhaseReturnCfg, sparseCountdownCfg, countdownCfg,
    mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode, controllerCfg,
    cleanReturnCfg, zeroShiftCleanupBase, shiftRoundBase, renamedStacks,
    countdownCoreRenaming, countdownCoreDecode]
  constructor
  · rfl
  · funext k
    cases k <;> simp [zeroShiftCleanupBase, shiftRoundBase, renamedStacks,
      countdownCoreRenaming, countdownCoreDecode, countdownCfg,
      countdownStacks, mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode]

theorem cappedShift_zero_finish {N : Nat} (rightShift : Bool)
    (w word : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hcountdown : FullInterpreterState.countdownLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[
          fuel.length + 2 * w + 5])
        (some (cappedShiftCfg (.countdown .scan)
          state w word 0 fuel m base)) =
      some (controllerCfg .done finalState
        (operandBoundaryBase w word m base)) := by
  have hzero := cappedCountdown_zero_correct rightShift w state
    (shiftRoundBase w word 0 fuel m base)
  rw [cappedCountdown_start_bridge w word 0 fuel m base state] at hzero
  rw [cappedCountdown_zero_bridge w word fuel m base state] at hzero
  have hstate : FullInterpreterState.countdownLens.put state default = state := by
    rw [← hcountdown]
    exact FullInterpreterState.countdownLens.put_get state
  rw [hstate] at hzero
  let zeroState := FullInterpreterState.countdownLens.put state
    { held := none, borrow := true, positiveSeen := false }
  rcases cappedShift_cleanup_all rightShift fuel []
      (List.replicate w (.bit true)) zeroState
      (zeroShiftCleanupBase w word fuel m base)
      (by rfl) (by rfl) (by rfl) with ⟨finalState, hclean⟩
  have htapes :
      Function.update
        (Function.update
          (Function.update (zeroShiftCleanupBase w word fuel m base)
            .work1 []) .work3 []) .work4 [] =
      operandBoundaryBase w word m base := by
    funext k
    cases k <;> simp [zeroShiftCleanupBase, operandBoundaryBase,
      Function.update]
  let stepO := fun x : Option (TM2.Cfg
      (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N)) =>
    x.bind (TM2.step (cappedShiftProgram rightShift))
  rw [htapes] at hclean
  simp only [List.length_nil, List.length_replicate] at hclean
  have hall := chain_iterations stepO hzero hclean
  refine ⟨finalState, ?_⟩
  change (stepO^[fuel.length + 2 * w + 5])
    (some (cappedShiftCfg (.countdown .scan)
      state w word 0 fuel m base)) = _
  rw [show fuel.length + 2 * w + 5 =
    (w + 2) + (fuel.length + 0 + w + 3) by omega]
  exact hall

theorem cappedShift_positive_noFuel_finish {N : Nat} (rightShift : Bool)
    (w word count : Nat) (hcount0 : 0 < count)
    (hcount : count < 2 ^ w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hcountdown : FullInterpreterState.countdownLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram rightShift)))^[
          3 * w + 7])
        (some (cappedShiftCfg (.countdown .scan)
          state w word count [] m base)) =
      some (controllerCfg .done finalState
        (operandBoundaryBase w word m base)) := by
  rcases cappedCountdown_positive_correct rightShift w count hcount0 hcount state
      (shiftRoundBase w word count [] m base) with
    ⟨countState, hcountRun⟩
  rw [cappedCountdown_start_bridge w word count [] m base state] at hcountRun
  rw [cappedCountdown_positive_bridge countState w word count (count - 1)
      [] m base state] at hcountRun
  have hstate : FullInterpreterState.countdownLens.put state default = state := by
    rw [← hcountdown]
    exact FullInterpreterState.countdownLens.put_get state
  rw [hstate] at hcountRun
  let afterCount := FullInterpreterState.countdownLens.put state countState
  have hfuel := cappedShift_fuel_empty_step rightShift w word (count - 1)
    m base afterCount
  let afterFuel := FullInterpreterState.moveLens.put afterCount ⟨none⟩
  rcases cappedShift_cleanup_roundBase rightShift w word (count - 1) [] m base
      afterFuel with ⟨finalState, hclean⟩
  let stepO := fun x : Option (TM2.Cfg
      (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
      (FullInterpreterState N)) =>
    x.bind (TM2.step (cappedShiftProgram rightShift))
  have hfuel' : (stepO^[1])
      (some (cappedShiftCfg .fuel afterCount w word (count - 1) [] m base)) =
      some (cappedShiftCfg .cleanupFuel afterFuel
        w word (count - 1) [] m base) := by
    simpa [stepO, afterFuel] using hfuel
  have h₁ := chain_iterations stepO hcountRun hfuel'
  have h₂ := chain_iterations stepO h₁ hclean
  refine ⟨finalState, ?_⟩
  change (stepO^[3 * w + 7])
    (some (cappedShiftCfg (.countdown .scan)
      state w word count [] m base)) = _
  rw [show 3 * w + 7 = (2 * w + 3) + 1 + (0 + w + 3) by omega]
  exact h₂

def cappedShiftLoopBound (w : Nat) : Nat -> Nat
  | 0 => 3 * w + 7
  | fuel + 1 => 6 * w + 14 + cappedShiftLoopBound w fuel

theorem fuel_le_cappedShiftLoopBound (w fuel : Nat) :
    fuel <= cappedShiftLoopBound w fuel := by
  induction fuel with
  | zero => simp [cappedShiftLoopBound]
  | succ fuel ih =>
      simp [cappedShiftLoopBound]
      omega

def cappedLeftValue (w word count : Nat) : Nat -> Nat
  | 0 => word
  | fuel + 1 =>
      if count = 0 then word
      else cappedLeftValue w ((2 * word) % 2 ^ w) (count - 1) fuel

def cappedRightValue (word count : Nat) : Nat -> Nat
  | 0 => word
  | fuel + 1 =>
      if count = 0 then word
      else cappedRightValue (word / 2) (count - 1) fuel

theorem min_succ_of_pos (count fuel : Nat) (hcount : 0 < count) :
    min count (fuel + 1) = min (count - 1) fuel + 1 := by
  omega

theorem cappedLeftValue_eq_min (w word count fuel : Nat)
    (hword : word < 2 ^ w) :
    cappedLeftValue w word count fuel =
      word * 2 ^ min count fuel % 2 ^ w := by
  induction fuel generalizing word count with
  | zero =>
      simp [cappedLeftValue, Nat.mod_eq_of_lt hword]
  | succ fuel ih =>
      by_cases hc0 : count = 0
      · subst count
        simp [cappedLeftValue, Nat.mod_eq_of_lt hword]
      · have hcpos : 0 < count := Nat.pos_of_ne_zero hc0
        let word' := 2 * word % 2 ^ w
        have hword' : word' < 2 ^ w := Nat.mod_lt _ (by positivity)
        rw [cappedLeftValue]
        simp only [hc0, ↓reduceIte]
        rw [ih word' (count - 1) hword', min_succ_of_pos count fuel hcpos,
          pow_succ]
        dsimp [word']
        rw [Nat.mod_mul_mod]
        congr 1
        ring

theorem cappedRightValue_eq_min (word count fuel : Nat) :
    cappedRightValue word count fuel = word / 2 ^ min count fuel := by
  induction fuel generalizing word count with
  | zero => simp [cappedRightValue]
  | succ fuel ih =>
      by_cases hc0 : count = 0
      · subst count
        simp [cappedRightValue]
      · have hcpos : 0 < count := Nat.pos_of_ne_zero hc0
        rw [cappedRightValue]
        simp only [hc0, ↓reduceIte]
        rw [ih, min_succ_of_pos count fuel hcpos, pow_succ,
          Nat.div_div_eq_div_mul]
        rw [Nat.mul_comm 2 (2 ^ min (count - 1) fuel)]

theorem cappedLeftValue_width (w word count : Nat)
    (hword : word < 2 ^ w) :
    cappedLeftValue w word count w = word * 2 ^ count % 2 ^ w := by
  rw [cappedLeftValue_eq_min w word count w hword]
  by_cases hc : count <= w
  · rw [Nat.min_eq_left hc]
  · have hwc : w < count := Nat.lt_of_not_ge hc
    rw [Nat.min_eq_right (Nat.le_of_lt hwc)]
    have hdvd : 2 ^ w ∣ 2 ^ count := Nat.pow_dvd_pow 2 (Nat.le_of_lt hwc)
    have hleft : word * 2 ^ w % 2 ^ w = 0 := by simp
    have hright : word * 2 ^ count % 2 ^ w = 0 := by
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd word)
    rw [hleft, hright]

theorem cappedRightValue_width (w word count : Nat)
    (hword : word < 2 ^ w) :
    cappedRightValue word count w = word / 2 ^ count := by
  rw [cappedRightValue_eq_min]
  by_cases hc : count <= w
  · rw [Nat.min_eq_left hc]
  · have hwc : w < count := Nat.lt_of_not_ge hc
    rw [Nat.min_eq_right (Nat.le_of_lt hwc)]
    have hp : 2 ^ w <= 2 ^ count := Nat.pow_le_pow_right (by omega) hwc.le
    rw [Nat.div_eq_of_lt hword, Nat.div_eq_of_lt (lt_of_lt_of_le hword hp)]

theorem cappedLeft_loop_correct {N : Nat}
    (w word count : Nat) (hw : 0 < w) (hword : word < 2 ^ w)
    (hcount : count < 2 ^ w) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hcountdown : FullInterpreterState.countdownLens.get state = default) :
    ∃ steps, steps <= cappedShiftLoopBound w fuel.length ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram false)))^[steps])
        (some (cappedShiftCfg (.countdown .scan)
          state w word count fuel m base)) =
      some (controllerCfg .done finalState
        (operandBoundaryBase w
          (cappedLeftValue w word count fuel.length) m base)) := by
  induction fuel generalizing word count state with
  | nil =>
      by_cases hc0 : count = 0
      · subst count
        rcases cappedShift_zero_finish false w word [] m base state hcountdown with
          ⟨finalState, hrun⟩
        refine ⟨2 * w + 5, ?_, finalState, ?_⟩
        · simp [cappedShiftLoopBound]; omega
        · simpa [cappedLeftValue] using hrun
      · have hcpos : 0 < count := Nat.pos_of_ne_zero hc0
        rcases cappedShift_positive_noFuel_finish false w word count hcpos
            hcount m base state hcountdown with ⟨finalState, hrun⟩
        exact ⟨3 * w + 7, by rfl, finalState, by
          simpa [cappedShiftLoopBound, cappedLeftValue] using hrun⟩
  | cons symbol fuel ih =>
      by_cases hc0 : count = 0
      · subst count
        rcases cappedShift_zero_finish false w word (symbol :: fuel) m base
            state hcountdown with ⟨finalState, hrun⟩
        refine ⟨(symbol :: fuel).length + 2 * w + 5, ?_, finalState, ?_⟩
        · simp [cappedShiftLoopBound]
          have hb := fuel_le_cappedShiftLoopBound w fuel.length
          omega
        · simpa [cappedLeftValue] using hrun
      · have hcpos : 0 < count := Nat.pos_of_ne_zero hc0
        rcases cappedLeft_cycle_correct w word count hw hcpos hcount symbol fuel
            m base state hcountdown with ⟨cycleState, hcycleCountdown, hcycle⟩
        let word' := (2 * word) % 2 ^ w
        have hword' : word' < 2 ^ w := by
          exact Nat.mod_lt _ (by positivity)
        have hcount' : count - 1 < 2 ^ w := lt_of_le_of_lt
          (Nat.sub_le count 1) hcount
        rcases ih word' (count - 1) hword' hcount' cycleState
            hcycleCountdown with ⟨restSteps, hrestBound, finalState, hrest⟩
        let stepO := fun x : Option (TM2.Cfg
            (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
            (FullInterpreterState N)) =>
          x.bind (TM2.step (cappedShiftProgram false))
        have hall := chain_iterations stepO hcycle hrest
        refine ⟨(6 * w + 13) + restSteps, ?_, finalState, ?_⟩
        · simp [cappedShiftLoopBound]
          omega
        · change (stepO^[(6 * w + 13) + restSteps])
            (some (cappedShiftCfg (.countdown .scan)
              state w word count (symbol :: fuel) m base)) = _
          simpa [cappedLeftValue, hc0, word'] using hall

theorem cappedRight_loop_correct {N : Nat}
    (w word count : Nat) (hw : 0 < w) (hword : word < 2 ^ w)
    (hcount : count < 2 ^ w) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hcountdown : FullInterpreterState.countdownLens.get state = default) :
    ∃ steps, steps <= cappedShiftLoopBound w fuel.length ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step (cappedShiftProgram true)))^[steps])
        (some (cappedShiftCfg (.countdown .scan)
          state w word count fuel m base)) =
      some (controllerCfg .done finalState
        (operandBoundaryBase w
          (cappedRightValue word count fuel.length) m base)) := by
  induction fuel generalizing word count state with
  | nil =>
      by_cases hc0 : count = 0
      · subst count
        rcases cappedShift_zero_finish true w word [] m base state hcountdown with
          ⟨finalState, hrun⟩
        refine ⟨2 * w + 5, ?_, finalState, ?_⟩
        · simp [cappedShiftLoopBound]; omega
        · simpa [cappedRightValue] using hrun
      · have hcpos : 0 < count := Nat.pos_of_ne_zero hc0
        rcases cappedShift_positive_noFuel_finish true w word count hcpos
            hcount m base state hcountdown with ⟨finalState, hrun⟩
        exact ⟨3 * w + 7, by rfl, finalState, by
          simpa [cappedShiftLoopBound, cappedRightValue] using hrun⟩
  | cons symbol fuel ih =>
      by_cases hc0 : count = 0
      · subst count
        rcases cappedShift_zero_finish true w word (symbol :: fuel) m base
            state hcountdown with ⟨finalState, hrun⟩
        refine ⟨(symbol :: fuel).length + 2 * w + 5, ?_, finalState, ?_⟩
        · simp [cappedShiftLoopBound]
          have hb := fuel_le_cappedShiftLoopBound w fuel.length
          omega
        · simpa [cappedRightValue] using hrun
      · have hcpos : 0 < count := Nat.pos_of_ne_zero hc0
        rcases cappedRight_cycle_correct w word count hw hword hcpos hcount
            symbol fuel m base state hcountdown with
          ⟨cycleState, hcycleCountdown, hcycle⟩
        have hword' : word / 2 < 2 ^ w :=
          lt_of_le_of_lt (Nat.div_le_self word 2) hword
        have hcount' : count - 1 < 2 ^ w := lt_of_le_of_lt
          (Nat.sub_le count 1) hcount
        rcases ih (word / 2) (count - 1) hword' hcount' cycleState
            hcycleCountdown with ⟨restSteps, hrestBound, finalState, hrest⟩
        let stepO := fun x : Option (TM2.Cfg
            (fun _ : CoreStack => SparseSymbol) CappedShiftLabel
            (FullInterpreterState N)) =>
          x.bind (TM2.step (cappedShiftProgram true))
        have hall := chain_iterations stepO hcycle hrest
        refine ⟨(6 * w + 12) + restSteps, ?_, finalState, ?_⟩
        · simp [cappedShiftLoopBound]
          omega
        · change (stepO^[(6 * w + 12) + restSteps])
            (some (cappedShiftCfg (.countdown .scan)
              state w word count (symbol :: fuel) m base)) = _
          simpa [cappedRightValue, hc0] using hall

end Lax51Proofs.RamToTM
end

-- Module 366/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMStoreIndInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

abbrev StoreIndInstructionLabel (address : Nat) (R : Type) :=
  OperandEvalLabel (.mem address) (StoreInstructionTailLabel R)

def storeIndInstructionProgram {N : Nat} {R : Type} (address : Nat)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    StoreIndInstructionLabel address R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (StoreIndInstructionLabel address R)
      (FullInterpreterState N) :=
  operandEvalProgram (.mem address) (Sum.inl StoreResetLabel.reset)
    (storeInstructionTailProgram returnLabel right)

def storeIndInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 4 * w + 11

theorem storeIndInstruction_correct {N : Nat} {R : Type}
    (address : Nat) (hN : address <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w accumulator : Nat) (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= storeIndInstructionBound w m ∧ ∃ finalState,
      ((fun o => o.bind (TM2.step
        (storeIndInstructionProgram address returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := StoreInstructionTailLabel R) (.mem address) hN
          w accumulator m state base)) =
      some (embedOperandReturnCfg (.mem address)
        (mapLabelCfg (fun l : FullStoreLabel R => Sum.inr l)
          (mapLabelCfg (fun l : StorePrependTailLabel R => Sum.inr l)
            (mapLabelCfg (fun l : FullPrependLabel R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel finalState
                  (operandBoundaryBase w accumulator
                    (m.write w (m.read (address % 2 ^ w)) accumulator)
                    base))))))) := by
  rcases operandEval_correct (.mem address) hN w accumulator m hm
      (Sum.inl StoreResetLabel.reset)
      (storeInstructionTailProgram returnLabel right) state base with
    ⟨operandSteps, operandBound, operandState, hoperand⟩
  let wordAddress := operandWordValue w (.mem address) m
  have hresetStep := storeReset_step returnLabel right w wordAddress
    accumulator m base operandState
  have hreset :
      ((fun o => o.bind (TM2.step
        (storeInstructionTailProgram returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl StoreResetLabel.reset) operandState
          (operandResultBase w accumulator wordAddress m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg
          (copyCoreRenaming .accumulator .work1 .work7
            (by decide) (by decide) (by decide))
          FullInterpreterState.moveLens
          (copyCfg .scan ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          operandState
          (operandResultBase w accumulator wordAddress m base))) := by
    simpa using hresetStep
  rcases fullStore_correct returnLabel right w wordAddress accumulator m base
      operandState with ⟨storeState, hstore⟩
  have htail := chain_liftRightProgram storeResetProgram
    (fullStoreProgram returnLabel right) hreset hstore
  have hlift := transport_iterate_operand_right (.mem address)
    (Sum.inl StoreResetLabel.reset)
    (storeInstructionTailProgram returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun o : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (StoreIndInstructionLabel address R) (FullInterpreterState N)) =>
        o.bind (TM2.step (storeIndInstructionProgram address returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (1 + (4 * w + 10)), ?_, storeState, ?_⟩
  · simp [storeIndInstructionBound]
    omega
  · have hwrite : m.write w wordAddress accumulator =
        m.write w (m.read (address % 2 ^ w)) accumulator := by
      simp [wordAddress, SparseMemory.write_mod_address]
    rw [hwrite] at hchain
    simpa [storeIndInstructionProgram, storeInstructionTailProgram,
      wordAddress] using hchain

end Lax51Proofs.RamToTM
end

-- Module 367/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullSubtractCore20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

theorem sparseSubLocal_fixed_run (w a b : Nat)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    ((fun o => o.bind (TM2.step sparseSubCoreProgram))^[w + 1])
      (some (sparseSubLocalCfg false (fixedBits w a) (fixedBits w b) [])) =
    some (sparseSubLocalDoneCfg (decide (a < b))
      (subBits (fixedBits w a) (fixedBits w b) false).reverse) := by
  have hp : sparseSubCoreProgram = sparseSubProgram := by
    funext l
    cases l <;> rfl
  rw [hp]
  have hrun := subMachine_reaches_done false
    (fixedBits w a) (fixedBits w b) [] (by simp)
  rw [subBorrowOut_fixed_eq_decide_lt w a b ha hb] at hrun
  have hsparse := transport_iterate_mapAlphabetProgram
    sparseBitEncode sparseBitDecode sparseBitDecode_encode subMachine.m hrun
  simpa [sparseSubLocalCfg, sparseSubLocalDoneCfg, sparseSubCfg,
    sparseSubDoneCfg, subCfg, subDoneCfg, subPartialDoneCfg,
    mapAlphabetCfg, subMachine, sparseSubProgram, Turing.FinTM2.Cfg] using hsparse

abbrev FullSubtractCoreLabel (R : Type) := Sum AddLabel R

def fullSubtractCoreProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullSubtractCoreLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullSubtractCoreLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft binaryCoreRenaming FullInterpreterState.subLens
      sparseSubCoreProgram .done returnLabel)
    right

def subtractCoreResultStacks (w a b : Nat)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator | .work1 => []
  | .work0 =>
      (subBits (fixedBits w a) (fixedBits w b) false).reverse.map SparseSymbol.bit
  | k => base k

theorem fullSubtractCore_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w a b : Nat)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg binaryCoreRenaming FullInterpreterState.subLens returnLabel
      (sparseSubLocalDoneCfg (decide (a < b))
        (subBits (fixedBits w a) (fixedBits w b) false).reverse)
      state base =
    cleanReturnCfg returnLabel
      (FullInterpreterState.subLens.put state
        ⟨decide (a < b), none, none⟩)
      (subtractCoreResultStacks w a b base) := by
  simp only [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    sparseSubLocalDoneCfg]
  have hs : renamedStacks binaryCoreRenaming
      (mapAlphabetStacks sparseBitEncode
        (addStackFamily [] []
          (subBits (fixedBits w a) (fixedBits w b) false).reverse))
      base = subtractCoreResultStacks w a b base := by
    funext k
    cases k <;> simp [renamedStacks, binaryCoreRenaming, binaryCoreDecode,
      addStackFamily, mapAlphabetStacks, sparseBitEncode,
      subtractCoreResultStacks]
  rw [hs]

theorem fullSubtractCore_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    ((fun o => o.bind (TM2.step
      (fullSubtractCoreProgram returnLabel right)))^[w + 2])
      (some (lensRenamedCfg binaryCoreRenaming FullInterpreterState.subLens
        (sparseSubLocalCfg false (fixedBits w a) (fixedBits w b) [])
        state base)) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel
        (FullInterpreterState.subLens.put state
          ⟨decide (a < b), none, none⟩)
        (subtractCoreResultStacks w a b base))) := by
  have h := run_lensPhase_to_right binaryCoreRenaming
    FullInterpreterState.subLens sparseSubCoreProgram .done (by rfl)
    returnLabel right (sparseSubLocal_fixed_run w a b ha hb) rfl state base
  rw [fullSubtractCore_return_bridge returnLabel w a b base state] at h
  simpa [fullSubtractCoreProgram] using h

end Lax51Proofs.RamToTM
end

-- Module 368/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMConditionalSubtractInstall20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive ConditionalInstallLabel
  | loop | done
  deriving DecidableEq, Fintype, Inhabited

def subtractInstallZero {N : Nat} (state : FullInterpreterState N) : Bool :=
  (FullInterpreterState.subLens.get state).borrow || state.subtractForceZero

def conditionalInstallProgram (N : Nat) : ConditionalInstallLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) ConditionalInstallLabel
      (FullInterpreterState N)
  | .loop =>
      .pop .work0
        (fun s a => FullInterpreterState.moveLens.put s ⟨a⟩) <|
      .branch (fun s => (FullInterpreterState.moveLens.get s).held.isNone)
        (.load (fun s => FullInterpreterState.moveLens.put s default) <|
          .goto fun _ => .done)
        (.push .accumulator (fun s =>
            if subtractInstallZero s then .bit false
            else (FullInterpreterState.moveLens.get s).held.getD (.bit false)) <|
          .load (fun s => FullInterpreterState.moveLens.put s default) <|
            .goto fun _ => .loop)
  | .done => .halt

def conditionalInstallCfg {N : Nat} (label : ConditionalInstallLabel)
    (state : FullInterpreterState N) (source accumulator : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) ConditionalInstallLabel
      (FullInterpreterState N) where
  l := some label
  var := state
  stk := fun
    | .work0 => source
    | .accumulator => accumulator
    | k => base k

@[simp] theorem subLens_get_moveLens_put {N : Nat}
    (state : FullInterpreterState N) (move : SymbolMoveControl) :
    FullInterpreterState.subLens.get
      (FullInterpreterState.moveLens.put state move) =
    FullInterpreterState.subLens.get state := by
  rfl

@[simp] theorem subtractInstallZero_moveLens_put {N : Nat}
    (state : FullInterpreterState N) (move : SymbolMoveControl) :
    subtractInstallZero (FullInterpreterState.moveLens.put state move) =
      subtractInstallZero state := by
  rfl

@[simp] theorem conditionalInstall_step_nil {N : Nat}
    (state : FullInterpreterState N) (accumulator : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (conditionalInstallProgram N)
      (conditionalInstallCfg .loop state [] accumulator base) =
    some (conditionalInstallCfg .done
      (FullInterpreterState.moveLens.put state default) [] accumulator
      base) := by
  simp [conditionalInstallProgram, conditionalInstallCfg, TM2.step]
  simp [FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]

@[simp] theorem conditionalInstall_step_cons {N : Nat}
    (state : FullInterpreterState N) (x : SparseSymbol)
    (xs accumulator : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (conditionalInstallProgram N)
      (conditionalInstallCfg .loop state (x :: xs) accumulator base) =
    some (conditionalInstallCfg .loop
      (FullInterpreterState.moveLens.put state default) xs
      ((if subtractInstallZero state then .bit false else x) ::
        accumulator) base) := by
  simp [conditionalInstallProgram, conditionalInstallCfg, TM2.step,
    Function.update, FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

def conditionalInstalled (borrow : Bool) (source : List SparseSymbol) :
    List SparseSymbol :=
  if borrow then List.replicate source.length (.bit false) else source.reverse

theorem conditionalInstall_iterate {N : Nat}
    (state : FullInterpreterState N) (source accumulator : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ((fun o => o.bind (TM2.step (conditionalInstallProgram N)))^[source.length])
      (some (conditionalInstallCfg .loop state source accumulator base)) =
    some (conditionalInstallCfg .loop
      (FullInterpreterState.moveLens.put state default) []
      (conditionalInstalled (subtractInstallZero state) source ++
        accumulator) base) := by
  induction source generalizing state accumulator base with
  | nil =>
      have hstate : FullInterpreterState.moveLens.put state default = state := by
        rw [← hmove, FullInterpreterState.moveLens.put_get]
      simp [conditionalInstalled, hstate]
  | cons x xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, conditionalInstall_step_cons]
      rw [ih (FullInterpreterState.moveLens.put state default)
        ((if subtractInstallZero state then .bit false else x) ::
          accumulator) base (FullInterpreterState.moveLens.get_put _ _)]
      simp [conditionalInstalled, List.replicate_succ, List.reverse_cons,
        List.append_assoc]
      by_cases h : subtractInstallZero state <;>
        simp [h, subLens_get_moveLens_put, List.append_assoc,
          FullInterpreterState.moveLens.put_put,
          replicate_append_same_cons]

theorem conditionalInstall_correct {N : Nat}
    (state : FullInterpreterState N) (source : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ((fun o => o.bind (TM2.step (conditionalInstallProgram N)))^[source.length + 1])
      (some (conditionalInstallCfg .loop state source [] base)) =
    some (conditionalInstallCfg .done
      (FullInterpreterState.moveLens.put state default) []
      (conditionalInstalled (subtractInstallZero state) source)
      base) := by
  rw [Nat.add_comm, Function.iterate_add_apply,
    conditionalInstall_iterate state source [] base hmove]
  simp only [List.append_nil, Function.iterate_one, Option.bind_some,
    conditionalInstall_step_nil, FullInterpreterState.moveLens.put_put]

end Lax51Proofs.RamToTM
end

-- Module 369/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullSubtractMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def fullStateIdentityLens (N : Nat) :
    StateLens (FullInterpreterState N) (FullInterpreterState N) where
  get := id
  put := fun _ value => value
  get_put := by intros; rfl
  put_get := by intros; rfl
  put_put := by intros; rfl

abbrev SubtractInstallPhaseLabel (R : Type) :=
  Sum ConditionalInstallLabel R

abbrev FullSubtractTailLabel (R : Type) :=
  Sum AddLabel (SubtractInstallPhaseLabel R)

abbrev FullSubtractLabel (R : Type) :=
  Sum SymbolMoveLabel (FullSubtractTailLabel R)

def subtractInstallPhaseProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    SubtractInstallPhaseLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (SubtractInstallPhaseLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft coreIdentityRenaming (fullStateIdentityLens N)
      (conditionalInstallProgram N) .done returnLabel)
    right

def fullSubtractTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullSubtractTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullSubtractTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft binaryCoreRenaming FullInterpreterState.subLens
      sparseSubCoreProgram .done (Sum.inl ConditionalInstallLabel.loop))
    (subtractInstallPhaseProgram returnLabel right)

def fullSubtractProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullSubtractLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullSubtractLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl AddLabel.loop))
    (fullSubtractTailProgram returnLabel right)

def subtractReadyStacks (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w a).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work1 => (fixedBits w b).map SparseSymbol.bit
  | .work0 | .work2 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def subtractResultStacks (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol :=
  operandBoundaryBase w (a - b) m base

theorem subtractMove_bridge {N : Nat} {R : Type}
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hsub : FullInterpreterState.subLens.get state = default) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl AddLabel.loop : FullSubtractTailLabel R)
      (symbolMoveLocalCfg .done [] ((fixedBits w b).map SparseSymbol.bit))
      state (operandResultBase w a b m base) =
    lensRenamedCfg binaryCoreRenaming FullInterpreterState.subLens
      (sparseSubLocalCfg false (fixedBits w a) (fixedBits w b) [])
      (FullInterpreterState.moveLens.put state default)
      (subtractReadyStacks w a b m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
    operandResultBase, subtractReadyStacks, sparseSubLocalCfg,
    sparseSubCfg, subCfg, addStackFamily, mapAlphabetStacks,
    sparseBitEncode, renamedStacks, binaryCoreRenaming, binaryCoreDecode]
  constructor
  · have hs : FullInterpreterState.subLens.get
        (FullInterpreterState.moveLens.put state default) = default := by
      simpa using hsub
    symm
    calc
      FullInterpreterState.subLens.put
          (FullInterpreterState.moveLens.put state default) default =
        FullInterpreterState.subLens.put
          (FullInterpreterState.moveLens.put state default)
          (FullInterpreterState.subLens.get
            (FullInterpreterState.moveLens.put state default)) := by rw [hs]
      _ = FullInterpreterState.moveLens.put state default :=
        FullInterpreterState.subLens.put_get _
  · funext k
    cases k <;> simp [operandResultBase, subtractReadyStacks,
      symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
      symbolMoveStacks, renamedStacks, binaryCoreRenaming,
      binaryCoreDecode, sparseSubLocalCfg, sparseSubCfg, subCfg,
      addStackFamily, mapAlphabetStacks, sparseBitEncode,
      List.map_reverse]

theorem subtractCore_install_bridge {N : Nat} {R : Type}
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    cleanReturnCfg (Sum.inl ConditionalInstallLabel.loop :
        SubtractInstallPhaseLabel R)
      (FullInterpreterState.subLens.put state
        ⟨decide (a < b), none, none⟩)
      (subtractCoreResultStacks w a b (subtractReadyStacks w a b m base)) =
    mapLabelCfg Sum.inl (conditionalInstallCfg .loop
      (FullInterpreterState.subLens.put state
        ⟨decide (a < b), none, none⟩)
      ((subBits (fixedBits w a) (fixedBits w b) false).reverse.map
        SparseSymbol.bit) []
      (operandBoundaryBase w a m base)) := by
  simp [cleanReturnCfg, conditionalInstallCfg, subtractCoreResultStacks,
    subtractReadyStacks, operandBoundaryBase, mapLabelCfg]
  funext k
  cases k <;> simp [subtractCoreResultStacks, subtractReadyStacks,
    List.map_reverse]

theorem conditionalInstalled_subBits (w a b : Nat) :
    conditionalInstalled (decide (a < b))
      ((subBits (fixedBits w a) (fixedBits w b) false).reverse.map
        SparseSymbol.bit) =
      (fixedBits w (a - b)).map SparseSymbol.bit := by
  by_cases h : a < b
  · have hab : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
    simp [conditionalInstalled, h, hab, subBits_length_fixed]
  · have hba : b ≤ a := Nat.le_of_not_gt h
    simp [conditionalInstalled, h, fixedBits_sub_of_le w hba,
      List.map_reverse]

theorem conditionalInstalled_subBits_or (force : Bool) (w a b : Nat) :
    conditionalInstalled (decide (a < b) || force)
      ((subBits (fixedBits w a) (fixedBits w b) false).reverse.map
        SparseSymbol.bit) =
      (fixedBits w (if force then 0 else a - b)).map SparseSymbol.bit := by
  cases force
  · simpa using conditionalInstalled_subBits w a b
  · simp [conditionalInstalled, subBits_length_fixed]

theorem subtractInstall_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (force : Bool) (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hborrow : subtractInstallZero state = (decide (a < b) || force)) :
    phaseReturnCfg coreIdentityRenaming (fullStateIdentityLens N) returnLabel
      (conditionalInstallCfg .done
        (FullInterpreterState.moveLens.put state default) []
        (conditionalInstalled (subtractInstallZero state)
          ((subBits (fixedBits w a) (fixedBits w b) false).reverse.map
            SparseSymbol.bit))
        (operandBoundaryBase w a m base))
      state (operandBoundaryBase w a m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (operandBoundaryBase w (if force then 0 else a - b) m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, conditionalInstallCfg,
    fullStateIdentityLens, renamedStacks_coreIdentity,
    subtractReadyStacks]
  funext k
  cases k <;> simp [operandBoundaryBase, hborrow]
  simpa [List.map_reverse] using conditionalInstalled_subBits_or force w a b

theorem fullSubtract_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hsub : FullInterpreterState.subLens.get state = default)
    (force : Bool) (hforce : state.subtractForceZero = force) :
    ∃ finalState,
      ((fun o => o.bind (TM2.step
        (fullSubtractProgram returnLabel right)))^[3 * w + 6])
        (some (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .work1 (by decide))
          FullInterpreterState.moveLens
          (symbolMoveLocalCfg .loop
            ((fixedBits w b).reverse.map SparseSymbol.bit) [])
          state (operandResultBase w a b m base))) =
      some (mapLabelCfg (fun l : FullSubtractTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : SubtractInstallPhaseLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w (if force then 0 else a - b) m base))))) := by
  have hmove := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work0 .work1 (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl AddLabel.loop)
    (fullSubtractTailProgram returnLabel right)
    (symbolMoveLocal_correct
      ((fixedBits w b).reverse.map SparseSymbol.bit) []) rfl state
    (operandResultBase w a b m base)
  simp only [List.length_map, List.length_reverse, fixedBits_length,
    List.append_nil, List.map_reverse, List.reverse_reverse] at hmove
  rw [subtractMove_bridge w a b m base state hsub] at hmove
  let moveState := FullInterpreterState.moveLens.put state default
  have hcore := fullSubtractCore_correct
    (Sum.inl ConditionalInstallLabel.loop : SubtractInstallPhaseLabel R)
    (subtractInstallPhaseProgram returnLabel right)
    w a b ha hb (subtractReadyStacks w a b m base) moveState
  rw [subtractCore_install_bridge (R := R) w a b m base moveState] at hcore
  let coreState := FullInterpreterState.subLens.put moveState
    ⟨decide (a < b), none, none⟩
  have hinstallRaw := run_lensPhase_to_right coreIdentityRenaming
    (fullStateIdentityLens N) (conditionalInstallProgram N) .done (by rfl)
    returnLabel right
    (conditionalInstall_correct coreState
      ((subBits (fixedBits w a) (fixedBits w b) false).reverse.map
        SparseSymbol.bit)
      (operandBoundaryBase w a m base) (by rfl)) rfl
    coreState (operandBoundaryBase w a m base)
  simp only [List.length_map, List.length_reverse, subBits_length_fixed]
    at hinstallRaw
  rw [subtractInstall_return_bridge returnLabel force w a b m base coreState
    (by
      change (decide (a < b) || state.subtractForceZero) =
        (decide (a < b) || force)
      rw [hforce])]
    at hinstallRaw
  have htail := chain_liftRightProgram (m := w + 2) (n := w + 2)
    (lensPhaseLeft binaryCoreRenaming FullInterpreterState.subLens
      sparseSubCoreProgram .done (Sum.inl ConditionalInstallLabel.loop))
    (subtractInstallPhaseProgram returnLabel right) hcore hinstallRaw
  have htail' :
      ((fun o => o.bind (TM2.step
        (fullSubtractTailProgram returnLabel right)))^[2 * w + 4])
        (some (lensRenamedCfg binaryCoreRenaming FullInterpreterState.subLens
          (sparseSubLocalCfg false (fixedBits w a) (fixedBits w b) [])
          moveState (subtractReadyStacks w a b m base))) =
      some (mapLabelCfg (fun l : SubtractInstallPhaseLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
          (cleanReturnCfg returnLabel
            (FullInterpreterState.moveLens.put coreState default)
            (operandBoundaryBase w (if force then 0 else a - b) m base)))) := by
    simpa only [show w + 2 + (w + 2) = 2 * w + 4 by omega, fullSubtractTailProgram] using htail
  have hall := chain_liftRightProgram (m := w + 2) (n := 2 * w + 4)
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl AddLabel.loop))
    (fullSubtractTailProgram returnLabel right) hmove htail'
  refine ⟨FullInterpreterState.moveLens.put coreState default, ?_⟩
  have htime : 3 * w + 6 = (w + 2) + (2 * w + 4) := by omega
  rw [htime]
  simpa [fullSubtractProgram, moveState, coreState] using hall

end Lax51Proofs.RamToTM
end

-- Module 370/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSubtractInstruction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

inductive SubtractResetLabel
  | reset
  deriving DecidableEq, Fintype, Inhabited

abbrev SubtractInstructionTailLabel (R : Type) :=
  Sum SubtractResetLabel (FullSubtractLabel R)

abbrev SubtractInstructionLabel (o : Op) (R : Type) :=
  OperandEvalLabel o (SubtractInstructionTailLabel R)

def operandForcesSubtractionZero {N : Nat} (o : Op)
    (state : FullInterpreterState N) : Bool :=
  match o with
  | .lit _ => (FullInterpreterState.literalLens.get state).remaining.val != 0
  | .mem _ | .ind _ => false

def subtractResetProgram {N : Nat} {R : Type} (o : Op) : SubtractResetLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (SubtractInstructionTailLabel R) (FullInterpreterState N)
  | .reset =>
      .load (fun s => FullInterpreterState.moveLens.put
        (FullInterpreterState.subLens.put
          { s with subtractForceZero := operandForcesSubtractionZero o s }
          default) default) <|
      .goto fun _ => Sum.inr (Sum.inl SymbolMoveLabel.loop)

def subtractInstructionTailProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    SubtractInstructionTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (SubtractInstructionTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram (subtractResetProgram o) (fullSubtractProgram returnLabel right)

def subtractInstructionProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    SubtractInstructionLabel o R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (SubtractInstructionLabel o R)
      (FullInterpreterState N) :=
  operandEvalProgram o (Sum.inl SubtractResetLabel.reset)
    (subtractInstructionTailProgram o returnLabel right)

theorem subtractReset_step {N : Nat} {R : Type}
    (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a b : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    TM2.step (subtractInstructionTailProgram o returnLabel right)
      (cleanReturnCfg (Sum.inl SubtractResetLabel.reset)
        state (operandResultBase w a b m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg
        (symbolMoveCoreRenaming .work0 .work1 (by decide))
        FullInterpreterState.moveLens
        (symbolMoveLocalCfg .loop
          ((fixedBits w b).reverse.map SparseSymbol.bit) [])
        (FullInterpreterState.moveLens.put
          (FullInterpreterState.subLens.put
            { state with subtractForceZero := operandForcesSubtractionZero o state }
            default) default)
        (operandResultBase w a b m base))) := by
  simp [subtractInstructionTailProgram, subtractResetProgram,
    cleanReturnCfg, mapLabelCfg, liftRightProgram, TM2.step,
    lensRenamedCfg]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [symbolMoveCoreRenaming, symbolMoveCoreDecode,
        symbolMoveLocalCfg, symbolMoveStacks, renamedStacks,
        operandResultBase, List.map_reverse]

def subtractInstructionBound (w : Nat) (m : SparseMemory) : Nat :=
  operandEvalBound w m + 3 * w + 8

theorem subtractInstruction_finish {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (ha : a < 2 ^ w)
    (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol)
    (state operandState : FullInterpreterState N)
    (operandSteps : Nat) (operandBound : operandSteps <= operandEvalBound w m)
    (hoperand :
      ((fun x => x.bind (TM2.step
        (operandEvalProgram o (Sum.inl SubtractResetLabel.reset)
          (subtractInstructionTailProgram o returnLabel right))))^[operandSteps])
        (some (operandEvalStartCfg
          (R := SubtractInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (cleanReturnCfg (Sum.inl SubtractResetLabel.reset) operandState
          (operandResultBase w a (operandWordValue w o m) m base))))
    (force : Bool)
    (hforce : operandForcesSubtractionZero o operandState = force) :
    ∃ steps, steps <= subtractInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (subtractInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := SubtractInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullSubtractLabel R => Sum.inr l)
          (mapLabelCfg (fun l : FullSubtractTailLabel R => Sum.inr l)
            (mapLabelCfg (fun l : SubtractInstallPhaseLabel R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel finalState
                  (operandBoundaryBase w
                    (if force then 0 else a - operandWordValue w o m)
                    m base))))))) := by
  let b := operandWordValue w o m
  have hb : b < 2 ^ w := operandWordValue_lt w o m
  have hresetStep := subtractReset_step o returnLabel right w a b m base
    operandState
  have hreset :
      ((fun x => x.bind (TM2.step
        (subtractInstructionTailProgram o returnLabel right)))^[1])
        (some (cleanReturnCfg (Sum.inl SubtractResetLabel.reset)
          operandState (operandResultBase w a b m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .work1 (by decide))
          FullInterpreterState.moveLens
          (symbolMoveLocalCfg .loop
            ((fixedBits w b).reverse.map SparseSymbol.bit) [])
          (FullInterpreterState.moveLens.put
          (FullInterpreterState.subLens.put
              { operandState with subtractForceZero :=
                operandForcesSubtractionZero o operandState } default) default)
          (operandResultBase w a b m base))) := by
    simpa using hresetStep
  rcases fullSubtract_correct returnLabel right w a b ha hb m base
      (FullInterpreterState.moveLens.put
        (FullInterpreterState.subLens.put
          { operandState with subtractForceZero :=
            operandForcesSubtractionZero o operandState } default) default)
      (by
        rw [subLens_get_moveLens_put,
          FullInterpreterState.subLens.get_put])
      force (by simpa [FullInterpreterState.moveLens, FullInterpreterState.subLens, FullInterpreterState.macroLens, InterpreterMacroState.moveLens, InterpreterMacroState.subLens, StateLens.comp] using hforce) with
    ⟨subtractState, hsubtract⟩
  have htail := chain_liftRightProgram (subtractResetProgram o)
    (fullSubtractProgram returnLabel right) hreset hsubtract
  have hlift := transport_iterate_operand_right o
    (Sum.inl SubtractResetLabel.reset)
    (subtractInstructionTailProgram o returnLabel right) htail
  have hchain := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (SubtractInstructionLabel o R) (FullInterpreterState N)) =>
      x.bind (TM2.step (subtractInstructionProgram o returnLabel right)))
    hoperand hlift
  refine ⟨operandSteps + (1 + (3 * w + 6)), ?_, subtractState, ?_⟩
  · simp [subtractInstructionBound]
    omega
  · simpa [subtractInstructionProgram, subtractInstructionTailProgram,
      b, subtractResultStacks] using hchain

theorem subtractInstruction_correct_of_operand_lt {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (ha : a < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hop : sparseValue w o m < 2 ^ w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= subtractInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (subtractInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := SubtractInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullSubtractLabel R => Sum.inr l)
          (mapLabelCfg (fun l : FullSubtractTailLabel R => Sum.inr l)
            (mapLabelCfg (fun l : SubtractInstallPhaseLabel R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel finalState
                  (operandBoundaryBase w (a - sparseValue w o m) m base))))))) := by
  cases o with
  | lit n =>
      change n <= N at hN
      let operandState := FullInterpreterState.literalLens.put state
        ⟨none, ⟨n / 2 ^ w, by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩
      have hoperand := literalOperand_correct n hN w a m
        (Sum.inl SubtractResetLabel.reset)
        (subtractInstructionTailProgram (.lit n) returnLabel right) state base
      have hbound : 2 * w + 3 <= operandEvalBound w m := by
        simp [operandEvalBound]
        omega
      have hnlt : n < 2 ^ w := by
        simpa [sparseValue, Op.value] using hop
      have hzero : n / 2 ^ w = 0 :=
        (literalWord_remaining_eq_zero_iff n w).2 hnlt
      have hfinish := subtractInstruction_finish (.lit n) hN returnLabel right
        w a ha m base state operandState (2 * w + 3) hbound
        (by simpa [operandEvalProgram, operandEvalStartCfg, operandArgument,
          embedOperandReturnCfg, operandState, OperandEvalLabel, SubtractInstructionTailLabel] using hoperand)
        false (by
          simp only [operandForcesSubtractionZero]
          change ((FullInterpreterState.literalLens.get operandState).remaining.val !=
            0) = false
          rw [show FullInterpreterState.literalLens.get operandState =
              ⟨none, ⟨n / 2 ^ w, by
                exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩ by
            exact FullInterpreterState.literalLens.get_put _ _]
          simp [hzero])
      simpa [sparseValue, Op.value, operandWordValue,
        Nat.mod_eq_of_lt hnlt] using hfinish
  | mem address =>
      rcases operandEval_correct (.mem address) hN w a m hm
          (Sum.inl SubtractResetLabel.reset)
          (subtractInstructionTailProgram (.mem address) returnLabel right)
          state base with ⟨steps, hsteps, operandState, hoperand⟩
      have hfinish := subtractInstruction_finish (.mem address) hN
        returnLabel right w a ha m base state operandState steps hsteps hoperand
        false (by rfl)
      simpa [operandWordValue, Nat.mod_eq_of_lt hop] using hfinish
  | ind address =>
      rcases operandEval_correct (.ind address) hN w a m hm
          (Sum.inl SubtractResetLabel.reset)
          (subtractInstructionTailProgram (.ind address) returnLabel right)
          state base with ⟨steps, hsteps, operandState, hoperand⟩
      have hfinish := subtractInstruction_finish (.ind address) hN
        returnLabel right w a ha m base state operandState steps hsteps hoperand
        false (by rfl)
      simpa [operandWordValue, Nat.mod_eq_of_lt hop] using hfinish

theorem subtractInstruction_correct {N : Nat} {R : Type}
    (o : Op) (hN : operandArgument o <= N)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (ha : a < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ steps, steps <= subtractInstructionBound w m ∧ ∃ finalState,
      ((fun x => x.bind (TM2.step
        (subtractInstructionProgram o returnLabel right)))^[steps])
        (some (operandEvalStartCfg
          (R := SubtractInstructionTailLabel R) o hN w a m state base)) =
      some (embedOperandReturnCfg o
        (mapLabelCfg (fun l : FullSubtractLabel R => Sum.inr l)
          (mapLabelCfg (fun l : FullSubtractTailLabel R => Sum.inr l)
            (mapLabelCfg (fun l : SubtractInstallPhaseLabel R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel finalState
                  (operandBoundaryBase w (a - sparseValue w o m) m base))))))) := by
  cases o with
  | mem address =>
      exact subtractInstruction_correct_of_operand_lt (.mem address) hN
        returnLabel right w a ha m hm (sparseValue_mem_lt hm address)
        base state
  | ind address =>
      exact subtractInstruction_correct_of_operand_lt (.ind address) hN
        returnLabel right w a ha m hm (sparseValue_ind_lt hm address)
        base state
  | lit n =>
      by_cases hnlt : n < 2 ^ w
      · apply subtractInstruction_correct_of_operand_lt (.lit n) hN
          returnLabel right w a ha m hm
        simpa [sparseValue, Op.value] using hnlt
      · change n <= N at hN
        let operandState := FullInterpreterState.literalLens.put state
          ⟨none, ⟨n / 2 ^ w, by
            exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩
        have hoperand := literalOperand_correct n hN w a m
          (Sum.inl SubtractResetLabel.reset)
          (subtractInstructionTailProgram (.lit n) returnLabel right) state base
        have hbound : 2 * w + 3 <= operandEvalBound w m := by
          simp [operandEvalBound]
          omega
        have hquot : n / 2 ^ w ≠ 0 := by
          intro hz
          exact hnlt ((literalWord_remaining_eq_zero_iff n w).1 hz)
        have hfinish := subtractInstruction_finish (.lit n) hN returnLabel right
          w a ha m base state operandState (2 * w + 3) hbound
          (by simpa [operandEvalProgram, operandEvalStartCfg, operandArgument,
            embedOperandReturnCfg, operandState, OperandEvalLabel, SubtractInstructionTailLabel] using hoperand)
          true (by
            simp only [operandForcesSubtractionZero]
            change ((FullInterpreterState.literalLens.get operandState).remaining.val !=
              0) = true
            rw [show FullInterpreterState.literalLens.get operandState =
                ⟨none, ⟨n / 2 ^ w, by
                  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩ by
              exact FullInterpreterState.literalLens.get_put _ _]
            simp [hquot])
        have hle : a <= n := le_trans (Nat.le_of_lt ha) (Nat.le_of_not_gt hnlt)
        have hsub : a - n = 0 := Nat.sub_eq_zero_of_le hle
        simpa [sparseValue, Op.value, hsub] using hfinish

end Lax51Proofs.RamToTM
end

-- Module 371/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullDivideCore20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def preparedDivEncode : DivStack -> CoreStack
  | .dividend => .work7
  | .divisor => .work1
  | .remainder => .work2
  | .quotient => .accumulator
  | .divisorBackup => .work3
  | .remainderBackup => .work4
  | .differenceReverse => .work5
  | .shiftTemp => .work6

def preparedDivDecode : CoreStack -> Option DivStack
  | .work7 => some .dividend
  | .work1 => some .divisor
  | .work2 => some .remainder
  | .accumulator => some .quotient
  | .work3 => some .divisorBackup
  | .work4 => some .remainderBackup
  | .work5 => some .differenceReverse
  | .work6 => some .shiftTemp
  | _ => none

def preparedDivRenaming : StackRenaming DivStack CoreStack where
  encode := preparedDivEncode
  decode := preparedDivDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;>
      simp [preparedDivDecode, preparedDivEncode] at h ⊢

abbrev FullDivideCoreLabel (R : Type) := Sum DivLabel R

def fullDivideCoreProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullDivideCoreLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullDivideCoreLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft preparedDivRenaming FullInterpreterState.divLens
      sparseDivCoreProgram .done returnLabel)
    right

def preparedDivideStacks (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .work7 => (fixedBits w a).reverse.map SparseSymbol.bit
  | .work1 => (fixedBits (w + 1) d).map SparseSymbol.bit
  | .work2 => (fixedBits (w + 1) 0).map SparseSymbol.bit
  | .accumulator | .work0 | .work3 | .work4 | .work5 | .work6 => []
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | k => base k

def divideCoreResultStacks (w d remainder quotient : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w quotient).map SparseSymbol.bit
  | .work1 => (fixedBits (w + 1) d).map SparseSymbol.bit
  | .work2 => (fixedBits (w + 1) remainder).map SparseSymbol.bit
  | .work0 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | k => base k

theorem preparedDivide_initial_cfg {N : Nat} {R : Type}
    (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    lensRenamedCfg (Λx := R) preparedDivRenaming FullInterpreterState.divLens
      (sparseDivLocalInitialCfg (fixedBits w a).reverse
        (fixedBits (w + 1) d) (fixedBits (w + 1) 0))
      state (preparedDivideStacks w a d m base) =
    lensRenamedCfg preparedDivRenaming FullInterpreterState.divLens
      (sparseDivLocalInitialCfg (fixedBits w a).reverse
        (fixedBits (w + 1) d) (fixedBits (w + 1) 0))
      state (preparedDivideStacks w a d m base) := rfl

theorem divideCore_zero_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w a : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg preparedDivRenaming FullInterpreterState.divLens returnLabel
      (sparseDivLocalDoneCfg false (fixedBits (w + 1) 0)
        (fixedBits (w + 1) 0) (fixedBits w 0))
      state (preparedDivideStacks w a 0 m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.divLens.put state
        { (default : DivControl) with divisorNonzero := false })
      (divideCoreResultStacks w 0 0 0 m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, sparseDivLocalDoneCfg,
    preparedDivideStacks, divideCoreResultStacks, renamedStacks,
    preparedDivRenaming, preparedDivDecode, divStacks, mapAlphabetStacks,
    sparseBitEncode]
  funext k
  cases k <;> simp [renamedStacks, preparedDivRenaming,
    preparedDivDecode, divStacks, mapAlphabetStacks, sparseBitEncode,
    divideCoreResultStacks, preparedDivideStacks]

theorem divideCore_positive_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg preparedDivRenaming FullInterpreterState.divLens returnLabel
      (sparseDivLocalDoneCfg true (fixedBits (w + 1) d)
        (fixedBits (w + 1) (a % d)) (fixedBits w (a / d)))
      state (preparedDivideStacks w a d m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.divLens.put state
        { (default : DivControl) with divisorNonzero := true })
      (divideCoreResultStacks w d (a % d) (a / d) m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, sparseDivLocalDoneCfg,
    preparedDivideStacks, divideCoreResultStacks, renamedStacks,
    preparedDivRenaming, preparedDivDecode, divStacks, mapAlphabetStacks,
    sparseBitEncode]
  funext k
  cases k <;> rfl

theorem fullDivideCore_zero_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    ((fun o => o.bind (TM2.step
      (fullDivideCoreProgram returnLabel right)))^[divZeroRunTime w + 1])
      (some (lensRenamedCfg preparedDivRenaming FullInterpreterState.divLens
        (sparseDivLocalInitialCfg (fixedBits w a).reverse
          (fixedBits (w + 1) 0) (fixedBits (w + 1) 0))
        state (preparedDivideStacks w a 0 m base))) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel
        (FullInterpreterState.divLens.put state
          { (default : DivControl) with divisorNonzero := false })
        (divideCoreResultStacks w 0 0 0 m base))) := by
  have h := run_lensPhase_to_right preparedDivRenaming
    FullInterpreterState.divLens sparseDivCoreProgram .done (by rfl)
    returnLabel right (sparseDivLocal_zero_correct w a) rfl state
    (preparedDivideStacks w a 0 m base)
  rw [divideCore_zero_return_bridge returnLabel w a m base state] at h
  simpa [fullDivideCoreProgram] using h

theorem fullDivideCore_positive_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a d : Nat) (ha : a < 2 ^ w) (hd0 : 0 < d) (hd : d < 2 ^ w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ((fun o => o.bind (TM2.step
      (fullDivideCoreProgram returnLabel right)))^[divPositiveRunTime w + 1])
      (some (lensRenamedCfg preparedDivRenaming FullInterpreterState.divLens
        (sparseDivLocalInitialCfg (fixedBits w a).reverse
          (fixedBits (w + 1) d) (fixedBits (w + 1) 0))
        state (preparedDivideStacks w a d m base))) =
    some (mapLabelCfg Sum.inr
      (cleanReturnCfg returnLabel
        (FullInterpreterState.divLens.put state
          { (default : DivControl) with divisorNonzero := true })
        (divideCoreResultStacks w d (a % d) (a / d) m base))) := by
  have h := run_lensPhase_to_right preparedDivRenaming
    FullInterpreterState.divLens sparseDivCoreProgram .done (by rfl)
    returnLabel right (sparseDivLocal_positive_correct w a d ha hd0 hd) rfl
    state (preparedDivideStacks w a d m base)
  rw [divideCore_positive_return_bridge returnLabel w a d m base state] at h
  simpa [fullDivideCoreProgram] using h

end Lax51Proofs.RamToTM
end

-- Module 372/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullDivideCleanup20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev DivideCleanupFinalLabel (R : Type) := Sum DiscardLabel R
abbrev DivideCleanupTailLabel (R : Type) :=
  Sum DiscardLabel (DivideCleanupFinalLabel R)
abbrev FullDivideCleanLabel (R : Type) := Sum DivLabel (DivideCleanupTailLabel R)

def divideCleanupFinalProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DivideCleanupFinalLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (DivideCleanupFinalLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work2)
      FullInterpreterState.moveLens discardProgram .done returnLabel)
    right

def divideCleanupTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DivideCleanupTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (DivideCleanupTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl DiscardLabel.loop))
    (divideCleanupFinalProgram returnLabel right)

def fullDivideCleanProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullDivideCleanLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullDivideCleanLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft preparedDivRenaming FullInterpreterState.divLens
      sparseDivCoreProgram .done (Sum.inl DiscardLabel.loop))
    (divideCleanupTailProgram returnLabel right)

def divideAfterFirstCleanupStacks (w remainder quotient : Nat)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w quotient).map SparseSymbol.bit
  | .work2 => (fixedBits (w + 1) remainder).map SparseSymbol.bit
  | .work0 | .work1 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | k => base k

theorem divideFirstCleanup_bridge {N : Nat} {R : Type}
    (w d remainder quotient : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    cleanReturnCfg (Sum.inl DiscardLabel.loop : DivideCleanupTailLabel R)
      state (divideCoreResultStacks w d remainder quotient m base) =
    lensRenamedCfg (discardCoreRenaming .work1)
      FullInterpreterState.moveLens
      (discardCfg .loop ((fixedBits (w + 1) d).map SparseSymbol.bit))
      state (divideCoreResultStacks w d remainder quotient m base) := by
  simp [cleanReturnCfg, lensRenamedCfg, discardCoreRenaming, discardCfg,
    discardStacks, divideCoreResultStacks, renamedStacks]
  constructor
  · symm
    rw [← hmove, FullInterpreterState.moveLens.put_get]
  · funext k
    cases k <;> simp [renamedStacks, discardCoreRenaming, discardCfg,
      discardStacks, divideCoreResultStacks]

theorem divideSecondCleanup_bridge {N : Nat} {R : Type}
    (w remainder quotient : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg (discardCoreRenaming .work1)
      FullInterpreterState.moveLens
      (Sum.inl DiscardLabel.loop : DivideCleanupFinalLabel R)
      (discardCfg .done []) state
      (divideCoreResultStacks w 0 remainder quotient m base) =
    lensRenamedCfg (discardCoreRenaming .work2)
      FullInterpreterState.moveLens
      (discardCfg .loop
        ((fixedBits (w + 1) remainder).map SparseSymbol.bit))
      (FullInterpreterState.moveLens.put state default)
      (divideAfterFirstCleanupStacks w remainder quotient m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, discardCoreRenaming, discardCfg,
    discardStacks, divideCoreResultStacks, divideAfterFirstCleanupStacks,
    renamedStacks]
  constructor
  · rfl
  · funext k
    cases k <;> rfl

theorem divideCleanup_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w remainder quotient : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg (discardCoreRenaming .work2)
      FullInterpreterState.moveLens returnLabel
      (discardCfg .done []) state
      (divideAfterFirstCleanupStacks w remainder quotient m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (operandBoundaryBase w quotient m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    discardCoreRenaming, discardCfg, discardStacks,
    divideAfterFirstCleanupStacks, operandBoundaryBase, renamedStacks]
  funext k
  cases k <;> rfl

theorem fullDivideClean_zero_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      FullInterpreterState.moveLens.get finalState = default ∧
      FullInterpreterState.literalLens.get finalState =
        FullInterpreterState.literalLens.get state ∧
      ((fun o => o.bind (TM2.step
        (fullDivideCleanProgram returnLabel right)))^[
          divZeroRunTime w + 2 * w + 7])
        (some (lensRenamedCfg preparedDivRenaming FullInterpreterState.divLens
          (sparseDivLocalInitialCfg (fixedBits w a).reverse
            (fixedBits (w + 1) 0) (fixedBits (w + 1) 0))
          state (preparedDivideStacks w a 0 m base))) =
      some (mapLabelCfg (fun l : DivideCleanupTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : DivideCleanupFinalLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w 0 m base))))) := by
  have hcore := fullDivideCore_zero_correct
    (Sum.inl DiscardLabel.loop : DivideCleanupTailLabel R)
    (divideCleanupTailProgram returnLabel right) w a m base state
  let coreState := FullInterpreterState.divLens.put state
    { (default : DivControl) with divisorNonzero := false }
  rw [divideFirstCleanup_bridge (R := R) w 0 0 0 m base coreState
    (by simpa [coreState, FullInterpreterState.moveLens, FullInterpreterState.divLens, FullInterpreterState.macroLens, InterpreterMacroState.moveLens, InterpreterMacroState.divLens, StateLens.comp] using hmove)] at hcore
  have hfirstRaw := run_lensPhase_to_right (discardCoreRenaming .work1)
    FullInterpreterState.moveLens discardProgram .done (by rfl)
    (Sum.inl DiscardLabel.loop) (divideCleanupFinalProgram returnLabel right)
    (discard_correct ((fixedBits (w + 1) 0).map SparseSymbol.bit)) rfl
    coreState (divideCoreResultStacks w 0 0 0 m base)
  simp only [List.length_map, fixedBits_length] at hfirstRaw
  rw [divideSecondCleanup_bridge (R := R) w 0 0 m base coreState] at hfirstRaw
  let firstState := FullInterpreterState.moveLens.put coreState default
  have hsecondRaw := run_lensPhase_to_right (discardCoreRenaming .work2)
    FullInterpreterState.moveLens discardProgram .done (by rfl)
    returnLabel right
    (discard_correct ((fixedBits (w + 1) 0).map SparseSymbol.bit)) rfl
    firstState (divideAfterFirstCleanupStacks w 0 0 m base)
  simp only [List.length_map, fixedBits_length] at hsecondRaw
  rw [divideCleanup_return_bridge returnLabel w 0 0 m base firstState]
    at hsecondRaw
  have hcleanup := chain_liftRightProgram (m := w + 3) (n := w + 3)
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl DiscardLabel.loop))
    (divideCleanupFinalProgram returnLabel right) hfirstRaw hsecondRaw
  have hcleanup' :
      ((fun o => o.bind (TM2.step
        (divideCleanupTailProgram returnLabel right)))^[2 * w + 6])
        (some (lensRenamedCfg (discardCoreRenaming .work1)
          FullInterpreterState.moveLens
          (discardCfg .loop ((fixedBits (w + 1) 0).map SparseSymbol.bit))
          coreState (divideCoreResultStacks w 0 0 0 m base))) =
      some (mapLabelCfg (fun l : DivideCleanupFinalLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
          (cleanReturnCfg returnLabel
            (FullInterpreterState.moveLens.put firstState default)
            (operandBoundaryBase w 0 m base)))) := by
    simpa only [divideCleanupTailProgram,
      show w + 3 + (w + 3) = 2 * w + 6 by omega] using hcleanup
  have hall := chain_liftRightProgram
    (m := divZeroRunTime w + 1) (n := 2 * w + 6)
    (lensPhaseLeft preparedDivRenaming FullInterpreterState.divLens
      sparseDivCoreProgram .done (Sum.inl DiscardLabel.loop))
    (divideCleanupTailProgram returnLabel right) hcore hcleanup'
  refine ⟨FullInterpreterState.moveLens.put firstState default,
    FullInterpreterState.moveLens.get_put _ _, by rfl, ?_⟩
  have ht : divZeroRunTime w + 2 * w + 7 =
      (divZeroRunTime w + 1) + (2 * w + 6) := by omega
  rw [ht]
  simpa [fullDivideCleanProgram, coreState, firstState] using hall

theorem fullDivideClean_positive_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a d : Nat) (ha : a < 2 ^ w) (hd0 : 0 < d) (hd : d < 2 ^ w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      FullInterpreterState.moveLens.get finalState = default ∧
      FullInterpreterState.literalLens.get finalState =
        FullInterpreterState.literalLens.get state ∧
      ((fun o => o.bind (TM2.step
        (fullDivideCleanProgram returnLabel right)))^[
          divPositiveRunTime w + 2 * w + 7])
        (some (lensRenamedCfg preparedDivRenaming FullInterpreterState.divLens
          (sparseDivLocalInitialCfg (fixedBits w a).reverse
            (fixedBits (w + 1) d) (fixedBits (w + 1) 0))
          state (preparedDivideStacks w a d m base))) =
      some (mapLabelCfg (fun l : DivideCleanupTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : DivideCleanupFinalLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (operandBoundaryBase w (a / d) m base))))) := by
  have hcore := fullDivideCore_positive_correct
    (Sum.inl DiscardLabel.loop : DivideCleanupTailLabel R)
    (divideCleanupTailProgram returnLabel right) w a d ha hd0 hd m base state
  let coreState := FullInterpreterState.divLens.put state
    { (default : DivControl) with divisorNonzero := true }
  rw [divideFirstCleanup_bridge (R := R) w d (a % d) (a / d) m base coreState
    (by simpa [coreState, FullInterpreterState.moveLens, FullInterpreterState.divLens, FullInterpreterState.macroLens, InterpreterMacroState.moveLens, InterpreterMacroState.divLens, StateLens.comp] using hmove)]
    at hcore
  have hfirstRaw := run_lensPhase_to_right (discardCoreRenaming .work1)
    FullInterpreterState.moveLens discardProgram .done (by rfl)
    (Sum.inl DiscardLabel.loop) (divideCleanupFinalProgram returnLabel right)
    (discard_correct ((fixedBits (w + 1) d).map SparseSymbol.bit)) rfl
    coreState (divideCoreResultStacks w d (a % d) (a / d) m base)
  simp only [List.length_map, fixedBits_length] at hfirstRaw
  have hbridge : phaseReturnCfg (discardCoreRenaming .work1)
      FullInterpreterState.moveLens
      (Sum.inl DiscardLabel.loop : DivideCleanupFinalLabel R)
      (discardCfg .done []) coreState
      (divideCoreResultStacks w d (a % d) (a / d) m base) =
    lensRenamedCfg (discardCoreRenaming .work2)
      FullInterpreterState.moveLens
      (discardCfg .loop ((fixedBits (w + 1) (a % d)).map SparseSymbol.bit))
      (FullInterpreterState.moveLens.put coreState default)
      (divideAfterFirstCleanupStacks w (a % d) (a / d) m base) := by
    simp [phaseReturnCfg, lensRenamedCfg, discardCoreRenaming, discardCfg,
      discardStacks, divideCoreResultStacks, divideAfterFirstCleanupStacks,
      renamedStacks]
    constructor
    · rfl
    · funext k
      cases k <;> rfl
  rw [hbridge] at hfirstRaw
  let firstState := FullInterpreterState.moveLens.put coreState default
  have hsecondRaw := run_lensPhase_to_right (discardCoreRenaming .work2)
    FullInterpreterState.moveLens discardProgram .done (by rfl)
    returnLabel right
    (discard_correct ((fixedBits (w + 1) (a % d)).map SparseSymbol.bit)) rfl
    firstState (divideAfterFirstCleanupStacks w (a % d) (a / d) m base)
  simp only [List.length_map, fixedBits_length] at hsecondRaw
  rw [divideCleanup_return_bridge returnLabel w (a % d) (a / d) m base firstState]
    at hsecondRaw
  have hcleanup := chain_liftRightProgram (m := w + 3) (n := w + 3)
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl DiscardLabel.loop))
    (divideCleanupFinalProgram returnLabel right) hfirstRaw hsecondRaw
  have hcleanup' :
      ((fun o => o.bind (TM2.step
        (divideCleanupTailProgram returnLabel right)))^[2 * w + 6])
        (some (lensRenamedCfg (discardCoreRenaming .work1)
          FullInterpreterState.moveLens
          (discardCfg .loop ((fixedBits (w + 1) d).map SparseSymbol.bit))
          coreState (divideCoreResultStacks w d (a % d) (a / d) m base))) =
      some (mapLabelCfg (fun l : DivideCleanupFinalLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
          (cleanReturnCfg returnLabel
            (FullInterpreterState.moveLens.put firstState default)
            (operandBoundaryBase w (a / d) m base)))) := by
    simpa only [divideCleanupTailProgram,
      show w + 3 + (w + 3) = 2 * w + 6 by omega] using hcleanup
  have hall := chain_liftRightProgram
    (m := divPositiveRunTime w + 1) (n := 2 * w + 6)
    (lensPhaseLeft preparedDivRenaming FullInterpreterState.divLens
      sparseDivCoreProgram .done (Sum.inl DiscardLabel.loop))
    (divideCleanupTailProgram returnLabel right) hcore hcleanup'
  refine ⟨FullInterpreterState.moveLens.put firstState default,
    FullInterpreterState.moveLens.get_put _ _, by rfl, ?_⟩
  have ht : divPositiveRunTime w + 2 * w + 7 =
      (divPositiveRunTime w + 1) + (2 * w + 6) := by omega
  rw [ht]
  simpa [fullDivideCleanProgram, coreState, firstState] using hall

end Lax51Proofs.RamToTM
end

-- Module 373/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullDivideMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

theorem fixedBits_succ_of_lt (w n : Nat) (h : n < 2 ^ w) :
    fixedBits (w + 1) n = fixedBits w n ++ [false] := by
  apply bitsValue_injective_of_length
  · simp
  · rw [bitsValue_append_false, bitsValue_fixedBits_of_lt h]
    exact bitsValue_fixedBits_of_lt (lt_trans h (by
      rw [pow_succ]
      omega))

def divideZeroEncode : ZeroWordStack -> CoreStack
  | .query => .work1
  | .backup => .work3
  | .result => .work2

def divideZeroDecode : CoreStack -> Option ZeroWordStack
  | .work1 => some .query
  | .work3 => some .backup
  | .work2 => some .result
  | _ => none

def divideZeroRenaming : StackRenaming ZeroWordStack CoreStack where
  encode := divideZeroEncode
  decode := divideZeroDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;>
      simp [divideZeroDecode, divideZeroEncode] at h ⊢

inductive DividePrepareLabel
  | pushExtension
  deriving DecidableEq, Fintype, Inhabited

abbrev DivideZeroTailLabel (R : Type) :=
  Sum ZeroWordLabel (FullDivideCleanLabel R)
abbrev DivideDividendTailLabel (R : Type) :=
  Sum SymbolMoveLabel (DivideZeroTailLabel R)
abbrev DivideDivisorTailLabel (R : Type) :=
  Sum SymbolMoveLabel (DivideDividendTailLabel R)
abbrev FullDivideLabel (R : Type) :=
  Sum DividePrepareLabel (DivideDivisorTailLabel R)

def dividePrepareReset {N : Nat} (state : FullInterpreterState N) :
    FullInterpreterState N :=
  FullInterpreterState.zeroLens.put
    (FullInterpreterState.divLens.put
      (FullInterpreterState.moveLens.put state default) default) default

def dividePrepareProgram {N : Nat} {R : Type} : DividePrepareLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (FullDivideLabel R) (FullInterpreterState N)
  | .pushExtension =>
      .push .work0 (fun _ => .bit false) <|
      .load dividePrepareReset <|
      .goto fun _ => Sum.inr (Sum.inl SymbolMoveLabel.loop)

def divideZeroTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DivideZeroTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (DivideZeroTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft divideZeroRenaming FullInterpreterState.zeroLens
      zeroWordProgram .done (Sum.inl DivLabel.inspectDivisor))
    (fullDivideCleanProgram returnLabel right)

def divideDividendTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DivideDividendTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (DivideDividendTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl ZeroWordLabel.fill))
    (divideZeroTailProgram returnLabel right)

def divideDivisorTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DivideDivisorTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (DivideDivisorTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (divideDividendTailProgram returnLabel right)

def fullDivideProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    FullDivideLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (FullDivideLabel R)
      (FullInterpreterState N) :=
  liftRightProgram dividePrepareProgram
    (divideDivisorTailProgram returnLabel right)

def divideDivisorReadyStacks (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w a).map SparseSymbol.bit
  | .work1 => (fixedBits (w + 1) d).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work0 | .work2 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def divideDividendReadyStacks (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .work7 => (fixedBits w a).reverse.map SparseSymbol.bit
  | .work1 => (fixedBits (w + 1) d).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .accumulator | .work0 | .work2 | .work3 | .work4 | .work5 | .work6 => []
  | k => base k

theorem dividePrepare_step {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    TM2.step (fullDivideProgram returnLabel right)
      (mapLabelCfg Sum.inl
        (cleanReturnCfg DividePrepareLabel.pushExtension state
          (operandResultBase w a d m base))) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg
        (symbolMoveCoreRenaming .work0 .work1 (by decide))
        FullInterpreterState.moveLens
        (symbolMoveLocalCfg .loop
          (.bit false :: (fixedBits w d).reverse.map SparseSymbol.bit) [])
        (dividePrepareReset state) (operandResultBase w a d m base))) := by
  simp [fullDivideProgram, dividePrepareProgram, cleanReturnCfg, mapLabelCfg,
    liftRightProgram, TM2.step, lensRenamedCfg, dividePrepareReset]
  constructor
  · rfl
  · constructor
    · rfl
    · funext k
      cases k <;> simp [operandResultBase, renamedStacks,
        symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
        symbolMoveStacks]

theorem divideDivisor_bridge {N : Nat} {R : Type}
    (w a d : Nat) (hd : d < 2 ^ w) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl SymbolMoveLabel.loop : DivideDividendTailLabel R)
      (symbolMoveLocalCfg .done []
        ((.bit false :: (fixedBits w d).reverse.map SparseSymbol.bit).reverse))
      state (operandResultBase w a d m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((fixedBits w a).map SparseSymbol.bit) [])
      (FullInterpreterState.moveLens.put state default)
      (divideDivisorReadyStacks w a d m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
    operandResultBase, divideDivisorReadyStacks, renamedStacks,
    fixedBits_succ_of_lt w d hd, List.map_append, List.map_reverse]
  constructor
  · rfl
  · funext k
    cases k <;> simp [operandResultBase, divideDivisorReadyStacks,
      renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      symbolMoveLocalCfg, symbolMoveStacks, fixedBits_succ_of_lt w d hd,
      List.map_append, List.map_reverse]

theorem divideDividend_bridge {N : Nat} {R : Type}
    (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hzero : FullInterpreterState.zeroLens.get state = default) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl ZeroWordLabel.fill : DivideZeroTailLabel R)
      (symbolMoveLocalCfg .done []
        ((fixedBits w a).map SparseSymbol.bit).reverse)
      state (divideDivisorReadyStacks w a d m base) =
    lensRenamedCfg divideZeroRenaming FullInterpreterState.zeroLens
      (zeroWordTypedCfg .fill
        ((fixedBits (w + 1) d).map SparseSymbol.bit) [] [])
      (FullInterpreterState.moveLens.put state default)
      (divideDividendReadyStacks w a d m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
    divideDivisorReadyStacks, divideDividendReadyStacks,
    divideZeroRenaming, divideZeroDecode, zeroWordTypedCfg,
    zeroWordStacks, renamedStacks]
  constructor
  · symm
    have hz : FullInterpreterState.zeroLens.get
        (FullInterpreterState.moveLens.put state default) = default := by
      simpa [FullInterpreterState.zeroLens, FullInterpreterState.moveLens, FullInterpreterState.macroLens, InterpreterMacroState.zeroLens, InterpreterMacroState.moveLens, StateLens.comp] using hzero
    rw [← hz, FullInterpreterState.zeroLens.put_get]
  · funext k
    cases k <;> simp [divideDivisorReadyStacks, divideDividendReadyStacks,
      divideZeroRenaming, divideZeroDecode, zeroWordTypedCfg,
      zeroWordStacks, renamedStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
      List.map_reverse]

theorem divideZero_bridge {N : Nat} {R : Type}
    (w a d : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hdiv : FullInterpreterState.divLens.get state = default) :
    phaseReturnCfg divideZeroRenaming FullInterpreterState.zeroLens
      (Sum.inl DivLabel.inspectDivisor : FullDivideCleanLabel R)
      (zeroWordTypedCfg .done
        ((fixedBits (w + 1) d).map SparseSymbol.bit) []
        (List.replicate (w + 1) (.bit false)))
      state (divideDividendReadyStacks w a d m base) =
    lensRenamedCfg preparedDivRenaming FullInterpreterState.divLens
      (sparseDivLocalInitialCfg (fixedBits w a).reverse
        (fixedBits (w + 1) d) (fixedBits (w + 1) 0))
      (FullInterpreterState.zeroLens.put state default)
      (preparedDivideStacks w a d m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, divideZeroRenaming,
    divideZeroDecode, zeroWordTypedCfg, zeroWordStacks,
    divideDividendReadyStacks, preparedDivideStacks,
    preparedDivRenaming, preparedDivDecode, sparseDivLocalInitialCfg,
    divStacks, mapAlphabetStacks, sparseBitEncode, renamedStacks]
  constructor
  · symm
    have hd : FullInterpreterState.divLens.get
        (FullInterpreterState.zeroLens.put state default) = default := by
      simpa [FullInterpreterState.zeroLens, FullInterpreterState.divLens, FullInterpreterState.macroLens, InterpreterMacroState.zeroLens, InterpreterMacroState.divLens, StateLens.comp] using hdiv
    rw [← hd, FullInterpreterState.divLens.put_get]
  · funext k
    cases k <;> simp [divideZeroRenaming, divideZeroDecode,
      zeroWordTypedCfg, zeroWordStacks, divideDividendReadyStacks,
      preparedDivideStacks, preparedDivRenaming, preparedDivDecode,
      sparseDivLocalInitialCfg, divStacks, mapAlphabetStacks,
      sparseBitEncode, renamedStacks]

theorem dividePrepare_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a d : Nat) (hd : d < 2 ^ w) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    ∃ preparedState,
      FullInterpreterState.moveLens.get preparedState = default ∧
      FullInterpreterState.literalLens.get preparedState =
        FullInterpreterState.literalLens.get state ∧
      ((fun o => o.bind (TM2.step
        (fullDivideProgram returnLabel right)))^[4 * w + 11])
        (some (mapLabelCfg Sum.inl
          (cleanReturnCfg DividePrepareLabel.pushExtension state
            (operandResultBase w a d m base)))) =
      (some <| mapLabelCfg (fun l : DivideDivisorTailLabel R => Sum.inr l) <|
        mapLabelCfg (fun l : DivideDividendTailLabel R => Sum.inr l) <|
          mapLabelCfg (fun l : DivideZeroTailLabel R => Sum.inr l) <|
            mapLabelCfg (fun l : FullDivideCleanLabel R => Sum.inr l) <|
              lensRenamedCfg (Λx := DivideCleanupTailLabel R)
                preparedDivRenaming FullInterpreterState.divLens
                (sparseDivLocalInitialCfg (fixedBits w a).reverse
                  (fixedBits (w + 1) d) (fixedBits (w + 1) 0))
                preparedState (preparedDivideStacks w a d m base)) := by
  have hpush := dividePrepare_step returnLabel right w a d m base state
  have hpush' :
      ((fun x => x.bind (TM2.step
        (fullDivideProgram returnLabel right)))^[1])
        (some (mapLabelCfg Sum.inl
          (cleanReturnCfg DividePrepareLabel.pushExtension state
            (operandResultBase w a d m base)))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .work1 (by decide))
          FullInterpreterState.moveLens
          (symbolMoveLocalCfg .loop
            (.bit false :: (fixedBits w d).reverse.map SparseSymbol.bit) [])
          (dividePrepareReset state) (operandResultBase w a d m base))) := by
    simpa using hpush
  have hdivisor := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work0 .work1 (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop)
    (divideDividendTailProgram returnLabel right)
    (symbolMoveLocal_correct
      (.bit false :: (fixedBits w d).reverse.map SparseSymbol.bit) []) rfl
    (dividePrepareReset state) (operandResultBase w a d m base)
  simp only [List.length_cons, List.length_map, List.length_reverse,
    fixedBits_length, List.append_nil] at hdivisor
  rw [divideDivisor_bridge (R := R) w a d hd m base
    (dividePrepareReset state)] at hdivisor
  let divisorState := FullInterpreterState.moveLens.put
    (dividePrepareReset state) default
  have hdividend := run_lensPhase_to_right
    (symbolMoveCoreRenaming .accumulator .work7 (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl ZeroWordLabel.fill) (divideZeroTailProgram returnLabel right)
    (symbolMoveLocal_correct ((fixedBits w a).map SparseSymbol.bit) []) rfl
    divisorState (divideDivisorReadyStacks w a d m base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at hdividend
  rw [divideDividend_bridge (R := R) w a d m base divisorState
    (by rfl)] at hdividend
  let dividendState := FullInterpreterState.moveLens.put divisorState default
  have hzero := run_lensPhase_to_right divideZeroRenaming
    FullInterpreterState.zeroLens zeroWordProgram .done (by rfl)
    (Sum.inl DivLabel.inspectDivisor) (fullDivideCleanProgram returnLabel right)
    (zeroWordTyped_correct
      ((fixedBits (w + 1) d).map SparseSymbol.bit) []) rfl
    dividendState (divideDividendReadyStacks w a d m base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at hzero
  rw [divideZero_bridge (R := R) w a d m base dividendState
    (by rfl)] at hzero
  have h23 := chain_liftRightProgram (m := w + 2) (n := 2 * w + 5)
    (lensPhaseLeft
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl ZeroWordLabel.fill))
    (divideZeroTailProgram returnLabel right) hdividend hzero
  have h123 := chain_liftRightProgram
    (m := w + 3) (n := (w + 2) + (2 * w + 5))
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (divideDividendTailProgram returnLabel right) hdivisor h23
  have hrest := transport_iterate_liftRightProgram dividePrepareProgram
    (divideDivisorTailProgram returnLabel right) h123
  have hall := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (FullDivideLabel R) (FullInterpreterState N)) =>
      x.bind (TM2.step (fullDivideProgram returnLabel right))) hpush' hrest
  refine ⟨FullInterpreterState.zeroLens.put dividendState default, by rfl,
    by rfl, ?_⟩
  have ht : 4 * w + 11 =
      1 + ((w + 3) + ((w + 2) + (2 * w + 5))) := by omega
  rw [ht]
  simpa [fullDivideProgram, divisorState, dividendState] using hall

def embedFullDivideReturnCfg {N : Nat} {R : Type}
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) (FullDivideLabel R)
      (FullInterpreterState N) :=
  mapLabelCfg (fun l : DivideDivisorTailLabel R => Sum.inr l) <|
    mapLabelCfg (fun l : DivideDividendTailLabel R => Sum.inr l) <|
      mapLabelCfg (fun l : DivideZeroTailLabel R => Sum.inr l) <|
        mapLabelCfg (fun l : FullDivideCleanLabel R => Sum.inr l) <|
          mapLabelCfg (fun l : DivideCleanupTailLabel R => Sum.inr l) <|
            mapLabelCfg (fun l : DivideCleanupFinalLabel R => Sum.inr l) <|
              mapLabelCfg (fun l : R => Sum.inr l) c

theorem fullDivide_zero_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    ∃ finalState,
      FullInterpreterState.moveLens.get finalState = default ∧
      FullInterpreterState.literalLens.get finalState =
        FullInterpreterState.literalLens.get state ∧
      ((fun o => o.bind (TM2.step
        (fullDivideProgram returnLabel right)))^[divZeroRunTime w + 6 * w + 18])
        (some (mapLabelCfg Sum.inl
          (cleanReturnCfg DividePrepareLabel.pushExtension state
            (operandResultBase w a 0 m base)))) =
      some (embedFullDivideReturnCfg
        (cleanReturnCfg returnLabel finalState
          (operandBoundaryBase w 0 m base))) := by
  have hzeroLt : 0 < 2 ^ w := by positivity
  rcases dividePrepare_correct returnLabel right w a 0 hzeroLt m base state with
    ⟨preparedState, hmove, hprepareLiteral, hprepare⟩
  rcases fullDivideClean_zero_correct returnLabel right w a m base
      preparedState hmove with
    ⟨finalState, hfinalMove, hfinalLiteral, hclean⟩
  have hzeroLift := transport_iterate_liftRightProgram
    (lensPhaseLeft divideZeroRenaming FullInterpreterState.zeroLens
      zeroWordProgram .done (Sum.inl DivLabel.inspectDivisor))
    (fullDivideCleanProgram returnLabel right) hclean
  have hdividendLift := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl ZeroWordLabel.fill))
    (divideZeroTailProgram returnLabel right) hzeroLift
  have hdivisorLift := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (divideDividendTailProgram returnLabel right) hdividendLift
  have hcleanLift := transport_iterate_liftRightProgram dividePrepareProgram
    (divideDivisorTailProgram returnLabel right) hdivisorLift
  have hall := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (FullDivideLabel R) (FullInterpreterState N)) =>
      x.bind (TM2.step (fullDivideProgram returnLabel right)))
    hprepare hcleanLift
  refine ⟨finalState, hfinalMove, hfinalLiteral.trans hprepareLiteral, ?_⟩
  have ht : divZeroRunTime w + 6 * w + 18 =
      (4 * w + 11) + (divZeroRunTime w + 2 * w + 7) := by omega
  rw [ht]
  simpa [fullDivideProgram, divideDivisorTailProgram,
    divideDividendTailProgram, divideZeroTailProgram,
    embedFullDivideReturnCfg] using hall

theorem fullDivide_positive_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w a d : Nat) (ha : a < 2 ^ w) (hd0 : 0 < d) (hd : d < 2 ^ w)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    ∃ finalState,
      FullInterpreterState.moveLens.get finalState = default ∧
      FullInterpreterState.literalLens.get finalState =
        FullInterpreterState.literalLens.get state ∧
      ((fun o => o.bind (TM2.step
        (fullDivideProgram returnLabel right)))^[
          divPositiveRunTime w + 6 * w + 18])
        (some (mapLabelCfg Sum.inl
          (cleanReturnCfg DividePrepareLabel.pushExtension state
            (operandResultBase w a d m base)))) =
      some (embedFullDivideReturnCfg
        (cleanReturnCfg returnLabel finalState
          (operandBoundaryBase w (a / d) m base))) := by
  rcases dividePrepare_correct returnLabel right w a d hd m base state with
    ⟨preparedState, hmove, hprepareLiteral, hprepare⟩
  rcases fullDivideClean_positive_correct returnLabel right w a d ha hd0 hd
      m base preparedState hmove with
    ⟨finalState, hfinalMove, hfinalLiteral, hclean⟩
  have hzeroLift := transport_iterate_liftRightProgram
    (lensPhaseLeft divideZeroRenaming FullInterpreterState.zeroLens
      zeroWordProgram .done (Sum.inl DivLabel.inspectDivisor))
    (fullDivideCleanProgram returnLabel right) hclean
  have hdividendLift := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl ZeroWordLabel.fill))
    (divideZeroTailProgram returnLabel right) hzeroLift
  have hdivisorLift := transport_iterate_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (divideDividendTailProgram returnLabel right) hdividendLift
  have hcleanLift := transport_iterate_liftRightProgram dividePrepareProgram
    (divideDivisorTailProgram returnLabel right) hdivisorLift
  have hall := chain_loadInstruction_iterations
    (fun x : Option (TM2.Cfg (fun _ : CoreStack => SparseSymbol)
        (FullDivideLabel R) (FullInterpreterState N)) =>
      x.bind (TM2.step (fullDivideProgram returnLabel right)))
    hprepare hcleanLift
  refine ⟨finalState, hfinalMove, hfinalLiteral.trans hprepareLiteral, ?_⟩
  have ht : divPositiveRunTime w + 6 * w + 18 =
      (4 * w + 11) + (divPositiveRunTime w + 2 * w + 7) := by omega
  rw [ht]
  simpa [fullDivideProgram, divideDivisorTailProgram,
    divideDividendTailProgram, divideZeroTailProgram,
    embedFullDivideReturnCfg] using hall

end Lax51Proofs.RamToTM
end

-- Module 374/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMConditionalAccumulatorZero20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

def operandLiteralOversized {N : Nat} (o : Op)
    (state : FullInterpreterState N) : Bool :=
  match o with
  | .lit _ => (FullInterpreterState.literalLens.get state).remaining.val != 0
  | .mem _ | .ind _ => false

inductive ConditionalZeroLabel
  | rewrite | done
  deriving DecidableEq, Fintype, Inhabited

def conditionalZeroProgram (N : Nat) (o : Op) : ConditionalZeroLabel ->
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) ConditionalZeroLabel
      (FullInterpreterState N)
  | .rewrite =>
      .pop .accumulator
        (fun s a => FullInterpreterState.moveLens.put s ⟨a⟩) <|
      .branch (fun s => (FullInterpreterState.moveLens.get s).held.isNone)
        (.load (fun s => FullInterpreterState.moveLens.put s default) <|
          .goto fun _ => .done)
        (.push .work0 (fun s =>
            if operandLiteralOversized o s then .bit false
            else (FullInterpreterState.moveLens.get s).held.getD (.bit false)) <|
          .load (fun s => FullInterpreterState.moveLens.put s default) <|
            .goto fun _ => .rewrite)
  | .done => .halt

def conditionalZeroCfg {N : Nat} (label : ConditionalZeroLabel)
    (state : FullInterpreterState N) (source target : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) ConditionalZeroLabel
      (FullInterpreterState N) where
  l := some label
  var := state
  stk := fun
    | .accumulator => source
    | .work0 => target
    | k => base k

@[simp] theorem operandLiteralOversized_move_put {N : Nat} (o : Op)
    (state : FullInterpreterState N) (move : SymbolMoveControl) :
    operandLiteralOversized o (FullInterpreterState.moveLens.put state move) =
      operandLiteralOversized o state := by
  cases o <;> rfl

@[simp] theorem conditionalZero_step_nil {N : Nat} (o : Op)
    (state : FullInterpreterState N) (target : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (conditionalZeroProgram N o)
      (conditionalZeroCfg .rewrite state [] target base) =
    some (conditionalZeroCfg .done
      (FullInterpreterState.moveLens.put state default) [] target base) := by
  simp [conditionalZeroProgram, conditionalZeroCfg, TM2.step,
    FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]

@[simp] theorem conditionalZero_step_cons {N : Nat} (o : Op)
    (state : FullInterpreterState N) (x : SparseSymbol)
    (xs target : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol) :
    TM2.step (conditionalZeroProgram N o)
      (conditionalZeroCfg .rewrite state (x :: xs) target base) =
    some (conditionalZeroCfg .rewrite
      (FullInterpreterState.moveLens.put state default) xs
      ((if operandLiteralOversized o state then .bit false else x) :: target)
      base) := by
  simp [conditionalZeroProgram, conditionalZeroCfg, TM2.step,
    Function.update, FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

def conditionallyRewritten (zero : Bool) (source : List SparseSymbol) :
    List SparseSymbol :=
  if zero then List.replicate source.length (.bit false) else source.reverse

theorem conditionalZero_iterate {N : Nat} (o : Op)
    (state : FullInterpreterState N) (source target : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ((fun x => x.bind (TM2.step (conditionalZeroProgram N o)))^[source.length])
      (some (conditionalZeroCfg .rewrite state source target base)) =
    some (conditionalZeroCfg .rewrite
      (FullInterpreterState.moveLens.put state default) []
      (conditionallyRewritten (operandLiteralOversized o state) source ++ target)
      base) := by
  induction source generalizing state target base with
  | nil =>
      have hs : FullInterpreterState.moveLens.put state default = state := by
        rw [← hmove, FullInterpreterState.moveLens.put_get]
      simp [conditionallyRewritten, hs]
  | cons x xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, conditionalZero_step_cons]
      rw [ih (FullInterpreterState.moveLens.put state default)
        ((if operandLiteralOversized o state then .bit false else x) :: target)
        base (FullInterpreterState.moveLens.get_put _ _)]
      by_cases h : operandLiteralOversized o state <;>
        simp [conditionallyRewritten, h, List.replicate_succ,
          List.reverse_cons, List.append_assoc,
          FullInterpreterState.moveLens.put_put,
          replicate_append_same_cons]

theorem conditionalZero_correct {N : Nat} (o : Op)
    (state : FullInterpreterState N) (source : List SparseSymbol)
    (base : CoreStack -> List SparseSymbol)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ((fun x => x.bind (TM2.step (conditionalZeroProgram N o)))^[source.length + 1])
      (some (conditionalZeroCfg .rewrite state source [] base)) =
    some (conditionalZeroCfg .done
      (FullInterpreterState.moveLens.put state default) []
      (conditionallyRewritten (operandLiteralOversized o state) source) base) := by
  rw [Nat.add_comm, Function.iterate_add_apply,
    conditionalZero_iterate o state source [] base hmove]
  simp only [List.append_nil, Function.iterate_one, Option.bind_some,
    conditionalZero_step_nil, FullInterpreterState.moveLens.put_put]

end Lax51Proofs.RamToTM
end

-- Module 375/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMConditionalAccumulatorZeroPhase20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

abbrev ConditionalZeroTailLabel (R : Type) := Sum SymbolMoveLabel R
abbrev ConditionalZeroPhaseLabel (R : Type) :=
  Sum ConditionalZeroLabel (ConditionalZeroTailLabel R)

def conditionalZeroTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ConditionalZeroTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ConditionalZeroTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def conditionalZeroPhaseProgram {N : Nat} {R : Type} (o : Op)
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ConditionalZeroPhaseLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ConditionalZeroPhaseLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft coreIdentityRenaming (fullStateIdentityLens N)
      (conditionalZeroProgram N o) .done (Sum.inl SymbolMoveLabel.loop))
    (conditionalZeroTailProgram returnLabel right)

def conditionalZeroIntermediateStacks (w value : Nat) (zero : Bool)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .work0 => conditionallyRewritten zero
      ((fixedBits w value).map SparseSymbol.bit)
  | .accumulator => []
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work1 | .work2 | .work3 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

theorem conditionalZero_head_bridge {N : Nat} {R : Type}
    (o : Op) (w value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg coreIdentityRenaming (fullStateIdentityLens N)
      (Sum.inl SymbolMoveLabel.loop : ConditionalZeroTailLabel R)
      (conditionalZeroCfg .done
        (FullInterpreterState.moveLens.put state default) []
        (conditionallyRewritten (operandLiteralOversized o state)
          ((fixedBits w value).map SparseSymbol.bit))
        (operandBoundaryBase w value m base))
      state (operandBoundaryBase w value m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        (conditionallyRewritten (operandLiteralOversized o state)
          ((fixedBits w value).map SparseSymbol.bit)) [])
      (FullInterpreterState.moveLens.put state default)
      (conditionalZeroIntermediateStacks w value
        (operandLiteralOversized o state) m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, fullStateIdentityLens,
    conditionalZeroCfg, operandBoundaryBase, conditionalZeroIntermediateStacks,
    renamedStacks_coreIdentity, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks, renamedStacks]
  constructor
  · rfl
  · funext k
    cases k <;> simp [conditionalZeroIntermediateStacks,
      operandBoundaryBase, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      symbolMoveLocalCfg, symbolMoveStacks, renamedStacks]

theorem conditionallyRewritten_reverse (w value : Nat) (zero : Bool) :
    (conditionallyRewritten zero ((fixedBits w value).map SparseSymbol.bit)).reverse =
      (fixedBits w (if zero then 0 else value)).map SparseSymbol.bit := by
  cases zero
  · simp [conditionallyRewritten, List.map_reverse]
  · simp [conditionallyRewritten]

theorem conditionalZero_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w value : Nat) (zero : Bool) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens returnLabel
      (symbolMoveLocalCfg .done []
        (conditionallyRewritten zero
          ((fixedBits w value).map SparseSymbol.bit)).reverse)
      state (conditionalZeroIntermediateStacks w value zero m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (operandBoundaryBase w (if zero then 0 else value) m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, conditionalZeroIntermediateStacks,
    operandBoundaryBase, renamedStacks, conditionallyRewritten_reverse]
  funext k
  cases k <;> simp [conditionalZeroIntermediateStacks, operandBoundaryBase,
    renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, conditionallyRewritten_reverse]

theorem conditionalZeroPhase_correct {N : Nat} {R : Type}
    (o : Op) (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w value : Nat) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step
        (conditionalZeroPhaseProgram o returnLabel right)))^[2 * w + 4])
        (some (lensRenamedCfg coreIdentityRenaming (fullStateIdentityLens N)
          (conditionalZeroCfg .rewrite state
            ((fixedBits w value).map SparseSymbol.bit) []
            (operandBoundaryBase w value m base))
          state (operandBoundaryBase w value m base))) =
      some (mapLabelCfg (fun l : ConditionalZeroTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : R => Sum.inr l)
          (cleanReturnCfg returnLabel finalState
            (operandBoundaryBase w
              (if operandLiteralOversized o state then 0 else value) m base)))) := by
  have hhead := run_lensPhase_to_right coreIdentityRenaming
    (fullStateIdentityLens N) (conditionalZeroProgram N o) .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (conditionalZeroTailProgram returnLabel right)
    (conditionalZero_correct o state
      ((fixedBits w value).map SparseSymbol.bit)
      (operandBoundaryBase w value m base) hmove) rfl
    state (operandBoundaryBase w value m base)
  simp only [List.length_map, fixedBits_length] at hhead
  rw [conditionalZero_head_bridge (R := R) o w value m base state] at hhead
  let headState := FullInterpreterState.moveLens.put state default
  let zero := operandLiteralOversized o state
  have htail := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work0 .accumulator (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    returnLabel right
    (symbolMoveLocal_correct
      (conditionallyRewritten zero ((fixedBits w value).map SparseSymbol.bit)) [])
    rfl headState (conditionalZeroIntermediateStacks w value zero m base)
  have hrewriteLength :
      (conditionallyRewritten zero
        ((fixedBits w value).map SparseSymbol.bit)).length = w := by
    cases zero <;> simp [conditionallyRewritten]
  simp only [hrewriteLength, List.append_nil] at htail
  rw [conditionalZero_return_bridge returnLabel w value zero m base headState]
    at htail
  have hall := chain_liftRightProgram (m := w + 2) (n := w + 2)
    (lensPhaseLeft coreIdentityRenaming (fullStateIdentityLens N)
    (conditionalZeroProgram N o) .done (Sum.inl SymbolMoveLabel.loop))
    (conditionalZeroTailProgram returnLabel right) hhead htail
  rw [show 2 * w + 4 = (w + 2) + (w + 2) by omega]
  refine ⟨FullInterpreterState.moveLens.put headState default, ?_⟩
  simpa [conditionalZeroPhaseProgram, headState, zero] using hall

end Lax51Proofs.RamToTM
end

-- Module 376/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLiteralPreservation20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def PreservesLiteral {N : Nat} {Λ : Type}
    (stmt : TM2.Stmt (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N)) : Prop :=
  ∀ state tapes,
    (TM2.stepAux stmt state tapes).var.literal = state.literal

def ProgramPreservesLiteral {N : Nat} {Λ : Type}
    (program : Λ -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N)) : Prop :=
  ∀ label, PreservesLiteral (program label)

theorem step_preservesLiteral {N : Nat} {Λ : Type}
    (program : Λ -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N))
    (hprogram : ProgramPreservesLiteral program)
    (c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N))
    (hstep : TM2.step program c = some d) :
    d.var.literal = c.var.literal := by
  rcases c with ⟨label, state, tapes⟩
  cases label with
  | none => contradiction
  | some label =>
      simp only [TM2.step] at hstep
      have hd := Option.some.inj hstep
      subst d
      exact hprogram label state tapes

theorem iterate_preservesLiteral {N : Nat} {Λ : Type}
    (program : Λ -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N))
    (hprogram : ProgramPreservesLiteral program)
    {n : Nat}
    (c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N))
    (hrun : ((fun x => x.bind (TM2.step program))^[n]) (some c) = some d) :
    d.var.literal = c.var.literal := by
  induction n generalizing c with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun
      subst d
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hrun
      simp only [Option.bind_some] at hrun
      cases hs : TM2.step program c with
      | none =>
          rw [hs, iterate_optionBind_none] at hrun
          contradiction
      | some c' =>
          rw [hs] at hrun
          exact (ih c' hrun).trans (step_preservesLiteral program hprogram c c' hs)

theorem preservesLiteral_mapLabel {N : Nat} {Λ Λ' : Type}
    (encode : Λ -> Λ')
    (stmt : TM2.Stmt (fun _ : CoreStack => SparseSymbol) Λ
      (FullInterpreterState N))
    (h : PreservesLiteral stmt) :
    PreservesLiteral (mapLabelStmt encode stmt) := by
  intro state tapes
  rw [stepAux_mapLabelStmt]
  exact h state tapes

theorem preservesLiteral_lensRename {N : Nat}
    {K Λ R σ : Type} [DecidableEq K]
    (stackMap : StackRenaming K CoreStack)
    (lens : StateLens σ (FullInterpreterState N))
    (hput : ∀ state value, (lens.put state value).literal = state.literal)
    (stmt : TM2.Stmt (fun _ : K => SparseSymbol) Λ σ) :
    PreservesLiteral
      (lensRenameStmt (Λx := R) stackMap lens stmt) := by
  induction stmt with
  | push k f stmt ih =>
      intro state tapes
      simp only [lensRenameStmt, TM2.stepAux]
      exact ih _ _
  | peek k f stmt ih =>
      intro state tapes
      simp only [lensRenameStmt, TM2.stepAux]
      rw [ih, hput]
  | pop k f stmt ih =>
      intro state tapes
      simp only [lensRenameStmt, TM2.stepAux]
      rw [ih, hput]
  | load f stmt ih =>
      intro state tapes
      simp only [lensRenameStmt, TM2.stepAux]
      rw [ih, hput]
  | branch f left right ihLeft ihRight =>
      intro state tapes
      simp only [lensRenameStmt, TM2.stepAux]
      by_cases h : f (lens.get state)
      · simp only [h]
        exact ihLeft state tapes
      · simp only [h]
        exact ihRight state tapes
  | goto f => intro state tapes; rfl
  | halt => intro state tapes; rfl

theorem preservesLiteral_lensPhase {N : Nat}
    {K Λ R σ : Type} [DecidableEq K] [DecidableEq Λ]
    (stackMap : StackRenaming K CoreStack)
    (lens : StateLens σ (FullInterpreterState N))
    (hput : ∀ state value, (lens.put state value).literal = state.literal)
    (program : Λ -> TM2.Stmt (fun _ : K => SparseSymbol) Λ σ)
    (done : Λ) (entry : R) (label : Λ) :
    PreservesLiteral
      (lensPhaseLeft stackMap lens program done entry label) := by
  simp only [lensPhaseLeft]
  split
  · intro state tapes; rfl
  · exact preservesLiteral_lensRename stackMap lens hput (program label)

@[simp] theorem literal_move_put {N : Nat} (state : FullInterpreterState N)
    (value : SymbolMoveControl) :
    (FullInterpreterState.moveLens.put state value).literal = state.literal := by
  cases state <;> rfl

@[simp] theorem literal_shift_put {N : Nat} (state : FullInterpreterState N)
    (value : MoveControl) :
    (FullInterpreterState.shiftLens.put state value).literal = state.literal := by
  cases state <;> rfl

@[simp] theorem literal_countdown_put {N : Nat}
    (state : FullInterpreterState N) (value : CountdownControl) :
    (FullInterpreterState.countdownLens.put state value).literal =
      state.literal := by
  cases state <;> rfl

@[simp] theorem literal_resetShiftControls {N : Nat}
    (state : FullInterpreterState N) :
    (resetShiftControls state).literal = state.literal := by
  cases state <;> rfl

theorem preservesLiteral_shiftLeftRound {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (hright : ∀ label, PreservesLiteral (right label))
    (label : ShiftLeftRoundLabel R) :
    PreservesLiteral (shiftLeftRoundProgram returnLabel right label) := by
  rcases label with label | tail
  · exact preservesLiteral_lensPhase shiftRoundRenaming
      FullInterpreterState.shiftLens literal_shift_put
      sparseShiftLeftCoreProgram .done (Sum.inl SymbolMoveLabel.loop) label
  rcases tail with label | tail
  · apply preservesLiteral_mapLabel Sum.inr
    exact preservesLiteral_lensPhase
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens literal_move_put symbolMoveCoreProgram
      .done (Sum.inl SymbolMoveLabel.loop) label
  rcases tail with label | label
  · apply preservesLiteral_mapLabel Sum.inr
    apply preservesLiteral_mapLabel Sum.inr
    exact preservesLiteral_lensPhase
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens literal_move_put symbolMoveCoreProgram
      .done returnLabel label
  · apply preservesLiteral_mapLabel Sum.inr
    apply preservesLiteral_mapLabel Sum.inr
    exact preservesLiteral_mapLabel Sum.inr (right label) (hright label)

theorem preservesLiteral_shiftRightRound {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (hright : ∀ label, PreservesLiteral (right label))
    (label : ShiftRightRoundLabel R) :
    PreservesLiteral (shiftRightRoundProgram returnLabel right label) := by
  rcases label with label | tail
  · exact preservesLiteral_lensPhase shiftRoundRenaming
      FullInterpreterState.shiftLens literal_shift_put
      sparseShiftRightCoreProgram .done (Sum.inl SymbolMoveLabel.loop) label
  rcases tail with label | tail
  · apply preservesLiteral_mapLabel Sum.inr
    exact preservesLiteral_lensPhase
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens literal_move_put symbolMoveCoreProgram
      .done (Sum.inl SymbolMoveLabel.loop) label
  rcases tail with label | label
  · apply preservesLiteral_mapLabel Sum.inr
    apply preservesLiteral_mapLabel Sum.inr
    exact preservesLiteral_lensPhase
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens literal_move_put symbolMoveCoreProgram
      .done returnLabel label
  · apply preservesLiteral_mapLabel Sum.inr
    apply preservesLiteral_mapLabel Sum.inr
    exact preservesLiteral_mapLabel Sum.inr (right label) (hright label)

theorem preservesLiteral_countdownMultiLeft {N : Nat} {R : Type}
    (zeroLabel positiveLabel : R) (label : CountdownLabel) :
    PreservesLiteral
      (countdownMultiLeft (N := N) zeroLabel positiveLabel label) := by
  simp only [countdownMultiLeft, lensMultiPhaseLeft]
  split
  · intro state tapes
    simp [TM2.stepAux, countdownOnExit]
  · exact preservesLiteral_lensRename countdownCoreRenaming
      FullInterpreterState.countdownLens literal_countdown_put
      (sparseCountdownProgram label)

theorem preservesLiteral_cleanupStmt {N : Nat}
    (stack : CoreStack) (again next : CappedShiftLabel) :
    PreservesLiteral (N := N)
      (cappedShiftCleanupStmt stack again next) := by
  intro state tapes
  simp [cappedShiftCleanupStmt, TM2.stepAux,
    FullInterpreterState.moveLens.get_put,
    FullInterpreterState.moveLens.put_put]
  split <;> rfl

theorem preservesLiteral_cappedShiftProgram {N : Nat}
    (rightShift : Bool) (label : CappedShiftLabel) :
    PreservesLiteral (cappedShiftProgram (N := N) rightShift label) := by
  cases label with
  | countdown label =>
      exact preservesLiteral_mapLabel embedCountdownController
        (countdownMultiLeft CappedShiftLabel.cleanupFuel CappedShiftLabel.fuel label)
        (preservesLiteral_countdownMultiLeft CappedShiftLabel.cleanupFuel
          CappedShiftLabel.fuel label)
  | fuel =>
      intro state tapes
      simp [cappedShiftProgram, TM2.stepAux,
        FullInterpreterState.moveLens.get_put,
        FullInterpreterState.moveLens.put_put, literal_resetShiftControls]
      split <;> rfl
  | left label =>
      rcases label with label | tail
      · exact preservesLiteral_mapLabel CappedShiftLabel.left
          (shiftLeftRoundProgram () (fun _ => .halt) (Sum.inl label))
          (preservesLiteral_shiftLeftRound () (fun _ => .halt)
            (fun _ => by intro state tapes; rfl) (Sum.inl label))
      rcases tail with label | tail
      · exact preservesLiteral_mapLabel CappedShiftLabel.left
          (shiftLeftRoundProgram () (fun _ => .halt)
            (Sum.inr (Sum.inl label)))
          (preservesLiteral_shiftLeftRound () (fun _ => .halt)
            (fun _ => by intro state tapes; rfl) (Sum.inr (Sum.inl label)))
      rcases tail with label | terminal
      · exact preservesLiteral_mapLabel CappedShiftLabel.left
          (shiftLeftRoundProgram () (fun _ => .halt)
            (Sum.inr (Sum.inr (Sum.inl label))))
          (preservesLiteral_shiftLeftRound () (fun _ => .halt)
            (fun _ => by intro state tapes; rfl)
            (Sum.inr (Sum.inr (Sum.inl label))))
      · cases terminal
        intro state tapes
        simp [cappedShiftProgram, TM2.stepAux]
  | right label =>
      rcases label with label | tail
      · exact preservesLiteral_mapLabel CappedShiftLabel.right
          (shiftRightRoundProgram () (fun _ => .halt) (Sum.inl label))
          (preservesLiteral_shiftRightRound () (fun _ => .halt)
            (fun _ => by intro state tapes; rfl) (Sum.inl label))
      rcases tail with label | tail
      · exact preservesLiteral_mapLabel CappedShiftLabel.right
          (shiftRightRoundProgram () (fun _ => .halt)
            (Sum.inr (Sum.inl label)))
          (preservesLiteral_shiftRightRound () (fun _ => .halt)
            (fun _ => by intro state tapes; rfl) (Sum.inr (Sum.inl label)))
      rcases tail with label | terminal
      · exact preservesLiteral_mapLabel CappedShiftLabel.right
          (shiftRightRoundProgram () (fun _ => .halt)
            (Sum.inr (Sum.inr (Sum.inl label))))
          (preservesLiteral_shiftRightRound () (fun _ => .halt)
            (fun _ => by intro state tapes; rfl)
            (Sum.inr (Sum.inr (Sum.inl label))))
      · cases terminal
        intro state tapes
        simp [cappedShiftProgram, TM2.stepAux]
  | cleanupFuel =>
      exact preservesLiteral_cleanupStmt .work1 .cleanupFuel .cleanupCount
  | cleanupCount =>
      exact preservesLiteral_cleanupStmt .work3 .cleanupCount .cleanupTemp
  | cleanupTemp =>
      exact preservesLiteral_cleanupStmt .work4 .cleanupTemp .done
  | done => intro state tapes; rfl

end Lax51Proofs.RamToTM
end

