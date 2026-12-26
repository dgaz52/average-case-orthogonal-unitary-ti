/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0123
public import TI.M0274

@[expose] public section
set_option linter.all false

-- Module 348/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMultiplyPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev MulInstallLabel (R : Type) := Sum SymbolMoveLabel R
abbrev MulClearLabel (R : Type) := Sum SymbolMoveLabel (MulInstallLabel R)
abbrev MulReverseLabel (R : Type) := Sum SymbolMoveLabel (MulClearLabel R)
abbrev MulArithmeticLabel (R : Type) := Sum MulLabel (MulReverseLabel R)
abbrev MulZeroLabel (R : Type) := Sum ZeroWordLabel (MulArithmeticLabel R)
abbrev MulPipelineLabel (R : Type) := Sum SymbolMoveLabel (MulZeroLabel R)

def mulInstallProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    MulInstallLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulInstallLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work2 .accumulator (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def mulClearProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    MulClearLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulClearLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (mulInstallProgram returnLabel right)

def mulReverseProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    MulReverseLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulReverseLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (mulClearProgram returnLabel right)

def mulArithmeticProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    MulArithmeticLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulArithmeticLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft mulCoreRenaming InterpreterMacroState.mulLens
      sparseMulCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
    (mulReverseProgram returnLabel right)

def mulZeroProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    MulZeroLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulZeroLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft zeroWordCoreRenaming InterpreterMacroState.zeroLens
      zeroWordProgram .done (Sum.inl MulLabel.outer))
    (mulArithmeticProgram returnLabel right)

def mulPipelineProgram {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState) :
    MulPipelineLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (MulPipelineLabel R) InterpreterMacroState :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens symbolMoveCoreProgram .done
      (Sum.inl ZeroWordLabel.fill))
    (mulZeroProgram returnLabel right)

def mulPipelineBase (w a : ℕ)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => (fixedBits w a).map SparseSymbol.bit
  | .work0 | .work1 | .work2 | .work3
  | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def mulOperandBase (w a b : ℕ)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => (fixedBits w a).map SparseSymbol.bit
  | .work1 => (fixedBits w b).map SparseSymbol.bit
  | .work0 | .work2 | .work3 | .work4
  | .work5 | .work6 | .work7 => []
  | k => base k

theorem mul_operand_zero_bridge {R : Type} (w a b : ℕ)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .work1 (by decide))
      InterpreterMacroState.moveLens
      (Sum.inl ZeroWordLabel.fill : MulZeroLabel R)
      (symbolMoveLocalCfg .done [] ((fixedBits w b).map SparseSymbol.bit))
      default (mulPipelineBase w a base) =
    lensRenamedCfg (Λx := MulArithmeticLabel R) zeroWordCoreRenaming
      InterpreterMacroState.zeroLens
      (zeroWordTypedCfg .fill
        ((fixedBits w a).map SparseSymbol.bit) [] [])
      default (mulOperandBase w a b base) := by
  simp [phaseReturnCfg, lensRenamedCfg, mulPipelineBase, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, zeroWordCoreRenaming,
    zeroWordCoreDecode, symbolMoveLocalCfg, zeroWordTypedCfg,
      symbolMoveStacks, zeroWordStacks, mulOperandBase]
  constructor
  · rfl
  · funext k
    cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, zeroWordCoreRenaming, zeroWordCoreDecode,
      symbolMoveStacks, zeroWordStacks, mulPipelineBase, mulOperandBase]

theorem mul_zero_arithmetic_bridge {R : Type} (w a b : ℕ)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg zeroWordCoreRenaming InterpreterMacroState.zeroLens
      (Sum.inl MulLabel.outer : MulArithmeticLabel R)
      (zeroWordTypedCfg .done
        ((fixedBits w a).map SparseSymbol.bit) []
        (List.replicate w (.bit false)))
      default (mulOperandBase w a b base) =
    lensRenamedCfg (Λx := MulReverseLabel R) mulCoreRenaming
      InterpreterMacroState.mulLens
      (sparseMulLocalOuterCfg
        (fixedBits w b) (fixedBits w a) (fixedBits w 0))
      default (mulOperandBase w a b base) := by
  simp [phaseReturnCfg, lensRenamedCfg, mulPipelineBase, renamedStacks,
    zeroWordCoreRenaming, zeroWordCoreDecode, mulCoreRenaming, mulCoreDecode,
    zeroWordTypedCfg, zeroWordStacks, sparseMulLocalOuterCfg,
    mapAlphabetStacks, mulStacks, fixedBits_zero, List.map_replicate,
    mulOperandBase]
  constructor
  · rfl
  · funext k
    cases k <;> simp [renamedStacks, zeroWordCoreRenaming,
      zeroWordCoreDecode, mulCoreRenaming, mulCoreDecode, zeroWordStacks,
      mapAlphabetStacks, mulStacks, mulPipelineBase, mulOperandBase,
      sparseBitEncode,
      fixedBits_zero, List.map_replicate]

def mulProductBase (final product : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => final.map SparseSymbol.bit
  | .work0 => product.map SparseSymbol.bit
  | .work1 | .work2 | .work3 | .work4
  | .work5 | .work6 | .work7 => []
  | k => base k

theorem mul_arithmetic_reverse_bridge {R : Type}
    (w a b : ℕ) (final product : List Bool)
    (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg mulCoreRenaming InterpreterMacroState.mulLens
      (Sum.inl SymbolMoveLabel.loop : MulReverseLabel R)
      (sparseMulLocalDoneCfg final product)
      default (mulOperandBase w a b base) =
    lensRenamedCfg (Λx := MulClearLabel R)
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop (product.map SparseSymbol.bit) [])
      default (mulProductBase final product base) := by
  simp [phaseReturnCfg, lensRenamedCfg, renamedStacks, mulCoreRenaming,
    mulCoreDecode, sparseMulLocalDoneCfg, mapAlphabetStacks, mulStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, mulOperandBase, mulProductBase, sparseBitEncode]
  constructor
  · rfl
  · funext k
    cases k <;> simp [renamedStacks, mulCoreRenaming, mulCoreDecode,
      mapAlphabetStacks, mulStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveStacks, mulOperandBase,
      mulProductBase, sparseBitEncode]

def mulReversedBase (final product : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => final.map SparseSymbol.bit
  | .work2 => product.reverse.map SparseSymbol.bit
  | .work0 | .work1 | .work3 | .work4
  | .work5 | .work6 | .work7 => []
  | k => base k

theorem mul_reverse_clear_bridge {R : Type}
    (final product : List Bool) (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      InterpreterMacroState.moveLens
      (Sum.inl SymbolMoveLabel.loop : MulClearLabel R)
      (symbolMoveLocalCfg .done []
        (product.reverse.map SparseSymbol.bit))
      default (mulProductBase final product base) =
    lensRenamedCfg (Λx := MulInstallLabel R)
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop (final.map SparseSymbol.bit) [])
      default (mulReversedBase final product base) := by
  simp [phaseReturnCfg, lensRenamedCfg, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, mulProductBase, mulReversedBase]
  funext k
  cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveStacks, mulProductBase,
    mulReversedBase]

def mulClearedBase (final product : List Bool)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .work2 => product.reverse.map SparseSymbol.bit
  | .work7 => final.reverse.map SparseSymbol.bit
  | .accumulator | .work0 | .work1 | .work3
  | .work4 | .work5 | .work6 => []
  | k => base k

theorem mul_clear_install_bridge {R : Type}
    (final product : List Bool) (base : CoreStack → List SparseSymbol) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .accumulator .work7 (by decide))
      InterpreterMacroState.moveLens
      (Sum.inl SymbolMoveLabel.loop : MulInstallLabel R)
      (symbolMoveLocalCfg .done []
        (final.reverse.map SparseSymbol.bit))
      default (mulReversedBase final product base) =
    lensRenamedCfg (Λx := R)
      (symbolMoveCoreRenaming .work2 .accumulator (by decide))
      InterpreterMacroState.moveLens
      (symbolMoveLocalCfg .loop
        (product.reverse.map SparseSymbol.bit) [])
      default (mulClearedBase final product base) := by
  simp [phaseReturnCfg, lensRenamedCfg, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, mulReversedBase, mulClearedBase]
  funext k
  cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveStacks, mulReversedBase,
    mulClearedBase]

def mulPipelineFinalCfg {R : Type} (returnLabel : R)
    (final product : List Bool) (base : CoreStack → List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (MulPipelineLabel R) InterpreterMacroState :=
  mapLabelCfg (fun l : MulZeroLabel R => Sum.inr l)
    (mapLabelCfg (fun l : MulArithmeticLabel R => Sum.inr l)
      (mapLabelCfg (fun l : MulReverseLabel R => Sum.inr l)
        (mapLabelCfg (fun l : MulClearLabel R => Sum.inr l)
          (mapLabelCfg (fun l : MulInstallLabel R => Sum.inr l)
            (mapLabelCfg (fun l : R => Sum.inr l)
              (phaseReturnCfg
                (symbolMoveCoreRenaming .work2 .accumulator (by decide))
                InterpreterMacroState.moveLens returnLabel
                (symbolMoveLocalCfg .done [] (product.map SparseSymbol.bit))
                default (mulClearedBase final product base)))))))

theorem mulPipeline_correct {R : Type} (returnLabel : R)
    (rightProgram : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      InterpreterMacroState)
    (w a b : ℕ) (hw : 0 < w) (hb : b < 2 ^ w)
    (base : CoreStack → List SparseSymbol) :
    ∃ finalMultiplicand : List Bool, finalMultiplicand.length = w ∧
      ((fun o => o.bind (TM2.step
        (mulPipelineProgram returnLabel rightProgram)))^[
          mulRunTime (fixedBits w b) w + 6 * w + 12])
        (some (lensRenamedCfg
          (symbolMoveCoreRenaming .work0 .work1 (by decide))
          InterpreterMacroState.moveLens
          (symbolMoveLocalCfg .loop
            ((fixedBits w b).reverse.map SparseSymbol.bit) [])
          default (mulPipelineBase w a base))) =
      some (mulPipelineFinalCfg returnLabel finalMultiplicand
        (fixedBits w (a * b)) base) := by
  let operandMove := symbolMoveCoreRenaming .work0 .work1 (by decide)
  let reverseMove := symbolMoveCoreRenaming .work0 .work2 (by decide)
  let clearMove := symbolMoveCoreRenaming .accumulator .work7 (by decide)
  let installMove := symbolMoveCoreRenaming .work2 .accumulator (by decide)
  have h₁ := run_lensPhase_to_right operandMove
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl ZeroWordLabel.fill) (mulZeroProgram returnLabel rightProgram)
    (symbolMoveLocal_correct
      ((fixedBits w b).reverse.map SparseSymbol.bit) []) rfl
    default (mulPipelineBase w a base)
  simp only [List.length_map, List.length_reverse, fixedBits_length,
    List.append_nil] at h₁
  rw [show ((fixedBits w b).reverse.map SparseSymbol.bit).reverse =
      (fixedBits w b).map SparseSymbol.bit by simp] at h₁
  rw [mul_operand_zero_bridge (R := R) w a b base] at h₁
  have h₂ := run_lensPhase_to_right zeroWordCoreRenaming
    InterpreterMacroState.zeroLens zeroWordProgram .done (by rfl)
    (Sum.inl MulLabel.outer) (mulArithmeticProgram returnLabel rightProgram)
    (zeroWordTyped_correct ((fixedBits w a).map SparseSymbol.bit) []) rfl
    default (mulOperandBase w a b base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at h₂
  rw [mul_zero_arithmetic_bridge (R := R) w a b base] at h₂
  rcases sparseMulLocal_fixed_correct_with_length w a b hw hb with
    ⟨final, hfinal, hmul⟩
  have h₃ := run_lensPhase_to_right mulCoreRenaming
    InterpreterMacroState.mulLens sparseMulCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (mulReverseProgram returnLabel rightProgram)
    hmul rfl default (mulOperandBase w a b base)
  rw [mul_arithmetic_reverse_bridge (R := R) w a b final
    (fixedBits w (a * b)) base] at h₃
  have h₄ := run_lensPhase_to_right reverseMove
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (mulClearProgram returnLabel rightProgram)
    (symbolMoveLocal_correct
      ((fixedBits w (a * b)).map SparseSymbol.bit) []) rfl
    default (mulProductBase final (fixedBits w (a * b)) base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at h₄
  rw [show ((fixedBits w (a * b)).map SparseSymbol.bit).reverse =
      (fixedBits w (a * b)).reverse.map SparseSymbol.bit by simp] at h₄
  rw [mul_reverse_clear_bridge (R := R) final
    (fixedBits w (a * b)) base] at h₄
  have h₅ := run_lensPhase_to_right clearMove
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop) (mulInstallProgram returnLabel rightProgram)
    (symbolMoveLocal_correct (final.map SparseSymbol.bit) []) rfl
    default (mulReversedBase final (fixedBits w (a * b)) base)
  simp only [List.length_map, List.append_nil, hfinal] at h₅
  rw [show (final.map SparseSymbol.bit).reverse =
      final.reverse.map SparseSymbol.bit by simp] at h₅
  rw [mul_clear_install_bridge (R := R) final
    (fixedBits w (a * b)) base] at h₅
  have h₆ := run_lensPhase_to_right installMove
    InterpreterMacroState.moveLens symbolMoveCoreProgram .done (by rfl)
    returnLabel rightProgram
    (symbolMoveLocal_correct
      ((fixedBits w (a * b)).reverse.map SparseSymbol.bit) []) rfl
    default (mulClearedBase final (fixedBits w (a * b)) base)
  simp only [List.length_map, List.length_reverse, fixedBits_length,
    List.append_nil] at h₆
  simp only [List.map_reverse, List.reverse_reverse] at h₆
  have h₆' :
      ((fun o => o.bind (TM2.step
        (mulInstallProgram returnLabel rightProgram)))^[w + 2])
        (some (lensRenamedCfg
          (symbolMoveCoreRenaming .work2 .accumulator (by decide))
          InterpreterMacroState.moveLens
          (symbolMoveLocalCfg .loop
            ((fixedBits w (a * b)).reverse.map SparseSymbol.bit) [])
          default (mulClearedBase final (fixedBits w (a * b)) base))) =
      some (mapLabelCfg (fun l : R => Sum.inr l)
        (phaseReturnCfg
          (symbolMoveCoreRenaming .work2 .accumulator (by decide))
          InterpreterMacroState.moveLens returnLabel
          (symbolMoveLocalCfg .done []
            ((fixedBits w (a * b)).map SparseSymbol.bit))
          default (mulClearedBase final (fixedBits w (a * b)) base))) := by
    simpa [mulInstallProgram, installMove] using h₆
  have h₅₆ := chain_liftRightProgram
    (lensPhaseLeft clearMove InterpreterMacroState.moveLens
      symbolMoveCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
    (mulInstallProgram returnLabel rightProgram) h₅ h₆'
  have h₄₆ := chain_liftRightProgram
    (lensPhaseLeft reverseMove InterpreterMacroState.moveLens
      symbolMoveCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
    (mulClearProgram returnLabel rightProgram) h₄ h₅₆
  have h₃₆ := chain_liftRightProgram
    (lensPhaseLeft mulCoreRenaming InterpreterMacroState.mulLens
      sparseMulCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
    (mulReverseProgram returnLabel rightProgram) h₃ h₄₆
  have h₂₆ := chain_liftRightProgram
    (lensPhaseLeft zeroWordCoreRenaming InterpreterMacroState.zeroLens
      zeroWordProgram .done (Sum.inl MulLabel.outer))
    (mulArithmeticProgram returnLabel rightProgram) h₂ h₃₆
  have h := chain_liftRightProgram
    (lensPhaseLeft operandMove InterpreterMacroState.moveLens
      symbolMoveCoreProgram .done (Sum.inl ZeroWordLabel.fill))
    (mulZeroProgram returnLabel rightProgram) h₁ h₂₆
  refine ⟨final, hfinal, ?_⟩
  have htime :
      mulRunTime (fixedBits w b) w + 6 * w + 12 =
        (w + 2) + (2 * w + 2 + 1 +
          (mulRunTime (fixedBits w b) w + 1 +
            (w + 2 + (w + 2 + (w + 2))))) := by
    omega
  rw [htime]
  simpa [mulPipelineProgram, mulPipelineFinalCfg, operandMove,
    reverseMove, clearMove, installMove] using h

end Lax51Proofs.RamToTM
end

-- Module 359/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCountdownGlobal20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def sparseCountdownProgram : CountdownLabel ->
    TM2.Stmt (fun _ : CountdownStack => SparseSymbol)
      CountdownLabel CountdownControl :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode countdownMachine.m

def sparseCountdownCfg (label : CountdownLabel) (state : CountdownControl)
    (count temp : List Bool) :
    TM2.Cfg (fun _ : CountdownStack => SparseSymbol)
      CountdownLabel CountdownControl :=
  mapAlphabetCfg sparseBitEncode (countdownCfg label state count temp)

theorem sparseCountdown_zero_correct (w : Nat) :
    ((fun x => x.bind (TM2.step sparseCountdownProgram))^[w + 1])
      (some (sparseCountdownCfg .scan default (fixedBits w 0) [])) =
    some (sparseCountdownCfg .zero
      { held := none, borrow := true, positiveSeen := false }
      [] (List.replicate w true)) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode countdownMachine.m
    (countdownMachine_zero_correct w)

theorem sparseCountdown_positive_correct (w d : Nat)
    (hd0 : 0 < d) (hd : d < 2 ^ w) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step sparseCountdownProgram))^[2 * w + 2])
        (some (sparseCountdownCfg .scan default (fixedBits w d) [])) =
      some (sparseCountdownCfg .positive finalState
        (fixedBits w (d - 1)) []) := by
  rcases countdownMachine_positive_correct w d hd0 hd with
    ⟨finalState, hrun⟩
  refine ⟨finalState, ?_⟩
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode countdownMachine.m hrun

def countdownCoreEncode : CountdownStack -> CoreStack
  | .count => .work3
  | .temp => .work4

def countdownCoreDecode : CoreStack -> Option CountdownStack
  | .work3 => some .count
  | .work4 => some .temp
  | _ => none

def countdownCoreRenaming : StackRenaming CountdownStack CoreStack where
  encode := countdownCoreEncode
  decode := countdownCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;>
      simp [countdownCoreDecode, countdownCoreEncode] at h ⊢

def countdownExit {R : Type} (zeroLabel positiveLabel : R) :
    CountdownLabel -> Option R
  | .zero => some zeroLabel
  | .positive => some positiveLabel
  | .scan | .restore => none

def countdownOnExit {N : Nat} (_ : CountdownLabel)
    (state : FullInterpreterState N) : FullInterpreterState N := state

def countdownMultiLeft {N : Nat} {R : Type}
    (zeroLabel positiveLabel : R) :
    CountdownLabel -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (Sum CountdownLabel R)
      (FullInterpreterState N) :=
  lensMultiPhaseLeft countdownCoreRenaming FullInterpreterState.countdownLens
    sparseCountdownProgram (countdownExit zeroLabel positiveLabel)
    countdownOnExit

theorem countdownExit_halt {R : Type} (zeroLabel positiveLabel : R)
    (label : CountdownLabel)
    (h : (countdownExit zeroLabel positiveLabel label).isSome) :
    sparseCountdownProgram label = .halt := by
  cases label <;> simp [countdownExit] at h ⊢ <;> rfl

theorem globalCountdown_zero_correct {N : Nat} {R : Type}
    (zeroLabel positiveLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w : Nat) (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    ((fun x => x.bind (TM2.step
      (liftRightProgram (countdownMultiLeft zeroLabel positiveLabel) right)))^[
        w + 2])
      (some (lensRenamedCfg countdownCoreRenaming
        FullInterpreterState.countdownLens
        (sparseCountdownCfg .scan default (fixedBits w 0) [])
        state base)) =
    some (mapLabelCfg Sum.inr
      (multiPhaseReturnCfg countdownCoreRenaming
        FullInterpreterState.countdownLens zeroLabel id
        (sparseCountdownCfg .zero
          { held := none, borrow := true, positiveSeen := false }
          [] (List.replicate w true)) state base)) := by
  have h := run_lensMultiPhase_to_right countdownCoreRenaming
    FullInterpreterState.countdownLens sparseCountdownProgram
    (countdownExit zeroLabel positiveLabel) countdownOnExit
    (countdownExit_halt zeroLabel positiveLabel) right
    (sparseCountdown_zero_correct w) rfl (by rfl) state base
  have he : countdownOnExit .zero = (id : FullInterpreterState N → FullInterpreterState N) := rfl
  rw [he] at h
  simpa [countdownMultiLeft] using h

theorem globalCountdown_positive_correct {N : Nat} {R : Type}
    (zeroLabel positiveLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ w)
    (state : FullInterpreterState N)
    (base : CoreStack -> List SparseSymbol) :
    ∃ localFinal,
      ((fun x => x.bind (TM2.step
        (liftRightProgram (countdownMultiLeft zeroLabel positiveLabel) right)))^[
          2 * w + 3])
        (some (lensRenamedCfg countdownCoreRenaming
          FullInterpreterState.countdownLens
          (sparseCountdownCfg .scan default (fixedBits w d) [])
          state base)) =
      some (mapLabelCfg Sum.inr
        (multiPhaseReturnCfg countdownCoreRenaming
          FullInterpreterState.countdownLens positiveLabel id
          (sparseCountdownCfg .positive localFinal
            (fixedBits w (d - 1)) []) state base)) := by
  rcases sparseCountdown_positive_correct w d hd0 hd with
    ⟨localFinal, hrun⟩
  refine ⟨localFinal, ?_⟩
  have h := run_lensMultiPhase_to_right countdownCoreRenaming
    FullInterpreterState.countdownLens sparseCountdownProgram
    (countdownExit zeroLabel positiveLabel) countdownOnExit
    (countdownExit_halt zeroLabel positiveLabel) right hrun rfl (by rfl)
    state base
  have he : countdownOnExit .positive = (id : FullInterpreterState N → FullInterpreterState N) := rfl
  rw [he] at h
  simpa [countdownMultiLeft] using h

end Lax51Proofs.RamToTM
end

-- Module 360/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMShiftRightMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive ShiftRightLabel | discard | prepend | first | second | done
  deriving DecidableEq, Fintype, Inhabited

def shiftRightMachine : Turing.FinTM2 where
  K := ShiftStack
  k₀ := .source
  k₁ := .result
  Γ _ := Bool
  Λ := ShiftRightLabel
  main := .discard
  σ := MoveControl
  initialState := ⟨none⟩
  m
    | .discard =>
        .pop .source (fun _ _ => ⟨none⟩) (.goto fun _ => .prepend)
    | .prepend =>
        .push .result (fun _ => false) (.goto fun _ => .first)
    | .first => moveIteration .source .temp .first .second
    | .second => moveIteration .temp .result .second .done
    | .done => .halt

def shiftRightCfg (l : ShiftRightLabel) (source temp result : List Bool) :
    shiftRightMachine.Cfg where
  l := some l
  var := ⟨none⟩
  stk := shiftStacks source temp result

@[simp] theorem shiftRight_step_discard (a : Bool) (as temp result : List Bool) :
    shiftRightMachine.step (shiftRightCfg .discard (a :: as) temp result) =
      some (shiftRightCfg .prepend as temp result) := by
  change some (TM2.stepAux
    (.pop ShiftStack.source (fun _ _ => (⟨none⟩ : MoveControl))
      (.goto fun _ => ShiftRightLabel.prepend))
    ⟨none⟩ (shiftStacks (a :: as) temp result)) = _
  simp [shiftRightCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shiftRight_step_prepend (source temp result : List Bool) :
    shiftRightMachine.step (shiftRightCfg .prepend source temp result) =
      some (shiftRightCfg .first source temp (false :: result)) := by
  change some (TM2.stepAux
    (.push ShiftStack.result (fun _ : MoveControl => false)
      (.goto fun _ => ShiftRightLabel.first))
    ⟨none⟩ (shiftStacks source temp result)) = _
  simp [shiftRightCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shiftRight_step_first_cons (a : Bool)
    (as temp result : List Bool) :
    shiftRightMachine.step (shiftRightCfg .first (a :: as) temp result) =
      some (shiftRightCfg .first as (a :: temp) result) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.source ShiftStack.temp ShiftRightLabel.first
      ShiftRightLabel.second)
    ⟨none⟩ (shiftStacks (a :: as) temp result)) = _
  simp [moveIteration, shiftRightCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shiftRight_step_first_nil (temp result : List Bool) :
    shiftRightMachine.step (shiftRightCfg .first [] temp result) =
      some (shiftRightCfg .second [] temp result) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.source ShiftStack.temp ShiftRightLabel.first
      ShiftRightLabel.second)
    ⟨none⟩ (shiftStacks [] temp result)) = _
  simp [moveIteration, shiftRightCfg, shiftStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shiftRight_step_second_cons (source result : List Bool)
    (a : Bool) (temp : List Bool) :
    shiftRightMachine.step (shiftRightCfg .second source (a :: temp) result) =
      some (shiftRightCfg .second source temp (a :: result)) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.temp ShiftStack.result ShiftRightLabel.second
      ShiftRightLabel.done)
    ⟨none⟩ (shiftStacks source (a :: temp) result)) = _
  simp [moveIteration, shiftRightCfg, shiftStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem shiftRight_step_second_nil (source result : List Bool) :
    shiftRightMachine.step (shiftRightCfg .second source [] result) =
      some (shiftRightCfg .done source [] result) := by
  change some (TM2.stepAux
    (moveIteration ShiftStack.temp ShiftStack.result ShiftRightLabel.second
      ShiftRightLabel.done)
    ⟨none⟩ (shiftStacks source [] result)) = _
  simp [moveIteration, shiftRightCfg, shiftStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem shiftRight_first_iterate (source temp result : List Bool) :
    ((fun o : Option shiftRightMachine.Cfg =>
      o.bind shiftRightMachine.step)^[source.length])
      (some (shiftRightCfg .first source temp result)) =
    some (shiftRightCfg .first [] (source.reverse ++ temp) result) := by
  induction source generalizing temp with
  | nil => rfl
  | cons a as ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, shiftRight_step_first_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem shiftRight_second_iterate (source temp result : List Bool) :
    ((fun o : Option shiftRightMachine.Cfg =>
      o.bind shiftRightMachine.step)^[temp.length])
      (some (shiftRightCfg .second source temp result)) =
    some (shiftRightCfg .second source [] (temp.reverse ++ result)) := by
  induction temp generalizing result with
  | nil => rfl
  | cons a temp ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, shiftRight_step_second_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem shiftRightMachine_correct_nonempty (a : Bool) (as : List Bool) :
    ((fun o : Option shiftRightMachine.Cfg =>
      o.bind shiftRightMachine.step)^[2 * (a :: as).length + 2])
      (some (shiftRightCfg .discard (a :: as) [] [])) =
    some (shiftRightCfg .done [] [] (shiftRightBits (a :: as))) := by
  let stepO := fun o : Option shiftRightMachine.Cfg =>
    o.bind shiftRightMachine.step
  have chain {m n : Nat} {x y z : Option shiftRightMachine.Cfg}
      (h₁ : (stepO^[m]) x = y) (h₂ : (stepO^[n]) y = z) :
      (stepO^[m + n]) x = z := by
    rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]
  have hd : (stepO^[1])
      (some (shiftRightCfg .discard (a :: as) [] [])) =
      some (shiftRightCfg .prepend as [] []) := by
    simpa [stepO] using shiftRight_step_discard a as [] []
  have hp : (stepO^[1]) (some (shiftRightCfg .prepend as [] [])) =
      some (shiftRightCfg .first as [] [false]) := by
    simpa [stepO] using shiftRight_step_prepend as [] []
  have hfirst := shiftRight_first_iterate as [] [false]
  simp only [List.append_nil] at hfirst
  have hf : (stepO^[1])
      (some (shiftRightCfg .first [] as.reverse [false])) =
      some (shiftRightCfg .second [] as.reverse [false]) := by
    simpa [stepO] using shiftRight_step_first_nil as.reverse [false]
  have hsecond := shiftRight_second_iterate [] as.reverse [false]
  simp only [List.reverse_reverse] at hsecond
  have hs : (stepO^[1])
      (some (shiftRightCfg .second [] [] (as ++ [false]))) =
      some (shiftRightCfg .done [] [] (as ++ [false])) := by
    simpa [stepO] using shiftRight_step_second_nil [] (as ++ [false])
  have hall := chain (chain (chain (chain (chain hd hp) hfirst) hf) hsecond) hs
  simp only [List.length_reverse] at hall
  have ht : 1 + 1 + as.length + 1 + as.length + 1 =
      2 * (a :: as).length + 2 := by simp; omega
  rw [ht] at hall
  simpa [stepO, shiftRightBits] using hall

end Lax51Proofs.RamToTM
end

-- Module 361/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMShiftCorePrimitives20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def sparseShiftLeftCoreProgram : ShiftLabel ->
    TM2.Stmt (fun _ : ShiftStack => SparseSymbol) ShiftLabel MoveControl :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode shiftMachine.m

def sparseShiftLeftLocalCfg (label : ShiftLabel)
    (source temp result : List Bool) :
    TM2.Cfg (fun _ : ShiftStack => SparseSymbol) ShiftLabel MoveControl :=
  mapAlphabetCfg sparseBitEncode (shiftCfg label source temp result)

theorem sparseShiftLeftLocal_correct_nonempty (a : Bool) (as : List Bool) :
    ((fun x => x.bind (TM2.step sparseShiftLeftCoreProgram))^[
      2 * (a :: as).length + 3])
      (some (sparseShiftLeftLocalCfg .first (a :: as) [] [])) =
    some (sparseShiftLeftLocalCfg .done [] []
      (shiftLeftBits (a :: as))) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode shiftMachine.m
    (shiftMachine_correct_nonempty a as)

def sparseShiftRightCoreProgram : ShiftRightLabel ->
    TM2.Stmt (fun _ : ShiftStack => SparseSymbol) ShiftRightLabel MoveControl :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode shiftRightMachine.m

def sparseShiftRightLocalCfg (label : ShiftRightLabel)
    (source temp result : List Bool) :
    TM2.Cfg (fun _ : ShiftStack => SparseSymbol) ShiftRightLabel MoveControl :=
  mapAlphabetCfg sparseBitEncode (shiftRightCfg label source temp result)

theorem sparseShiftRightLocal_correct_nonempty (a : Bool) (as : List Bool) :
    ((fun x => x.bind (TM2.step sparseShiftRightCoreProgram))^[
      2 * (a :: as).length + 2])
      (some (sparseShiftRightLocalCfg .discard (a :: as) [] [])) =
    some (sparseShiftRightLocalCfg .done [] []
      (shiftRightBits (a :: as))) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode shiftRightMachine.m
    (shiftRightMachine_correct_nonempty a as)

end Lax51Proofs.RamToTM
end

-- Module 362/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMShiftLeftRound20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def shiftRoundEncode : ShiftStack -> CoreStack
  | .source => .accumulator
  | .temp => .work5
  | .result => .work6

def shiftRoundDecode : CoreStack -> Option ShiftStack
  | .accumulator => some .source
  | .work5 => some .temp
  | .work6 => some .result
  | _ => none

def shiftRoundRenaming : StackRenaming ShiftStack CoreStack where
  encode := shiftRoundEncode
  decode := shiftRoundDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;>
      simp [shiftRoundDecode, shiftRoundEncode] at h ⊢

abbrev ShiftRoundFinalLabel (R : Type) := Sum SymbolMoveLabel R
abbrev ShiftLeftRoundTailLabel (R : Type) :=
  Sum SymbolMoveLabel (ShiftRoundFinalLabel R)
abbrev ShiftLeftRoundLabel (R : Type) :=
  Sum ShiftLabel (ShiftLeftRoundTailLabel R)

def shiftRoundFinalProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ShiftRoundFinalLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ShiftRoundFinalLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def shiftLeftRoundTailProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ShiftLeftRoundTailLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ShiftLeftRoundTailLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (shiftRoundFinalProgram returnLabel right)

def shiftLeftRoundProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ShiftLeftRoundLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ShiftLeftRoundLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft shiftRoundRenaming FullInterpreterState.shiftLens
      sparseShiftLeftCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (shiftLeftRoundTailProgram returnLabel right)

def shiftRoundStacks (word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits (fuel.length + 1) word).map SparseSymbol.bit
  | .work1 => fuel
  | .work3 => (fixedBits (fuel.length + 1) count).map SparseSymbol.bit
  | .memory => encodeSparseMemory (fuel.length + 1) m ++ [.memoryEnd]
  | .work0 | .work2 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def shiftRoundBase (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .accumulator => (fixedBits w word).map SparseSymbol.bit
  | .work1 => fuel
  | .work3 => (fixedBits w count).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work0 | .work2 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def shiftAfterCoreStacks (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol) :
    CoreStack -> List SparseSymbol
  | .work6 => (shiftLeftBits (fixedBits w word)).map SparseSymbol.bit
  | .work1 => fuel
  | .work3 => (fixedBits w count).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .accumulator | .work0 | .work2 | .work4 | .work5 | .work7 => []
  | k => base k

def shiftAfterFirstMoveStacks (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .work0 => (shiftLeftBits (fixedBits w word)).reverse.map SparseSymbol.bit
  | .work1 => fuel
  | .work3 => (fixedBits w count).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .accumulator | .work2 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

theorem shiftLeft_core_bridge {N : Nat} {R : Type}
    (w word count : Nat) (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    phaseReturnCfg shiftRoundRenaming FullInterpreterState.shiftLens
      (Sum.inl SymbolMoveLabel.loop : ShiftLeftRoundTailLabel R)
      (sparseShiftLeftLocalCfg .done [] []
        (shiftLeftBits (fixedBits w word)))
      state (shiftRoundBase w word count fuel m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((shiftLeftBits (fixedBits w word)).map SparseSymbol.bit) [])
      (FullInterpreterState.shiftLens.put state default)
      (shiftAfterCoreStacks w word count fuel m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, shiftRoundRenaming,
    shiftRoundDecode, sparseShiftLeftLocalCfg, sparseShiftCfg, shiftCfg,
    shiftStacks, mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode,
    shiftRoundBase, shiftAfterCoreStacks, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks]
  constructor
  · rw [show ({ held := none } : MoveControl) = default by rfl]
    have hm : FullInterpreterState.moveLens.get
        (FullInterpreterState.shiftLens.put state default) = default := by
      simpa [FullInterpreterState.moveLens, FullInterpreterState.shiftLens,
        InterpreterMacroState.moveLens, InterpreterMacroState.shiftLens,
        FullInterpreterState.macroLens, StateLens.comp] using hmove
    rw [← hm, FullInterpreterState.moveLens.put_get]
  · funext k
    cases k <;> simp [shiftRoundBase, shiftAfterCoreStacks, renamedStacks,
      shiftRoundRenaming, shiftRoundDecode, sparseShiftLeftLocalCfg,
      sparseShiftCfg, shiftCfg, shiftStacks, mapAlphabetCfg,
      mapAlphabetStacks, sparseBitEncode, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks]

theorem shiftLeft_firstMove_bridge {N : Nat} {R : Type}
    (w word count : Nat) (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl SymbolMoveLabel.loop : ShiftRoundFinalLabel R)
      (symbolMoveLocalCfg .done []
        ((shiftLeftBits (fixedBits w word)).map SparseSymbol.bit).reverse)
      state (shiftAfterCoreStacks w word count fuel m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((shiftLeftBits (fixedBits w word)).map SparseSymbol.bit).reverse [])
      (FullInterpreterState.moveLens.put state default)
      (shiftAfterFirstMoveStacks w word count fuel m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, shiftAfterCoreStacks,
    shiftAfterFirstMoveStacks, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks]
  constructor
  · rfl
  · funext k
    cases k <;> simp [shiftAfterCoreStacks, shiftAfterFirstMoveStacks,
      renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
      symbolMoveLocalCfg, symbolMoveStacks]

theorem shiftLeft_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens returnLabel
      (symbolMoveLocalCfg .done []
        ((shiftLeftBits (fixedBits w word)).map SparseSymbol.bit).reverse.reverse)
      state (shiftAfterFirstMoveStacks w word count fuel m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (shiftRoundBase w (2 * word) count fuel m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    shiftAfterFirstMoveStacks, shiftRoundBase, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, shiftLeftBits_fixed, List.map_reverse]
  funext k
  cases k <;> simp [shiftAfterFirstMoveStacks, shiftRoundBase,
    renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, shiftLeftBits_fixed]

theorem shiftLeftRound_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w word count : Nat) (hw : 0 < w) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step
        (shiftLeftRoundProgram returnLabel right)))^[4 * w + 8])
        (some (lensRenamedCfg shiftRoundRenaming
          FullInterpreterState.shiftLens
          (sparseShiftLeftLocalCfg .first (fixedBits w word) [] [])
          state (shiftRoundBase w word count fuel m base))) =
      some (mapLabelCfg (fun l : ShiftLeftRoundTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : ShiftRoundFinalLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (shiftRoundBase w (2 * word) count fuel m base))))) := by
  cases w with
  | zero => omega
  | succ w =>
      have hcore := run_lensPhase_to_right shiftRoundRenaming
        FullInterpreterState.shiftLens sparseShiftLeftCoreProgram .done (by rfl)
        (Sum.inl SymbolMoveLabel.loop) (shiftLeftRoundTailProgram returnLabel right)
        (sparseShiftLeftLocal_correct_nonempty
          (Nat.bodd word) (fixedBits w word.div2)) rfl state
        (shiftRoundBase (w + 1) word count fuel m base)
      rw [show Nat.bodd word :: fixedBits w word.div2 =
        fixedBits (w + 1) word by rfl] at hcore
      simp only [fixedBits_length] at hcore
      rw [shiftLeft_core_bridge (R := R) (w + 1) word count fuel m base state
        hmove] at hcore
      let coreState := FullInterpreterState.shiftLens.put state default
      have hfirst := run_lensPhase_to_right
        (symbolMoveCoreRenaming .work6 .work0 (by decide))
        FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
        (Sum.inl SymbolMoveLabel.loop) (shiftRoundFinalProgram returnLabel right)
        (symbolMoveLocal_correct
          ((shiftLeftBits (fixedBits (w + 1) word)).map SparseSymbol.bit) [])
        rfl coreState (shiftAfterCoreStacks (w + 1) word count fuel m base)
      simp only [shiftLeftBits_length, fixedBits_length, List.length_map,
        List.append_nil] at hfirst
      rw [shiftLeft_firstMove_bridge (R := R) (w + 1) word count fuel m base
        coreState] at hfirst
      let firstState := FullInterpreterState.moveLens.put coreState default
      have hsecond := run_lensPhase_to_right
        (symbolMoveCoreRenaming .work0 .accumulator (by decide))
        FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
        returnLabel right
        (symbolMoveLocal_correct
          ((shiftLeftBits (fixedBits (w + 1) word)).map SparseSymbol.bit).reverse [])
        rfl firstState
        (shiftAfterFirstMoveStacks (w + 1) word count fuel m base)
      simp only [List.length_reverse, List.length_map, shiftLeftBits_length,
        fixedBits_length, List.append_nil] at hsecond
      rw [shiftLeft_return_bridge returnLabel (w + 1) word count fuel m base
        firstState] at hsecond
      have htail := chain_liftRightProgram
        (lensPhaseLeft
          (symbolMoveCoreRenaming .work6 .work0 (by decide))
          FullInterpreterState.moveLens symbolMoveCoreProgram .done
          (Sum.inl SymbolMoveLabel.loop))
        (shiftRoundFinalProgram returnLabel right) hfirst hsecond
      dsimp [coreState] at htail
      have hall := chain_liftRightProgram
        (lensPhaseLeft shiftRoundRenaming FullInterpreterState.shiftLens
          sparseShiftLeftCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
        (shiftLeftRoundTailProgram returnLabel right) hcore htail
      refine ⟨FullInterpreterState.moveLens.put firstState default, ?_⟩
      simpa [shiftLeftRoundProgram,
        show 4 * (w + 1) + 8 = (2 * (w + 1) + 4) +
          ((w + 1 + 2) + (w + 1 + 2)) by omega] using hall

end Lax51Proofs.RamToTM
end

-- Module 363/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMShiftRightRound20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev ShiftRightRoundLabel (R : Type) :=
  Sum ShiftRightLabel (ShiftLeftRoundTailLabel R)

def shiftRightRoundProgram {N : Nat} {R : Type} (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    ShiftRightRoundLabel R -> TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) (ShiftRightRoundLabel R)
      (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft shiftRoundRenaming FullInterpreterState.shiftLens
      sparseShiftRightCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (shiftLeftRoundTailProgram returnLabel right)

def shiftRightAfterCoreStacks (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .work6 => (shiftRightBits (fixedBits w word)).map SparseSymbol.bit
  | .work1 => fuel
  | .work3 => (fixedBits w count).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .accumulator | .work0 | .work2 | .work4 | .work5 | .work7 => []
  | k => base k

def shiftRightAfterFirstMoveStacks (w word count : Nat)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) : CoreStack -> List SparseSymbol
  | .work0 => (shiftRightBits (fixedBits w word)).reverse.map SparseSymbol.bit
  | .work1 => fuel
  | .work3 => (fixedBits w count).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .accumulator | .work2 | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

theorem shiftRight_core_bridge {N : Nat} {R : Type}
    (w word count : Nat) (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    phaseReturnCfg shiftRoundRenaming FullInterpreterState.shiftLens
      (Sum.inl SymbolMoveLabel.loop : ShiftLeftRoundTailLabel R)
      (sparseShiftRightLocalCfg .done [] []
        (shiftRightBits (fixedBits w word)))
      state (shiftRoundBase w word count fuel m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((shiftRightBits (fixedBits w word)).map SparseSymbol.bit) [])
      (FullInterpreterState.shiftLens.put state default)
      (shiftRightAfterCoreStacks w word count fuel m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, shiftRoundRenaming,
    shiftRoundDecode, sparseShiftRightLocalCfg, shiftRightCfg,
    shiftStacks, mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode,
    shiftRoundBase, shiftRightAfterCoreStacks, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks]
  constructor
  · have hm : FullInterpreterState.moveLens.get
        (FullInterpreterState.shiftLens.put state default) = default := by
      simpa [FullInterpreterState.moveLens, FullInterpreterState.shiftLens, InterpreterMacroState.moveLens, InterpreterMacroState.shiftLens, FullInterpreterState.macroLens, StateLens.comp] using hmove
    rw [← hm, FullInterpreterState.moveLens.put_get]
    rfl
  · funext k
    cases k <;> simp [shiftRoundBase, shiftRightAfterCoreStacks,
      renamedStacks, shiftRoundRenaming, shiftRoundDecode,
      sparseShiftRightLocalCfg, shiftRightCfg, shiftStacks,
      mapAlphabetCfg, mapAlphabetStacks, sparseBitEncode,
      symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
      symbolMoveStacks]

theorem shiftRight_firstMove_bridge {N : Nat} {R : Type}
    (w word count : Nat) (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work6 .work0 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl SymbolMoveLabel.loop : ShiftRoundFinalLabel R)
      (symbolMoveLocalCfg .done []
        ((shiftRightBits (fixedBits w word)).map SparseSymbol.bit).reverse)
      state (shiftRightAfterCoreStacks w word count fuel m base) =
    lensRenamedCfg
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((shiftRightBits (fixedBits w word)).map SparseSymbol.bit).reverse [])
      (FullInterpreterState.moveLens.put state default)
      (shiftRightAfterFirstMoveStacks w word count fuel m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, shiftRightAfterCoreStacks,
    shiftRightAfterFirstMoveStacks, renamedStacks, symbolMoveCoreRenaming,
    symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks]
  constructor
  · rfl
  · funext k
    cases k <;> simp [shiftRightAfterCoreStacks,
      shiftRightAfterFirstMoveStacks, renamedStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks]

theorem shiftRight_return_bridge {N : Nat} {R : Type}
    (returnLabel : R) (w word count : Nat) (fuel : List SparseSymbol)
    (m : SparseMemory) (base : CoreStack -> List SparseSymbol)
    (state : FullInterpreterState N) (hword : word < 2 ^ w) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .accumulator (by decide))
      FullInterpreterState.moveLens returnLabel
      (symbolMoveLocalCfg .done []
        ((shiftRightBits (fixedBits w word)).map SparseSymbol.bit).reverse.reverse)
      state (shiftRightAfterFirstMoveStacks w word count fuel m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.moveLens.put state default)
      (shiftRoundBase w (word / 2) count fuel m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    shiftRightAfterFirstMoveStacks, shiftRoundBase, renamedStacks,
    symbolMoveCoreRenaming, symbolMoveCoreDecode, symbolMoveLocalCfg,
    symbolMoveStacks, shiftRightBits_fixed w word hword, List.map_reverse]
  funext k
  cases k <;> simp [shiftRightAfterFirstMoveStacks, shiftRoundBase,
    renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, shiftRightBits_fixed w word hword]

theorem shiftRightRound_correct {N : Nat} {R : Type}
    (returnLabel : R)
    (right : R -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (w word count : Nat) (hw : 0 < w) (hword : word < 2 ^ w)
    (fuel : List SparseSymbol) (m : SparseMemory)
    (base : CoreStack -> List SparseSymbol) (state : FullInterpreterState N)
    (hmove : FullInterpreterState.moveLens.get state = default) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step
        (shiftRightRoundProgram returnLabel right)))^[4 * w + 7])
        (some (lensRenamedCfg shiftRoundRenaming
          FullInterpreterState.shiftLens
          (sparseShiftRightLocalCfg .discard (fixedBits w word) [] [])
          state (shiftRoundBase w word count fuel m base))) =
      some (mapLabelCfg (fun l : ShiftLeftRoundTailLabel R => Sum.inr l)
        (mapLabelCfg (fun l : ShiftRoundFinalLabel R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel finalState
              (shiftRoundBase w (word / 2) count fuel m base))))) := by
  cases w with
  | zero => omega
  | succ w =>
      have hcore := run_lensPhase_to_right shiftRoundRenaming
        FullInterpreterState.shiftLens sparseShiftRightCoreProgram .done (by rfl)
        (Sum.inl SymbolMoveLabel.loop) (shiftLeftRoundTailProgram returnLabel right)
        (sparseShiftRightLocal_correct_nonempty
          (Nat.bodd word) (fixedBits w word.div2)) rfl state
        (shiftRoundBase (w + 1) word count fuel m base)
      rw [show Nat.bodd word :: fixedBits w word.div2 =
        fixedBits (w + 1) word by rfl] at hcore
      simp only [fixedBits_length] at hcore
      rw [shiftRight_core_bridge (R := R) (w + 1) word count fuel m base state
        hmove] at hcore
      let coreState := FullInterpreterState.shiftLens.put state default
      have hfirst := run_lensPhase_to_right
        (symbolMoveCoreRenaming .work6 .work0 (by decide))
        FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
        (Sum.inl SymbolMoveLabel.loop) (shiftRoundFinalProgram returnLabel right)
        (symbolMoveLocal_correct
          ((shiftRightBits (fixedBits (w + 1) word)).map SparseSymbol.bit) [])
        rfl coreState (shiftRightAfterCoreStacks (w + 1) word count fuel m base)
      have hshiftLength :
          (shiftRightBits (fixedBits (w + 1) word)).length = w + 1 := by
        rw [shiftRightBits_length_of_ne_nil (by
          intro hnil
          have hlen := congrArg List.length hnil
          simp at hlen)]
        simp
      simp only [hshiftLength,
        List.length_map, List.append_nil] at hfirst
      rw [shiftRight_firstMove_bridge (R := R) (w + 1) word count fuel m base
        coreState] at hfirst
      let firstState := FullInterpreterState.moveLens.put coreState default
      have hsecond := run_lensPhase_to_right
        (symbolMoveCoreRenaming .work0 .accumulator (by decide))
        FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
        returnLabel right
        (symbolMoveLocal_correct
          ((shiftRightBits (fixedBits (w + 1) word)).map SparseSymbol.bit).reverse [])
        rfl firstState
        (shiftRightAfterFirstMoveStacks (w + 1) word count fuel m base)
      simp only [List.length_reverse, List.length_map, hshiftLength,
        List.append_nil] at hsecond
      rw [shiftRight_return_bridge returnLabel (w + 1) word count fuel m base
        firstState hword] at hsecond
      have htail := chain_liftRightProgram
        (lensPhaseLeft
          (symbolMoveCoreRenaming .work6 .work0 (by decide))
          FullInterpreterState.moveLens symbolMoveCoreProgram .done
          (Sum.inl SymbolMoveLabel.loop))
        (shiftRoundFinalProgram returnLabel right) hfirst hsecond
      dsimp [coreState] at htail
      have hall := chain_liftRightProgram
        (lensPhaseLeft shiftRoundRenaming FullInterpreterState.shiftLens
          sparseShiftRightCoreProgram .done (Sum.inl SymbolMoveLabel.loop))
        (shiftLeftRoundTailProgram returnLabel right) hcore htail
      refine ⟨FullInterpreterState.moveLens.put firstState default, ?_⟩
      simpa [shiftRightRoundProgram,
        show 4 * (w + 1) + 7 = (2 * (w + 1) + 3) +
          ((w + 1 + 2) + (w + 1 + 2)) by omega] using hall

end Lax51Proofs.RamToTM
end

-- Module 696/1686: Mathproof.Meta.Problem18IMPModularArithmetic20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IMPModularArithmetic20261001
open Lax13Proofs.Imp

/-- A concrete RAM-expression implementation of remainder; division by zero
has the same total natural-number semantics as Lean. -/
def modExpr (a p : Expr) : Expr := .sub a (.mul (.div a p) p)

/-- Remainder introduces no value larger than the numerator, so its actual
bounded execution follows from the bounds on the two operands. -/
theorem modExpr_evalB {a p : Expr} {σ : Env} {B n d : ℕ}
    (ha : a.evalB B σ=some n) (hp : p.evalB B σ=some d) :
    (modExpr a p).evalB B σ=some (n%d) := by
  have hn := Expr.lt_of_evalB ha
  have hq : n/d<B := (Nat.div_le_self n d).trans_lt hn
  have hm : n/d*d<B := (Nat.div_mul_le_self n d).trans_lt hn
  have hr : n-n/d*d<B := (Nat.sub_le n (n/d*d)).trans_lt hn
  simp [modExpr,Expr.evalB,ha,hp,Bop.apply,fit_self hq,fit_self hm,fit_self hr,Nat.mod_def] <;> simp only [Nat.mul_comm]

end Mathproof.Problem18IMPModularArithmetic20261001
end

-- Module 697/1686: Mathproof.Meta.Problem18IMPFieldLayout20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPFieldLayout20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning

/-- Names are static program parameters, never runtime callbacks. -/
structure FieldNames where
  mem : String
  scratch : String
  p : String
  e : String
  modBase : String
  aBase : String
  bBase : String
  outBase : String
  exp : String
  i : String
  j : String
  k : String
  value : String
  exponent : String
  flag : String
  deriving DecidableEq

def canonical : FieldNames :=
  ⟨"P18.mem","P18.scratch","P18.p","P18.e","P18.modBase",
    "P18.aBase","P18.bBase","P18.outBase","P18.exp",
    "P18.tmp.i","P18.tmp.j","P18.tmp.k","P18.tmp.value","P18.tmp.exponent","P18.flag"⟩

def scalarNames (r : FieldNames) : List String :=
  [r.p,r.e,r.modBase,r.aBase,r.bBase,r.outBase,r.exp,r.i,r.j,r.k,r.value,r.exponent,r.flag]

def ValidNames (r : FieldNames) : Prop := (scalarNames r).Nodup ∧ r.mem ≠ r.scratch

theorem canonical_valid : ValidNames canonical := by
  unfold ValidNames scalarNames canonical
  decide

def scalarWrites : Com → Finset String
  | .assign x _ => {x}
  | .read x => {x}
  | .seq c d => scalarWrites c ∪ scalarWrites d
  | .ite _ c d => scalarWrites c ∪ scalarWrites d
  | .while _ c => scalarWrites c
  | _ => ∅

def arrayWrites : Com → Finset String
  | .store a _ _ => {a}
  | .seq c d => arrayWrites c ∪ arrayWrites d
  | .ite _ c d => arrayWrites c ∪ arrayWrites d
  | .while _ c => arrayWrites c
  | _ => ∅

def noRead : Com → Prop
  | .read _ => False
  | .seq c d => noRead c ∧ noRead d
  | .ite _ c d => noRead c ∧ noRead d
  | .while _ c => noRead c
  | _ => True

theorem bigStep_vars_frame {c : Com} {σ τ : Env} {t : Nat} (h : BigStep c σ τ t) :
    ∀x,x ∉ scalarWrites c → τ.vars x=σ.vars x := by
  induction h with
  | skip => intro x hx; rfl
  | assign _ => intro x hx; simp only [scalarWrites,Finset.mem_singleton] at hx; simp [hx]
  | store _ _ _ => intro x hx; rfl
  | seq _ _ ih ih' =>
    intro x hx
    simp only [scalarWrites,Finset.mem_union,not_or] at hx
    exact (ih' x hx.2).trans (ih x hx.1)
  | ite_true _ _ ih => intro x hx; simp only [scalarWrites,Finset.mem_union,not_or] at hx; exact ih x hx.1
  | ite_false _ _ ih => intro x hx; simp only [scalarWrites,Finset.mem_union,not_or] at hx; exact ih x hx.2
  | while_true _ _ _ ih ih' => intro x hx; exact (ih' x hx).trans (ih x hx)
  | while_false _ => intro x hx; rfl
  | read _ => intro x hx; simp only [scalarWrites,Finset.mem_singleton] at hx; simp [Env.setVar,hx]
  | write _ => intro x hx; rfl

theorem bigStep_arrays_frame {c : Com} {σ τ : Env} {t : Nat} (h : BigStep c σ τ t) :
    ∀a,a ∉ arrayWrites c → τ.arrs a=σ.arrs a := by
  induction h with
  | skip => intro a ha; rfl
  | assign _ => intro a ha; rfl
  | store _ _ _ => intro a ha; simp only [arrayWrites,Finset.mem_singleton] at ha; simp [ha]
  | seq _ _ ih ih' =>
    intro a ha
    simp only [arrayWrites,Finset.mem_union,not_or] at ha
    exact (ih' a ha.2).trans (ih a ha.1)
  | ite_true _ _ ih => intro a ha; simp only [arrayWrites,Finset.mem_union,not_or] at ha; exact ih a ha.1
  | ite_false _ _ ih => intro a ha; simp only [arrayWrites,Finset.mem_union,not_or] at ha; exact ih a ha.2
  | while_true _ _ _ ih ih' => intro a ha; exact (ih' a ha).trans (ih a ha)
  | while_false _ => intro a ha; rfl
  | read _ => intro a ha; rfl
  | write _ => intro a ha; rfl

theorem bigStep_lengths {c : Com} {σ τ : Env} {t : Nat} (h : BigStep c σ τ t) :
    ∀a,(τ.arrs a).length=(σ.arrs a).length := by
  induction h with
  | skip => intro a; rfl
  | assign _ => intro a; rfl
  | store _ _ _ => intro a; exact length_arrs_setArr _ _ _ _ _
  | seq _ _ ih ih' => intro a; exact (ih' a).trans (ih a)
  | ite_true _ _ ih => exact ih
  | ite_false _ _ ih => exact ih
  | while_true _ _ _ ih ih' => intro a; exact (ih' a).trans (ih a)
  | while_false _ => intro a; rfl
  | read _ => intro a; rfl
  | write _ => intro a; rfl

theorem bigStep_input_frame {c : Com} {σ τ : Env} {t : Nat} (h : BigStep c σ τ t) :
    noRead c → τ.inp=σ.inp := by
  induction h with
  | skip => intro h; rfl
  | assign _ => intro h; rfl
  | store _ _ _ => intro h; rfl
  | seq _ _ ih ih' => intro h; exact (ih' h.2).trans (ih h.1)
  | ite_true _ _ ih => intro h; exact ih h.1
  | ite_false _ _ ih => intro h; exact ih h.2
  | while_true _ _ _ ih ih' => intro h; exact (ih' h).trans (ih h)
  | while_false _ => intro h; rfl
  | read _ => intro h; exact False.elim h
  | write _ => intro h; rfl

theorem run_frame {B cost : Nat} {c : Com} {σ τ : Env} (h : Run B c σ τ cost) :
    (∀x,x ∉ scalarWrites c → τ.vars x=σ.vars x) ∧
    (∀a,a ∉ arrayWrites c → τ.arrs a=σ.arrs a) ∧
    (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧
    (noRead c → τ.inp=σ.inp) ∧ (c.NoWrite → τ.out=σ.out) := by
  obtain ⟨t,ht,hb⟩:=h.bigStep
  exact ⟨bigStep_vars_frame hb,bigStep_arrays_frame hb,bigStep_lengths hb,
    bigStep_input_frame hb,hb.out_eq⟩

/-- An actual bounded loop, specialized to a deterministic family of successive states. -/
theorem countedLoop_run {B n cost : Nat} (idx lim : String) (body : Com) (states : Nat→Env)
    (hidx : ∀i ≤ n,(states i).vars idx=i) (hlim : ∀i ≤ n,(states i).vars lim=n)
    (hn : n<B) (hbody : ∀i<n,Run B body (states i) (states (i+1)) cost) :
    Run B (.while (.lt (.var idx) (.var lim)) body) (states 0) (states n) ((cost+4)*n+4) := by
  let I : Env→Prop:=fun σ=>∃i ≤ n,σ=states i
  let V : Env→Nat:=fun σ=>n-σ.vars idx
  have hdef : ∀σ,I σ → ∃v,(Cond.lt (.var idx) (.var lim)).evalB B σ=some v := by
    rintro σ ⟨i,hi,rfl⟩
    exact evalB_condLt_vars (by rw [hidx i hi]; omega) (by rw [hlim i hi]; exact hn)
  have hs : ∀σ,I σ → (Cond.lt (.var idx) (.var lim)).evalB B σ=some true →
      ∃τ,Run B body σ τ cost ∧ I τ ∧ V τ<V σ := by
    rintro σ ⟨i,hi,rfl⟩ hc
    have htest:=evalB_condLt (evalB_var (by rw [hidx i hi]; omega : (states i).vars idx<B))
      (evalB_var (by rw [hlim i hi]; exact hn : (states i).vars lim<B))
    rw [hidx i hi,hlim i hi,hc] at htest
    have hin:i<n := by simpa using htest.symm
    refine ⟨states (i+1),hbody i hin,⟨i+1,by omega,rfl⟩,?_⟩
    dsimp [V]
    rw [hidx i hi,hidx (i+1) (by omega)]
    omega
  obtain ⟨τ,hr,⟨i,hi,rfl⟩,hf⟩:=Run.while_count I V cost hdef hs ⟨0,by omega,rfl⟩
  have htest:=evalB_condLt (evalB_var (by rw [hidx i hi]; omega : (states i).vars idx<B))
    (evalB_var (by rw [hlim i hi]; exact hn : (states i).vars lim<B))
  rw [hidx i hi,hlim i hi,hf] at htest
  have hin:¬i<n := by simpa using htest.symm
  have hin':i=n:=by omega
  subst i
  apply hr.mono
  simp only [V,hidx 0 (by omega),Nat.sub_zero,Cond.size,Expr.size]
  nlinarith

end Mathproof.Problem18IMPFieldLayout20261001
end

-- Module 698/1686: Mathproof.Meta.Problem18IMPFieldAddition20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPFieldAddition20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPModularArithmetic20261001

inductive PointOp | copy | add | neg | sub
  deriving DecidableEq

def pointValue : PointOp→Nat→Nat→Nat→Nat
  | .copy,_,a,_=>a
  | .add,p,a,b=>(a+b)%p
  | .neg,p,a,_=>(p-a)%p
  | .sub,p,a,b=>(a+p-b)%p

def pointExpr (op : PointOp) (x y p : Expr) : Expr :=
  match op with
  | .copy=>x
  | .add=>modExpr (.add x y) p
  | .neg=>modExpr (.sub p x) p
  | .sub=>modExpr (.sub (.add x p) y) p

def address (base idx : String) : Expr:=.add (.var base) (.var idx)

def pointBody (r : FieldNames) (op : PointOp) : Com:=
  .seq (.store r.mem (address r.outBase r.i)
    (pointExpr op (.get r.mem (address r.aBase r.i))
      (.get r.mem (address r.bBase r.i)) (.var r.p)))
    (.assign r.i (.add (.var r.i) (.lit 1)))

def pointRoutine (r : FieldNames) (op : PointOp) : Com:=
  .seq (.assign r.i (.lit 0)) (.while (.lt (.var r.i) (.var r.e)) (pointBody r op))

def copyRoutine (r : FieldNames) : Com:=pointRoutine r .copy

def negRoutine (r : FieldNames) : Com:=pointRoutine r .neg

def subRoutine (r : FieldNames) : Com:=pointRoutine r .sub

def eqBody (r : FieldNames) : Com:=
  .seq (.ite (.eq (.get r.mem (address r.aBase r.i)) (.get r.mem (address r.bBase r.i)))
    .skip (.assign r.flag (.lit 0))) (.assign r.i (.add (.var r.i) (.lit 1)))

def eqRoutine (r : FieldNames) : Com:=
  .seq (.assign r.flag (.lit 1)) (.seq (.assign r.i (.lit 0))
    (.while (.lt (.var r.i) (.var r.e)) (eqBody r)))

/-- Literal stores into a preallocated coefficient slice. -/
def writeValues (xs : List Nat) (base : Nat) (f : Nat→Nat) : Nat→List Nat
  | 0=>xs
  | n+1=>(writeValues xs base f n).set (base+n) (f n)

theorem writeValues_length (xs : List Nat) (base : Nat) (f : Nat→Nat) (n : Nat) :
    (writeValues xs base f n).length=xs.length := by
  induction n <;> simp_all [writeValues]

theorem getD_set_other (xs : List Nat) (i j v : Nat) (hj : j<xs.length) (hij : i≠j) :
    (xs.set i v).getD j 0=xs.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getD_eq_getElem _ _ hj]
  exact List.getElem_set_of_ne hij v _

theorem getD_set_same (xs : List Nat) (i v : Nat) (hi : i<xs.length) :
    (xs.set i v).getD i 0=v := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem writeValues_outside (xs : List Nat) (base n j : Nat) (f : Nat→Nat)
    (hj : j<xs.length) (hout : j<base ∨ base+n ≤ j) :
    (writeValues xs base f n).getD j 0=xs.getD j 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [writeValues,getD_set_other _ _ _ _ (by simpa [writeValues_length] using hj) (by omega)]
    exact ih (by omega)

theorem writeValues_inside (xs : List Nat) (base n j : Nat) (f : Nat→Nat)
    (hfit : base+n ≤ xs.length) (hj : j<n) :
    (writeValues xs base f n).getD (base+j) 0=f j := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [writeValues]
    by_cases h:j=n
    · subst j
      exact getD_set_same _ _ _ (by rw [writeValues_length]; omega)
    · rw [getD_set_other _ _ _ _ (by rw [writeValues_length]; omega) (by omega)]
      exact ih (by omega) (by omega)

def pointState (σ : Env) (r : FieldNames) (f : Nat→Nat) (j : Nat) : Env:=
  { σ with vars := (fun x => if x=r.i then j else σ.vars x)
           arrs := (fun a => if a=r.mem then writeValues (σ.arrs r.mem) (σ.vars r.outBase) f j else σ.arrs a) }

theorem pointState_zero (σ : Env) (r : FieldNames) (f : Nat→Nat) :
    pointState σ r f 0=σ.setVar r.i 0 := by
  cases σ
  simp only [pointState,writeValues,Env.setVar]
  congr 1
  funext a
  split_ifs with h
  · subst a; rfl
  · rfl

theorem pointState_next (σ : Env) (r : FieldNames) (f : Nat→Nat) (j : Nat) :
    ((pointState σ r f j).setArr r.mem (σ.vars r.outBase+j) (f j)).setVar r.i (j+1)=
      pointState σ r f (j+1) := by
  cases σ
  simp only [pointState,Env.setArr,Env.setVar]
  congr 1
  · funext x; split_ifs <;> rfl
  · funext a; split_ifs with h
    · subst a; simp [writeValues]
    · rfl

theorem pointValue_lt (op : PointOp) {p a b : Nat} (hp : 0<p) (ha : a<p) :
    pointValue op p a b<p := by
  cases op
  · exact ha
  all_goals exact Nat.mod_lt _ hp

theorem pointExpr_evalB (op : PointOp) {B p a b : Nat} {σ : Env} {x y z : Expr}
    (hx : x.evalB B σ=some a) (hy : y.evalB B σ=some b) (hz : z.evalB B σ=some p)
    (ha : a<p) (hb : b<p) (hword : (p+1)^2<B) :
    (pointExpr op x y z).evalB B σ=some (pointValue op p a b) := by
  have hpB:=Expr.lt_of_evalB hz
  have hab:a+b<B:=by nlinarith
  have hap:a+p<B:=by nlinarith
  cases op with
  | copy=>exact hx
  | add=>exact modExpr_evalB (evalB_bin (op:=Bop.add) hx hy hab) hz
  | neg=>exact modExpr_evalB (evalB_bin (op:=Bop.sub) hz hx (by change p-a<B; omega)) hz
  | sub=>exact modExpr_evalB (evalB_bin (op:=Bop.sub)
      (evalB_bin (op:=Bop.add) hx hz hap) hy (by change a+p-b<B; omega)) hz

theorem getElem_some_getD (xs : List Nat) (j : Nat) (hj : j<xs.length) :
    xs[j]?=some (xs.getD j 0) := by
  rw [List.getElem?_eq_getElem hj,List.getD_eq_getElem _ _ hj]

def resultValues (σ : Env) (r : FieldNames) (op : PointOp) (j : Nat) : Nat:=
  pointValue op (σ.vars r.p) ((σ.arrs r.mem).getD (σ.vars r.aBase+j) 0)
    ((σ.arrs r.mem).getD (σ.vars r.bBase+j) 0)

/-- Actual array execution of copy/add/neg/sub, including every index operation. -/
theorem pointRoutine_run (r : FieldNames) (op : PointOp) {B : Nat} (σ : Env)
    (hregs : ∀x∈[r.p,r.e,r.aBase,r.bBase,r.outBase],x≠r.i)
    (hp : 0<σ.vars r.p) (he : σ.vars r.e<B)
    (hword : (σ.vars r.p+1)^2<B) (hmem : (σ.arrs r.mem).length<B)
    (ha : σ.vars r.aBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hb : σ.vars r.bBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (ho : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hda : σ.vars r.outBase+σ.vars r.e ≤ σ.vars r.aBase ∨
      σ.vars r.aBase+σ.vars r.e ≤ σ.vars r.outBase)
    (hdb : σ.vars r.outBase+σ.vars r.e ≤ σ.vars r.bBase ∨
      σ.vars r.bBase+σ.vars r.e ≤ σ.vars r.outBase)
    (hcoeff : ∀j<σ.vars r.e,(σ.arrs r.mem).getD (σ.vars r.aBase+j) 0<σ.vars r.p ∧
      (σ.arrs r.mem).getD (σ.vars r.bBase+j) 0<σ.vars r.p) :
    Run B (pointRoutine r op) σ
      (pointState σ r (resultValues σ r op) (σ.vars r.e)) (1000*(σ.vars r.e+1)) := by
  let f:=resultValues σ r op
  let states:=pointState σ r f
  have hv (j : Nat) (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.outBase]) :
      (states j).vars x=σ.vars x := by simp [states,pointState,hregs x hx]
  have hi (j : Nat) : (states j).vars r.i=j := by simp [states,pointState]
  have hlen (j : Nat) : ((states j).arrs r.mem).length=(σ.arrs r.mem).length := by
    simp [states,pointState,writeValues_length]
  have hpB:σ.vars r.p<B:=by nlinarith
  have hzero:0<B:=by omega
  have hstep : ∀j<σ.vars r.e,Run B (pointBody r op) (states j) (states (j+1)) 40 := by
    intro j hj
    have hjB:j<B:=by omega
    have hj1:j+1<B:=by omega
    have hjlenA:σ.vars r.aBase+j<(σ.arrs r.mem).length:=by omega
    have hjlenB:σ.vars r.bBase+j<(σ.arrs r.mem).length:=by omega
    have hjlenO:σ.vars r.outBase+j<(σ.arrs r.mem).length:=by omega
    have haddr (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.outBase])
        (hxj : σ.vars x+j<B) :
        (address x r.i).evalB B (states j)=some (σ.vars x+j) := by
      have hxB:σ.vars x<B:=by omega
      have hx' : (Expr.var x).evalB B (states j)=some (σ.vars x) := by
        simpa only [hv j x hx] using evalB_var (σ:=states j) (x:=x) (by rw [hv j x hx]; exact hxB)
      have hi' : (Expr.var r.i).evalB B (states j)=some j := by
        simpa only [hi j] using evalB_var (σ:=states j) (x:=r.i) (by rw [hi]; exact hjB)
      exact evalB_bin (op:=Bop.add) hx' hi' hxj
    have hreadA : ((states j).arrs r.mem).getD (σ.vars r.aBase+j) 0=
        (σ.arrs r.mem).getD (σ.vars r.aBase+j) 0 := by
      simpa [states,pointState] using
        writeValues_outside (σ.arrs r.mem) (σ.vars r.outBase) j (σ.vars r.aBase+j) f hjlenA (by omega)
    have hreadB : ((states j).arrs r.mem).getD (σ.vars r.bBase+j) 0=
        (σ.arrs r.mem).getD (σ.vars r.bBase+j) 0 := by
      simpa [states,pointState] using
        writeValues_outside (σ.arrs r.mem) (σ.vars r.outBase) j (σ.vars r.bBase+j) f hjlenB (by omega)
    have hlookupA:=getElem_some_getD ((states j).arrs r.mem) (σ.vars r.aBase+j) (by rw [hlen]; exact hjlenA)
    have hlookupB:=getElem_some_getD ((states j).arrs r.mem) (σ.vars r.bBase+j) (by rw [hlen]; exact hjlenB)
    rw [hreadA] at hlookupA
    rw [hreadB] at hlookupB
    have hxa:=evalB_get (haddr r.aBase (by simp) (by omega)) hlookupA ((hcoeff j hj).1.trans hpB)
    have hxb:=evalB_get (haddr r.bBase (by simp) (by omega)) hlookupB ((hcoeff j hj).2.trans hpB)
    have hxp : (Expr.var r.p).evalB B (states j)=some (σ.vars r.p) := by
      simpa only [hv j r.p (by simp)] using
        evalB_var (σ:=states j) (x:=r.p) (by rw [hv j r.p (by simp)]; exact hpB)
    have hexpr:=pointExpr_evalB op hxa hxb hxp (hcoeff j hj).1 (hcoeff j hj).2 hword
    have hout:=Run.store (a:=r.mem) (haddr r.outBase (by simp) (by omega)) hexpr (by rw [hlen]; exact hjlenO)
    let τ:=(states j).setArr r.mem (σ.vars r.outBase+j) (f j)
    have hτi:τ.vars r.i=j := by simpa [τ] using hi j
    have hinc : (Expr.add (.var r.i) (.lit 1)).evalB B τ=some (j+1) := by
      have hv' : (Expr.var r.i).evalB B τ=some j := by
        simpa only [hτi] using evalB_var (σ:=τ) (x:=r.i) (by rw [hτi]; exact hjB)
      exact evalB_bin (op:=Bop.add) hv' (evalB_lit (by omega)) hj1
    have hrun:=hout.seq (Run.assign (x:=r.i) hinc)
    have hfinal : τ.setVar r.i (j+1)=states (j+1) := pointState_next σ r f j
    apply (hrun.congr hfinal).mono
    cases op <;> norm_num [pointExpr,address,modExpr,Expr.size]
  have hloop:=countedLoop_run r.i r.e (pointBody r op) states
    (fun j _=>hi j) (fun j _=>hv j r.e (by simp)) he hstep
  have hinit : Run B (.assign r.i (.lit 0)) σ (states 0) 2 := by
    simpa only [states,pointState_zero,Expr.size] using Run.assign (x:=r.i) (σ:=σ) (evalB_lit hzero)
  exact (hinit.seq hloop).mono (by omega)

end Mathproof.Problem18IMPFieldAddition20261001
end

-- Module 699/1686: Mathproof.Meta.Problem18IMPFieldEquality20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPFieldEquality20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001

def entryA (σ : Env) (r : FieldNames) (j : Nat) : Nat:=
  (σ.arrs r.mem).getD (σ.vars r.aBase+j) 0

def entryB (σ : Env) (r : FieldNames) (j : Nat) : Nat:=
  (σ.arrs r.mem).getD (σ.vars r.bBase+j) 0

def prefixEqual (σ : Env) (r : FieldNames) (n : Nat) : Bool:=
  (List.range n).all fun j=>entryA σ r j==entryB σ r j

def eqState (σ : Env) (r : FieldNames) (j : Nat) : Env:=
  (σ.setVar r.i j).setVar r.flag (if prefixEqual σ r j then 1 else 0)

theorem prefixEqual_succ (σ : Env) (r : FieldNames) (j : Nat) :
    prefixEqual σ r (j+1)=(prefixEqual σ r j && (entryA σ r j==entryB σ r j)) := by
  simp [prefixEqual,List.range_succ,List.all_append]

theorem eqState_initial (σ : Env) (r : FieldNames) (hif : r.i≠r.flag) :
    (σ.setVar r.flag 1).setVar r.i 0=eqState σ r 0 := by
  cases σ
  simp only [eqState,Env.setVar]
  congr 1
  funext x
  by_cases hx:x=r.i <;> by_cases hy:x=r.flag <;> simp_all [prefixEqual]

theorem eqState_next_true (σ : Env) (r : FieldNames) (j : Nat) (hif : r.i≠r.flag)
    (h : entryA σ r j=entryB σ r j) :
    (eqState σ r j).setVar r.i (j+1)=eqState σ r (j+1) := by
  cases σ
  simp only [eqState,Env.setVar]
  congr 1
  funext x
  by_cases hx:x=r.i <;> by_cases hy:x=r.flag <;> simp_all [prefixEqual_succ]

theorem eqState_next_false (σ : Env) (r : FieldNames) (j : Nat) (hif : r.i≠r.flag)
    (h : entryA σ r j≠entryB σ r j) :
    ((eqState σ r j).setVar r.flag 0).setVar r.i (j+1)=eqState σ r (j+1) := by
  cases σ
  simp only [eqState,Env.setVar]
  congr 1
  funext x
  by_cases hx:x=r.i <;> by_cases hy:x=r.flag <;> simp_all [prefixEqual_succ]

theorem eqState_flag (σ : Env) (r : FieldNames) (n : Nat) :
    (eqState σ r n).vars r.flag=1 ↔ ∀j<n,entryA σ r j=entryB σ r j := by
  simp [eqState,prefixEqual,List.all_eq_true]

/-- A real bounded coefficient-array equality test; all arrays and input tapes are preserved. -/
theorem eqRoutine_run (r : FieldNames) {B : Nat} (σ : Env)
    (hif : r.i≠r.flag)
    (hregs : ∀x∈[r.p,r.e,r.aBase,r.bBase],x≠r.i ∧ x≠r.flag)
    (he : σ.vars r.e<B) (hword : (σ.vars r.p+1)^2<B)
    (hmem : (σ.arrs r.mem).length<B)
    (ha : σ.vars r.aBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hb : σ.vars r.bBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hcoeff : ∀j<σ.vars r.e,entryA σ r j<σ.vars r.p ∧ entryB σ r j<σ.vars r.p) :
    Run B (eqRoutine r) σ (eqState σ r (σ.vars r.e)) (1000*(σ.vars r.e+1)) := by
  let states:=eqState σ r
  have hv (j : Nat) (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase]) :
      (states j).vars x=σ.vars x := by
    simp [states,eqState,(hregs x hx).1,(hregs x hx).2]
  have hi (j : Nat) : (states j).vars r.i=j := by simp [states,eqState,hif]
  have hpB:σ.vars r.p<B:=by nlinarith
  have hone:1<B:=by nlinarith
  have hstep : ∀j<σ.vars r.e,Run B (eqBody r) (states j) (states (j+1)) 20 := by
    intro j hj
    have hjB:j<B:=by omega
    have hj1:j+1<B:=by omega
    have hjlenA:σ.vars r.aBase+j<(σ.arrs r.mem).length:=by omega
    have hjlenB:σ.vars r.bBase+j<(σ.arrs r.mem).length:=by omega
    have haddr (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase]) (hxj : σ.vars x+j<B) :
        (address x r.i).evalB B (states j)=some (σ.vars x+j) := by
      have hxB:σ.vars x<B:=by omega
      have hx' : (Expr.var x).evalB B (states j)=some (σ.vars x) := by
        simpa only [hv j x hx] using evalB_var (σ:=states j) (x:=x) (by rw [hv j x hx]; exact hxB)
      have hi' : (Expr.var r.i).evalB B (states j)=some j := by
        simpa only [hi j] using evalB_var (σ:=states j) (x:=r.i) (by rw [hi]; exact hjB)
      exact evalB_bin (op:=Bop.add) hx' hi' hxj
    have hlookupA : ((states j).arrs r.mem)[σ.vars r.aBase+j]?=some (entryA σ r j) :=
      getElem_some_getD _ _ hjlenA
    have hlookupB : ((states j).arrs r.mem)[σ.vars r.bBase+j]?=some (entryB σ r j) :=
      getElem_some_getD _ _ hjlenB
    have hxa:=evalB_get (haddr r.aBase (by simp) (by omega)) hlookupA ((hcoeff j hj).1.trans hpB)
    have hxb:=evalB_get (haddr r.bBase (by simp) (by omega)) hlookupB ((hcoeff j hj).2.trans hpB)
    have hc:=evalB_condEq hxa hxb
    by_cases h : entryA σ r j=entryB σ r j
    · have ht : (Cond.eq (.get r.mem (address r.aBase r.i))
          (.get r.mem (address r.bBase r.i))).evalB B (states j)=some true := by
        simpa only [h,beq_self_eq_true] using hc
      have hfirst:=Run.ite_true (d:=.assign r.flag (.lit 0)) ht (Run.skip (B:=B))
      have hinc : (Expr.add (.var r.i) (.lit 1)).evalB B (states j)=some (j+1) := by
        have hv' : (Expr.var r.i).evalB B (states j)=some j := by
          simpa only [hi j] using evalB_var (σ:=states j) (x:=r.i) (by rw [hi]; exact hjB)
        exact evalB_bin (op:=Bop.add) hv' (evalB_lit hone) hj1
      have hr:=hfirst.seq (Run.assign (x:=r.i) hinc)
      apply (hr.congr (eqState_next_true σ r j hif h)).mono
      norm_num [address,Expr.size,Cond.size]
    · have ht : (Cond.eq (.get r.mem (address r.aBase r.i))
          (.get r.mem (address r.bBase r.i))).evalB B (states j)=some false := by
        simpa only [beq_eq_false_iff_ne.mpr h] using hc
      have hfirst:=Run.ite_false (c:=.skip) ht (Run.assign (x:=r.flag) (evalB_lit (by omega : 0<B)))
      have hτi : ((states j).setVar r.flag 0).vars r.i=j := by simp [hi,hif]
      have hinc : (Expr.add (.var r.i) (.lit 1)).evalB B ((states j).setVar r.flag 0)=some (j+1) := by
        have hv' : (Expr.var r.i).evalB B ((states j).setVar r.flag 0)=some j := by
          simpa only [hτi] using evalB_var (σ:=(states j).setVar r.flag 0) (x:=r.i) (by rw [hτi]; exact hjB)
        exact evalB_bin (op:=Bop.add) hv' (evalB_lit hone) hj1
      have hr:=hfirst.seq (Run.assign (x:=r.i) hinc)
      apply (hr.congr (eqState_next_false σ r j hif h)).mono
      norm_num [address,Expr.size,Cond.size]
  have hloop:=countedLoop_run r.i r.e (eqBody r) states
    (fun j _=>hi j) (fun j _=>hv j r.e (by simp)) he hstep
  have hflag:=Run.assign (σ:=σ) (x:=r.flag) (evalB_lit hone)
  have hidx:=Run.assign (σ:=σ.setVar r.flag 1) (x:=r.i) (evalB_lit (by omega : 0<B))
  have hinit:Run B (.seq (.assign r.flag (.lit 1)) (.assign r.i (.lit 0))) σ (states 0) 4 := by
    exact (hflag.seq hidx).congr (eqState_initial σ r hif)
  obtain ⟨k,hk,hstart⟩:=hflag
  obtain ⟨l,hl,hindex⟩:=hidx
  obtain ⟨t,ht,hloop'⟩:=hloop
  dsimp only [states] at hloop'
  rw [←eqState_initial σ r hif] at hloop'
  refine ⟨k+(l+t),?_,BigStepB.seq hstart (BigStepB.seq hindex hloop')⟩
  simp only [Expr.size] at hk hl
  omega

end Mathproof.Problem18IMPFieldEquality20261001
end

-- Module 700/1686: Mathproof.Meta.Problem18IMPFieldMultiplication20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPFieldMultiplication20261001
open scoped BigOperators
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPModularArithmetic20261001

theorem pointState_read_preserved (r : FieldNames) (σ : Env) (f : Nat→Nat)
    (n j : Nat) (src : String) (hj : j<(σ.arrs src).length)
    (hsep : src≠r.mem ∨ j<σ.vars r.outBase ∨ σ.vars r.outBase+n ≤ j) :
    ((pointState σ r f n).arrs src).getD j 0=(σ.arrs src).getD j 0 := by
  by_cases hs:src=r.mem
  · subst src
    simpa [pointState] using writeValues_outside (σ.arrs r.mem) (σ.vars r.outBase) n j f hj (hsep.resolve_left (by simp))
  · simp [pointState,hs]

theorem pointState_array_length (r : FieldNames) (σ : Env) (f : Nat→Nat)
    (n : Nat) (src : String) :
    ((pointState σ r f n).arrs src).length=(σ.arrs src).length := by
  by_cases hs:src=r.mem
  · subst src
    simp [pointState,writeValues_length]
  · simp [pointState,hs]

theorem pointState_get_evalB (r : FieldNames) (σ : Env) (f : Nat→Nat)
    {B n j : Nat} (src : String) (idx : Expr)
    (hidx : idx.evalB B (pointState σ r f n)=some j)
    (hj : j<(σ.arrs src).length)
    (hsep : src≠r.mem ∨ j<σ.vars r.outBase ∨ σ.vars r.outBase+n ≤ j)
    (hvalue : (σ.arrs src).getD j 0<B) :
    (Expr.get src idx).evalB B (pointState σ r f n)=some ((σ.arrs src).getD j 0) := by
  have hh:=getElem_some_getD ((pointState σ r f n).arrs src) j
    (by rw [pointState_array_length]; exact hj)
  rw [pointState_read_preserved r σ f n j src hj hsep] at hh
  exact evalB_get hidx hh hvalue

/-- A literal array map loop, used only with concrete bounded IMP expressions below. -/
def storeBody (r : FieldNames) (rhs : Expr) : Com :=
  .seq (.store r.mem (address r.outBase r.i) rhs)
    (.assign r.i (.add (.var r.i) (.lit 1)))

def storeLoop (r : FieldNames) (rhs : Expr) : Com :=
  .seq (.assign r.i (.lit 0))
    (.while (.lt (.var r.i) (.var r.e)) (storeBody r rhs))

theorem storeLoop_run (r : FieldNames) (rhs : Expr) {B : Nat} (σ : Env) (f : Nat→Nat)
    (hbase : r.outBase≠r.i) (hlim : r.e≠r.i)
    (he : σ.vars r.e<B) (hmem : (σ.arrs r.mem).length<B)
    (hfit : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hval : ∀j<σ.vars r.e,rhs.evalB B (pointState σ r f j)=some (f j)) :
    Run B (storeLoop r rhs) σ (pointState σ r f (σ.vars r.e))
      ((rhs.size+12)*(σ.vars r.e+1)) := by
  let states:=pointState σ r f
  have hi (j : Nat) : (states j).vars r.i=j := by simp [states,pointState]
  have ho (j : Nat) : (states j).vars r.outBase=σ.vars r.outBase := by
    simp [states,pointState,hbase]
  have hn (j : Nat) : (states j).vars r.e=σ.vars r.e := by simp [states,pointState,hlim]
  have hstep : ∀j<σ.vars r.e,Run B (storeBody r rhs) (states j) (states (j+1)) (rhs.size+8) := by
    intro j hj
    have hjB:j<B:=by omega
    have hoB:σ.vars r.outBase<B:=by omega
    have haddr : (address r.outBase r.i).evalB B (states j)=some (σ.vars r.outBase+j) := by
      have hb' : (Expr.var r.outBase).evalB B (states j)=some (σ.vars r.outBase) := by
        simpa only [ho j] using evalB_var (σ:=states j) (x:=r.outBase) (by rw [ho]; exact hoB)
      have hi' : (Expr.var r.i).evalB B (states j)=some j := by
        simpa only [hi j] using evalB_var (σ:=states j) (x:=r.i) (by rw [hi]; exact hjB)
      exact evalB_bin (op:=Bop.add) hb' hi' (by change σ.vars r.outBase+j<B; omega)
    have hs:=Run.store (a:=r.mem) haddr (hval j hj)
      (by simp only [states,pointState]; simp [writeValues_length]; omega)
    let τ:=(states j).setArr r.mem (σ.vars r.outBase+j) (f j)
    have hτi:τ.vars r.i=j := by simpa [τ] using hi j
    have hinc : (Expr.add (.var r.i) (.lit 1)).evalB B τ=some (j+1) := by
      have hi' : (Expr.var r.i).evalB B τ=some j := by
        simpa only [hτi] using evalB_var (σ:=τ) (x:=r.i) (by rw [hτi]; exact hjB)
      exact evalB_bin (op:=Bop.add) hi' (evalB_lit (by omega)) (by change j+1<B; omega)
    have hr:=hs.seq (Run.assign (x:=r.i) hinc)
    apply (hr.congr (pointState_next σ r f j)).mono
    simp only [address,Expr.size]
    omega
  have hloop:=countedLoop_run r.i r.e (storeBody r rhs) states
    (fun j _=>hi j) (fun j _=>hn j) he hstep
  have hinit : Run B (.assign r.i (.lit 0)) σ (states 0) 2 := by
    simpa only [states,pointState_zero,Expr.size] using
      Run.assign (x:=r.i) (σ:=σ) (evalB_lit (by omega : 0<B))
  apply (hinit.seq hloop).mono
  nlinarith

/-- Horner reduction uses two preallocated e-cell scratch slices. -/
def shiftValue (v : Nat→Nat) (j : Nat) : Nat := if j=0 then 0 else v (j-1)

def hornerStep (p e : Nat) (modulus acc rhs : Nat→Nat) (a j : Nat) : Nat :=
  (shiftValue acc j+p-(acc (e-1)*modulus j)%p+a*rhs j)%p

def hornerCoeffs (p e : Nat) (modulus lhs rhs : Nat→Nat) : Nat→Nat→Nat
  | 0 => fun _=>0
  | t+1 => hornerStep p e modulus (hornerCoeffs p e modulus lhs rhs t) rhs (lhs (e-1-t))

def workNames (r : FieldNames) : FieldNames :=
  { r with mem:=r.scratch, outBase:=r.k, i:=r.j }

def finishNames (r : FieldNames) : FieldNames := {r with i:=r.j}

def initAccumulator (r : FieldNames) : Com :=
  .seq (.assign r.k (.lit 0)) (storeLoop (workNames r) (.lit 0))

/-- `1-(1-j)` is the literal natural-number indicator of `j>0`. -/
def shiftExpr (r : FieldNames) : Expr :=
  .mul (.get r.scratch (.sub (.var r.j) (.lit 1)))
    (.sub (.lit 1) (.sub (.lit 1) (.var r.j)))

theorem shiftExpr_evalB (r : FieldNames) {B p j : Nat} {σ : Env} (acc : Nat→Nat)
    (hj : (Expr.var r.j).evalB B σ=some j)
    (hread : (Expr.get r.scratch (.sub (.var r.j) (.lit 1))).evalB B σ=some (acc (j-1)))
    (hacc : acc (j-1)<p) (hpB : p<B) (hone : 1<B) :
    (shiftExpr r).evalB B σ=some (shiftValue acc j) := by
  have hone':(Expr.lit 1).evalB B σ=some 1:=evalB_lit hone
  have hsub : (Expr.sub (.lit 1) (.var r.j)).evalB B σ=some (1-j) :=
    evalB_bin (op:=Bop.sub) hone' hj (by change 1-j<B; omega)
  have hind : (Expr.sub (.lit 1) (.sub (.lit 1) (.var r.j))).evalB B σ=some (1-(1-j)) :=
    evalB_bin (op:=Bop.sub) hone' hsub (by change 1-(1-j)<B; omega)
  have hi : 1-(1-j)=if j=0 then 0 else 1 := by split_ifs <;> omega
  have hm : acc (j-1)*(1-(1-j))<B := by rw [hi]; split_ifs <;> simp only [mul_zero,mul_one] <;> omega
  have hh:=evalB_bin (op:=Bop.mul) hread hind hm
  simpa only [shiftExpr,shiftValue,hi,Bop.apply,mul_ite,mul_zero,mul_one] using hh

def hornerArithmetic (shift lead modulus a b p : Expr) : Expr :=
  modExpr (.add (.sub (.add shift p) (modExpr (.mul lead modulus) p)) (.mul a b)) p

def hornerExpr (r : FieldNames) (modArray : String) : Expr :=
  hornerArithmetic (shiftExpr r) (.var r.value) (.get modArray (address r.modBase r.j))
    (.get r.mem (.add (.var r.aBase) (.sub (.sub (.var r.e) (.lit 1)) (.var r.i))))
    (.get r.mem (address r.bBase r.j)) (.var r.p)

theorem hornerArithmetic_evalB {B p s l m a b : Nat} {σ : Env}
    {S L M A C P : Expr}
    (hS : S.evalB B σ=some s) (hL : L.evalB B σ=some l)
    (hM : M.evalB B σ=some m) (hA : A.evalB B σ=some a)
    (hC : C.evalB B σ=some b) (hP : P.evalB B σ=some p)
    (hs : s<p) (hl : l<p) (hm : m<p) (ha : a<p) (hb : b<p)
    (hword : (p+1)^2<B) :
    (hornerArithmetic S L M A C P).evalB B σ=some ((s+p-(l*m)%p+a*b)%p) := by
  have hlm : l*m ≤ p*p := Nat.mul_le_mul (by omega) (by omega)
  have hab : a*b ≤ p*p := Nat.mul_le_mul (by omega) (by omega)
  have hleft : s+p-(l*m)%p ≤ s+p := Nat.sub_le _ _
  have hprod : (Expr.mul L M).evalB B σ=some (l*m) :=
    evalB_bin (op:=Bop.mul) hL hM (by change l*m<B; nlinarith)
  have hmod:=modExpr_evalB hprod hP
  have hsum : (Expr.add S P).evalB B σ=some (s+p) :=
    evalB_bin (op:=Bop.add) hS hP (by change s+p<B; nlinarith)
  have hsub : (Expr.sub (.add S P) (modExpr (.mul L M) P)).evalB B σ=some (s+p-(l*m)%p) :=
    evalB_bin (op:=Bop.sub) hsum hmod (by change s+p-(l*m)%p<B; nlinarith)
  have hright : (Expr.mul A C).evalB B σ=some (a*b) :=
    evalB_bin (op:=Bop.mul) hA hC (by change a*b<B; nlinarith)
  exact modExpr_evalB (evalB_bin (op:=Bop.add) hsub hright (by change s+p-(l*m)%p+a*b<B; nlinarith)) hP

def sourceCoeff (σ : Env) (arr base : String) (j : Nat) : Nat :=
  (σ.arrs arr).getD (σ.vars base+j) 0

def stepValues (r : FieldNames) (modArray : String) (σ : Env) : Nat→Nat :=
  hornerStep (σ.vars r.p) (σ.vars r.e) (sourceCoeff σ modArray r.modBase)
    (fun j=>(σ.arrs r.scratch).getD j 0) (sourceCoeff σ r.mem r.bBase)
    (sourceCoeff σ r.mem r.aBase (σ.vars r.e-1-σ.vars r.i))

theorem hornerMap_run (r : FieldNames) (modArray : String) {B : Nat} (σ : Env)
    (hregs : ∀x∈[r.p,r.e,r.aBase,r.bBase,r.modBase,r.i,r.value,r.k],x≠r.j)
    (hk : σ.vars r.k=σ.vars r.e)
    (hlead : σ.vars r.value=(σ.arrs r.scratch).getD (σ.vars r.e-1) 0)
    (he0 : 0<σ.vars r.e) (hi : σ.vars r.i<σ.vars r.e)
    (hword : (σ.vars r.p+1)^2<B)
    (hmem : (σ.arrs r.mem).length<B) (hmod : (σ.arrs modArray).length<B)
    (hscr : (σ.arrs r.scratch).length<B)
    (hwork : 2*σ.vars r.e ≤ (σ.arrs r.scratch).length)
    (hfitA : σ.vars r.aBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hfitB : σ.vars r.bBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hfitM : σ.vars r.modBase+σ.vars r.e ≤ (σ.arrs modArray).length)
    (hsepA : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.aBase)
    (hsepB : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.bBase)
    (hsepM : modArray≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.modBase)
    (hcoeff : ∀j<σ.vars r.e,
      sourceCoeff σ r.mem r.aBase j<σ.vars r.p ∧
      sourceCoeff σ r.mem r.bBase j<σ.vars r.p ∧
      sourceCoeff σ modArray r.modBase j<σ.vars r.p ∧
      (σ.arrs r.scratch).getD j 0<σ.vars r.p) :
    Run B (storeLoop (workNames r) (hornerExpr r modArray)) σ
      (pointState σ (workNames r) (stepValues r modArray σ) (σ.vars r.e))
      (1000*(σ.vars r.e+1)) := by
  let f:=stepValues r modArray σ
  have he:σ.vars r.e<B:=by omega
  have hp:σ.vars r.p<B:=by nlinarith
  have hone:1<B:=by nlinarith
  have hh:=storeLoop_run (workNames r) (hornerExpr r modArray) σ f
    (hregs r.k (by simp)) (hregs r.e (by simp)) he hscr
    (by change σ.vars r.k+σ.vars r.e ≤ (σ.arrs r.scratch).length; omega) ?_
  · apply hh.mono
    norm_num [hornerExpr,hornerArithmetic,shiftExpr,address,modExpr,Expr.size,workNames]
  intro j hj
  change j<σ.vars r.e at hj
  let τ:=pointState σ (workNames r) f j
  have hv (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.modBase,r.i,r.value,r.k]) :
      τ.vars x=σ.vars x := by simp [τ,pointState,workNames,hregs x hx]
  have v (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.modBase,r.i,r.value,r.k])
      (hB : σ.vars x<B) : (Expr.var x).evalB B τ=some (σ.vars x) := by
    simpa only [hv x hx] using evalB_var (σ:=τ) (x:=x) (by rw [hv x hx]; exact hB)
  have hji:τ.vars r.j=j:=by simp [τ,pointState,workNames]
  have hjv : (Expr.var r.j).evalB B τ=some j := by
    simpa only [hji] using evalB_var (σ:=τ) (x:=r.j) (by rw [hji]; omega)
  have hload (arr base : String)
      (hx : base∈[r.p,r.e,r.aBase,r.bBase,r.modBase,r.i,r.value,r.k])
      (t : Nat) (tExpr : Expr) (ht : t<σ.vars r.e)
      (hte : tExpr.evalB B τ=some t)
      (hlen : (σ.arrs arr).length<B)
      (hfit : σ.vars base+σ.vars r.e ≤ (σ.arrs arr).length)
      (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars base)
      (hval : sourceCoeff σ arr base t<σ.vars r.p) :
      (Expr.get arr (.add (.var base) tExpr)).evalB B τ=some (sourceCoeff σ arr base t) := by
    have ha : (Expr.add (.var base) tExpr).evalB B τ=some (σ.vars base+t) :=
      evalB_bin (op:=Bop.add) (v base hx (by omega)) hte (by change σ.vars base+t<B; omega)
    apply pointState_get_evalB (workNames r) σ f arr _ ha (by omega) _ (hval.trans hp)
    change arr≠r.scratch ∨ σ.vars base+t<σ.vars r.k ∨ σ.vars r.k+j ≤ σ.vars base+t
    rcases hsep with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by omega))
  have hm:=hload modArray r.modBase (by simp) j (.var r.j) hj hjv hmod hfitM hsepM (hcoeff j hj).2.2.1
  have hb:=hload r.mem r.bBase (by simp) j (.var r.j) hj hjv hmem hfitB hsepB (hcoeff j hj).2.1
  have ht:σ.vars r.e-1-σ.vars r.i<σ.vars r.e:=by omega
  have htExpr : (Expr.sub (.sub (.var r.e) (.lit 1)) (.var r.i)).evalB B τ=
      some (σ.vars r.e-1-σ.vars r.i) :=
    evalB_bin (op:=Bop.sub)
      (evalB_bin (op:=Bop.sub) (v r.e (by simp) he) (evalB_lit hone)
        (by change σ.vars r.e-1<B; omega))
      (v r.i (by simp) (by omega)) (by change σ.vars r.e-1-σ.vars r.i<B; omega)
  have ha:=hload r.mem r.aBase (by simp) _ _ ht htExpr hmem hfitA hsepA (hcoeff _ ht).1
  have hpred : (Expr.sub (.var r.j) (.lit 1)).evalB B τ=some (j-1) :=
    evalB_bin (op:=Bop.sub) hjv (evalB_lit hone) (by change j-1<B; omega)
  have hacc:=pointState_get_evalB (workNames r) σ f r.scratch _ hpred
    (by omega) (Or.inr (Or.inl (by change j-1<σ.vars r.k; omega)))
    ((hcoeff (j-1) (by omega)).2.2.2.trans hp)
  have hshift:=shiftExpr_evalB r (fun t=>(σ.arrs r.scratch).getD t 0) hjv hacc
    (hcoeff (j-1) (by omega)).2.2.2 hp hone
  have hs : shiftValue (fun t=>(σ.arrs r.scratch).getD t 0) j<σ.vars r.p := by
    unfold shiftValue
    split_ifs
    · have hh:=(hcoeff 0 he0).1; omega
    · exact (hcoeff (j-1) (by omega)).2.2.2
  have hl : σ.vars r.value<σ.vars r.p := by rw [hlead]; exact (hcoeff _ (by omega)).2.2.2
  have hz:=hornerArithmetic_evalB hshift (v r.value (by simp) (hl.trans hp)) hm ha hb
    (v r.p (by simp) hp) hs hl (hcoeff j hj).2.2.1 (hcoeff _ ht).1 (hcoeff j hj).2.1 hword
  simpa only [hornerExpr,f,stepValues,hornerStep,hlead,τ,address] using hz

def hornerIteration (r : FieldNames) (modArray : String) : Com :=
  .seq (.assign r.value (.get r.scratch (.sub (.var r.e) (.lit 1)))) <|
  .seq (.assign r.k (.var r.e)) <|
  .seq (storeLoop (workNames r) (hornerExpr r modArray)) <|
  .seq (.assign r.k (.lit 0)) <|
  .seq (storeLoop (workNames r) (.get r.scratch (.add (.var r.e) (.var r.j)))) <|
    .assign r.i (.add (.var r.i) (.lit 1))

/-- Static IMP syntax; no evaluator or arithmetic callback occurs in the program. -/
def mulCore (r : FieldNames) (modArray : String) : Com :=
  .seq (initAccumulator r) <|
  .seq (.assign r.i (.lit 0)) <|
  .seq (.while (.lt (.var r.i) (.var r.e)) (hornerIteration r modArray)) <|
    storeLoop (finishNames r) (.get r.scratch (.var r.j))

def mulRoutine (r : FieldNames) : Com := mulCore r r.mem

theorem initAccumulator_run (r : FieldNames) {B : Nat} (σ : Env)
    (hscalar : (scalarNames r).Nodup)
    (he : σ.vars r.e<B) (hmem : (σ.arrs r.scratch).length<B)
    (hfit : σ.vars r.e ≤ (σ.arrs r.scratch).length) :
    Run B (initAccumulator r) σ
      (pointState (σ.setVar r.k 0) (workNames r) (fun _=>0) (σ.vars r.e))
      (100*(σ.vars r.e+1)) := by
  have hek:r.e≠r.k := by
    have hh:=hscalar
    simp only [scalarNames,List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at hh
    tauto
  have hkj:r.k≠r.j := by
    have hh:=hscalar
    simp only [scalarNames,List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at hh
    tauto
  have hej:r.e≠r.j := by
    have hh:=hscalar
    simp only [scalarNames,List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at hh
    tauto
  let ρ:=σ.setVar r.k 0
  have hρ:ρ.vars r.e=σ.vars r.e := by simp [ρ,hek]
  have hh:=storeLoop_run (workNames r) (.lit 0) ρ (fun _=>0)
    hkj hej (by simpa only [workNames,hρ] using he)
    (by simpa only [workNames,ρ,arrs_setVar] using hmem)
    (by simpa [workNames,ρ,hek] using hfit)
    (fun j _=>evalB_lit (by omega))
  rw [show (workNames r).e=r.e from rfl,hρ] at hh
  have hi:=Run.assign (x:=r.k) (σ:=σ) (evalB_lit (by omega : 0<B))
  apply (hi.seq hh).mono
  simp only [Expr.size]
  omega

theorem finishAccumulator_run (r : FieldNames) {B p : Nat} (σ : Env)
    (hoj : r.outBase≠r.j) (hej : r.e≠r.j)
    (he : σ.vars r.e<B) (hmem : (σ.arrs r.mem).length<B)
    (hfit : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (hsrc : σ.vars r.e ≤ (σ.arrs r.scratch).length)
    (hdisjoint : r.mem≠r.scratch ∨ σ.vars r.e ≤ σ.vars r.outBase)
    (hp : p<B) (hcoeff : ∀j<σ.vars r.e,(σ.arrs r.scratch).getD j 0<p) :
    Run B (storeLoop (finishNames r) (.get r.scratch (.var r.j))) σ
      (pointState σ (finishNames r) (fun j=>(σ.arrs r.scratch).getD j 0) (σ.vars r.e))
      (100*(σ.vars r.e+1)) := by
  let f:=fun j=>(σ.arrs r.scratch).getD j 0
  have hh:=storeLoop_run (finishNames r) (.get r.scratch (.var r.j)) σ f
    hoj hej he hmem hfit ?_
  · exact hh.mono (by simp only [Expr.size,finishNames]; omega)
  intro j hj
  change j<σ.vars r.e at hj
  let τ:=pointState σ (finishNames r) f j
  have hidx:τ.vars r.j=j := by simp [τ,pointState,finishNames]
  have hlen:(τ.arrs r.scratch).length=(σ.arrs r.scratch).length := by
    simp only [τ,pointState,finishNames]
    split_ifs with h
    · rw [h]
      exact writeValues_length _ _ _ _
    · rfl
  have hread:(τ.arrs r.scratch).getD j 0=(σ.arrs r.scratch).getD j 0 := by
    by_cases hm:r.scratch=r.mem
    · have hbase:σ.vars r.e ≤ σ.vars r.outBase := hdisjoint.resolve_left (by exact fun h=>h hm.symm)
      have hsrc':σ.vars r.e ≤ (σ.arrs r.mem).length := by simpa only [hm] using hsrc
      simpa [τ,pointState,finishNames,hm] using
        writeValues_outside (σ.arrs r.mem) (σ.vars r.outBase) j j f (by omega) (Or.inl (by omega))
    · simp [τ,pointState,finishNames,hm]
  have hjB:j<B:=by omega
  have hix : (Expr.var r.j).evalB B τ=some j := by
    simpa only [hidx] using evalB_var (σ:=τ) (x:=r.j) (by rw [hidx]; exact hjB)
  have hlookup:=getElem_some_getD (τ.arrs r.scratch) j (by rw [hlen]; omega)
  rw [hread] at hlookup
  exact evalB_get hix hlookup ((hcoeff j hj).trans hp)

def weighted {K : Type*} [Semiring K] (θ : K) (n : Nat) (v : Nat→K) : K :=
  ∑ j∈Finset.range n,v j*θ^j

theorem weighted_shift {K : Type*} [CommRing K] (θ : K) (v : Nat→K) {e : Nat}
    (he : 0<e) :
    weighted θ e (fun j=>if j=0 then 0 else v (j-1))=
      θ*weighted θ e v-v (e-1)*θ^e := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  unfold weighted
  rw [Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel,
    pow_zero,zero_mul,zero_add,Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  simp_rw [pow_succ,←mul_assoc]
  rw [←Finset.sum_mul]
  simp only [ite_true,Nat.succ_sub_one]
  ring

theorem hornerStep_cast {K : Type*} [Field K] (p e : Nat) [CharP K p]
    (modulus acc rhs : Nat→Nat) (a j : Nat) (hp : 0<p) :
    (hornerStep p e modulus acc rhs a j : K)=
      (if j=0 then 0 else (acc (j-1) : K))-
        (acc (e-1) : K)*(modulus j : K)+(a : K)*(rhs j : K) := by
  have hmod : (acc (e-1)*modulus j)%p ≤ shiftValue acc j+p := by
    have hh:=Nat.mod_lt (acc (e-1)*modulus j) hp
    omega
  rw [hornerStep,←CharP.cast_eq_mod K p,Nat.cast_add,Nat.cast_sub hmod,
    Nat.cast_add,←CharP.cast_eq_mod K p,Nat.cast_mul,Nat.cast_mul,CharP.cast_eq_zero K p,add_zero]
  simp [shiftValue]

theorem hornerStep_weighted {K : Type*} [Field K] (p e : Nat) [CharP K p]
    (θ : K) (modulus acc rhs : Nat→Nat) (a : Nat) (hp : 0<p) (he : 0<e)
    (hmod : θ^e+weighted θ e (fun j=>(modulus j : K))=0) :
    weighted θ e (fun j=>(hornerStep p e modulus acc rhs a j : K))=
      θ*weighted θ e (fun j=>(acc j : K))+
        (a : K)*weighted θ e (fun j=>(rhs j : K)) := by
  simp_rw [hornerStep_cast p e modulus acc rhs a _ hp]
  simp only [weighted,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  have hs:=weighted_shift θ (fun j=>(acc j : K)) he
  unfold weighted at hs hmod
  rw [hs]
  linear_combination -(acc (e-1) : K)*hmod

theorem hornerCoeffs_canonical {p e : Nat} (modulus lhs rhs : Nat→Nat) (hp : 0<p)
    (t j : Nat) : hornerCoeffs p e modulus lhs rhs t j<p := by
  cases t with
  | zero => exact hp
  | succ t => exact Nat.mod_lt _ hp

theorem weighted_cons {K : Type*} [CommSemiring K] (θ : K) (n : Nat) (v : Nat→K) :
    weighted θ (n+1) v=v 0+θ*weighted θ n (fun j=>v (j+1)) := by
  unfold weighted
  rw [Finset.sum_range_succ']
  simp only [pow_zero,mul_one]
  simp_rw [pow_succ,←mul_assoc]
  rw [←Finset.sum_mul]
  ring

theorem hornerCoeffs_weighted {K : Type*} [Field K] (p e : Nat) [CharP K p]
    (θ : K) (modulus lhs rhs : Nat→Nat) (hp : 0<p) (he : 0<e)
    (hmod : θ^e+weighted θ e (fun j=>(modulus j : K))=0) (t : Nat) (ht : t ≤ e) :
    weighted θ e (fun j=>(hornerCoeffs p e modulus lhs rhs t j : K))=
      weighted θ t (fun j=>(lhs (e-t+j) : K))*weighted θ e (fun j=>(rhs j : K)) := by
  induction t with
  | zero => simp [hornerCoeffs,weighted]
  | succ t ih =>
    change weighted θ e (fun j=>(hornerStep p e modulus
      (hornerCoeffs p e modulus lhs rhs t) rhs (lhs (e-1-t)) j : K))=_
    rw [hornerStep_weighted p e θ modulus _ rhs _ hp he hmod,ih (by omega),weighted_cons]
    have hn : e-1-t=e-(t+1) := by omega
    have hs : (fun j=>(lhs (e-t+j) : K))=(fun j=>(lhs (e-(t+1)+(j+1)) : K)) := by
      funext j
      have hidx:e-t+j=e-(t+1)+(j+1):=by omega
      rw [hidx]
    rw [hn,hs]
    simp only [Nat.add_zero]
    ring

theorem hornerCoeffs_mul {K : Type*} [Field K] (p e : Nat) [CharP K p]
    (θ : K) (modulus lhs rhs : Nat→Nat) (hp : 0<p) (he : 0<e)
    (hmod : θ^e+weighted θ e (fun j=>(modulus j : K))=0) :
    weighted θ e (fun j=>(hornerCoeffs p e modulus lhs rhs e j : K))=
      weighted θ e (fun j=>(lhs j : K))*weighted θ e (fun j=>(rhs j : K)) := by
  simpa only [Nat.sub_self,Nat.zero_add] using
    hornerCoeffs_weighted p e θ modulus lhs rhs hp he hmod e (le_refl e)

end Mathproof.Problem18IMPFieldMultiplication20261001
end

-- Module 701/1686: Mathproof.Meta.Problem18IMPFieldMultiplicationRun20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18IMPFieldMultiplicationRun20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001

def commitNames (r : FieldNames) : FieldNames :=
  {workNames r with aBase:=r.e, bBase:=r.e}

theorem commit_program (r : FieldNames) :
    storeLoop (workNames r) (.get r.scratch (.add (.var r.e) (.var r.j)))=
      pointRoutine (commitNames r) .copy := rfl

def iterLead (r : FieldNames) (σ : Env) : Env :=
  σ.setVar r.value ((σ.arrs r.scratch).getD (σ.vars r.e-1) 0)

def iterStart (r : FieldNames) (σ : Env) : Env :=
  (iterLead r σ).setVar r.k (σ.vars r.e)

def iterNext (r : FieldNames) (modArray : String) (σ : Env) : Env :=
  pointState (iterStart r σ) (workNames r)
    (stepValues r modArray (iterStart r σ)) (σ.vars r.e)

def iterCopyStart (r : FieldNames) (modArray : String) (σ : Env) : Env :=
  (iterNext r modArray σ).setVar r.k 0

def iterCopied (r : FieldNames) (modArray : String) (σ : Env) : Env :=
  pointState (iterCopyStart r modArray σ) (commitNames r)
    (resultValues (iterCopyStart r modArray σ) (commitNames r) .copy) (σ.vars r.e)

def iterEnd (r : FieldNames) (modArray : String) (σ : Env) : Env :=
  (iterCopied r modArray σ).setVar r.i (σ.vars r.i+1)

/-- The conditions are bounds and literal input coefficient properties only. -/
structure MulLayout (r : FieldNames) (modArray : String) (B : Nat) (σ : Env) : Prop where
  scalar_names : (scalarNames r).Nodup
  degree_pos : 0<σ.vars r.e
  arithmetic_word : (σ.vars r.p+1)^2<B
  memory_word : (σ.arrs r.mem).length<B
  modulus_word : (σ.arrs modArray).length<B
  scratch_word : (σ.arrs r.scratch).length<B
  scratch_fit : 2*σ.vars r.e ≤ (σ.arrs r.scratch).length
  first_fit : σ.vars r.aBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  second_fit : σ.vars r.bBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  modulus_fit : σ.vars r.modBase+σ.vars r.e ≤ (σ.arrs modArray).length
  first_separate : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.aBase
  second_separate : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.bBase
  modulus_separate : modArray≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.modBase
  coefficients : ∀j<σ.vars r.e,
    sourceCoeff σ r.mem r.aBase j<σ.vars r.p ∧
    sourceCoeff σ r.mem r.bBase j<σ.vars r.p ∧
    sourceCoeff σ modArray r.modBase j<σ.vars r.p ∧
    (σ.arrs r.scratch).getD j 0<σ.vars r.p

theorem MulLayout.setVar {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (x : String) (v : Nat)
    (hx : ∀y∈[r.p,r.e,r.aBase,r.bBase,r.modBase],y≠x) :
    MulLayout r modArray B (σ.setVar x v) := by
  have hp:r.p≠x:=hx r.p (by simp)
  have he:r.e≠x:=hx r.e (by simp)
  have ha:r.aBase≠x:=hx r.aBase (by simp)
  have hb:r.bBase≠x:=hx r.bBase (by simp)
  have hm:r.modBase≠x:=hx r.modBase (by simp)
  constructor
  · exact h.scalar_names
  · simpa [he] using h.degree_pos
  · simpa [hp] using h.arithmetic_word
  · exact h.memory_word
  · exact h.modulus_word
  · exact h.scratch_word
  · simpa [he] using h.scratch_fit
  · simpa [ha,he] using h.first_fit
  · simpa [hb,he] using h.second_fit
  · simpa [hm,he] using h.modulus_fit
  · simpa [ha,he] using h.first_separate
  · simpa [hb,he] using h.second_separate
  · simpa [hm,he] using h.modulus_separate
  · simpa [sourceCoeff,hp,he,ha,hb,hm] using h.coefficients

theorem iterStart_layout {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) : MulLayout r modArray B (iterStart r σ) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  apply MulLayout.setVar (x:=r.k)
  · apply MulLayout.setVar h (x:=r.value)
    intro y hy
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> tauto
  · intro y hy
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> tauto

theorem iterStart_vars (r : FieldNames) (σ : Env) (x : String)
    (hxv : x≠r.value) (hxk : x≠r.k) : (iterStart r σ).vars x=σ.vars x := by
  simp [iterStart,iterLead,hxv,hxk]

theorem iterStart_arrays (r : FieldNames) (σ : Env) (arr : String) :
    (iterStart r σ).arrs arr=σ.arrs arr := rfl

theorem iter_map_run {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (hi : σ.vars r.i<σ.vars r.e) :
    Run B (storeLoop (workNames r) (hornerExpr r modArray)) (iterStart r σ)
      (iterNext r modArray σ) (1000*(σ.vars r.e+1)) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hev:r.e≠r.value:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hiv:r.i≠r.value:=by tauto
  have hik:r.i≠r.k:=by tauto
  have hvk:r.value≠r.k:=Ne.symm (by tauto : r.k≠r.value)
  have heq:=iterStart_vars r σ r.e hev hek
  have hiq:=iterStart_vars r σ r.i hiv hik
  have hs:=iterStart_layout h
  have hregs : ∀x∈[r.p,r.e,r.aBase,r.bBase,r.modBase,r.i,r.value,r.k],x≠r.j := by
    intro x hx
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | tauto | exact Ne.symm (by tauto)
  have hk : (iterStart r σ).vars r.k=(iterStart r σ).vars r.e := by
    rw [heq]; simp [iterStart]
  have hv : (iterStart r σ).vars r.value=
      ((iterStart r σ).arrs r.scratch).getD ((iterStart r σ).vars r.e-1) 0 := by
    rw [heq]
    simp [iterStart,iterLead,hvk]
  have hr:=hornerMap_run r modArray (iterStart r σ) hregs hk hv hs.degree_pos
    (by rw [heq,hiq]; exact hi) hs.arithmetic_word hs.memory_word hs.modulus_word
    hs.scratch_word hs.scratch_fit hs.first_fit hs.second_fit hs.modulus_fit
    hs.first_separate hs.second_separate hs.modulus_separate hs.coefficients
  simpa only [iterNext,heq] using hr

theorem commit_run (r : FieldNames) {B : Nat} (σ : Env)
    (hregs : ∀x∈[r.p,r.e,r.k],x≠r.j)
    (hk : σ.vars r.k=0) (hp : 0<σ.vars r.p)
    (he : σ.vars r.e<B) (hword : (σ.vars r.p+1)^2<B)
    (hmem : (σ.arrs r.scratch).length<B)
    (hfit : 2*σ.vars r.e ≤ (σ.arrs r.scratch).length)
    (hcoeff : ∀j<σ.vars r.e,(σ.arrs r.scratch).getD (σ.vars r.e+j) 0<σ.vars r.p) :
    Run B (storeLoop (workNames r) (.get r.scratch (.add (.var r.e) (.var r.j)))) σ
      (pointState σ (commitNames r) (resultValues σ (commitNames r) .copy) (σ.vars r.e))
      (1000*(σ.vars r.e+1)) := by
  rw [commit_program]
  apply pointRoutine_run (commitNames r) .copy σ
  · intro x hx
    simp only [commitNames,workNames,List.mem_cons,List.mem_singleton] at hx
    exact hregs x (by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]; tauto)
  · exact hp
  · exact he
  · exact hword
  · exact hmem
  · change σ.vars r.e+σ.vars r.e ≤ (σ.arrs r.scratch).length
    omega
  · change σ.vars r.e+σ.vars r.e ≤ (σ.arrs r.scratch).length
    omega
  · change σ.vars r.k+σ.vars r.e ≤ (σ.arrs r.scratch).length
    omega
  · left; change σ.vars r.k+σ.vars r.e ≤ σ.vars r.e; omega
  · left; change σ.vars r.k+σ.vars r.e ≤ σ.vars r.e; omega
  · intro j hj
    exact ⟨hcoeff j hj,hcoeff j hj⟩

theorem iterCopyStart_vars (r : FieldNames) (modArray : String) (σ : Env) (x : String)
    (hxv : x≠r.value) (hxk : x≠r.k) (hxj : x≠r.j) :
    (iterCopyStart r modArray σ).vars x=σ.vars x := by
  simp [iterCopyStart,iterNext,pointState,workNames,iterStart,iterLead,hxv,hxk,hxj]

theorem iterCopyStart_length (r : FieldNames) (modArray : String) (σ : Env) :
    ((iterCopyStart r modArray σ).arrs r.scratch).length=(σ.arrs r.scratch).length := by
  simp [iterCopyStart,iterNext,pointState,workNames,writeValues_length,iterStart,iterLead]

theorem iterNext_second (r : FieldNames) (modArray : String) (σ : Env)
    (hfit : 2*σ.vars r.e ≤ (σ.arrs r.scratch).length) {j : Nat} (hj : j<σ.vars r.e) :
    ((iterNext r modArray σ).arrs r.scratch).getD (σ.vars r.e+j) 0=
      stepValues r modArray (iterStart r σ) j := by
  have hh:=writeValues_inside (σ.arrs r.scratch) (σ.vars r.e) (σ.vars r.e) j
    (stepValues r modArray (iterStart r σ)) (by omega) hj
  simpa [iterNext,pointState,workNames,iterStart,iterLead] using hh

theorem iter_commit_run {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) :
    Run B (storeLoop (workNames r) (.get r.scratch (.add (.var r.e) (.var r.j))))
      (iterCopyStart r modArray σ) (iterCopied r modArray σ) (1000*(σ.vars r.e+1)) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hpv:r.p≠r.value:=by tauto
  have hpk:r.p≠r.k:=by tauto
  have hpj:r.p≠r.j:=by tauto
  have hev:r.e≠r.value:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have hkj:r.k≠r.j:=Ne.symm (by tauto : r.j≠r.k)
  have hpq:=iterCopyStart_vars r modArray σ r.p hpv hpk hpj
  have heq:=iterCopyStart_vars r modArray σ r.e hev hek hej
  have hk:(iterCopyStart r modArray σ).vars r.k=0:=by simp [iterCopyStart]
  have hp0:0<σ.vars r.p:=by have h0:=(h.coefficients 0 h.degree_pos).1; omega
  have hps:(iterStart r σ).vars r.p=σ.vars r.p:=iterStart_vars r σ r.p hpv hpk
  have hc : ∀j<(iterCopyStart r modArray σ).vars r.e,
      ((iterCopyStart r modArray σ).arrs r.scratch).getD
        ((iterCopyStart r modArray σ).vars r.e+j) 0<(iterCopyStart r modArray σ).vars r.p := by
    intro j hj
    rw [heq,hpq]
    change ((iterNext r modArray σ).arrs r.scratch).getD (σ.vars r.e+j) 0<σ.vars r.p
    rw [iterNext_second r modArray σ h.scratch_fit (by simpa only [heq] using hj)]
    change (_ % (iterStart r σ).vars r.p)<σ.vars r.p
    rw [hps]
    exact Nat.mod_lt _ hp0
  have hr:=commit_run (B:=B) r (iterCopyStart r modArray σ)
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl; exact hpj; exact hej; exact hkj)
    hk (by rw [hpq]; exact hp0)
    (by rw [heq]; have hs:=h.scratch_fit; have hw:=h.scratch_word; omega)
    (by rw [hpq]; exact h.arithmetic_word)
    (by rw [iterCopyStart_length]; exact h.scratch_word)
    (by rw [iterCopyStart_length,heq]; exact h.scratch_fit) hc
  simpa only [iterCopied,heq] using hr

theorem iterCopied_vars (r : FieldNames) (modArray : String) (σ : Env) (x : String)
    (hxv : x≠r.value) (hxk : x≠r.k) (hxj : x≠r.j) :
    (iterCopied r modArray σ).vars x=σ.vars x := by
  simpa [iterCopied,pointState,commitNames,workNames,hxj] using
    iterCopyStart_vars r modArray σ x hxv hxk hxj

theorem hornerIteration_run {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (hi : σ.vars r.i<σ.vars r.e) :
    Run B (hornerIteration r modArray) σ (iterEnd r modArray σ) (3000*(σ.vars r.e+1)) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hev:r.e≠r.value:=by tauto
  have hiv:r.i≠r.value:=by tauto
  have hik:r.i≠r.k:=by tauto
  have hij:r.i≠r.j:=by tauto
  have he:σ.vars r.e<B:=by have hs:=h.scratch_fit; have hw:=h.scratch_word; omega
  have hp:σ.vars r.p<B:=by have hw:=h.arithmetic_word; nlinarith
  have hone:1<B:=by have hw:=h.arithmetic_word; nlinarith
  have heval : (Expr.var r.e).evalB B σ=some (σ.vars r.e) := evalB_var he
  have hidx : (Expr.sub (.var r.e) (.lit 1)).evalB B σ=some (σ.vars r.e-1) :=
    evalB_bin (op:=Bop.sub) heval (evalB_lit hone) (by change σ.vars r.e-1<B; omega)
  have hl:=getElem_some_getD (σ.arrs r.scratch) (σ.vars r.e-1)
    (by have hs:=h.scratch_fit; have he0:=h.degree_pos; omega)
  have hc : (σ.arrs r.scratch).getD (σ.vars r.e-1) 0<B :=
    ((h.coefficients _ (by have he0:=h.degree_pos; omega)).2.2.2).trans hp
  have hlead:=Run.assign (x:=r.value) (evalB_get hidx hl hc)
  have hle:(iterLead r σ).vars r.e=σ.vars r.e:=by simp [iterLead,hev]
  have hset : (Expr.var r.e).evalB B (iterLead r σ)=some (σ.vars r.e) := by
    simpa only [hle] using evalB_var (σ:=iterLead r σ) (x:=r.e) (by rw [hle]; exact he)
  have hk:=Run.assign (x:=r.k) hset
  have hmap:=iter_map_run h hi
  have hzero:=Run.assign (σ:=iterNext r modArray σ) (x:=r.k) (evalB_lit (by omega : 0<B))
  have hcopy:=iter_commit_run h
  have hci:=iterCopied_vars r modArray σ r.i hiv hik hij
  have hcount : (Expr.var r.i).evalB B (iterCopied r modArray σ)=some (σ.vars r.i) := by
    simpa only [hci] using evalB_var (σ:=iterCopied r modArray σ) (x:=r.i) (by rw [hci]; omega)
  have hinc:=Run.assign (x:=r.i)
    (evalB_bin (op:=Bop.add) hcount (evalB_lit hone) (by change σ.vars r.i+1<B; omega))
  have hr:=hlead.seq (hk.seq (hmap.seq (hzero.seq (hcopy.seq hinc))))
  apply hr.mono
  simp only [Expr.size]
  omega

theorem iterEnd_lengths (r : FieldNames) (modArray : String) (σ : Env) (arr : String) :
    ((iterEnd r modArray σ).arrs arr).length=(σ.arrs arr).length := by
  simp [iterEnd,iterCopied,iterCopyStart,iterNext,pointState_array_length,iterStart_arrays]

theorem iterEnd_read_preserved (r : FieldNames) (modArray : String) (σ : Env)
    (arr : String) (j : Nat) (hj : j<(σ.arrs arr).length)
    (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ j) :
    ((iterEnd r modArray σ).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
  have hfirst : ((iterNext r modArray σ).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
    apply pointState_read_preserved (workNames r) (iterStart r σ)
    · exact hj
    · change arr≠r.scratch ∨ j<(iterStart r σ).vars r.k ∨
        (iterStart r σ).vars r.k+σ.vars r.e ≤ j
      rcases hsep with h | h
      · exact Or.inl h
      · right; right
        simp only [iterStart,vars_setVar,if_pos rfl,ite_true]
        omega
  have hlen : ((iterCopyStart r modArray σ).arrs arr).length=(σ.arrs arr).length := by
    simp [iterCopyStart,iterNext,pointState_array_length,iterStart_arrays]
  have hsecond : ((iterCopied r modArray σ).arrs arr).getD j 0=
      ((iterCopyStart r modArray σ).arrs arr).getD j 0 := by
    apply pointState_read_preserved (commitNames r) (iterCopyStart r modArray σ)
    · rw [hlen]; exact hj
    · change arr≠r.scratch ∨ j<(iterCopyStart r modArray σ).vars r.k ∨
        (iterCopyStart r modArray σ).vars r.k+σ.vars r.e ≤ j
      rcases hsep with h | h
      · exact Or.inl h
      · right; right
        simp only [iterCopyStart,vars_setVar,if_pos rfl,ite_true]
        omega
  exact hsecond.trans hfirst

theorem iterEnd_vars (r : FieldNames) (modArray : String) (σ : Env) (x : String)
    (hxi : x≠r.i) (hxv : x≠r.value) (hxk : x≠r.k) (hxj : x≠r.j) :
    (iterEnd r modArray σ).vars x=σ.vars x := by
  simpa [iterEnd,hxi] using iterCopied_vars r modArray σ x hxv hxk hxj

theorem iterEnd_counter (r : FieldNames) (modArray : String) (σ : Env) :
    (iterEnd r modArray σ).vars r.i=σ.vars r.i+1 := by simp [iterEnd]

theorem iterEnd_first {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) {j : Nat} (hj : j<σ.vars r.e) :
    ((iterEnd r modArray σ).arrs r.scratch).getD j 0=
      stepValues r modArray (iterStart r σ) j := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hev:r.e≠r.value:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have heq:=iterCopyStart_vars r modArray σ r.e hev hek hej
  have hk:(iterCopyStart r modArray σ).vars r.k=0:=by simp [iterCopyStart]
  have hlen:=iterCopyStart_length r modArray σ
  have hr:=writeValues_inside ((iterCopyStart r modArray σ).arrs r.scratch) 0
    (σ.vars r.e) j (resultValues (iterCopyStart r modArray σ) (commitNames r) .copy)
    (by rw [hlen]; have hs:=h.scratch_fit; omega) hj
  have hout : ((iterEnd r modArray σ).arrs r.scratch).getD j 0=
      resultValues (iterCopyStart r modArray σ) (commitNames r) .copy j := by
    simpa [iterEnd,iterCopied,pointState,commitNames,workNames,hk] using hr
  rw [hout]
  change ((iterCopyStart r modArray σ).arrs r.scratch).getD
    ((iterCopyStart r modArray σ).vars r.e+j) 0=_
  rw [heq]
  exact iterNext_second r modArray σ h.scratch_fit hj

theorem stepValues_iterStart {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) :
    stepValues r modArray (iterStart r σ)=stepValues r modArray σ := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  funext j
  simp_all [stepValues,hornerStep,sourceCoeff,iterStart,iterLead]

theorem iterEnd_layout {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) : MulLayout r modArray B (iterEnd r modArray σ) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hv (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.modBase]) :
      (iterEnd r modArray σ).vars x=σ.vars x := by
    apply iterEnd_vars
    all_goals simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto
  have hpq:=hv r.p (by simp)
  have heq:=hv r.e (by simp)
  have haq:=hv r.aBase (by simp)
  have hbq:=hv r.bBase (by simp)
  have hmq:=hv r.modBase (by simp)
  have hget (arr base : String) (hx : base∈[r.p,r.e,r.aBase,r.bBase,r.modBase])
      (hfit : σ.vars base+σ.vars r.e ≤ (σ.arrs arr).length)
      (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars base) (j : Nat) (hj : j<σ.vars r.e) :
      sourceCoeff (iterEnd r modArray σ) arr base j=sourceCoeff σ arr base j := by
    unfold sourceCoeff
    rw [hv base hx]
    apply iterEnd_read_preserved
    · omega
    · rcases hsep with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  constructor
  · exact h.scalar_names
  · rw [heq]; exact h.degree_pos
  · rw [hpq]; exact h.arithmetic_word
  · rw [iterEnd_lengths]; exact h.memory_word
  · rw [iterEnd_lengths]; exact h.modulus_word
  · rw [iterEnd_lengths]; exact h.scratch_word
  · rw [heq,iterEnd_lengths]; exact h.scratch_fit
  · rw [haq,heq,iterEnd_lengths]; exact h.first_fit
  · rw [hbq,heq,iterEnd_lengths]; exact h.second_fit
  · rw [hmq,heq,iterEnd_lengths]; exact h.modulus_fit
  · rw [haq,heq]; exact h.first_separate
  · rw [hbq,heq]; exact h.second_separate
  · rw [hmq,heq]; exact h.modulus_separate
  · intro j hj
    rw [heq] at hj
    rw [hpq,hget r.mem r.aBase (by simp) h.first_fit h.first_separate j hj,
      hget r.mem r.bBase (by simp) h.second_fit h.second_separate j hj,
      hget modArray r.modBase (by simp) h.modulus_fit h.modulus_separate j hj,
      iterEnd_first h hj,stepValues_iterStart h]
    refine ⟨(h.coefficients j hj).1,(h.coefficients j hj).2.1,(h.coefficients j hj).2.2.1,?_⟩
    have hp:0<σ.vars r.p:=by have hh:=(h.coefficients 0 h.degree_pos).1; omega
    exact Nat.mod_lt _ hp

end Mathproof.Problem18IMPFieldMultiplicationRun20261001
end

-- Module 702/1686: Mathproof.Meta.Problem18IMPFieldMultiplicationLoop20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18IMPFieldMultiplicationLoop20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldMultiplicationRun20261001

def loopState (r : FieldNames) (modArray : String) (σ : Env) : Nat→Env
  | 0=>σ
  | t+1=>iterEnd r modArray (loopState r modArray σ t)

theorem loopState_layout {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (t : Nat) : MulLayout r modArray B (loopState r modArray σ t) := by
  induction t with
  | zero=>exact h
  | succ t ih=>exact iterEnd_layout ih

theorem loopState_vars (r : FieldNames) (modArray : String) (σ : Env) (x : String)
    (hxi : x≠r.i) (hxv : x≠r.value) (hxk : x≠r.k) (hxj : x≠r.j) (t : Nat) :
    (loopState r modArray σ t).vars x=σ.vars x := by
  induction t with
  | zero=>rfl
  | succ t ih=>exact (iterEnd_vars r modArray _ x hxi hxv hxk hxj).trans ih

theorem loopState_counter (r : FieldNames) (modArray : String) (σ : Env) (t : Nat) :
    (loopState r modArray σ t).vars r.i=σ.vars r.i+t := by
  induction t with
  | zero=>simp [loopState]
  | succ t ih=>rw [loopState,iterEnd_counter,ih]; omega

theorem loopState_lengths (r : FieldNames) (modArray : String) (σ : Env) (arr : String) (t : Nat) :
    ((loopState r modArray σ t).arrs arr).length=(σ.arrs arr).length := by
  induction t with
  | zero=>rfl
  | succ t ih=>exact (iterEnd_lengths r modArray _ arr).trans ih

theorem hornerLoop_run {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (hzero : σ.vars r.i=0) :
    Run B (.while (.lt (.var r.i) (.var r.e)) (hornerIteration r modArray)) σ
      (loopState r modArray σ (σ.vars r.e))
      ((3000*(σ.vars r.e+1)+4)*σ.vars r.e+4) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hei:r.e≠r.i:=by tauto
  have hev:r.e≠r.value:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have heq (t : Nat): (loopState r modArray σ t).vars r.e=σ.vars r.e :=
    loopState_vars r modArray σ r.e hei hev hek hej t
  have hiq (t : Nat): (loopState r modArray σ t).vars r.i=t := by
    simpa only [hzero,Nat.zero_add] using loopState_counter r modArray σ t
  have he:σ.vars r.e<B:=by have hs:=h.scratch_fit; have hw:=h.scratch_word; omega
  exact countedLoop_run r.i r.e (hornerIteration r modArray) (loopState r modArray σ)
    (fun t _=>hiq t) (fun t _=>heq t) he (by
      intro t ht
      have hr:=hornerIteration_run (loopState_layout h t) (by rw [hiq,heq]; exact ht)
      simpa only [loopState,heq] using hr)

theorem loopState_read_preserved {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (arr : String) (j : Nat)
    (hj : j<(σ.arrs arr).length) (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ j) (t : Nat) :
    ((loopState r modArray σ t).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hei:r.e≠r.i:=by tauto
  have hev:r.e≠r.value:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have heq (t : Nat): (loopState r modArray σ t).vars r.e=σ.vars r.e :=
    loopState_vars r modArray σ r.e hei hev hek hej t
  induction t with
  | zero=>rfl
  | succ t ih=>
    have hr:=iterEnd_read_preserved r modArray (loopState r modArray σ t) arr j
      (by rw [loopState_lengths]; exact hj) (by rw [heq]; exact hsep)
    exact hr.trans ih

theorem loopState_sourceCoeff {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (arr base : String)
    (hx : base∈[r.p,r.e,r.aBase,r.bBase,r.modBase])
    (hfit : σ.vars base+σ.vars r.e ≤ (σ.arrs arr).length)
    (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars base)
    (t j : Nat) (hj : j<σ.vars r.e) :
    sourceCoeff (loopState r modArray σ t) arr base j=sourceCoeff σ arr base j := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hv : (loopState r modArray σ t).vars base=σ.vars base := by
    apply loopState_vars
    all_goals simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto
  unfold sourceCoeff
  rw [hv]
  apply loopState_read_preserved h
  · omega
  · rcases hsep with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

theorem loopState_first {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulLayout r modArray B σ) (hi0 : σ.vars r.i=0)
    (hz : ∀j<σ.vars r.e,(σ.arrs r.scratch).getD j 0=0)
    (t j : Nat) (hj : j<σ.vars r.e) :
    ((loopState r modArray σ t).arrs r.scratch).getD j 0=
      hornerCoeffs (σ.vars r.p) (σ.vars r.e) (sourceCoeff σ modArray r.modBase)
        (sourceCoeff σ r.mem r.aBase) (sourceCoeff σ r.mem r.bBase) t j := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hv (x : String) (hx : x∈[r.p,r.e]) (t : Nat) :
      (loopState r modArray σ t).vars x=σ.vars x := by
    apply loopState_vars
    all_goals simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl|rfl <;> tauto
  have heq:=hv r.e (by simp)
  have hpq:=hv r.p (by simp)
  have hiq (t : Nat) : (loopState r modArray σ t).vars r.i=t := by
    simpa only [hi0,Nat.zero_add] using loopState_counter r modArray σ t
  induction t generalizing j with
  | zero=>exact hz j hj
  | succ t ih=>
    rw [loopState,iterEnd_first (loopState_layout h t) (by rw [heq]; exact hj),
      stepValues_iterStart (loopState_layout h t)]
    dsimp only [stepValues,hornerCoeffs,hornerStep]
    rw [hpq,heq,hiq]
    rw [loopState_sourceCoeff h modArray r.modBase (by simp) h.modulus_fit h.modulus_separate t j hj,
      loopState_sourceCoeff h r.mem r.bBase (by simp) h.second_fit h.second_separate t j hj,
      loopState_sourceCoeff h r.mem r.aBase (by simp) h.first_fit h.first_separate t _
        (by have he0:=h.degree_pos; omega),
      ih (σ.vars r.e-1) (by have he0:=h.degree_pos; omega)]
    unfold shiftValue
    split_ifs
    · rfl
    · try dsimp only []
      rw [ih (j-1) (by omega)]

/-- Valid operand/modulus slices and preallocated workspace; scratch contents are arbitrary. -/
structure MulInput (r : FieldNames) (modArray : String) (B : Nat) (σ : Env) : Prop where
  scalar_names : (scalarNames r).Nodup
  degree_pos : 0<σ.vars r.e
  arithmetic_word : (σ.vars r.p+1)^2<B
  memory_word : (σ.arrs r.mem).length<B
  modulus_word : (σ.arrs modArray).length<B
  scratch_word : (σ.arrs r.scratch).length<B
  scratch_fit : 2*σ.vars r.e ≤ (σ.arrs r.scratch).length
  first_fit : σ.vars r.aBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  second_fit : σ.vars r.bBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  modulus_fit : σ.vars r.modBase+σ.vars r.e ≤ (σ.arrs modArray).length
  output_fit : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  first_separate : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.aBase
  second_separate : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.bBase
  modulus_separate : modArray≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.modBase
  output_separate : r.mem≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars r.outBase
  coefficients : ∀j<σ.vars r.e,
    sourceCoeff σ r.mem r.aBase j<σ.vars r.p ∧
    sourceCoeff σ r.mem r.bBase j<σ.vars r.p ∧
    sourceCoeff σ modArray r.modBase j<σ.vars r.p

def initialized (r : FieldNames) (σ : Env) : Env :=
  (pointState (σ.setVar r.k 0) (workNames r) (fun _=>0) (σ.vars r.e)).setVar r.i 0

theorem initialized_vars (r : FieldNames) (σ : Env) (x : String)
    (hxi : x≠r.i) (hxk : x≠r.k) (hxj : x≠r.j) :
    (initialized r σ).vars x=σ.vars x := by
  simp [initialized,pointState,workNames,hxi,hxk,hxj]

theorem initialized_counter (r : FieldNames) (σ : Env) : (initialized r σ).vars r.i=0 := by
  simp [initialized]

theorem initialized_lengths (r : FieldNames) (σ : Env) (arr : String) :
    ((initialized r σ).arrs arr).length=(σ.arrs arr).length := by
  simp [initialized,pointState_array_length]

theorem initialized_read_preserved (r : FieldNames) (σ : Env) (arr : String) (j : Nat)
    (hj : j<(σ.arrs arr).length) (hsep : arr≠r.scratch ∨ σ.vars r.e ≤ j) :
    ((initialized r σ).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
  apply pointState_read_preserved (workNames r) (σ.setVar r.k 0)
  · exact hj
  · change arr≠r.scratch ∨ j<(σ.setVar r.k 0).vars r.k ∨
      (σ.setVar r.k 0).vars r.k+σ.vars r.e ≤ j
    rcases hsep with h | h
    · exact Or.inl h
    · right; right; simpa using h

theorem initialized_zero (r : FieldNames) (σ : Env)
    (hfit : σ.vars r.e ≤ (σ.arrs r.scratch).length) {j : Nat} (hj : j<σ.vars r.e) :
    ((initialized r σ).arrs r.scratch).getD j 0=0 := by
  have hh:=writeValues_inside (σ.arrs r.scratch) 0 (σ.vars r.e) j (fun _=>0) (by omega) hj
  simpa [initialized,pointState,workNames] using hh

theorem initialize_run {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) :
    Run B (.seq (initAccumulator r) (.assign r.i (.lit 0))) σ (initialized r σ)
      (102*(σ.vars r.e+1)) := by
  have he:σ.vars r.e<B:=by have hs:=h.scratch_fit; have hw:=h.scratch_word; omega
  have hr:=initAccumulator_run r σ h.scalar_names he h.scratch_word
    (by have hs:=h.scratch_fit; omega)
  have hz:=Run.assign (σ:=pointState (σ.setVar r.k 0) (workNames r) (fun _=>0) (σ.vars r.e))
    (x:=r.i) (evalB_lit (by omega : 0<B))
  exact (hr.seq hz).mono (by simp only [Expr.size]; omega)

theorem initialized_layout {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) : MulLayout r modArray B (initialized r σ) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hv (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.modBase]) :
      (initialized r σ).vars x=σ.vars x := by
    apply initialized_vars
    all_goals simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto
  have hpq:=hv r.p (by simp)
  have heq:=hv r.e (by simp)
  have haq:=hv r.aBase (by simp)
  have hbq:=hv r.bBase (by simp)
  have hmq:=hv r.modBase (by simp)
  have hget (arr base : String) (hx : base∈[r.p,r.e,r.aBase,r.bBase,r.modBase])
      (hfit : σ.vars base+σ.vars r.e ≤ (σ.arrs arr).length)
      (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars base) (j : Nat) (hj : j<σ.vars r.e) :
      sourceCoeff (initialized r σ) arr base j=sourceCoeff σ arr base j := by
    unfold sourceCoeff
    rw [hv base hx]
    apply initialized_read_preserved
    · omega
    · rcases hsep with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  constructor
  · exact h.scalar_names
  · rw [heq]; exact h.degree_pos
  · rw [hpq]; exact h.arithmetic_word
  · rw [initialized_lengths]; exact h.memory_word
  · rw [initialized_lengths]; exact h.modulus_word
  · rw [initialized_lengths]; exact h.scratch_word
  · rw [heq,initialized_lengths]; exact h.scratch_fit
  · rw [haq,heq,initialized_lengths]; exact h.first_fit
  · rw [hbq,heq,initialized_lengths]; exact h.second_fit
  · rw [hmq,heq,initialized_lengths]; exact h.modulus_fit
  · rw [haq,heq]; exact h.first_separate
  · rw [hbq,heq]; exact h.second_separate
  · rw [hmq,heq]; exact h.modulus_separate
  · intro j hj
    rw [heq] at hj
    rw [hpq,hget r.mem r.aBase (by simp) h.first_fit h.first_separate j hj,
      hget r.mem r.bBase (by simp) h.second_fit h.second_separate j hj,
      hget modArray r.modBase (by simp) h.modulus_fit h.modulus_separate j hj,
      initialized_zero r σ (by have hs:=h.scratch_fit; omega) hj]
    refine ⟨(h.coefficients j hj).1,(h.coefficients j hj).2.1,(h.coefficients j hj).2.2,?_⟩
    have h0:=(h.coefficients 0 h.degree_pos).1
    omega

def processed (r : FieldNames) (modArray : String) (σ : Env) : Env :=
  loopState r modArray (initialized r σ) (σ.vars r.e)

def completed (r : FieldNames) (modArray : String) (σ : Env) : Env :=
  pointState (processed r modArray σ) (finishNames r)
    (fun j=>((processed r modArray σ).arrs r.scratch).getD j 0) (σ.vars r.e)

theorem processed_vars (r : FieldNames) (modArray : String) (σ : Env) (x : String)
    (hxi : x≠r.i) (hxv : x≠r.value) (hxk : x≠r.k) (hxj : x≠r.j) :
    (processed r modArray σ).vars x=σ.vars x :=
  (loopState_vars r modArray (initialized r σ) x hxi hxv hxk hxj _).trans
    (initialized_vars r σ x hxi hxk hxj)

theorem processed_lengths (r : FieldNames) (modArray : String) (σ : Env) (arr : String) :
    ((processed r modArray σ).arrs arr).length=(σ.arrs arr).length :=
  (loopState_lengths r modArray (initialized r σ) arr _).trans (initialized_lengths r σ arr)

theorem processed_layout {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) : MulLayout r modArray B (processed r modArray σ) :=
  loopState_layout (initialized_layout h) _

/-- Complete concrete multiplication execution, including initialization, all Horner
iterations, and the final output copy. The output coefficients are defined by the actual states. -/
theorem mulCore_run {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) :
    Run B (mulCore r modArray) σ (completed r modArray σ) (10000*(σ.vars r.e+1)^2) := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hei:r.e≠r.i:=by tauto
  have hev:r.e≠r.value:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have hoi:r.outBase≠r.i:=by tauto
  have hov:r.outBase≠r.value:=by tauto
  have hok:r.outBase≠r.k:=by tauto
  have hoj:r.outBase≠r.j:=by tauto
  have hpi:r.p≠r.i:=by tauto
  have hpv:r.p≠r.value:=by tauto
  have hpk:r.p≠r.k:=by tauto
  have hpj:r.p≠r.j:=by tauto
  have hie:=initialized_vars r σ r.e hei hek hej
  have heq:=processed_vars r modArray σ r.e hei hev hek hej
  have hoq:=processed_vars r modArray σ r.outBase hoi hov hok hoj
  have hpq:=processed_vars r modArray σ r.p hpi hpv hpk hpj
  have hl:=processed_layout h
  have hp:σ.vars r.p<B:=by have hw:=h.arithmetic_word; nlinarith
  have hi:=initialize_run h
  have hlo : Run B (.while (.lt (.var r.i) (.var r.e)) (hornerIteration r modArray))
      (initialized r σ) (processed r modArray σ)
      ((3000*(σ.vars r.e+1)+4)*σ.vars r.e+4) := by
    simpa only [processed,hie] using hornerLoop_run (initialized_layout h) (initialized_counter r σ)
  have hf : Run B (storeLoop (finishNames r) (.get r.scratch (.var r.j)))
      (processed r modArray σ) (completed r modArray σ) (100*(σ.vars r.e+1)) := by
    have hrun:=finishAccumulator_run r (processed r modArray σ) hoj hej
      (by rw [heq]; have hs:=h.scratch_fit; have hw:=h.scratch_word; omega)
      (by rw [processed_lengths]; exact h.memory_word)
      (by rw [hoq,heq,processed_lengths]; exact h.output_fit)
      (by rw [heq,processed_lengths]; have hs:=h.scratch_fit; omega)
      (by rw [heq,hoq]; rcases h.output_separate with hh|hh
          · exact Or.inl hh
          · exact Or.inr (by omega)) hp
      (by intro j hj; simpa only [hpq] using (hl.coefficients j hj).2.2.2)
    simpa only [completed,heq] using hrun
  obtain ⟨a,ha,hia⟩:=hi
  obtain ⟨b,hb,hib⟩:=hlo
  obtain ⟨c,hc,hic⟩:=hf
  cases hia with
  | seq hinit hzero=>
    refine ⟨_,?_,BigStepB.seq hinit (BigStepB.seq hzero (BigStepB.seq hib hic))⟩
    nlinarith

theorem hornerCoeffs_congr {p e : Nat} (he : 0<e)
    {m a b m' a' b' : Nat→Nat}
    (hm : ∀j<e,m j=m' j) (ha : ∀j<e,a j=a' j) (hb : ∀j<e,b j=b' j)
    (t j : Nat) (hj : j<e) :
    hornerCoeffs p e m a b t j=hornerCoeffs p e m' a' b' t j := by
  induction t generalizing j with
  | zero=>rfl
  | succ t ih=>
    simp only [hornerCoeffs,hornerStep]
    rw [hm j hj,hb j hj,ha (e-1-t) (by omega),ih (e-1) (by omega)]
    unfold shiftValue
    split_ifs
    · rfl
    · try dsimp only []
      rw [ih (j-1) (by omega)]

def productCoeffs (r : FieldNames) (modArray : String) (σ : Env) : Nat→Nat :=
  hornerCoeffs (σ.vars r.p) (σ.vars r.e) (sourceCoeff σ modArray r.modBase)
    (sourceCoeff σ r.mem r.aBase) (sourceCoeff σ r.mem r.bBase) (σ.vars r.e)

theorem processed_first {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) {j : Nat} (hj : j<σ.vars r.e) :
    ((processed r modArray σ).arrs r.scratch).getD j 0=productCoeffs r modArray σ j := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hv (x : String) (hx : x∈[r.p,r.e,r.aBase,r.bBase,r.modBase]) :
      (initialized r σ).vars x=σ.vars x := by
    apply initialized_vars
    all_goals simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto
  have hpq:=hv r.p (by simp)
  have heq:=hv r.e (by simp)
  have hget (arr base : String) (hx : base∈[r.p,r.e,r.aBase,r.bBase,r.modBase])
      (hfit : σ.vars base+σ.vars r.e ≤ (σ.arrs arr).length)
      (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ σ.vars base) (i : Nat) (hi : i<σ.vars r.e) :
      sourceCoeff (initialized r σ) arr base i=sourceCoeff σ arr base i := by
    unfold sourceCoeff
    rw [hv base hx]
    apply initialized_read_preserved
    · omega
    · rcases hsep with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  have hvalue:=loopState_first (initialized_layout h) (initialized_counter r σ)
    (by intro i hi; apply initialized_zero; have hs:=h.scratch_fit; omega
        simpa only [heq] using hi)
    (σ.vars r.e) j (by simpa only [heq] using hj)
  rw [hpq,heq] at hvalue
  refine hvalue.trans (hornerCoeffs_congr h.degree_pos ?_ ?_ ?_ _ _ hj)
  · exact hget modArray r.modBase (by simp) h.modulus_fit h.modulus_separate
  · exact hget r.mem r.aBase (by simp) h.first_fit h.first_separate
  · exact hget r.mem r.bBase (by simp) h.second_fit h.second_separate

theorem completed_output {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) {j : Nat} (hj : j<σ.vars r.e) :
    ((completed r modArray σ).arrs r.mem).getD (σ.vars r.outBase+j) 0=productCoeffs r modArray σ j := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hoi:r.outBase≠r.i:=by tauto
  have hov:r.outBase≠r.value:=by tauto
  have hok:r.outBase≠r.k:=by tauto
  have hoj:r.outBase≠r.j:=by tauto
  have hoq:=processed_vars r modArray σ r.outBase hoi hov hok hoj
  have hl:=processed_lengths r modArray σ r.mem
  have hread:=writeValues_inside ((processed r modArray σ).arrs r.mem)
    (σ.vars r.outBase) (σ.vars r.e) j (fun i=>((processed r modArray σ).arrs r.scratch).getD i 0)
    (by rw [hl]; exact h.output_fit) hj
  have hout : ((completed r modArray σ).arrs r.mem).getD (σ.vars r.outBase+j) 0=
      ((processed r modArray σ).arrs r.scratch).getD j 0 := by
    simpa [completed,pointState,finishNames,hoq] using hread
  exact hout.trans (processed_first h hj)

/-- Sufficient execution-and-output contract of the complete explicit multiplication macro. -/
theorem mulCore_correct {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) :
    Run B (mulCore r modArray) σ (completed r modArray σ) (10000*(σ.vars r.e+1)^2) ∧
      ∀j<σ.vars r.e,((completed r modArray σ).arrs r.mem).getD (σ.vars r.outBase+j) 0=
        productCoeffs r modArray σ j ∧ productCoeffs r modArray σ j<σ.vars r.p := by
  refine ⟨mulCore_run h,fun j hj=>⟨completed_output h hj,?_⟩⟩
  have hp:0<σ.vars r.p:=by have h0:=(h.coefficients 0 h.degree_pos).1; omega
  exact hornerCoeffs_canonical _ _ _ hp _ _

theorem processed_read_preserved {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) (arr : String) (j : Nat)
    (hj : j<(σ.arrs arr).length) (hsep : arr≠r.scratch ∨ 2*σ.vars r.e ≤ j) :
    ((processed r modArray σ).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hei:r.e≠r.i:=by tauto
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have heq:=initialized_vars r σ r.e hei hek hej
  have hr:=loopState_read_preserved (initialized_layout h) arr j
    (by rw [initialized_lengths]; exact hj) (by rw [heq]; exact hsep) (σ.vars r.e)
  apply hr.trans
  apply initialized_read_preserved r σ arr j hj
  rcases hsep with hs|hs
  · exact Or.inl hs
  · exact Or.inr (by omega)

theorem completed_vars (r : FieldNames) (modArray : String) (σ : Env) (x : String)
    (hxi : x≠r.i) (hxv : x≠r.value) (hxk : x≠r.k) (hxj : x≠r.j) :
    (completed r modArray σ).vars x=σ.vars x := by
  simpa [completed,pointState,finishNames,hxj] using processed_vars r modArray σ x hxi hxv hxk hxj

theorem completed_lengths (r : FieldNames) (modArray : String) (σ : Env) (arr : String) :
    ((completed r modArray σ).arrs arr).length=(σ.arrs arr).length := by
  simp [completed,pointState_array_length,processed_lengths]

/-- Only the first 2e scratch cells and the explicit output slice may change. -/
theorem completed_read_preserved {r : FieldNames} {modArray : String} {B : Nat} {σ : Env}
    (h : MulInput r modArray B σ) (arr : String) (j : Nat) (hj : j<(σ.arrs arr).length)
    (hwork : arr≠r.scratch ∨ 2*σ.vars r.e ≤ j)
    (hout : arr≠r.mem ∨ j<σ.vars r.outBase ∨ σ.vars r.outBase+σ.vars r.e ≤ j) :
    ((completed r modArray σ).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
  have hh:=h.scalar_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hoi:r.outBase≠r.i:=by tauto
  have hov:r.outBase≠r.value:=by tauto
  have hok:r.outBase≠r.k:=by tauto
  have hoj:r.outBase≠r.j:=by tauto
  have hoq:=processed_vars r modArray σ r.outBase hoi hov hok hoj
  have hr : ((completed r modArray σ).arrs arr).getD j 0=
      ((processed r modArray σ).arrs arr).getD j 0 := by
    apply pointState_read_preserved (finishNames r) (processed r modArray σ)
    · rw [processed_lengths]; exact hj
    · change arr≠r.mem ∨ j<(processed r modArray σ).vars r.outBase ∨
        (processed r modArray σ).vars r.outBase+σ.vars r.e ≤ j
      rw [hoq]
      exact hout
  exact hr.trans (processed_read_preserved h arr j hj hwork)

end Mathproof.Problem18IMPFieldMultiplicationLoop20261001
end

-- Module 703/1686: Mathproof.Meta.Problem18IMPFieldPresentation20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPFieldPresentation20261001
open scoped BigOperators
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldEquality20261001 Problem18AllFormatRoot20260930
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldMultiplicationLoop20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

def decode (v : Fin F.e → Nat) : K :=
  ∑ i : Fin F.e, (v i : K) * F.generator ^ i.val

def slice (σ : Env) (r : FieldNames) (base : Nat) : Fin F.e → Nat :=
  fun i => (σ.arrs r.mem).getD (base+i.val) 0

def Canonical (v : Fin F.e → Nat) : Prop := ∀i,v i<F.p

theorem decode_coordinates (x : K) : decode F (fun i => (F.coordinate x i).val)=x :=
  (F.coordinate_spec x).symm

theorem decode_injective {v w : Fin F.e → Nat} (hv : Canonical F v) (hw : Canonical F w) :
    decode F v=decode F w ↔ v=w := by
  let cv : Fin F.e → Fin F.p := fun i => ⟨v i,hv i⟩
  let cw : Fin F.e → Fin F.p := fun i => ⟨w i,hw i⟩
  have hcv : decode F v=F.coordinate.symm cv := by
    simpa [decode,cv] using (F.coordinate_spec (F.coordinate.symm cv)).symm
  have hcw : decode F w=F.coordinate.symm cw := by
    simpa [decode,cw] using (F.coordinate_spec (F.coordinate.symm cw)).symm
  constructor
  · intro h
    rw [hcv,hcw] at h
    have hc:=F.coordinate.symm.injective h
    funext i
    exact congrArg Fin.val (congrFun hc i)
  · rintro rfl; rfl

def fieldValue (op : PointOp) (x y : K) : K :=
  match op with
  | .copy => x
  | .add => x+y
  | .neg => -x
  | .sub => x-y

theorem cast_pointValue (op : PointOp) {a b : Nat} (ha : a<F.p) (hb : b<F.p) :
    (pointValue op F.p a b : K)=fieldValue op (a : K) (b : K) := by
  letI : CharP K F.p := F.characteristic
  have hp : (F.p : K)=0 := CharP.cast_eq_zero K F.p
  cases op with
  | copy => rfl
  | add =>
    change (((a+b)%F.p : Nat) : K)=(a : K)+b
    rw [←CharP.cast_eq_mod K F.p (a+b),Nat.cast_add]
  | neg =>
    change (((F.p-a)%F.p : Nat) : K)=-(a : K)
    rw [←CharP.cast_eq_mod K F.p (F.p-a),Nat.cast_sub (Nat.le_of_lt ha),hp,zero_sub]
  | sub =>
    change (((a+F.p-b)%F.p : Nat) : K)=(a : K)-b
    rw [←CharP.cast_eq_mod K F.p (a+F.p-b),Nat.cast_sub (by omega),Nat.cast_add,hp,add_zero]

theorem decode_pointValue (op : PointOp) {v w : Fin F.e → Nat}
    (hv : Canonical F v) (hw : Canonical F w) :
    decode F (fun i => pointValue op F.p (v i) (w i))=
      fieldValue op (decode F v) (decode F w) := by
  unfold decode
  simp_rw [cast_pointValue F op (hv _) (hw _)]
  cases op <;> simp [fieldValue,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem pointState_slice (r : FieldNames) (σ : Env) (f : Nat→Nat)
    (he : σ.vars r.e=F.e)
    (ho : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length) :
    slice F (pointState σ r f (σ.vars r.e)) r (σ.vars r.outBase)=fun i=>f i.val := by
  funext i
  simpa [slice,pointState] using writeValues_inside (σ.arrs r.mem) (σ.vars r.outBase)
    (σ.vars r.e) i.val f ho (by simpa only [he] using i.isLt)

theorem pointState_decodes (r : FieldNames) (op : PointOp) (σ : Env)
    (he : σ.vars r.e=F.e) (hp : σ.vars r.p=F.p)
    (ho : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (ha : Canonical F (slice F σ r (σ.vars r.aBase)))
    (hb : Canonical F (slice F σ r (σ.vars r.bBase))) :
    decode F (slice F (pointState σ r (resultValues σ r op) (σ.vars r.e)) r (σ.vars r.outBase))=
      fieldValue op (decode F (slice F σ r (σ.vars r.aBase)))
        (decode F (slice F σ r (σ.vars r.bBase))) := by
  rw [pointState_slice F r σ _ he ho]
  simpa only [resultValues,hp,slice] using decode_pointValue F op ha hb

theorem pointState_canonical (r : FieldNames) (op : PointOp) (σ : Env)
    (he : σ.vars r.e=F.e) (hp : σ.vars r.p=F.p)
    (ho : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length)
    (ha : Canonical F (slice F σ r (σ.vars r.aBase))) :
    Canonical F (slice F (pointState σ r (resultValues σ r op) (σ.vars r.e)) r (σ.vars r.outBase)) := by
  rw [pointState_slice F r σ _ he ho]
  intro i
  simp only [resultValues,hp]
  exact pointValue_lt op F.prime.pos (ha i)

theorem equality_decodes (r : FieldNames) (σ : Env) (he : σ.vars r.e=F.e)
    (ha : Canonical F (slice F σ r (σ.vars r.aBase)))
    (hb : Canonical F (slice F σ r (σ.vars r.bBase))) :
    (eqState σ r (σ.vars r.e)).vars r.flag=1 ↔
      decode F (slice F σ r (σ.vars r.aBase))=decode F (slice F σ r (σ.vars r.bBase)) := by
  rw [eqState_flag,decode_injective F ha hb]
  constructor
  · intro h
    funext i
    exact h i.val (by simpa [he] using i.isLt)
  · intro h j hj
    exact congrFun h ⟨j,by simpa [he] using hj⟩

/-- Concrete input-layout and canonical-coefficient conditions; no machine execution is assumed. -/
structure PointInput (r : FieldNames) (B : Nat) (σ : Env) : Prop where
  degree : σ.vars r.e=F.e
  prime : σ.vars r.p=F.p
  names : ∀x∈[r.p,r.e,r.aBase,r.bBase,r.outBase],x≠r.i
  degree_word : σ.vars r.e<B
  arithmetic_word : (σ.vars r.p+1)^2<B
  memory_word : (σ.arrs r.mem).length<B
  first_fits : σ.vars r.aBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  second_fits : σ.vars r.bBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  output_fits : σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length
  first_disjoint : σ.vars r.outBase+σ.vars r.e ≤ σ.vars r.aBase ∨
    σ.vars r.aBase+σ.vars r.e ≤ σ.vars r.outBase
  second_disjoint : σ.vars r.outBase+σ.vars r.e ≤ σ.vars r.bBase ∨
    σ.vars r.bBase+σ.vars r.e ≤ σ.vars r.outBase
  first_canonical : Canonical F (slice F σ r (σ.vars r.aBase))
  second_canonical : Canonical F (slice F σ r (σ.vars r.bBase))

/-- Copy, addition, negation and subtraction execute the actual field operation
in the supplied root presentation, within the advertised concrete IMP bound. -/
theorem pointRoutine_correct (r : FieldNames) (op : PointOp) {B : Nat} (σ : Env)
    (h : PointInput F r B σ) :
    ∃τ,Run B (pointRoutine r op) σ τ (1000*(F.e+1)) ∧
      decode F (slice F τ r (σ.vars r.outBase))=
        fieldValue op (decode F (slice F σ r (σ.vars r.aBase)))
          (decode F (slice F σ r (σ.vars r.bBase))) ∧
      Canonical F (slice F τ r (σ.vars r.outBase)) ∧
      (∀x,x≠r.i → τ.vars x=σ.vars x) ∧
      (∀arr,arr≠r.mem → τ.arrs arr=σ.arrs arr) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let τ:=pointState σ r (resultValues σ r op) (σ.vars r.e)
  have hp:0<σ.vars r.p:=by rw [h.prime]; exact F.prime.pos
  have hc : ∀j<σ.vars r.e,(σ.arrs r.mem).getD (σ.vars r.aBase+j) 0<σ.vars r.p ∧
      (σ.arrs r.mem).getD (σ.vars r.bBase+j) 0<σ.vars r.p := by
    intro j hj
    let i:Fin F.e:=⟨j,by simpa [h.degree] using hj⟩
    simpa only [Canonical,slice,i,h.prime] using
      And.intro (h.first_canonical i) (h.second_canonical i)
  refine ⟨τ,?_,pointState_decodes F r op σ h.degree h.prime h.output_fits
    h.first_canonical h.second_canonical,
    pointState_canonical F r op σ h.degree h.prime h.output_fits h.first_canonical,?_,?_,rfl,rfl⟩
  · simpa only [τ,h.degree] using pointRoutine_run (B:=B) r op σ h.names hp h.degree_word
      h.arithmetic_word h.memory_word h.first_fits h.second_fits h.output_fits
      h.first_disjoint h.second_disjoint hc
  · intro x hx; simp [τ,pointState,hx]
  · intro arr harr; simp [τ,pointState,harr]

theorem weighted_decode (v : Nat→Nat) :
    weighted F.generator F.e (fun j=>(v j : K))=decode F (fun i=>v i.val) := by
  unfold weighted decode
  rw [Finset.sum_range]

theorem productCoeffs_decodes (r : FieldNames) (modArray : String) (σ : Env)
    (he : σ.vars r.e=F.e) (hp : σ.vars r.p=F.p)
    (hm : ∀i:Fin F.e,sourceCoeff σ modArray r.modBase i.val=(F.modulus i).val) :
    decode F (fun i=>productCoeffs r modArray σ i.val)=
      decode F (slice F σ r (σ.vars r.aBase))*decode F (slice F σ r (σ.vars r.bBase)) := by
  letI : CharP K F.p:=F.characteristic
  unfold slice
  have hroot : F.generator^F.e+weighted F.generator F.e
      (fun j=>(sourceCoeff σ modArray r.modBase j : K))=0 := by
    rw [weighted_decode]
    simpa [decode,hm] using F.modulus_spec
  have hh:=hornerCoeffs_mul F.p F.e F.generator (sourceCoeff σ modArray r.modBase)
    (sourceCoeff σ r.mem r.aBase) (sourceCoeff σ r.mem r.bBase) F.prime.pos F.degree_pos hroot
  simpa only [productCoeffs,he,hp,weighted_decode,slice,sourceCoeff] using hh

/-- The actual multiplication command computes multiplication in the supplied root field. -/
theorem mulCore_field_correct (r : FieldNames) (modArray : String) {B : Nat} (σ : Env)
    (h : MulInput r modArray B σ) (he : σ.vars r.e=F.e) (hp : σ.vars r.p=F.p)
    (hm : ∀i:Fin F.e,sourceCoeff σ modArray r.modBase i.val=(F.modulus i).val) :
    Run B (mulCore r modArray) σ (completed r modArray σ) (10000*(F.e+1)^2) ∧
      decode F (slice F (completed r modArray σ) r (σ.vars r.outBase))=
        decode F (slice F σ r (σ.vars r.aBase))*decode F (slice F σ r (σ.vars r.bBase)) ∧
      Canonical F (slice F (completed r modArray σ) r (σ.vars r.outBase)) := by
  have hc:=mulCore_correct h
  refine ⟨by simpa only [he] using hc.1,?_,?_⟩
  · have hs : slice F (completed r modArray σ) r (σ.vars r.outBase)=
        fun i=>productCoeffs r modArray σ i.val := by
      funext i
      exact (hc.2 i.val (by simpa only [he] using i.isLt)).1
    rw [hs]
    exact productCoeffs_decodes F r modArray σ he hp hm
  · intro i
    have hh:=hc.2 i.val (by simpa only [he] using i.isLt)
    change ((completed r modArray σ).arrs r.mem).getD (σ.vars r.outBase+i.val) 0<F.p
    rw [hh.1]
    simpa only [hp] using hh.2

end Mathproof.Problem18IMPFieldPresentation20261001
end

-- Module 704/1686: Mathproof.Meta.Problem18IMPNaturalPower20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPNaturalPower20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPModularArithmetic20261001

/-- Static scalar registers; the exponent is looped over, not enumerated as field data. -/
structure Names where
  base : String
  exponent : String
  out : String
  index : String

def body (r : Names) : Com :=
  .seq (.assign r.out (.mul (.var r.out) (.var r.base)))
    (.assign r.index (.add (.var r.index) (.lit 1)))

def naturalPowerRoutine (r : Names) : Com :=
  .seq (.seq (.assign r.out (.lit 1)) (.assign r.index (.lit 0)))
    (.while (.lt (.var r.index) (.var r.exponent)) (body r))

def state (r : Names) (σ : Env) (i : Nat) : Env :=
  (σ.setVar r.out (σ.vars r.base ^ i)).setVar r.index i

/-- Actual bounded execution, including initialization and every loop test.
The linear exponent cost is used only when the exponent is input-size bounded. -/
theorem naturalPower_run (r : Names) {B : Nat} (σ : Env)
    (ho : r.out ≠ r.index)
    (hbase : r.base ≠ r.out ∧ r.base ≠ r.index)
    (hexp : r.exponent ≠ r.out ∧ r.exponent ≠ r.index)
    (hn : σ.vars r.exponent < B) (hp : σ.vars r.base < B)
    (hpow : ∀ i ≤ σ.vars r.exponent, σ.vars r.base ^ i < B) :
    Run B (naturalPowerRoutine r) σ (state r σ (σ.vars r.exponent))
      (20 * (σ.vars r.exponent + 1)) := by
  have hzero : 0 < B := by omega
  have hone : 1 < B := by simpa using hpow 0 (Nat.zero_le _)
  have hi (i : Nat) : (state r σ i).vars r.index = i := by simp [state, Env.setVar]
  have hv (i : Nat) : (state r σ i).vars r.out = σ.vars r.base ^ i := by
    simp [state, Env.setVar, ho]
  have hb (i : Nat) : (state r σ i).vars r.base = σ.vars r.base := by
    simp [state, Env.setVar, hbase.1, hbase.2]
  have he (i : Nat) : (state r σ i).vars r.exponent = σ.vars r.exponent := by
    simp [state, Env.setVar, hexp.1, hexp.2]
  have hstep : ∀ i < σ.vars r.exponent,
      Run B (body r) (state r σ i) (state r σ (i+1)) 8 := by
    intro i hin
    have hleft : (Expr.var r.out).evalB B (state r σ i) = some (σ.vars r.base ^ i) := by
      simpa only [hv] using evalB_var (σ := state r σ i) (x := r.out)
        (by rw [hv]; exact hpow i (by omega))
    have hright : (Expr.var r.base).evalB B (state r σ i) = some (σ.vars r.base) := by
      simpa only [hb] using evalB_var (σ := state r σ i) (x := r.base) (by rw [hb]; exact hp)
    have hmul : (Expr.mul (.var r.out) (.var r.base)).evalB B (state r σ i) =
        some (σ.vars r.base ^ (i+1)) := by
      simpa only [pow_succ,Bop.apply] using evalB_bin (op := Bop.mul) hleft hright
        (by change σ.vars r.base ^ i * σ.vars r.base < B; simpa only [pow_succ] using hpow (i+1) (by omega))
    let τ := (state r σ i).setVar r.out (σ.vars r.base ^ (i+1))
    have hτi : τ.vars r.index = i := by simp [τ, Env.setVar, Ne.symm ho, hi]
    have hinc : (Expr.add (.var r.index) (.lit 1)).evalB B τ = some (i+1) := by
      have hx : (Expr.var r.index).evalB B τ = some i := by
        simpa only [hτi] using evalB_var (σ := τ) (x := r.index) (by rw [hτi]; omega)
      exact evalB_bin (op := Bop.add) hx (evalB_lit hone) (by change i+1<B; omega)
    have hfinal : τ.setVar r.index (i+1) = state r σ (i+1) := by
      cases σ
      simp only [τ, state, Env.setVar]
      congr 1
      funext x
      split_ifs <;> simp_all
    exact ((Run.assign (x := r.out) hmul).seq (Run.assign (x := r.index) hinc)).congr hfinal
  have hloop := countedLoop_run r.index r.exponent (body r) (state r σ)
    (fun i _ => hi i) (fun i _ => he i) hn hstep
  have hinit : Run B (.seq (.assign r.out (.lit 1)) (.assign r.index (.lit 0)))
      σ (state r σ 0) 4 := by
    simpa only [state, pow_zero, Expr.size] using
      (Run.assign (x := r.out) (σ := σ) (evalB_lit hone)).seq
        (Run.assign (x := r.index) (evalB_lit hzero))
  exact (hinit.seq hloop).mono (by omega)

/-- A concrete single word-width condition suffices for all intermediate powers. -/
theorem naturalPower_run_bounded (r : Names) {B : Nat} (σ : Env)
    (ho : r.out ≠ r.index)
    (hbase : r.base ≠ r.out ∧ r.base ≠ r.index)
    (hexp : r.exponent ≠ r.out ∧ r.exponent ≠ r.index)
    (hn : σ.vars r.exponent < B)
    (hcap : (σ.vars r.base + 1) ^ (σ.vars r.exponent + 1) < B) :
    Run B (naturalPowerRoutine r) σ (state r σ (σ.vars r.exponent))
      (20 * (σ.vars r.exponent + 1)) := by
  have hp : σ.vars r.base < B := by
    have h : (σ.vars r.base + 1)^1 ≤ (σ.vars r.base + 1)^(σ.vars r.exponent + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [pow_one] at h
    omega
  apply naturalPower_run r σ ho hbase hexp hn hp
  intro i hi
  have h₁ : σ.vars r.base ^ i ≤ (σ.vars r.base + 1)^i := Nat.pow_le_pow_left (by omega) i
  have h₂ : (σ.vars r.base + 1)^i ≤ (σ.vars r.base + 1)^(σ.vars r.exponent + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact (h₁.trans h₂).trans_lt hcap

end Mathproof.Problem18IMPNaturalPower20261001
end

-- Module 705/1686: Mathproof.Meta.Problem18IMPModularPower20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPModularPower20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPModularArithmetic20261001

def powBody : Com := .seq
  (.ite (.eq (modExpr (.var "e") (.lit 2)) (.lit 1))
    (.assign "r" (modExpr (.mul (.var "r") (.var "a")) (.var "p"))) .skip)
  (.seq (.assign "a" (modExpr (.mul (.var "a") (.var "a")) (.var "p")))
    (.assign "e" (.div (.var "e") (.lit 2))))

def powLoop : Com := .while (.lt (.lit 0) (.var "e")) powBody

def powNext (σ : Env) : Env :=
  ((σ.setVar "r" (if σ.vars "e"%2=1 then σ.vars "r"*σ.vars "a"%σ.vars "p"
    else σ.vars "r")).setVar "a" (σ.vars "a"*σ.vars "a"%σ.vars "p")).setVar
    "e" (σ.vars "e"/2)

theorem binary_power_split (a e : ℕ) :
    a^e=a^(e%2)*(a*a)^(e/2) := by
  calc a^e=a^(e%2+2*(e/2)) := congrArg (a^·) (Nat.mod_add_div e 2).symm
       _ = _ := by rw [pow_add,pow_mul,pow_two]

theorem modular_step_invariant (r a e p : ℕ) :
    ((if e%2=1 then r*a%p else r)*(a*a%p)^(e/2))%p=(r*a^e)%p := by
  have he := Nat.mod_lt e (by omega : 0<2)
  rw [binary_power_split a e]
  rcases (show e%2=0 ∨ e%2=1 by omega) with he | he
  · simpa only [Nat.ModEq,he,if_false,Nat.zero_ne_one,pow_zero,one_mul] using
      (Nat.ModEq.refl r).mul (Nat.ModEq.pow (e/2) (Nat.mod_modEq (a*a) p))
  · simpa only [Nat.ModEq,he,if_true,pow_one,Nat.mul_assoc] using
      (Nat.mod_modEq (r*a) p).mul (Nat.ModEq.pow (e/2) (Nat.mod_modEq (a*a) p))

theorem size_half_lt {e : ℕ} (he : 0<e) : (e/2).size<e.size := by
  have hs := Nat.size_pos.mpr he
  have hlt := Nat.lt_size_self e
  have hp : 2^e.size=2^(e.size-1)*2 := by
    conv_lhs => rw [show e.size=(e.size-1)+1 by omega]
    rw [pow_succ]
  rw [hp] at hlt
  have hh : e/2<2^(e.size-1) := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
  have hh' := Nat.size_le.mpr hh
  omega

/-- A real bounded IMP step of binary modular powering, including all
intermediate products and division/remainder subexpressions. -/
theorem powBody_run {B : ℕ} (σ : Env)
    (h2 : 2<B) (hp : 0<σ.vars "p") (hpB : σ.vars "p"<B)
    (hpp : σ.vars "p"*σ.vars "p"≤B)
    (hr : σ.vars "r"<σ.vars "p") (ha : σ.vars "a"<σ.vars "p")
    (he : σ.vars "e"<B) : Run B powBody σ (powNext σ) 80 := by
  have hrB := hr.trans hpB
  have haB := ha.trans hpB
  have hra : σ.vars "r"*σ.vars "a"<B :=
    (Nat.mul_lt_mul_of_lt_of_lt hr ha).trans_le hpp
  have haa : σ.vars "a"*σ.vars "a"<B :=
    (Nat.mul_lt_mul_of_lt_of_lt ha ha).trans_le hpp
  have hpar := modExpr_evalB (evalB_var he) (evalB_lit h2)
  let τ := σ.setVar "r" (if σ.vars "e"%2=1 then
    σ.vars "r"*σ.vars "a"%σ.vars "p" else σ.vars "r")
  have hfirst : Run B
      (.ite (.eq (modExpr (.var "e") (.lit 2)) (.lit 1))
        (.assign "r" (modExpr (.mul (.var "r") (.var "a")) (.var "p"))) .skip)
      σ τ 22 := by
    by_cases hodd : σ.vars "e"%2=1
    · have hc := evalB_condEq hpar (evalB_lit (by omega : 1<B))
      simp only [hodd,beq_self_eq_true] at hc
      have hm := modExpr_evalB
        (evalB_bin (op := Bop.mul) (evalB_var hrB) (evalB_var haB) hra) (evalB_var hpB)
      have hh := Run.ite_true (d := .skip) hc (Run.assign (x := "r") hm)
      simpa [τ,hodd,modExpr,Expr.size,Cond.size] using hh
    · have hc := evalB_condEq hpar (evalB_lit (by omega : 1<B))
      simp only [beq_eq_false_iff_ne.mpr hodd] at hc
      have hh := Run.ite_false (c := .assign "r"
        (modExpr (.mul (.var "r") (.var "a")) (.var "p"))) hc Run.skip
      have ht : τ=σ := by
        simp only [τ,if_neg hodd]
        cases σ
        simp only [Env.setVar]
        congr 1
        funext y
        split_ifs with hy
        · subst y; rfl
        · rfl
      rw [ht]
      exact hh.mono (by decide)
  have hτa : τ.vars "a"=σ.vars "a" := by simp [τ]
  have hτp : τ.vars "p"=σ.vars "p" := by simp [τ]
  have hm := modExpr_evalB
    (evalB_bin (op := Bop.mul) (evalB_var (σ := τ) (x := "a") (by simpa only [hτa] using haB))
      (evalB_var (σ := τ) (x := "a") (by simpa only [hτa] using haB)) (by simpa only [hτa,Bop.apply_mul] using haa))
    (evalB_var (σ := τ) (x := "p") (by simpa only [hτp] using hpB))
  simp only [hτa,hτp,Bop.apply_mul] at hm
  have hsecond := Run.assign (x := "a") hm
  have hlast : Run B (.assign "e" (.div (.var "e") (.lit 2)))
      (τ.setVar "a" (σ.vars "a"*σ.vars "a"%σ.vars "p")) (powNext σ) 4 := by
    have hv : (τ.setVar "a" (σ.vars "a"*σ.vars "a"%σ.vars "p")).vars "e"
        =σ.vars "e" := by simp [τ]
    have hh := Run.assign (x := "e")
      (evalB_bin (op := Bop.div) (evalB_var (σ := τ.setVar "a" (σ.vars "a"*σ.vars "a"%σ.vars "p")) (x := "e") (by simpa only [hv] using he)) (evalB_lit h2)
        (by simpa only [hv,Bop.apply_div] using (Nat.div_le_self (σ.vars "e") 2).trans_lt he))
    simpa [powNext,τ,hv,Expr.size] using hh
  have hh := hfirst.seq (hsecond.seq hlast)
  apply hh.mono
  simp [modExpr,Expr.size]

/-- The actual loop halts in a number of bounded IMP operations linear in
binary exponent length, and returns the modular-power accumulator. -/
theorem powLoop_run {B : ℕ} (σ : Env)
    (h2 : 2<B) (hp : 0<σ.vars "p") (hpB : σ.vars "p"<B)
    (hpp : σ.vars "p"*σ.vars "p"≤B)
    (hr : σ.vars "r"<σ.vars "p") (ha : σ.vars "a"<σ.vars "p")
    (he : σ.vars "e"<B) :
    ∃ τ, Run B powLoop σ τ (84*(σ.vars "e").size+4) ∧
      τ.vars "r"=(σ.vars "r"*σ.vars "a"^σ.vars "e")%σ.vars "p" ∧
      τ.vars "p"=σ.vars "p" ∧ τ.vars "e"=0 := by
  let I : Env → Prop := fun τ => τ.vars "p"=σ.vars "p" ∧
    τ.vars "r"<σ.vars "p" ∧ τ.vars "a"<σ.vars "p" ∧ τ.vars "e"≤σ.vars "e" ∧
    (τ.vars "r"*τ.vars "a"^τ.vars "e")%σ.vars "p"=
      (σ.vars "r"*σ.vars "a"^σ.vars "e")%σ.vars "p"
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.lit 0) (.var "e")).evalB B τ=some v := by
    intro τ hτ
    exact ⟨_,evalB_condLt (evalB_lit (by omega)) (evalB_var (hτ.2.2.2.1.trans_lt he))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.lit 0) (.var "e")).evalB B τ=some true →
      ∃ τ',Run B powBody τ τ' 80 ∧ I τ' ∧ (τ'.vars "e").size<(τ.vars "e").size := by
    intro τ hτ ht
    have hτe : 0<τ.vars "e" := by
      have hv := evalB_condLt (evalB_lit (by omega : 0<B))
        (evalB_var (hτ.2.2.2.1.trans_lt he))
      rw [ht] at hv
      simpa using hv.symm
    refine ⟨powNext τ,powBody_run τ h2 (by simpa only [hτ.1] using hp)
      (by simpa only [hτ.1] using hpB) (by simpa only [hτ.1] using hpp)
      (by simpa only [hτ.1] using hτ.2.1)
      (by simpa only [hτ.1] using hτ.2.2.1) (hτ.2.2.2.1.trans_lt he),?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩
      · simpa [powNext] using hτ.1
      · change (if τ.vars "e"%2=1 then τ.vars "r"*τ.vars "a"%τ.vars "p"
          else τ.vars "r")<σ.vars "p"
        split_ifs
        · simpa only [hτ.1] using Nat.mod_lt (τ.vars "r"*τ.vars "a") hp
        · exact hτ.2.1
      · simpa [powNext,hτ.1] using Nat.mod_lt (τ.vars "a"*τ.vars "a") hp
      · simpa [powNext] using (Nat.div_le_self (τ.vars "e") 2).trans hτ.2.2.2.1
      · simpa [powNext,hτ.1] using
          (modular_step_invariant (τ.vars "r") (τ.vars "a") (τ.vars "e") (σ.vars "p")).trans hτ.2.2.2.2
    · simpa [powNext] using size_half_lt hτe
  obtain ⟨τ,hrun,hI,hfalse⟩ := Run.while_count I (fun τ => (τ.vars "e").size) 80
    hdef hstep (σ := σ) ⟨rfl,hr,ha,le_rfl,rfl⟩
  have hτe : τ.vars "e"=0 := by
    have hv := evalB_condLt (evalB_lit (by omega : 0<B))
      (evalB_var (hI.2.2.2.1.trans_lt he))
    rw [hfalse] at hv
    have : ¬0<τ.vars "e" := by simpa using hv.symm
    omega
  refine ⟨τ,by simpa [powLoop,Cond.size,Expr.size] using hrun,?_,hI.1,hτe⟩
  simpa [hτe,Nat.mod_eq_of_lt hI.2.1] using hI.2.2.2.2

/-- Concrete initialization followed by the binary loop. -/
def modPowRoutine : Com := .seq
  (.assign "a" (modExpr (.var "a") (.var "p")))
  (.seq (.assign "r" (modExpr (.lit 1) (.var "p"))) powLoop)

theorem modPowRoutine_run {B : ℕ} (σ : Env)
    (h2 : 2<B) (hp : 0<σ.vars "p") (hpB : σ.vars "p"<B)
    (hpp : σ.vars "p"*σ.vars "p"≤B)
    (ha : σ.vars "a"<B) (he : σ.vars "e"<B) :
    ∃ τ,Run B modPowRoutine σ τ (84*(σ.vars "e").size+30) ∧
      τ.vars "r"=σ.vars "a"^σ.vars "e"%σ.vars "p" := by
  let σ₁ := σ.setVar "a" (σ.vars "a"%σ.vars "p")
  let σ₂ := σ₁.setVar "r" (1%σ.vars "p")
  have hfirst := Run.assign (x := "a")
    (modExpr_evalB (evalB_var ha) (evalB_var hpB))
  have hs₁p : σ₁.vars "p"=σ.vars "p" := by simp [σ₁]
  have hsecond := Run.assign (σ := σ₁) (x := "r")
    (modExpr_evalB (evalB_lit (by omega : 1<B)) (evalB_var (σ := σ₁) (x := "p") (by simpa only [hs₁p] using hpB)))
  simp only [hs₁p] at hsecond
  have hs₂p : σ₂.vars "p"=σ.vars "p" := by simp [σ₂,σ₁]
  have hs₂e : σ₂.vars "e"=σ.vars "e" := by simp [σ₂,σ₁]
  have hs₂a : σ₂.vars "a"=σ.vars "a"%σ.vars "p" := by simp [σ₂,σ₁]
  have hs₂r : σ₂.vars "r"=1%σ.vars "p" := by simp [σ₂]
  obtain ⟨τ,hrun,hout,_,_⟩ := powLoop_run σ₂ h2
    (by simpa [hs₂p] using hp) (by simpa [hs₂p] using hpB)
    (by simpa [hs₂p] using hpp) (by simpa [hs₂r,hs₂p] using Nat.mod_lt 1 hp)
    (by simpa [hs₂a,hs₂p] using Nat.mod_lt (σ.vars "a") hp)
    (by simpa [hs₂e] using he)
  refine ⟨τ,?_,?_⟩
  · have hh := hfirst.seq (hsecond.seq hrun)
    apply hh.mono
    simp [modExpr,Expr.size,hs₂e]
    omega
  · rw [hs₂r,hs₂a,hs₂e,hs₂p] at hout
    have hh := (Nat.mod_modEq 1 (σ.vars "p")).mul
      (Nat.ModEq.pow (σ.vars "e") (Nat.mod_modEq (σ.vars "a") (σ.vars "p")))
    exact hout.trans (by simpa only [Nat.ModEq,one_mul] using hh)

end Mathproof.Problem18IMPModularPower20261001
end

-- Module 706/1686: Mathproof.Meta.Problem18IMPFieldPower20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18IMPFieldPower20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldMultiplicationLoop20261001
open Problem18IMPModularArithmetic20261001

/-- Private names remain under P18.tmp.* for the canonical ABI. -/
def innerNames (r : FieldNames) : FieldNames :=
  {r with
    mem:=r.scratch, scratch:=r.scratch,
    aBase:=r.i++".mul.aBase", bBase:=r.i++".mul.bBase", outBase:=r.i++".mul.outBase",
    i:=r.i++".mul.i", j:=r.i++".mul.j", k:=r.i++".mul.k", value:=r.i++".mul.value"}

def buffer (r : FieldNames) (n : Nat) : Expr := .mul (.lit n) (.var r.e)

def callSetup (r : FieldNames) (a b out : Nat) : Com :=
  .seq (.assign (innerNames r).aBase (buffer r a)) <|
  .seq (.assign (innerNames r).bBase (buffer r b)) <|
    .assign (innerNames r).outBase (buffer r out)

def multiplyInto (r : FieldNames) (a b out : Nat) : Com :=
  .seq (callSetup r a b out) (mulCore (innerNames r) r.mem)

def copyInto (r : FieldNames) (src out : Nat) : Com :=
  .seq (callSetup r src src out) (copyRoutine (innerNames r))

def powerBody (r : FieldNames) : Com :=
  .seq (.ite (.eq (modExpr (.var r.exponent) (.lit 2)) (.lit 1))
    (.seq (multiplyInto r 3 2 4) (copyInto r 4 3)) .skip) <|
  .seq (multiplyInto r 2 2 4) <|
  .seq (copyInto r 4 2) <|
    .assign r.exponent (.div (.var r.exponent) (.lit 2))

def bufferStore (r : FieldNames) (n : Nat) (rhs : Expr) : Com :=
  .seq (.assign r.k (buffer r n)) (storeLoop (workNames r) rhs)

/-- Fixed buffers are base at2e, accumulator at3e and temporary product at4e. -/
def initializePower (r : FieldNames) (exponent : Expr) : Com :=
  .seq (.assign r.exponent exponent) <|
  .seq (bufferStore r 2 (.get r.mem (address r.aBase r.j))) <|
  .seq (bufferStore r 3 (.sub (.lit 1) (.var r.j))) <|
    bufferStore r 4 (.lit 0)

def powerCore (r : FieldNames) (exponent : Expr) : Com :=
  .seq (initializePower r exponent) <|
  .seq (.while (.lt (.lit 0) (.var r.exponent)) (powerBody r)) <|
    storeLoop (finishNames r) (.get r.scratch (.add (buffer r 3) (.var r.j)))

def powRoutine (r : FieldNames) : Com := powerCore r (.var r.exp)

def cardNames (r : FieldNames) : Problem18IMPNaturalPower20261001.Names :=
  ⟨r.p,r.e,r.i++".card",r.i++".card.index"⟩

/-- The positive exponent2|K|-3 handles zero and the field with two elements uniformly. -/
def invRoutine (r : FieldNames) : Com :=
  .seq (Problem18IMPNaturalPower20261001.naturalPowerRoutine (cardNames r)) <|
    powerCore r (.sub (.mul (.lit 2) (.var (cardNames r).out)) (.lit 3))

def callState (r : FieldNames) (σ : Env) (a b out : Nat) : Env :=
  ((σ.setVar (innerNames r).aBase (a*σ.vars r.e)).setVar (innerNames r).bBase
    (b*σ.vars r.e)).setVar (innerNames r).outBase (out*σ.vars r.e)

def callResult (r : FieldNames) (σ : Env) (a b out : Nat) : Env :=
  completed (innerNames r) r.mem (callState r σ a b out)

theorem callState_vars (r : FieldNames) (σ : Env) (a b out : Nat) (x : String)
    (ha : x≠(innerNames r).aBase) (hb : x≠(innerNames r).bBase)
    (ho : x≠(innerNames r).outBase) :
    (callState r σ a b out).vars x=σ.vars x := by
  simp [callState,ha,hb,ho]

theorem callState_arrays (r : FieldNames) (σ : Env) (a b out : Nat) (arr : String) :
    (callState r σ a b out).arrs arr=σ.arrs arr := rfl

theorem callSetup_run (r : FieldNames) {B : Nat} (σ : Env) (a b out : Nat)
    (he : r.e≠(innerNames r).aBase ∧ r.e≠(innerNames r).bBase)
    (hw : σ.vars r.e<B) (hn : a<B ∧ b<B ∧ out<B)
    (hv : a*σ.vars r.e<B ∧ b*σ.vars r.e<B ∧ out*σ.vars r.e<B) :
    Run B (callSetup r a b out) σ (callState r σ a b out) 12 := by
  let σ₁:=σ.setVar (innerNames r).aBase (a*σ.vars r.e)
  let σ₂:=σ₁.setVar (innerNames r).bBase (b*σ.vars r.e)
  have h₁: (buffer r a).evalB B σ=some (a*σ.vars r.e) :=
    evalB_bin (op:=Bop.mul) (evalB_lit hn.1) (evalB_var hw) hv.1
  have hσ₁:σ₁.vars r.e=σ.vars r.e:=by simp [σ₁,he.1]
  have hσ₂:σ₂.vars r.e=σ.vars r.e:=by simp [σ₂,σ₁,he.1,he.2]
  have h₂: (buffer r b).evalB B σ₁=some (b*σ.vars r.e) := by
    exact evalB_bin (op:=Bop.mul) (evalB_lit hn.2.1)
      (by simpa only [hσ₁] using evalB_var (σ:=σ₁) (x:=r.e) (by rw [hσ₁]; exact hw)) hv.2.1
  have h₃: (buffer r out).evalB B σ₂=some (out*σ.vars r.e) := by
    exact evalB_bin (op:=Bop.mul) (evalB_lit hn.2.2)
      (by simpa only [hσ₂] using evalB_var (σ:=σ₂) (x:=r.e) (by rw [hσ₂]; exact hw)) hv.2.2
  exact (Run.assign (x:=(innerNames r).aBase) h₁).seq
    ((Run.assign (x:=(innerNames r).bBase) h₂).seq
      (Run.assign (x:=(innerNames r).outBase) h₃))

/-- A field call is literal register setup followed by the certified multiplication code. -/
theorem multiplyInto_run (r : FieldNames) {B : Nat} (σ : Env) (a b out : Nat)
    (he : r.e≠(innerNames r).aBase ∧ r.e≠(innerNames r).bBase ∧
      r.e≠(innerNames r).outBase)
    (hw : σ.vars r.e<B) (hn : a<B ∧ b<B ∧ out<B)
    (hv : a*σ.vars r.e<B ∧ b*σ.vars r.e<B ∧ out*σ.vars r.e<B)
    (h : MulInput (innerNames r) r.mem B (callState r σ a b out)) :
    Run B (multiplyInto r a b out) σ (callResult r σ a b out)
      (11000*(σ.vars r.e+1)^2) := by
  have hs:=callSetup_run r σ a b out ⟨he.1,he.2.1⟩ hw hn hv
  have hm:=mulCore_run h
  have heq:(callState r σ a b out).vars (innerNames r).e=σ.vars r.e:=
    callState_vars r σ a b out r.e he.1 he.2.1 he.2.2
  apply (hs.seq hm).mono
  rw [heq]
  nlinarith

def callWrites (r : FieldNames) : List String :=
  [(innerNames r).aBase,(innerNames r).bBase,(innerNames r).outBase,
    (innerNames r).i,(innerNames r).j,(innerNames r).k,(innerNames r).value]

def PrivateNames (r : FieldNames) : Prop :=
  ∀x∈scalarNames r,x∉callWrites r

theorem canonical_privateNames : PrivateNames canonical := by
  unfold PrivateNames scalarNames canonical callWrites innerNames
  decide

theorem canonical_innerNames : (scalarNames (innerNames canonical)).Nodup := by decide

theorem callState_shared {r : FieldNames} (h : PrivateNames r) (σ : Env)
    (a b out : Nat) (x : String) (hx : x∈scalarNames r) :
    (callState r σ a b out).vars x=σ.vars x := by
  have hh:=h x hx
  simp only [callWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
  exact callState_vars r σ a b out x (by tauto) (by tauto) (by tauto)

theorem callResult_vars (r : FieldNames) (σ : Env) (a b out : Nat) (x : String)
    (hx : x∉callWrites r) : (callResult r σ a b out).vars x=σ.vars x := by
  simp only [callWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  exact (completed_vars (innerNames r) r.mem _ x (by tauto) (by tauto) (by tauto)
    (by tauto)).trans (callState_vars r σ a b out x (by tauto) (by tauto) (by tauto))

theorem callResult_lengths (r : FieldNames) (σ : Env) (a b out : Nat) (arr : String) :
    ((callResult r σ a b out).arrs arr).length=(σ.arrs arr).length := by
  exact completed_lengths (innerNames r) r.mem (callState r σ a b out) arr

/-- Numeric and coefficient invariants of the three materialized binary-power buffers. -/
structure BufferInput {K : Type} [Field K]
    (F : Problem18AllFormatRoot20260930.FieldPresentation K)
    (r : FieldNames) (B : Nat) (σ : Env) : Prop where
  degree : σ.vars r.e=F.e
  prime : σ.vars r.p=F.p
  separate : r.mem≠r.scratch
  outer_names : (scalarNames r).Nodup
  inner_names : (scalarNames (innerNames r)).Nodup
  private_names : PrivateNames r
  arithmetic_word : (F.p+1)^2<B
  memory_word : (σ.arrs r.mem).length<B
  scratch_word : (σ.arrs r.scratch).length<B
  scratch_fit : 5*F.e ≤ (σ.arrs r.scratch).length
  modulus_fit : σ.vars r.modBase+F.e ≤ (σ.arrs r.mem).length
  modulus_value : ∀i:Fin F.e,sourceCoeff σ r.mem r.modBase i.val=(F.modulus i).val
  buffer_canonical : ∀n∈[2,3,4],∀j<F.e,(σ.arrs r.scratch).getD (n*F.e+j) 0<F.p
  exponent_word : σ.vars r.exponent<B

theorem callState_arguments {r : FieldNames}
    (hn : (scalarNames (innerNames r)).Nodup) (σ : Env) (a b out : Nat) :
    (callState r σ a b out).vars (innerNames r).aBase=a*σ.vars r.e ∧
    (callState r σ a b out).vars (innerNames r).bBase=b*σ.vars r.e ∧
    (callState r σ a b out).vars (innerNames r).outBase=out*σ.vars r.e := by
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hn
  have hab:(innerNames r).aBase≠(innerNames r).bBase:=by tauto
  have hao:(innerNames r).aBase≠(innerNames r).outBase:=by tauto
  have hbo:(innerNames r).bBase≠(innerNames r).outBase:=by tauto
  simp [callState,hab,hao,hbo]

/-- Every multiplication used by binary powering satisfies the concrete numeric input contract. -/
theorem BufferInput.mulInput {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {a b out : Nat} (ha : a∈[2,3,4]) (hb : b∈[2,3,4]) (ho : out∈[2,3,4]) :
    MulInput (innerNames r) r.mem B (callState r σ a b out) := by
  have hs (x : String) (hx : x∈scalarNames r):
      (callState r σ a b out).vars x=σ.vars x := callState_shared h.private_names σ a b out x hx
  have heq:(callState r σ a b out).vars (innerNames r).e=F.e:=
    (hs r.e (by simp [scalarNames])).trans h.degree
  have hpq:(callState r σ a b out).vars (innerNames r).p=F.p:=
    (hs r.p (by simp [scalarNames])).trans h.prime
  have hmq:(callState r σ a b out).vars (innerNames r).modBase=σ.vars r.modBase:=
    hs r.modBase (by simp [scalarNames])
  have hav:=callState_arguments h.inner_names σ a b out
  rw [h.degree] at hav
  have hab:2≤a ∧ a≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha; omega
  have hbb:2≤b ∧ b≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hb; omega
  have hob:2≤out ∧ out≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ho; omega
  refine {
    scalar_names:=h.inner_names, degree_pos:=?_, arithmetic_word:=?_,
    memory_word:=h.scratch_word, modulus_word:=h.memory_word, scratch_word:=h.scratch_word,
    scratch_fit:=?_, first_fit:=?_, second_fit:=?_, modulus_fit:=?_, output_fit:=?_,
    first_separate:=?_, second_separate:=?_, modulus_separate:=Or.inl h.separate,
    output_separate:=?_, coefficients:=?_ }
  · simpa only [heq] using F.degree_pos
  · simpa only [hpq] using h.arithmetic_word
  · change 2*(callState r σ a b out).vars (innerNames r).e ≤ (σ.arrs r.scratch).length
    rw [heq]; have hf:=h.scratch_fit; omega
  · change (callState r σ a b out).vars (innerNames r).aBase+
      (callState r σ a b out).vars (innerNames r).e ≤ (σ.arrs r.scratch).length
    rw [hav.1,heq]; have hf:=h.scratch_fit; nlinarith
  · change (callState r σ a b out).vars (innerNames r).bBase+
      (callState r σ a b out).vars (innerNames r).e ≤ (σ.arrs r.scratch).length
    rw [hav.2.1,heq]; have hf:=h.scratch_fit; nlinarith
  · change (callState r σ a b out).vars (innerNames r).modBase+
      (callState r σ a b out).vars (innerNames r).e ≤ (σ.arrs r.mem).length
    rw [hmq,heq]; exact h.modulus_fit
  · change (callState r σ a b out).vars (innerNames r).outBase+
      (callState r σ a b out).vars (innerNames r).e ≤ (σ.arrs r.scratch).length
    rw [hav.2.2,heq]; have hf:=h.scratch_fit; nlinarith
  · exact Or.inr (by rw [heq,hav.1]; nlinarith)
  · exact Or.inr (by rw [heq,hav.2.1]; nlinarith)
  · exact Or.inr (by rw [heq,hav.2.2]; nlinarith)
  · intro j hj
    rw [heq] at hj
    change (σ.arrs r.scratch).getD ((callState r σ a b out).vars (innerNames r).aBase+j) 0<
      (callState r σ a b out).vars (innerNames r).p ∧
      (σ.arrs r.scratch).getD ((callState r σ a b out).vars (innerNames r).bBase+j) 0<
      (callState r σ a b out).vars (innerNames r).p ∧
      (σ.arrs r.mem).getD ((callState r σ a b out).vars (innerNames r).modBase+j) 0<
      (callState r σ a b out).vars (innerNames r).p
    rw [hav.1,hav.2.1,hpq,hmq]
    refine ⟨h.buffer_canonical a ha j hj,h.buffer_canonical b hb j hj,?_⟩
    have hm:=h.modulus_value ⟨j,hj⟩
    exact hm.trans_lt (F.modulus ⟨j,hj⟩).isLt

theorem BufferInput.multiply_run {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {a b out : Nat} (ha : a∈[2,3,4]) (hb : b∈[2,3,4]) (ho : out∈[2,3,4]) :
    Run B (multiplyInto r a b out) σ (callResult r σ a b out) (11000*(F.e+1)^2) := by
  have hn:=h.private_names r.e (by simp [scalarNames])
  simp only [callWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have hab:2≤a ∧ a≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha; omega
  have hbb:2≤b ∧ b≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hb; omega
  have hob:2≤out ∧ out≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ho; omega
  have he:=F.degree_pos
  have hf:=h.scratch_fit
  have hw:=h.scratch_word
  have hr:=multiplyInto_run r (B:=B) σ a b out ⟨by tauto,by tauto,by tauto⟩
    (by rw [h.degree]; omega) (by omega)
    (by rw [h.degree]; constructor; nlinarith; constructor <;> nlinarith)
    (h.mulInput ha hb ho)
  simpa only [h.degree] using hr

def bufferCoeffs {K : Type} [Field K]
    (F : Problem18AllFormatRoot20260930.FieldPresentation K)
    (r : FieldNames) (σ : Env) (n : Nat) : Fin F.e→Nat :=
  fun i=>(σ.arrs r.scratch).getD (n*F.e+i.val) 0

def bufferValue {K : Type} [Field K]
    (F : Problem18AllFormatRoot20260930.FieldPresentation K)
    (r : FieldNames) (σ : Env) (n : Nat) : K :=
  Problem18IMPFieldPresentation20261001.decode F (bufferCoeffs F r σ n)

theorem BufferInput.multiply_value {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {a b out : Nat} (ha : a∈[2,3,4]) (hb : b∈[2,3,4]) (ho : out∈[2,3,4]) :
    bufferValue F r (callResult r σ a b out) out=bufferValue F r σ a*bufferValue F r σ b ∧
      Problem18IMPFieldPresentation20261001.Canonical F
        (bufferCoeffs F r (callResult r σ a b out) out) := by
  have hs (x : String) (hx : x∈scalarNames r):
      (callState r σ a b out).vars x=σ.vars x := callState_shared h.private_names σ a b out x hx
  have heq:(callState r σ a b out).vars (innerNames r).e=F.e:=
    (hs r.e (by simp [scalarNames])).trans h.degree
  have hpq:(callState r σ a b out).vars (innerNames r).p=F.p:=
    (hs r.p (by simp [scalarNames])).trans h.prime
  have hmq:(callState r σ a b out).vars (innerNames r).modBase=σ.vars r.modBase:=
    hs r.modBase (by simp [scalarNames])
  have hav:=callState_arguments h.inner_names σ a b out
  rw [h.degree] at hav
  have hm : ∀i:Fin F.e,sourceCoeff (callState r σ a b out) r.mem (innerNames r).modBase i.val=
      (F.modulus i).val := by
    intro i
    simpa only [sourceCoeff,hmq,callState_arrays] using h.modulus_value i
  have hc:=Problem18IMPFieldPresentation20261001.mulCore_field_correct F
    (innerNames r) r.mem (callState r σ a b out) (h.mulInput ha hb ho) heq hpq hm
  have hsout : Problem18IMPFieldPresentation20261001.slice F
      (callResult r σ a b out) (innerNames r) ((callState r σ a b out).vars (innerNames r).outBase)=
      bufferCoeffs F r (callResult r σ a b out) out := by
    funext i
    change ((callResult r σ a b out).arrs r.scratch).getD
      ((callState r σ a b out).vars (innerNames r).outBase+i.val) 0=_
    rw [hav.2.2]
    rfl
  have hsa : Problem18IMPFieldPresentation20261001.slice F (callState r σ a b out)
      (innerNames r) ((callState r σ a b out).vars (innerNames r).aBase)=bufferCoeffs F r σ a := by
    funext i
    change (σ.arrs r.scratch).getD ((callState r σ a b out).vars (innerNames r).aBase+i.val) 0=_
    rw [hav.1]
    rfl
  have hsb : Problem18IMPFieldPresentation20261001.slice F (callState r σ a b out)
      (innerNames r) ((callState r σ a b out).vars (innerNames r).bBase)=bufferCoeffs F r σ b := by
    funext i
    change (σ.arrs r.scratch).getD ((callState r σ a b out).vars (innerNames r).bBase+i.val) 0=_
    rw [hav.2.1]
    rfl
  change _ ∧ _ at hc
  change Problem18IMPFieldPresentation20261001.decode F (bufferCoeffs F r (callResult r σ a b out) out)=
    Problem18IMPFieldPresentation20261001.decode F (bufferCoeffs F r σ a)*
    Problem18IMPFieldPresentation20261001.decode F (bufferCoeffs F r σ b) ∧ _
  have hc':=hc.2
  change Problem18IMPFieldPresentation20261001.decode F
      (Problem18IMPFieldPresentation20261001.slice F (callResult r σ a b out) (innerNames r)
        ((callState r σ a b out).vars (innerNames r).outBase)) = _ ∧ _ at hc'
  rw [hsout,hsa,hsb] at hc'
  have hcan:=hc'.2
  change Problem18IMPFieldPresentation20261001.Canonical F
      (Problem18IMPFieldPresentation20261001.slice F (callResult r σ a b out) (innerNames r)
        ((callState r σ a b out).vars (innerNames r).outBase)) at hcan
  rw [hsout] at hcan
  exact ⟨hc'.1,hcan⟩

theorem BufferInput.multiply_memory {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {a b out : Nat} (ha : a∈[2,3,4]) (hb : b∈[2,3,4]) (ho : out∈[2,3,4]) :
    (callResult r σ a b out).arrs r.mem=σ.arrs r.mem := by
  have hr:=mulCore_run (h.mulInput ha hb ho)
  exact (run_frame hr).2.1 r.mem (by
    simp [arrayWrites,mulCore,initAccumulator,storeLoop,storeBody,hornerIteration,
      workNames,finishNames,innerNames,h.separate])

theorem BufferInput.multiply_other {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {a b out n : Nat} (ha : a∈[2,3,4]) (hb : b∈[2,3,4]) (ho : out∈[2,3,4])
    (hn : n∈[2,3,4]) (hne : n≠out) :
    bufferCoeffs F r (callResult r σ a b out) n=bufferCoeffs F r σ n := by
  have hs (x : String) (hx : x∈scalarNames r):
      (callState r σ a b out).vars x=σ.vars x := callState_shared h.private_names σ a b out x hx
  have heq:(callState r σ a b out).vars (innerNames r).e=F.e:=
    (hs r.e (by simp [scalarNames])).trans h.degree
  have hov: (callState r σ a b out).vars (innerNames r).outBase=out*F.e:=by
    simpa only [h.degree] using (callState_arguments h.inner_names σ a b out).2.2
  have hnb:2≤n ∧ n≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hn; omega
  funext i
  apply completed_read_preserved (h.mulInput ha hb ho) r.scratch (n*F.e+i.val)
  · change n*F.e+i.val < (σ.arrs r.scratch).length
    have hf:=h.scratch_fit; have hi:=i.isLt; nlinarith
  · right; rw [heq]; nlinarith
  · right
    rw [heq,hov]
    have hi:=i.isLt
    rcases lt_or_gt_of_ne hne with hl|hl
    · left; nlinarith
    · right; nlinarith

/-- A concrete multiplication preserves the materialized power-state invariant. -/
theorem BufferInput.multiply_preserves {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {a b out : Nat} (ha : a∈[2,3,4]) (hb : b∈[2,3,4]) (ho : out∈[2,3,4]) :
    BufferInput F r B (callResult r σ a b out) := by
  have hv (x : String) (hx : x∈scalarNames r):
      (callResult r σ a b out).vars x=σ.vars x :=
    callResult_vars r σ a b out x (h.private_names x hx)
  refine {
    degree:=(hv r.e (by simp [scalarNames])).trans h.degree,
    prime:=(hv r.p (by simp [scalarNames])).trans h.prime,
    separate:=h.separate, outer_names:=h.outer_names,inner_names:=h.inner_names,
    private_names:=h.private_names,arithmetic_word:=h.arithmetic_word,
    memory_word:=?_,scratch_word:=?_,scratch_fit:=?_,modulus_fit:=?_,modulus_value:=?_,
    buffer_canonical:=?_,exponent_word:=?_ }
  · rw [callResult_lengths]; exact h.memory_word
  · rw [callResult_lengths]; exact h.scratch_word
  · rw [callResult_lengths]; exact h.scratch_fit
  · rw [hv r.modBase (by simp [scalarNames]),callResult_lengths]; exact h.modulus_fit
  · intro i
    unfold sourceCoeff
    rw [hv r.modBase (by simp [scalarNames]),h.multiply_memory ha hb ho]
    exact h.modulus_value i
  · intro n hn j hj
    by_cases heq:n=out
    · subst n
      exact (h.multiply_value ha hb ho).2 ⟨j,hj⟩
    · have hh:=congrFun (h.multiply_other ha hb ho hn heq) ⟨j,hj⟩
      exact hh.trans_lt (h.buffer_canonical n hn j hj)
  · rw [hv r.exponent (by simp [scalarNames])]; exact h.exponent_word

def copyResult (r : FieldNames) (σ : Env) (src out : Nat) : Env :=
  pointState (callState r σ src src out) (innerNames r)
    (resultValues (callState r σ src src out) (innerNames r) .copy) (σ.vars r.e)

theorem copyResult_vars (r : FieldNames) (σ : Env) (src out : Nat) (x : String)
    (hx : x∉callWrites r) : (copyResult r σ src out).vars x=σ.vars x := by
  have hh:=hx
  simp only [callWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
  have hi:x≠(innerNames r).i:=by tauto
  simpa [copyResult,pointState,hi] using
    callState_vars r σ src src out x (by tauto) (by tauto) (by tauto)

theorem copyResult_lengths (r : FieldNames) (σ : Env) (src out : Nat) (arr : String) :
    ((copyResult r σ src out).arrs arr).length=(σ.arrs arr).length := by
  exact pointState_array_length _ _ _ _ _

theorem BufferInput.copyInput {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {src out : Nat} (hs : src∈[2,3,4]) (ho : out∈[2,3,4]) (hne : src≠out) :
    Problem18IMPFieldPresentation20261001.PointInput F (innerNames r) B
      (callState r σ src src out) := by
  have hm:=h.mulInput hs hs ho
  have hn:=h.inner_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hn
  have heq:(callState r σ src src out).vars (innerNames r).e=F.e:=
    (callState_shared h.private_names σ src src out r.e (by simp [scalarNames])).trans h.degree
  have hpq:(callState r σ src src out).vars (innerNames r).p=F.p:=
    (callState_shared h.private_names σ src src out r.p (by simp [scalarNames])).trans h.prime
  have hav:=callState_arguments h.inner_names σ src src out
  rw [h.degree] at hav
  have hdis : (callState r σ src src out).vars (innerNames r).outBase+
      (callState r σ src src out).vars (innerNames r).e ≤
        (callState r σ src src out).vars (innerNames r).aBase ∨
      (callState r σ src src out).vars (innerNames r).aBase+
        (callState r σ src src out).vars (innerNames r).e ≤
          (callState r σ src src out).vars (innerNames r).outBase := by
    rw [hav.1,hav.2.2,heq]
    rcases lt_or_gt_of_ne hne with hl|hl
    · right; nlinarith
    · left; nlinarith
  refine {
    degree:=heq,prime:=hpq,names:=?_,degree_word:=?_,
    arithmetic_word:=hm.arithmetic_word,memory_word:=hm.memory_word,
    first_fits:=hm.first_fit,second_fits:=hm.second_fit,output_fits:=hm.output_fit,
    first_disjoint:=hdis,second_disjoint:=?_,first_canonical:=?_,second_canonical:=?_ }
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto
  · rw [heq]; have hf:=h.scratch_fit; have hw:=h.scratch_word; omega
  · simpa only [hav.1,hav.2.1] using hdis
  · intro i
    simpa only [hpq,sourceCoeff,Problem18IMPFieldPresentation20261001.slice] using
      (hm.coefficients i.val (by simpa only [heq] using i.isLt)).1
  · intro i
    simpa only [hpq,sourceCoeff,Problem18IMPFieldPresentation20261001.slice] using
      (hm.coefficients i.val (by simpa only [heq] using i.isLt)).2.1

theorem BufferInput.copy_run {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {src out : Nat} (hs : src∈[2,3,4]) (ho : out∈[2,3,4]) (hne : src≠out) :
    Run B (copyInto r src out) σ (copyResult r σ src out) (1200*(F.e+1)) := by
  have hi:=h.copyInput hs ho hne
  have hn:=h.private_names r.e (by simp [scalarNames])
  simp only [callWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have hsb:2 ≤ src ∧ src≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs; omega
  have hob:2≤out ∧ out≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ho; omega
  have he:=F.degree_pos
  have hf:=h.scratch_fit
  have hw:=h.scratch_word
  have hsetup:=callSetup_run r (B:=B) σ src src out ⟨by tauto,by tauto⟩
    (by rw [h.degree]; omega) (by omega)
    (by rw [h.degree]; constructor; nlinarith; constructor <;> nlinarith)
  have hc : ∀j<(callState r σ src src out).vars (innerNames r).e,
      ((callState r σ src src out).arrs (innerNames r).mem).getD
        ((callState r σ src src out).vars (innerNames r).aBase+j) 0<
          (callState r σ src src out).vars (innerNames r).p ∧
      ((callState r σ src src out).arrs (innerNames r).mem).getD
        ((callState r σ src src out).vars (innerNames r).bBase+j) 0<
          (callState r σ src src out).vars (innerNames r).p := by
    intro j hj
    exact ⟨((h.mulInput hs hs ho).coefficients j hj).1,
      ((h.mulInput hs hs ho).coefficients j hj).2.1⟩
  have hr:=pointRoutine_run (B:=B) (innerNames r) .copy (callState r σ src src out)
    hi.names (by rw [hi.prime]; exact F.prime.pos) hi.degree_word hi.arithmetic_word
    hi.memory_word hi.first_fits hi.second_fits hi.output_fits hi.first_disjoint
    hi.second_disjoint hc
  have heq:(callState r σ src src out).vars (innerNames r).e=σ.vars r.e:=
    callState_shared h.private_names σ src src out r.e (by simp [scalarNames])
  rw [heq] at hr
  exact (hsetup.seq hr).mono (by rw [h.degree]; omega)

theorem BufferInput.copy_value {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {src out : Nat} (hs : src∈[2,3,4]) (ho : out∈[2,3,4]) (hne : src≠out) :
    bufferValue F r (copyResult r σ src out) out=bufferValue F r σ src ∧
      Problem18IMPFieldPresentation20261001.Canonical F
        (bufferCoeffs F r (copyResult r σ src out) out) := by
  have hi:=h.copyInput hs ho hne
  have hd:=Problem18IMPFieldPresentation20261001.pointState_decodes F (innerNames r) .copy
    (callState r σ src src out) hi.degree hi.prime hi.output_fits hi.first_canonical hi.second_canonical
  have hc:=Problem18IMPFieldPresentation20261001.pointState_canonical F (innerNames r) .copy
    (callState r σ src src out) hi.degree hi.prime hi.output_fits hi.first_canonical
  have heq:(callState r σ src src out).vars (innerNames r).e=σ.vars r.e:=
    callState_shared h.private_names σ src src out r.e (by simp [scalarNames])
  have hav:=callState_arguments h.inner_names σ src src out
  rw [h.degree] at hav
  rw [heq] at hd hc
  have hsout : Problem18IMPFieldPresentation20261001.slice F (copyResult r σ src out)
      (innerNames r) ((callState r σ src src out).vars (innerNames r).outBase)=
      bufferCoeffs F r (copyResult r σ src out) out := by
    funext i
    change ((copyResult r σ src out).arrs r.scratch).getD
      ((callState r σ src src out).vars (innerNames r).outBase+i.val) 0=_
    rw [hav.2.2]
    rfl
  have hsa : Problem18IMPFieldPresentation20261001.slice F (callState r σ src src out)
      (innerNames r) ((callState r σ src src out).vars (innerNames r).aBase)=bufferCoeffs F r σ src := by
    funext i
    change (σ.arrs r.scratch).getD ((callState r σ src src out).vars (innerNames r).aBase+i.val) 0=_
    rw [hav.1]
    rfl
  change Problem18IMPFieldPresentation20261001.decode F
      (Problem18IMPFieldPresentation20261001.slice F (copyResult r σ src out) (innerNames r)
        ((callState r σ src src out).vars (innerNames r).outBase)) =
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F (callState r σ src src out) (innerNames r)
          ((callState r σ src src out).vars (innerNames r).aBase)) at hd
  change Problem18IMPFieldPresentation20261001.Canonical F
      (Problem18IMPFieldPresentation20261001.slice F (copyResult r σ src out) (innerNames r)
        ((callState r σ src src out).vars (innerNames r).outBase)) at hc
  rw [hsout,hsa] at hd
  rw [hsout] at hc
  exact ⟨hd,hc⟩

theorem BufferInput.copy_memory {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ) (src out : Nat) :
    (copyResult r σ src out).arrs r.mem=σ.arrs r.mem := by
  simp [copyResult,pointState,innerNames,h.separate,callState]

theorem BufferInput.copy_other {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {src out n : Nat} (hn : n∈[2,3,4]) (hne : n≠out) :
    bufferCoeffs F r (copyResult r σ src out) n=bufferCoeffs F r σ n := by
  have hov: (callState r σ src src out).vars (innerNames r).outBase=out*F.e:=by
    simpa only [h.degree] using (callState_arguments h.inner_names σ src src out).2.2
  have hnb:2≤n ∧ n≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hn; omega
  funext i
  apply pointState_read_preserved (innerNames r) (callState r σ src src out) _ (σ.vars r.e)
    (n*F.e+i.val) r.scratch
  · change n*F.e+i.val < (σ.arrs r.scratch).length
    have hf:=h.scratch_fit; have hi:=i.isLt; nlinarith
  · right
    rw [h.degree,hov]
    have hi:=i.isLt
    rcases lt_or_gt_of_ne hne with hl|hl
    · left; nlinarith
    · right; nlinarith

theorem BufferInput.copy_preserves {K : Type} [Field K]
    {F : Problem18AllFormatRoot20260930.FieldPresentation K}
    {r : FieldNames} {B : Nat} {σ : Env} (h : BufferInput F r B σ)
    {src out : Nat} (hs : src∈[2,3,4]) (ho : out∈[2,3,4]) (hne : src≠out) :
    BufferInput F r B (copyResult r σ src out) := by
  have hv (x : String) (hx : x∈scalarNames r):
      (copyResult r σ src out).vars x=σ.vars x :=
    copyResult_vars r σ src out x (h.private_names x hx)
  refine {
    degree:=(hv r.e (by simp [scalarNames])).trans h.degree,
    prime:=(hv r.p (by simp [scalarNames])).trans h.prime,
    separate:=h.separate, outer_names:=h.outer_names,inner_names:=h.inner_names,
    private_names:=h.private_names,arithmetic_word:=h.arithmetic_word,
    memory_word:=?_,scratch_word:=?_,scratch_fit:=?_,modulus_fit:=?_,modulus_value:=?_,
    buffer_canonical:=?_,exponent_word:=?_ }
  · rw [copyResult_lengths]; exact h.memory_word
  · rw [copyResult_lengths]; exact h.scratch_word
  · rw [copyResult_lengths]; exact h.scratch_fit
  · rw [hv r.modBase (by simp [scalarNames]),copyResult_lengths]; exact h.modulus_fit
  · intro i
    unfold sourceCoeff
    rw [hv r.modBase (by simp [scalarNames]),h.copy_memory]
    exact h.modulus_value i
  · intro n hn j hj
    by_cases heq:n=out
    · subst n
      exact (h.copy_value hs ho hne).2 ⟨j,hj⟩
    · have hh:=congrFun (h.copy_other (src:=src) hn heq) ⟨j,hj⟩
      exact hh.trans_lt (h.buffer_canonical n hn j hj)
  · rw [hv r.exponent (by simp [scalarNames])]; exact h.exponent_word

theorem binary_step_invariant {K : Type*} [Monoid K] (acc base : K) (n : Nat) :
    (if n%2=1 then acc*base else acc)*(base*base)^(n/2)=acc*base^n := by
  have hn : base^n=base^(n%2)*(base*base)^(n/2) := by
    calc base^n=base^(n%2+2*(n/2)) := congrArg (base^·) (Nat.mod_add_div n 2).symm
         _ = _ := by rw [pow_add,pow_mul,pow_two]
  rw [hn]
  rcases Nat.mod_two_eq_zero_or_one n with he|he <;> simp [he,mul_assoc]

theorem finiteField_inverse_power {K : Type*} [Field K] [Fintype K] (x : K) :
    x^(2*Fintype.card K-3)=x⁻¹ := by
  have hq:2 ≤ Fintype.card K:=Fintype.one_lt_card
  have he:0<2*Fintype.card K-3:=by omega
  by_cases hx:x=0
  · simp [hx,Nat.ne_of_gt he]
  · have hp:=FiniteField.pow_card_sub_one_eq_one x hx
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx,←pow_succ]
    have hn:(2*Fintype.card K-3)+1=(Fintype.card K-1)*2:=by omega
    rw [hn,pow_mul,hp,one_pow]

end Mathproof.Problem18IMPFieldPower20261001
end

-- Module 708/1686: Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
Field: Groebner bases and polynomial normal forms.
Index: leading ideals, divisibility, reductions, Buchberger criterion,
reduced bases, canonical remainders, and standard monomial independence.

MEASURED coverage scan, 2026-09-08, USES 60 / FEEDS 40 / SHARES 6 40:
  MonomialOrder: 1/0/0; USES total 217; SHARES 0 features, 0 neighbors.
  MonomialOrder.degree: 0/0/0; USES total 103; SHARES 3 features, 40 neighbors.
  MonomialOrder.leadingCoeff: 0/0/0; total 52; SHARES 2 features, 40 neighbors.
  MonomialOrder.leadingTerm: 0/0/0; total 29; SHARES 2 features, 40 neighbors.
  MonomialOrder.sPolynomial: 0/0/0; total 18; SHARES 2 features, 40 neighbors.
Counts refer only to returned project-module consumers. The empty structural
result for MonomialOrder itself is inconclusive; the other four are informative.

Eight candidate fields were tested before selection; USES counts below:
- Groebner bases: RETAINED, 1,0,0,0,0 for the five anchors above.
- Tropical algebra: DEFERRED, 0,0,0,0,missing for Tropical, Tropical.trop,
  Tropical.untrop, Tropical.instCommSemiring, Tropical.instLinearOrder.
- Exterior algebra: REJECTED, 0,0,60,0,0 for ExteriorAlgebra,
  ExteriorAlgebra.lift, AlternatingMap, CliffordAlgebra, CliffordAlgebra.lift.
- Quadratic forms: REJECTED, 1,4,2,0,0 for QuadraticForm, QuadraticMap,
  QuadraticMap.polar, QuadraticMap.Isometry, QuadraticMap.IsometryEquiv.
- Matroids: REJECTED, 23,5,4,3,9 for Matroid, Matroid.Indep,
  Matroid.IsBase, Matroid.IsCircuit, Matroid.closure.
- Valuation filtrations: REJECTED, 45,0,0,0,0 for AddValuation,
  AddValuation.map_zero, AddValuation.map_one, AddValuation.map_mul,
  AddValuation.map_add; already in the ledger.
- Centralizers: REJECTED, 2,10,0,17,33 for Algebra.IsCentral, IsSimpleRing,
  Subalgebra.centralizer, AlgEquiv, CSA; already in the ledger.
- Coalgebras: REJECTED, 0,0,47,0,0 for Coalgebra, Bialgebra, HopfAlgebra,
  Bialgebra.comulAlgHom, IsGroupLikeElem; elements/integrals already recorded.
All existing anchors also returned zero project matches in FEEDS and SHARES.
"Missing" denotes an exact identifier miss, not a proof of missing foundations.

MEASURED smallest-case checks, lexicographic order x > y over F_3:
All 729 polynomials supported on {1,x,y,x^2,xy,y^2} passed reduction checks
against H={x-y,y^2-1}. Two reduction orders gave the same remainder, obtained
independently by sending x^a*y^b to y^((a+b) mod 2).
The empty basis and the monomial basis {x,y} were checked first.
Total: 2916 reductions, 256 exponent/lcm checks, all four S-pairs of H.
Standard monomials of H are 1,y. Finite checks do not prove universal
existence, uniqueness, termination, or Buchberger's criterion.

DEAD: arbitrary generators need not have unique reduced remainders.
For G={xy-1,y^2-1}, xy^2 reduces either to y or to x.
DEAD: replace the Buchberger reduction test by S-polynomial ideal membership.
The S-polynomial x-y equals y*(xy-1)-x*(y^2-1), hence lies in the ideal,
but is nonzero and irreducible by G. Ideal membership alone is vacuous here.

PROVED marks kernel-checked statements. [Release note: the original module also stated
twelve FOLKLORE textbook facts as `axiom`s; none is used by the proof, and they are omitted
from this release together with the one lemma derived from them. The facts the proof needs
are proved in the Problem18BoundedGroebner*/Buchberger* sections (`*_checked`).]
Reference: David Cox, John Little, Donal O'Shea (2015), Ideals, Varieties,
and Algorithms, fourth edition, Chapter 2 (division and Groebner bases),
Chapter 5 (standard monomials). Buchberger's criterion: Bruno Buchberger
(1965), doctoral dissertation, algorithm for a basis of a residue-class ring.
-/

namespace Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

noncomputable section
universe u v
variable {σ : Type u} {K : Type v} [Field K] (m : MonomialOrder σ)

/-- Coordinatewise exponent comparison, expressing monomial divisibility. -/
def ExponentDivides (d e : Finsupp σ Nat) : Prop :=
  ∀ i : σ, d i ≤ e i

/-- The ideal generated by a family of polynomials. -/
def generatedIdeal (G : Set (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span G

/-- The ideal generated by the leading terms of a family. -/
def leadingIdeal (G : Set (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.image m.leadingTerm G)

/-- The initial ideal of a polynomial ideal. -/
def initialIdeal (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  leadingIdeal m (I : Set (MvPolynomial σ K))

/-- A Groebner basis is defined by divisibility of every nonzero ideal element's
leading monomial by that of a nonzero generator. Zero generators are allowed. -/
def IsGroebner (G : Set (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ generatedIdeal G, f ≠ 0 →
    ∃ g ∈ G, g ≠ 0 ∧ ExponentDivides (m.degree g) (m.degree f)

/-- The monomials outside the leading monomial ideal. -/
def standardMonomials (G : Set (MvPolynomial σ K)) : Set (Finsupp σ Nat) :=
  {d | ∀ g ∈ G, g ≠ 0 → ¬ ExponentDivides (m.degree g) d}

/-- Every monomial occurring in a reduced polynomial is standard. -/
def IsReduced (G : Set (MvPolynomial σ K)) (r : MvPolynomial σ K) : Prop :=
  ∀ d ∈ r.support, d ∈ standardMonomials m G

/-- An algebraic normal-form certificate; uniqueness requires a Groebner basis. -/
def NormalForm (G : Set (MvPolynomial σ K)) (f r : MvPolynomial σ K) : Prop :=
  f - r ∈ generatedIdeal G ∧ IsReduced m G r

/-- Subtract the multiple of g that cancels f's term at exponent d.
The validity conditions for this formula belong to OneStep. -/
def reductionStep (f g : MvPolynomial σ K) (d : Finsupp σ Nat) :
    MvPolynomial σ K :=
  f - MvPolynomial.monomial (d - m.degree g)
    (f.coeff d / m.leadingCoeff g) * g

/-- A permitted reduction cancels an actually present term by a nonzero generator. -/
def OneStep (G : Set (MvPolynomial σ K)) (f r : MvPolynomial σ K) : Prop :=
  ∃ g ∈ G, g ≠ 0 ∧ ∃ d ∈ f.support,
    ExponentDivides (m.degree g) d ∧ r = reductionStep m f g d

/-- A finite, possibly empty, sequence of polynomial reductions. -/
def Reduces (G : Set (MvPolynomial σ K)) (f r : MvPolynomial σ K) : Prop :=
  Relation.ReflTransGen (OneStep m G) f r

/-- Existence of a reduction sequence ending at zero. -/
def ReducesToZero (G : Set (MvPolynomial σ K)) (f : MvPolynomial σ K) : Prop :=
  Reduces m G f 0

/-- Buchberger's pair condition, using Mathlib's coefficient-cleared S-polynomial. -/
def BuchbergerCriterion (G : Set (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ G, ∀ g ∈ G, f ≠ 0 → g ≠ 0 →
    ReducesToZero m G (m.sPolynomial f g)

/-- A finite, monic family reduced with respect to every other family member. -/
def IsReducedBasis (G : Set (MvPolynomial σ K)) : Prop :=
  G.Finite ∧ ∀ g ∈ G, m.Monic g ∧ IsReduced m {h | h ∈ G ∧ h ≠ g} g

/-- A finite, monic family with pairwise incomparable leading monomials. -/
def IsMinimalBasis (G : Set (MvPolynomial σ K)) : Prop :=
  G.Finite ∧ ∀ g ∈ G, m.Monic g ∧
    ∀ h ∈ G, h ≠ g → ¬ ExponentDivides (m.degree h) (m.degree g)

/-- A Groebner basis together with the ideal it presents. -/
def IsBasisFor (I : Ideal (MvPolynomial σ K)) (G : Set (MvPolynomial σ K)) : Prop :=
  IsGroebner m G ∧ generatedIdeal G = I

end
end Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
end

-- Module 709/1686: Mathproof.Meta.Problem18BoundedControlledDickson20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# A controlled Dickson tree for uniform completion bounds

Contribution to the unchanged bounded solver target: histories of fresh leading
exponents whose coordinates obey the coefficient-independent doubling bound form
a finitely branching well-founded tree. Consequently all such histories have a
single length bound depending only on the variable type and the numerical degree
parameter.

Falsifier: an infinite fresh history, an extension that fails to strictly enlarge
its exponent ideal, an infinite bounded-coordinate child set, or controlled
histories of arbitrarily large length.
-/

namespace Mathproof.Meta.Problem18BoundedControlledDickson20260930

open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

universe u v

variable {σ : Type u} [Finite σ]

abbrev Exponent (σ : Type u) := Finsupp σ Nat

/-- A newest-first history extension. The newly prepended exponent is not
divisible by any exponent already in the history. -/
def FreshExtension (new old : List (Exponent σ)) : Prop :=
  ∃ a : Exponent σ, new = a :: old ∧
    ∀ b ∈ old, ¬ ExponentDivides b a

/-- The additive monomial ideal generated by a finite exponent history. -/
noncomputable def exponentIdeal (l : List (Exponent σ)) :
    AddSemigroupIdeal (Exponent σ) := by
  classical
  exact AddSemigroupIdeal.closure (l.toFinset : Set (Exponent σ))

/-- Prepending a fresh exponent strictly enlarges the generated monomial ideal. -/
theorem exponentIdeal_lt_of_freshExtension
    {new old : List (Exponent σ)} (h : FreshExtension new old) :
    exponentIdeal old < exponentIdeal new := by
  classical
  rcases h with ⟨a, rfl, hfresh⟩
  have hmono : exponentIdeal old ≤ exponentIdeal (a :: old) := by
    apply AddSemigroupIdeal.closure_mono
    intro z hz
    simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff]
    exact Or.inr hz
  refine lt_of_le_of_ne hmono ?_
  intro heq
  have ha_new : a ∈ exponentIdeal (a :: old) := by
    apply AddSemigroupIdeal.subset_closure
    simp [exponentIdeal]
  have ha_old : a ∈ exponentIdeal old := by
    rw [heq]
    exact ha_new
  rw [exponentIdeal, AddSemigroupIdeal.mem_closure''] at ha_old
  rcases ha_old with ⟨y, z, hz, hyz⟩
  have hzold : z ∈ old := by
    simpa using hz
  apply hfresh z hzold
  intro i
  rw [← hyz]
  simpa using Nat.le_add_left (z i) (y i)

/-- Fresh history extension is well-founded, because every extension strictly
enlarges a monomial ideal and those ideals satisfy ACC by Dickson's lemma. -/
theorem freshExtension_wellFounded :
    WellFounded (FreshExtension (σ := σ)) := by
  have hwf :
      WellFounded ((· > ·) :
        AddSemigroupIdeal (Exponent σ) ->
        AddSemigroupIdeal (Exponent σ) -> Prop) :=
    wellFounded_gt
  apply (WellFounded.onFun (f := exponentIdeal (σ := σ)) hwf).mono
  intro new old h
  exact exponentIdeal_lt_of_freshExtension h

/-- The numerical control used in the completion proof: at history length j,
the next exponent lies coordinatewise below d * 2^(j+1). -/
def ControlledExtension (d : Nat) (new old : List (Exponent σ)) : Prop :=
  ∃ a : Exponent σ, new = a :: old ∧
    (∀ b ∈ old, ¬ ExponentDivides b a) ∧
    ∀ i : σ, a i ≤ d * 2 ^ (old.length + 1)

/-- Controlled extension inherits well-foundedness from fresh extension. -/
theorem controlledExtension_wellFounded (d : Nat) :
    WellFounded (ControlledExtension (σ := σ) d) :=
  freshExtension_wellFounded.mono fun _ _ h => ⟨h.choose, h.choose_spec.1,
    h.choose_spec.2.1⟩

/-- Exponents in a fixed coordinate box form a finite type. -/
def BoundedExponent (B : Nat) :=
  {a : Exponent σ // ∀ i : σ, a i ≤ B}

noncomputable instance boundedExponent_finite (B : Nat) :
    Finite (BoundedExponent (σ := σ) B) := by
  classical
  let enc : BoundedExponent (σ := σ) B -> (σ -> Fin (B + 1)) :=
    fun a i => ⟨a.1 i, Nat.lt_succ_iff.mpr (a.2 i)⟩
  apply Finite.of_injective enc
  intro a b hab
  apply Subtype.ext
  ext i
  exact congrArg (fun x : Fin (B + 1) => (x : Nat)) (congrFun hab i)

/-- Every controlled history has only finitely many immediate extensions. -/
theorem controlledExtension_finite (d : Nat) (old : List (Exponent σ)) :
    {new | ControlledExtension d new old}.Finite := by
  classical
  let B := d * 2 ^ (old.length + 1)
  apply (Set.finite_range
    (fun a : BoundedExponent (σ := σ) B => (a.1 :: old))).subset
  intro new hnew
  rcases hnew with ⟨a, rfl, _hfresh, hbound⟩
  exact ⟨⟨a, hbound⟩, rfl⟩

/-- In a well-founded finitely branching relation, the set of descendants of
any root is finite. -/
theorem finite_reflTransGen_predecessors
    {α : Type v} {r : α -> α -> Prop}
    (hwf : WellFounded r) (hfinite : ∀ x, {y | r y x}.Finite)
    (x : α) :
    {y | Relation.ReflTransGen r y x}.Finite := by
  induction x using hwf.induction with
  | h x ih =>
      have hpred : {z | r z x}.Finite := hfinite x
      have hunion :
          (⋃ z : {z // r z x},
            {y | Relation.ReflTransGen r y z.1}).Finite := by
        letI : Finite {z // r z x} := hpred.to_subtype
        exact Set.finite_iUnion fun z => ih z.1 z.2
      apply ((Set.finite_singleton x).union hunion).subset
      intro y hy
      rcases Relation.ReflTransGen.cases_tail hy with hxy | ⟨z, hyz, hzx⟩
      · exact Set.mem_union_left _ hxy.symm
      · apply Set.mem_union_right
        exact Set.mem_iUnion.2 ⟨⟨z, hzx⟩, hyz⟩

/-- The controlled bad-sequence tree has a single coefficient-independent
height bound. This is the length bound needed for the doubling-degree argument. -/
theorem exists_controlled_history_length_bound (d : Nat) :
    ∃ T : Nat, ∀ l : List (Exponent σ),
      Relation.ReflTransGen (ControlledExtension (σ := σ) d) l [] ->
      l.length ≤ T := by
  have hdesc :
      {l | Relation.ReflTransGen (ControlledExtension (σ := σ) d) l []}.Finite :=
    finite_reflTransGen_predecessors
      (controlledExtension_wellFounded (σ := σ) d)
      (fun old : List (Exponent σ) => controlledExtension_finite (σ := σ) d old) []
  have hlength :
      (List.length '' {l | Relation.ReflTransGen (ControlledExtension (σ := σ) d) l []}).Finite :=
    hdesc.image List.length
  rcases hlength.bddAbove with ⟨T, hT⟩
  exact ⟨T, fun l hl => hT ⟨l, hl, rfl⟩⟩

end Mathproof.Meta.Problem18BoundedControlledDickson20260930
end

-- Module 710/1686: Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Executable controlled-level enumeration

Contribution to the unchanged bounded solver target: for N variables this file
explicitly enumerates every controlled fresh-exponent history at each length.
The least empty level is defined by executable Nat.find, and every controlled
history has length strictly below it. Thus the coefficient-independent completion
bound is a terminating search over finite levels, rather than an arbitrarily
chosen witness.

Falsifier: a bounded exponent omitted from the explicit box, a controlled child
omitted from the next level, a controlled history missing from its length level,
or a history at or beyond the computed first empty level.
-/

namespace Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Meta.Problem18BoundedControlledDickson20260930

abbrev FinExponent (N : Nat) := Finsupp (Fin N) Nat

/-- A fully computable conversion from a finite coordinate vector to a Finsupp. -/
def functionToExponent {N : Nat} (f : Fin N -> Nat) : FinExponent N where
  support := Finset.univ.filter (fun i => f i ≠ 0)
  toFun := f
  mem_support_toFun := by intro i; simp

/-- The explicit finite box of exponent vectors with every coordinate at most B. -/
def boundedExponentFinset (N B : Nat) : Finset (FinExponent N) :=
  (Finset.univ : Finset (Fin N -> Fin (B + 1))).image
    (fun f => functionToExponent (fun i => (f i : Nat)))

theorem mem_boundedExponentFinset_iff {N B : Nat} (a : FinExponent N) :
    a ∈ boundedExponentFinset N B ↔ ∀ i : Fin N, a i ≤ B := by
  constructor
  · intro ha i
    rcases Finset.mem_image.1 ha with ⟨f, _hf, rfl⟩
    simpa [functionToExponent] using (f i).isLt
  · intro ha
    let f : Fin N -> Fin (B + 1) :=
      fun i => ⟨a i, Nat.lt_succ_iff.mpr (ha i)⟩
    apply Finset.mem_image.2
    refine ⟨f, Finset.mem_univ f, ?_⟩
    ext i
    simp [functionToExponent, f]

/-- Computably decidable freshness against a finite history. -/
def FreshFor {N : Nat} (old : List (FinExponent N)) (a : FinExponent N) : Prop :=
  old.Forall (fun b => ¬ ExponentDivides b a)

instance freshFor_decidable {N : Nat} (old : List (FinExponent N)) :
    DecidablePred (FreshFor old) := fun a => by
  unfold FreshFor ExponentDivides
  infer_instance

/-- All controlled one-step extensions of a concrete history. -/
def controlledChildren (N d : Nat) (old : List (FinExponent N)) :
    Finset (List (FinExponent N)) :=
  ((boundedExponentFinset N (d * 2 ^ (old.length + 1))).filter
      (FreshFor old)).image
    (fun a => a :: old)

theorem mem_controlledChildren_iff {N d : Nat}
    {old new : List (FinExponent N)} :
    new ∈ controlledChildren N d old ↔ ControlledExtension d new old := by
  constructor
  · intro hnew
    rcases Finset.mem_image.1 hnew with ⟨a, ha, rfl⟩
    have haf := Finset.mem_filter.1 ha
    exact ⟨a, rfl, List.forall_iff_forall_mem.mp haf.2,
      (mem_boundedExponentFinset_iff a).1 haf.1⟩
  · rintro ⟨a, rfl, hfresh, hbound⟩
    apply Finset.mem_image.2
    exact ⟨a, Finset.mem_filter.2
      ⟨(mem_boundedExponentFinset_iff a).2 hbound,
        List.forall_iff_forall_mem.mpr hfresh⟩, rfl⟩

/-- The explicit finite level of all controlled histories of a given length. -/
def controlledLevel (N d : Nat) : Nat -> Finset (List (FinExponent N))
  | 0 => {[]}
  | n + 1 => (controlledLevel N d n).biUnion (controlledChildren N d)

/-- The level enumeration is exact: membership is equivalent to having that
length and being reachable from the empty history by controlled extensions. -/
theorem mem_controlledLevel_iff {N d n : Nat} (l : List (FinExponent N)) :
    l ∈ controlledLevel N d n ↔
      l.length = n ∧
      Relation.ReflTransGen (ControlledExtension d) l [] := by
  induction n generalizing l with
  | zero =>
      simp only [controlledLevel, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · intro hl
        subst l
        exact ⟨rfl, Relation.ReflTransGen.refl⟩
      · exact fun h => h.1
  | succ n ih =>
      constructor
      · intro hl
        rcases Finset.mem_biUnion.1 hl with ⟨old, hold, hlchild⟩
        have hold' := (ih old).1 hold
        have hstep := mem_controlledChildren_iff.1 hlchild
        rcases hstep with ⟨a, rfl, hfresh, hbound⟩
        exact ⟨by simp [hold'.1],
          Relation.ReflTransGen.head
            ⟨a, rfl, hfresh, hbound⟩ hold'.2⟩
      · rintro ⟨hlen, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨old, hstep, hrest⟩
        · subst l
          simp at hlen
        · rcases hstep with ⟨a, rfl, hfresh, hbound⟩
          have holdlen : old.length = n := by
            simpa using Nat.succ.inj hlen
          apply Finset.mem_biUnion.2
          refine ⟨old, (ih old).2 ⟨holdlen, hrest⟩, ?_⟩
          exact mem_controlledChildren_iff.2 ⟨a, rfl, hfresh, hbound⟩

/-- Some explicit controlled level is empty, by the verified uniform height
bound for the controlled Dickson tree. -/
theorem exists_empty_controlledLevel (N d : Nat) :
    ∃ n : Nat, controlledLevel N d n = ∅ := by
  obtain ⟨T, hT⟩ :=
    exists_controlled_history_length_bound (σ := Fin N) d
  refine ⟨T + 1, Finset.eq_empty_iff_forall_notMem.2 ?_⟩
  intro l hl
  have hs := (mem_controlledLevel_iff l).1 hl
  have hle := hT l hs.2
  rw [hs.1] at hle
  exact Nat.not_succ_le_self T hle

/-- The least empty controlled level. This definition executes finite level
enumeration until the first empty level; termination is supplied above. -/
def controlledDepth (N d : Nat) : Nat :=
  Nat.find (exists_empty_controlledLevel N d)

theorem controlledLevel_depth_eq_empty (N d : Nat) :
    controlledLevel N d (controlledDepth N d) = ∅ :=
  Nat.find_spec (exists_empty_controlledLevel N d)

/-- Once a controlled level is empty, every later level is empty. -/
theorem controlledLevel_empty_mono {N d n m : Nat}
    (hempty : controlledLevel N d n = ∅) (hnm : n ≤ m) :
    controlledLevel N d m = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simpa using hempty
  | succ k ih =>
      rw [Nat.add_succ, controlledLevel, ih]
      simp

/-- Every controlled history is shorter than the explicitly searched first
empty level. -/
theorem controlled_history_length_lt_depth {N d : Nat}
    {l : List (FinExponent N)}
    (hreach : Relation.ReflTransGen (ControlledExtension d) l []) :
    l.length < controlledDepth N d := by
  by_contra hlt
  have hdepth : controlledDepth N d ≤ l.length := Nat.le_of_not_gt hlt
  have hempty : controlledLevel N d l.length = ∅ :=
    controlledLevel_empty_mono
      (controlledLevel_depth_eq_empty N d) hdepth
  have hmem : l ∈ controlledLevel N d l.length :=
    (mem_controlledLevel_iff l).2 ⟨rfl, hreach⟩
  rw [hempty] at hmem
  simp at hmem

end Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
end

-- Module 712/1686: Mathproof.Meta.Problem18BoundedGroebnerFoundations20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual normal forms and finite Groebner bases, proved from Mathlib division
and Dickson's lemma. No folklore axiom of the imported vocabulary is used.
This closes the algebraic existence/uniqueness block, not the separate uniform
bounded completion algorithm or rational-point geometric estimate. -/
namespace Mathproof.Problem18BoundedGroebnerFoundations20260930
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open MvPolynomial
variable {σ K : Type*} [Field K]

/-- A reduced member of a Groebner ideal is zero. -/
theorem reduced_mem_eq_zero_checked (m : MonomialOrder σ)
    (G : Set (MvPolynomial σ K)) (hG : IsGroebner m G)
    (r : MvPolynomial σ K) (hr : IsReduced m G r)
    (hmem : r ∈ generatedIdeal G) : r = 0 := by
  by_contra hn
  obtain ⟨g, hg, hg0, hdiv⟩ := hG r hmem hn
  exact hr (m.degree r) (m.degree_mem_support hn) g hg hg0 hdiv

end Mathproof.Problem18BoundedGroebnerFoundations20260930
end

-- Module 713/1686: Mathproof.Meta.Problem18BuchbergerRepresentation20260930
-- Third-party (see NOTICE B7): Contains portions adapted from ten-proofs (https://github.com/openai/ten-proofs), Copyright (c) OpenAI, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Generic polynomial-representation lemmas extracted from registered
External/TenProofsLean433/MetricCodes.lean, namespace
MetricCodes.Spherical.HigherYoungCoprimeLeadingBuchberger. These lemmas do
not assume coprime leaders. They support the general critical-pair proof. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18BuchbergerRepresentation20260930

open MvPolynomial

def representationDegree {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) : m.syn :=
  g.support.sup fun i => m.toSyn (m.degree (b i * g i))

theorem degree_mul_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) (hi : g i ≠ 0) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  exact Finset.le_sup (f := fun j => m.toSyn (m.degree (b j * g j)))
    (Finsupp.mem_support_iff.mpr hi)

theorem degree_mul_le_representationDegree_all
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  classical
  by_cases hi : g i = 0
  · simp [hi]
  · exact degree_mul_le_representationDegree m b g i hi

theorem exists_minimalRepresentation
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p) :
    ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p ∧
      ∀ h : ι →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K) b h = p →
          representationDegree m b g ≤ representationDegree m b h := by
  obtain ⟨g, hg⟩ := exists_minimalFor_of_wellFoundedLT
    (fun g : ι →₀ MvPolynomial σ K =>
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (representationDegree m b) hrep
  exact ⟨g, hg.prop, fun h hh => hg.le hh⟩

theorem degree_linearCombination_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) :
    m.toSyn
      (m.degree (Finsupp.linearCombination (MvPolynomial σ K) b g)) ≤
        representationDegree m b g := by
  classical
  simpa [representationDegree, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul, mul_comm] using
      (m.degree_sum_le (s := g.support) (f := fun i => b i * g i))

theorem representationDegree_add_le
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g h : ι →₀ MvPolynomial σ K) :
    representationDegree m b (g + h) ≤
      representationDegree m b g ⊔ representationDegree m b h := by
  classical
  unfold representationDegree
  apply Finset.sup_le
  intro i _
  rw [Finsupp.add_apply, mul_add]
  exact le_trans m.degree_add_le
    (sup_le_sup (degree_mul_le_representationDegree_all m b g i)
      (degree_mul_le_representationDegree_all m b h i))

theorem representationDegree_lt_of_forall
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ i : ι, g i ≠ 0 →
      m.toSyn (m.degree (b i * g i)) < d) :
    representationDegree m b g < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  exact hterm i (Finsupp.mem_support_iff.mp hi)

theorem representationDegree_sum_lt
    {σ K ι α : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α)
    (g : α → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, representationDegree m b (g a) < d) :
    representationDegree m b (∑ a ∈ s, g a) < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [representationDegree] using hd
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt
        (representationDegree_add_le m b (g a) (∑ j ∈ s, g j))
        ((max_lt_iff).mpr
          ⟨hterm a (Finset.mem_insert_self _ _),
            ih (fun j hj => hterm j (Finset.mem_insert_of_mem hj))⟩)

theorem representationDegree_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b (∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply representationDegree_sum_lt m b s _ d hd
  intro a ha
  exact representationDegree_sum_lt m b t _ d hd (hterm a ha)

theorem representationDegree_add_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (r : ι →₀ MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hr : representationDegree m b r < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b
      (r + ∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply lt_of_le_of_lt
    (representationDegree_add_le m b r (∑ a ∈ s, ∑ a' ∈ t, g a a'))
  exact (max_lt_iff).mpr
    ⟨hr, representationDegree_sum_sum_lt m b s t g d hd hterm⟩

theorem exists_topRepresentationIndex
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hg : g ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  classical
  have hsupport : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
  obtain ⟨i, hi, hmax⟩ :=
    Finset.sup_mem_of_nonempty
      (f := fun j => m.toSyn (m.degree (b j * g j))) hsupport
  exact ⟨i, Finsupp.mem_support_iff.mp hi, hmax⟩

theorem exists_topRepresentationIndex_of_ne_zero
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hp : p ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  apply exists_topRepresentationIndex m b g
  intro hg
  subst g
  exact hp (by simpa using hrep.symm)

theorem exists_degree_le_of_representationImprovement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ≠ 0)
    (p : MvPolynomial σ K)
    (hp : p ≠ 0)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (himprove : ∀ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p →
      m.toSyn (m.degree p) < representationDegree m b g →
        ∃ h : ι →₀ MvPolynomial σ K,
          Finsupp.linearCombination (MvPolynomial σ K) b h = p ∧
          representationDegree m b h < representationDegree m b g) :
    ∃ i : ι, m.degree (b i) ≤ m.degree p := by
  obtain ⟨g, hg, hminimal⟩ := exists_minimalRepresentation m b p hrep
  have hbound : m.toSyn (m.degree p) ≤ representationDegree m b g := by
    simpa [hg] using degree_linearCombination_le_representationDegree m b g
  have hnot : ¬ m.toSyn (m.degree p) < representationDegree m b g := by
    intro hlt
    obtain ⟨h, hh, hstrict⟩ := himprove g hg hlt
    exact (not_lt_of_ge (hminimal h hh)) hstrict
  have hdegree : m.toSyn (m.degree p) = representationDegree m b g :=
    le_antisymm hbound (le_of_not_gt hnot)
  obtain ⟨i, hi, htop⟩ :=
    exists_topRepresentationIndex_of_ne_zero m b p g hg hp
  refine ⟨i, ?_⟩
  have heq : m.degree (b i * g i) = m.degree p :=
    m.toSyn.injective (htop.trans hdegree.symm)
  rw [m.degree_mul (hb i) hi] at heq
  rw [← heq]
  exact self_le_add_right _ _

theorem top_leading_multiple_sPolynomial_decomposition
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (B : Finset ι)
    (b q : ι → MvPolynomial σ K)
    (d : m.syn)
    (hd : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (q i) * b i)) = d ∨
        m.leadingTerm (q i) * b i = 0)
    (hsum : m.toSyn
      (m.degree (∑ i ∈ B, m.leadingTerm (q i) * b i)) < d) :
    ∃ c : ι → ι → K,
      (∑ i ∈ B, m.leadingTerm (q i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (MvPolynomial.monomial
            (m.degree (q i * b i) ⊔ m.degree (q j * b j) -
              m.degree (b i) ⊔ m.degree (b j))
            (m.leadingCoeff (q i) * m.leadingCoeff (q j)) *
            m.sPolynomial (b i) (b j)) := by
  obtain ⟨c, hc⟩ := m.sPolynomial_decomposition'
    (fun i => m.leadingTerm (q i) * b i) hd hsum
  refine ⟨c, ?_⟩
  simpa only [m.sPolynomial_leadingTerm_mul'] using hc

theorem top_leadingTerm_sum_degree_lt
    {σ K ι : Type*} [Field K] [DecidableEq σ]
    (m : MonomialOrder σ)
    (b g : ι → MvPolynomial σ K)
    (s : Finset ι) (D : σ →₀ ℕ)
    (hbound : ∀ i ∈ s,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D)
    (htotal : m.toSyn
      (m.degree (∑ i ∈ s, b i * g i)) < m.toSyn D) :
    m.toSyn (m.degree
      (∑ i ∈ s.filter
        (fun i => m.degree (b i * g i) = D),
        m.leadingTerm (g i) * b i)) < m.toSyn D := by
  classical
  let T : Finset ι := s.filter
    (fun i => m.degree (b i * g i) = D)
  let q : MvPolynomial σ K :=
    ∑ i ∈ T, m.leadingTerm (g i) * b i
  have hdegree : m.toSyn (m.degree q) ≤ m.toSyn D := by
    calc
      m.toSyn (m.degree q) ≤
          T.sup (fun i =>
            m.toSyn (m.degree (m.leadingTerm (g i) * b i))) :=
        m.degree_sum_le
      _ ≤ m.toSyn D := by
        apply Finset.sup_le
        intro i hi
        have hitop := (Finset.mem_filter.mp hi).2
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
  have hcoeff : q.coeff D =
      (∑ i ∈ s, b i * g i).coeff D := by
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    dsimp [q, T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hitop : m.degree (b i * g i) = D
    · simp only [hitop, ↓reduceIte]
      have hlead :
          m.degree (m.leadingTerm (g i) * b i) = D := by
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
      calc
        (m.leadingTerm (g i) * b i).coeff D =
            m.leadingCoeff (m.leadingTerm (g i) * b i) := by
              rw [MonomialOrder.leadingCoeff, hlead]
        _ = m.leadingCoeff (b i * g i) := by
              simp [m.leadingCoeff_mul, mul_comm]
        _ = (b i * g i).coeff D := by
              rw [MonomialOrder.leadingCoeff, hitop]
    · simp only [hitop, ↓reduceIte]
      have hlt : m.toSyn (m.degree (b i * g i)) < m.toSyn D :=
        lt_of_le_of_ne (hbound i hi) (by
          intro h
          exact hitop (m.toSyn.injective h))
      exact (m.coeff_eq_zero_of_lt hlt).symm
  have hcoeffzero : q.coeff D = 0 := by
    rw [hcoeff]
    exact m.coeff_eq_zero_of_lt htotal
  have hD : D ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at htotal
    exact (not_lt_bot htotal)
  apply lt_of_le_of_ne hdegree
  intro heq
  have hdeg : m.degree q = D := m.toSyn.injective heq
  have hq : q ≠ 0 := by
    intro hzero
    apply hD
    simpa [hzero] using hdeg.symm
  exact (m.coeff_degree_ne_zero_iff.mpr hq)
    (by simpa [hdeg] using hcoeffzero)

theorem representationDegree_strip_top_leading_terms_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (d : m.syn)
    (hd : (⊥ : m.syn) < d)
    (hb : ∀ i : ι, b i ≠ 0)
    (hbound : ∀ i : ι,
      m.toSyn (m.degree (b i * g i)) ≤ d)
    (hB : ∀ i : ι,
      i ∈ B ↔ g i ≠ 0 ∧ m.toSyn (m.degree (b i * g i)) = d) :
    representationDegree m b
      (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  have hcoefficient :
      (g - ∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i ≠ 0 :=
    Finsupp.mem_support_iff.mp hi
  have hslice :
      (∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i =
        if i ∈ B then m.leadingTerm (g i) else 0 := by
    simp [Finsupp.single_apply]
  rw [Finsupp.sub_apply, hslice] at hcoefficient ⊢
  by_cases hiB : i ∈ B
  · simp only [if_pos hiB] at hcoefficient ⊢
    obtain ⟨hgi, htop⟩ := (hB i).mp hiB
    have hdegree := m.degree_ne_zero_of_sub_leadingTerm_ne_zero hcoefficient
    have hsmall := m.degree_sub_leadingTerm_lt_degree hdegree
    rw [m.degree_mul (hb i) hcoefficient, map_add]
    calc
      m.toSyn (m.degree (b i)) +
          m.toSyn (m.degree (g i - m.leadingTerm (g i))) <
        m.toSyn (m.degree (b i)) + m.toSyn (m.degree (g i)) :=
          by simpa [add_comm] using
            add_lt_add_right hsmall (m.toSyn (m.degree (b i)))
      _ = d := by
        rw [← map_add, ← m.degree_mul (hb i) hgi]
        exact htop
  · simp only [if_neg hiB, sub_zero] at hcoefficient ⊢
    exact lt_of_le_of_ne (hbound i)
      (fun heq => hiB ((hB i).mpr ⟨hcoefficient, heq⟩))

end Mathproof.Problem18BuchbergerRepresentation20260930
end
end

-- Module 714/1686: Mathproof.Meta.Problem18GeneralBuchberger20260930
-- End of third-party portion.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! General critical-pair correctness using small S-polynomial representations.
This removes the pairwise-coprime assumption in the retrieved MetricCodes proof.
No Buchberger folklore axiom is used. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18GeneralBuchberger20260930
open MvPolynomial
open Mathproof.Problem18BuchbergerRepresentation20260930
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

theorem monomial_correction_lt {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ) (b : ι → MvPolynomial σ K)
    (q : ι →₀ MvPolynomial σ K) (P : MvPolynomial σ K)
    (D E : σ →₀ ℕ) (hD : (⊥ : m.syn) < m.toSyn D)
    (hE : E ≤ D) (hP : m.toSyn (m.degree P) ≤ m.toSyn (D-E))
    (hq : ∀ k, q k ≠ 0 → m.toSyn (m.degree (b k * q k)) < m.toSyn E) :
    representationDegree m b (P • q) < m.toSyn D := by
  apply representationDegree_lt_of_forall m b _ _ hD
  intro k hk
  have hqk : q k ≠ 0 := by
    intro hz
    apply hk
    simp [Finsupp.smul_apply, hz]
  change m.toSyn (m.degree (b k * (P * q k))) < m.toSyn D
  rw [mul_left_comm]
  calc
    m.toSyn (m.degree (P * (b k * q k))) ≤
        m.toSyn (m.degree P) + m.toSyn (m.degree (b k * q k)) := by
      simpa only [map_add] using m.degree_mul_le (f := P) (g := b k * q k)
    _ < m.toSyn (D-E) + m.toSyn E := add_lt_add_of_le_of_lt hP (hq k hqk)
    _ = m.toSyn D := by rw [← map_add, tsub_add_cancel_of_le hE]

theorem general_representation_improvement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ≠ 0)
    (pairs : ι → ι → ι →₀ MvPolynomial σ K)
    (hpairs : ∀ i j, Finsupp.linearCombination (MvPolynomial σ K) b (pairs i j) =
      m.sPolynomial (b i) (b j))
    (hsmall : ∀ i j k, pairs i j k ≠ 0 →
      m.toSyn (m.degree (b k * pairs i j k)) <
        m.toSyn (m.degree (b i) ⊔ m.degree (b j)))
    (g : ι →₀ MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hbad : m.toSyn (m.degree p) < representationDegree m b g)
    (hresidual :
      representationDegree m b
        (g - ∑ i ∈ g.support.filter
            (fun i => m.toSyn (m.degree (b i * g i)) =
              representationDegree m b g),
          Finsupp.single i (m.leadingTerm (g i))) <
        representationDegree m b g) :
    ∃ g' : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g' = p ∧
        representationDegree m b g' < representationDegree m b g := by
  classical
  let d : m.syn := representationDegree m b g
  let D : σ →₀ ℕ := m.toSyn.symm d
  let B : Finset ι := g.support.filter
    (fun i => m.toSyn (m.degree (b i * g i)) = d)
  have hd : (⊥ : m.syn) < d :=
    lt_of_le_of_lt bot_le hbad
  have hsum : (∑ i ∈ g.support, b i * g i) = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum,
      smul_eq_mul, mul_comm] using hrep
  have htotal :
      m.toSyn (m.degree (∑ i ∈ g.support, b i * g i)) <
        m.toSyn D := by
    rw [hsum]
    simpa [D] using hbad
  have hbound : ∀ i ∈ g.support,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D := by
    intro i hi
    simpa [D, d] using
      degree_mul_le_representationDegree m b g i
        (Finsupp.mem_support_iff.mp hi)
  have htopcancel :
      m.toSyn (m.degree
        (∑ i ∈ B, m.leadingTerm (g i) * b i)) < d := by
    have hfilter :
        g.support.filter (fun i => m.degree (b i * g i) = D) = B := by
      ext i
      simp only [B, Finset.mem_filter]
      change
        (i ∈ g.support ∧ m.degree (b i * g i) = D) ↔
          (i ∈ g.support ∧ m.toSyn (m.degree (b i * g i)) = d)
      constructor
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        rw [hdegree]
        simp [D]
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        apply m.toSyn.injective
        simpa [D] using hdegree
    simpa [hfilter, D] using
      top_leadingTerm_sum_degree_lt m b (fun i => g i)
        g.support D hbound htotal
  have htop : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (g i) * b i)) = d ∨
        m.leadingTerm (g i) * b i = 0 := by
    intro i hi
    left
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [m.degree_leadingTerm_mul, mul_comm] using hi'
  obtain ⟨c, hc⟩ := top_leading_multiple_sPolynomial_decomposition
    m B b (fun i => g i) d htop htopcancel
  let P : ι → ι → MvPolynomial σ K := fun i j =>
    MvPolynomial.monomial
      (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
        m.degree (b i) ⊔ m.degree (b j))
      (m.leadingCoeff (g i) * m.leadingCoeff (g j))
  let residual := g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))
  let correction : ι → ι → ι →₀ MvPolynomial σ K := fun i j =>
    (c i j • P i j) • pairs i j
  refine ⟨residual + ∑ i ∈ B, ∑ j ∈ B, correction i j, ?_, ?_⟩
  · have hremove : Finsupp.linearCombination (MvPolynomial σ K) b
        (∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) =
        ∑ i ∈ B, m.leadingTerm (g i) * b i := by
      simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    have hrestore : Finsupp.linearCombination (MvPolynomial σ K) b
        (∑ i ∈ B, ∑ j ∈ B, correction i j) =
        ∑ i ∈ B, m.leadingTerm (g i) * b i := by
      rw [hc]
      simp only [map_sum, correction, map_smul, hpairs, smul_eq_mul, P,
        smul_mul_assoc]
    simp only [map_add, residual, map_sub, hremove, hrestore, sub_add_cancel, hrep]
  · apply representationDegree_add_sum_sum_lt m b residual B B correction d hd
    · exact hresidual
    · intro i hi j hj
      have heq : ∀ k ∈ B, m.degree (g k * b k) = D := by
        intro k hk
        apply m.toSyn.injective
        simpa [mul_comm, D] using (Finset.mem_filter.mp hk).2
      have hgi : g i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hi).1
      have hgj : g j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
      have hE : m.degree (b i) ⊔ m.degree (b j) ≤ D := by
        apply sup_le
        · rw [← heq i hi, m.degree_mul hgi (hb i)]
          exact self_le_add_left _ _
        · rw [← heq j hj, m.degree_mul hgj (hb j)]
          exact self_le_add_left _ _
      have hP : m.toSyn (m.degree (c i j • P i j)) ≤
          m.toSyn (D - (m.degree (b i) ⊔ m.degree (b j))) := by
        apply (m.degree_smul_le (r := c i j) (f := P i j)).trans
        dsimp [P]
        rw [heq i hi, heq j hj, sup_idem]
        exact m.degree_monomial_le (m.leadingCoeff (g i) * m.leadingCoeff (g j))
      simpa only [correction, D, AddEquiv.apply_symm_apply] using
        monomial_correction_lt m b (pairs i j) (c i j • P i j) D
          (m.degree (b i) ⊔ m.degree (b j)) (by simpa [D] using hd)
          hE hP (hsmall i j)

/-- General small-critical-pair certificates imply the leading-divisibility
property of a Groebner family; no coprimality assumption is required. -/
theorem leading_divisibility_of_small_pairs {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ) (b : ι → MvPolynomial σ K)
    (hb : ∀ i, b i ≠ 0)
    (pairs : ι → ι → ι →₀ MvPolynomial σ K)
    (hpairs : ∀ i j, Finsupp.linearCombination (MvPolynomial σ K) b (pairs i j) =
      m.sPolynomial (b i) (b j))
    (hsmall : ∀ i j k, pairs i j k ≠ 0 →
      m.toSyn (m.degree (b k * pairs i j k)) <
        m.toSyn (m.degree (b i) ⊔ m.degree (b j)))
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p) :
    ∃ i, m.degree (b i) ≤ m.degree p := by
  classical
  apply exists_degree_le_of_representationImprovement m b hb p hp hrep
  intro g hg hbad
  apply general_representation_improvement m b hb pairs hpairs hsmall g p hg hbad
  apply representationDegree_strip_top_leading_terms_lt m b g _ _
    (lt_of_le_of_lt bot_le hbad) hb
    (degree_mul_le_representationDegree_all m b g)
  intro i
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]

end Mathproof.Problem18GeneralBuchberger20260930
end
end

