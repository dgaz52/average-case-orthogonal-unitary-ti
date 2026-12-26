/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0222

@[expose] public section
set_option linter.all false

-- Module 307/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMDivideMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A width-uniform restoring divider.  The dividend is supplied most
significant bit first, while divisor and remainder words are little endian.
Each round shifts one dividend bit into the remainder and performs one ripple
subtraction.  A borrow restores the old remainder; otherwise the difference
is retained.  Thus the number of machine steps is quadratic in the word
width, independently of the numeric values. -/

structure DivControl where
  held : Option Bool
  selected : Bool
  left : Option Bool
  right : Option Bool
  borrow : Bool
  divisorNonzero : Bool
  deriving DecidableEq, Fintype, Inhabited

private theorem divControl_default : (default : DivControl) =
    ⟨none, false, none, none, false, false⟩ := rfl

attribute [local simp] divControl_default

def DivControl.clearHeld (s : DivControl) : DivControl := { s with held := none }

def DivControl.diffBit (s : DivControl) : Bool :=
  (fullSubtractor (s.left.getD false) (s.right.getD false) s.borrow).1

def DivControl.subAdvance (s : DivControl) : DivControl :=
  { s with
    borrow := (fullSubtractor (s.left.getD false) (s.right.getD false) s.borrow).2,
    left := none, right := none }

inductive DivStack
  | dividend | divisor | remainder | quotient
  | divisorBackup | remainderBackup | differenceReverse | shiftTemp
  deriving DecidableEq, Fintype, Inhabited

inductive DivLabel
  | inspectDivisor | restoreInspectedDivisor | dispatch
  | zeroLoop | outer
  | shiftFirst | shiftDiscard | shiftSecond | shiftPrepend
  | subtract | restoreDivisor | choose
  | discardDifference | restoreRemainder
  | discardOldRemainder | restoreDifference | emit
  | done
  deriving DecidableEq, Fintype, Inhabited

def divMoveIteration (source target : DivStack) (loop done : DivLabel) :
    TM2.Stmt (fun _ : DivStack => Bool) DivLabel DivControl :=
  .pop source (fun s a => { s with held := a }) <|
    .branch (fun s => s.held.isNone)
      (.load DivControl.clearHeld <| .goto fun _ => done)
      (.push target (fun s => s.held.getD false) <|
        .load DivControl.clearHeld <| .goto fun _ => loop)

def divDiscardIteration (source : DivStack) (loop done : DivLabel) :
    TM2.Stmt (fun _ : DivStack => Bool) DivLabel DivControl :=
  .pop source (fun s a => { s with held := a }) <|
    .branch (fun s => s.held.isNone)
      (.load DivControl.clearHeld <| .goto fun _ => done)
      (.load DivControl.clearHeld <| .goto fun _ => loop)

def divMachine : Turing.FinTM2 where
  K := DivStack
  k₀ := .dividend
  k₁ := .quotient
  Γ _ := Bool
  Λ := DivLabel
  main := .inspectDivisor
  σ := DivControl
  initialState := default
  m
    | .inspectDivisor =>
        .pop .divisor (fun s a =>
          { s with
            held := a,
            divisorNonzero := s.divisorNonzero || a.getD false }) <|
          .branch (fun s => s.held.isNone)
            (.load DivControl.clearHeld <| .goto fun _ => .restoreInspectedDivisor)
            (.push .divisorBackup (fun s => s.held.getD false) <|
              .load DivControl.clearHeld <| .goto fun _ => .inspectDivisor)
    | .restoreInspectedDivisor =>
        divMoveIteration .divisorBackup .divisor .restoreInspectedDivisor .dispatch
    | .dispatch => .branch DivControl.divisorNonzero
        (.goto fun _ => .outer) (.goto fun _ => .zeroLoop)
    | .zeroLoop =>
        .pop .dividend (fun s a => { s with held := a }) <|
          .branch (fun s => s.held.isNone)
            (.load DivControl.clearHeld <| .goto fun _ => .done)
            (.push .quotient (fun _ => false) <|
              .load DivControl.clearHeld <| .goto fun _ => .zeroLoop)
    | .outer =>
        .pop .dividend (fun s a => { s with held := a }) <|
          .branch (fun s => s.held.isNone)
            (.load DivControl.clearHeld <| .goto fun _ => .done)
            (.load (fun s => { s with selected := s.held.getD false, held := none }) <|
              .goto fun _ => .shiftFirst)
    | .shiftFirst => divMoveIteration .remainder .shiftTemp .shiftFirst .shiftDiscard
    | .shiftDiscard =>
        .pop .shiftTemp (fun s _ => DivControl.clearHeld s) <|
          .goto fun _ => .shiftSecond
    | .shiftSecond => divMoveIteration .shiftTemp .remainder .shiftSecond .shiftPrepend
    | .shiftPrepend =>
        .push .remainder DivControl.selected <|
          .load (fun s => { s with borrow := false, left := none, right := none }) <|
            .goto fun _ => .subtract
    | .subtract =>
        .pop .remainder (fun s a => { s with left := a }) <|
          .branch (fun s => s.left.isNone)
            (.goto fun _ => .restoreDivisor)
            (.pop .divisor (fun s b => { s with right := b }) <|
              .push .remainderBackup (fun s => s.left.getD false) <|
                .push .divisorBackup (fun s => s.right.getD false) <|
                  .push .differenceReverse DivControl.diffBit <|
                    .load DivControl.subAdvance <| .goto fun _ => .subtract)
    | .restoreDivisor =>
        divMoveIteration .divisorBackup .divisor .restoreDivisor .choose
    | .choose => .branch DivControl.borrow
        (.goto fun _ => .discardDifference) (.goto fun _ => .discardOldRemainder)
    | .discardDifference =>
        divDiscardIteration .differenceReverse .discardDifference .restoreRemainder
    | .restoreRemainder =>
        divMoveIteration .remainderBackup .remainder .restoreRemainder .emit
    | .discardOldRemainder =>
        divDiscardIteration .remainderBackup .discardOldRemainder .restoreDifference
    | .restoreDifference =>
        divMoveIteration .differenceReverse .remainder .restoreDifference .emit
    | .emit =>
        .push .quotient (fun s => !s.borrow) <|
          .load (fun s =>
            { s with
              held := none, selected := false, left := none, right := none,
              borrow := false }) <|
            .goto fun _ => .outer
    | .done => .halt

def divStacks (dividend divisor remainder quotient divisorBackup remainderBackup
    differenceReverse shiftTemp : List Bool) : DivStack → List Bool
  | .dividend => dividend
  | .divisor => divisor
  | .remainder => remainder
  | .quotient => quotient
  | .divisorBackup => divisorBackup
  | .remainderBackup => remainderBackup
  | .differenceReverse => differenceReverse
  | .shiftTemp => shiftTemp

def divCfg (label : DivLabel) (state : DivControl)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp : List Bool) : divMachine.Cfg where
  l := some label
  var := state
  stk := divStacks dividend divisor remainder quotient divisorBackup remainderBackup
    differenceReverse shiftTemp

def divInitialCfg (dividend divisor remainder : List Bool) : divMachine.Cfg :=
  divCfg .inspectDivisor default dividend divisor remainder [] [] [] [] []

def divCleanCfg (label : DivLabel) (divisorNonzero : Bool)
    (dividend divisor remainder quotient divisorBackup : List Bool) :
    divMachine.Cfg :=
  divCfg label { (default : DivControl) with divisorNonzero := divisorNonzero }
    dividend divisor remainder quotient divisorBackup [] [] []

def divDoneCfg (divisorNonzero : Bool) (divisor remainder quotient : List Bool) :
    divMachine.Cfg :=
  divCfg .done { (default : DivControl) with divisorNonzero := divisorNonzero }
    [] divisor remainder quotient [] [] [] []

def divPhaseCfg (label : DivLabel) (selected borrow : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp : List Bool) : divMachine.Cfg :=
  divCfg label
    { (default : DivControl) with
      selected := selected, borrow := borrow,
      divisorNonzero := true }
    dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp

def divSubCfg (selected borrow : Bool) (left right : Option Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse : List Bool) : divMachine.Cfg :=
  divCfg .subtract
    { (default : DivControl) with
      selected := selected, borrow := borrow, left := left, right := right,
      divisorNonzero := true }
    dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse []

def containsTrue : List Bool → Bool
  | [] => false
  | b :: bs => b || containsTrue bs

theorem containsTrue_false_bitsValue_zero {bits : List Bool}
    (h : containsTrue bits = false) : bitsValue bits = 0 := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      simp [containsTrue] at h
      simp [bitsValue, h.1, ih h.2]

@[simp] theorem div_step_inspect_cons (nz b : Bool)
    (dividend divisor remainder backup : List Bool) :
    divMachine.step
        (divCleanCfg .inspectDivisor nz dividend (b :: divisor) remainder [] backup) =
      some (divCleanCfg .inspectDivisor (nz || b) dividend divisor remainder []
        (b :: backup)) := by
  simp [divMachine, divCleanCfg, divCfg, divStacks, DivControl.clearHeld,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_inspect_nil (nz : Bool)
    (dividend remainder backup : List Bool) :
    divMachine.step
        (divCleanCfg .inspectDivisor nz dividend [] remainder [] backup) =
      some (divCleanCfg .restoreInspectedDivisor nz dividend [] remainder [] backup) := by
  simp [divMachine, divCleanCfg, divCfg, divStacks, DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_inspect_iterate (nz : Bool)
    (dividend divisor remainder backup : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[divisor.length])
        (some (divCleanCfg .inspectDivisor nz dividend divisor remainder [] backup)) =
      some (divCleanCfg .inspectDivisor (nz || containsTrue divisor) dividend []
        remainder [] (divisor.reverse ++ backup)) := by
  induction divisor generalizing nz backup with
  | nil => simp [containsTrue]
  | cons b divisor ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_inspect_cons]
      rw [ih]
      simp [containsTrue, List.reverse_cons, List.append_assoc, Bool.or_assoc]

@[simp] theorem div_step_restore_inspected_cons (nz b : Bool)
    (dividend divisor remainder quotient backup : List Bool) :
    divMachine.step (divCleanCfg .restoreInspectedDivisor nz dividend divisor remainder
        quotient (b :: backup)) =
      some (divCleanCfg .restoreInspectedDivisor nz dividend (b :: divisor) remainder
        quotient backup) := by
  simp [divMachine, divMoveIteration, divCleanCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_restore_inspected_nil (nz : Bool)
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step (divCleanCfg .restoreInspectedDivisor nz dividend divisor remainder
        quotient []) =
      some (divCleanCfg .dispatch nz dividend divisor remainder quotient []) := by
  simp [divMachine, divMoveIteration, divCleanCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_restore_inspected_iterate (nz : Bool)
    (dividend divisor remainder quotient backup : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[backup.length])
        (some (divCleanCfg .restoreInspectedDivisor nz dividend divisor remainder
          quotient backup)) =
      some (divCleanCfg .restoreInspectedDivisor nz dividend
        (backup.reverse ++ divisor) remainder quotient []) := by
  induction backup generalizing divisor with
  | nil => rfl
  | cons b backup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_restore_inspected_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_dispatch_false
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step (divCleanCfg .dispatch false dividend divisor remainder quotient []) =
      some (divCleanCfg .zeroLoop false dividend divisor remainder quotient []) := by
  rfl

@[simp] theorem div_step_dispatch_true
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step (divCleanCfg .dispatch true dividend divisor remainder quotient []) =
      some (divCleanCfg .outer true dividend divisor remainder quotient []) := by
  rfl

@[simp] theorem div_step_outer_nil
    (divisor remainder quotient : List Bool) :
    divMachine.step (divCleanCfg .outer true [] divisor remainder quotient []) =
      some (divDoneCfg true divisor remainder quotient) := by
  simp [divMachine, divCleanCfg, divDoneCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_zero_cons (b : Bool)
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step
        (divCleanCfg .zeroLoop false (b :: dividend) divisor remainder quotient []) =
      some (divCleanCfg .zeroLoop false dividend divisor remainder
        (false :: quotient) []) := by
  simp [divMachine, divCleanCfg, divCfg, divStacks, DivControl.clearHeld,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_zero_nil
    (divisor remainder quotient : List Bool) :
    divMachine.step (divCleanCfg .zeroLoop false [] divisor remainder quotient []) =
      some (divDoneCfg false divisor remainder quotient) := by
  simp [divMachine, divCleanCfg, divDoneCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_zero_iterate (dividend divisor remainder quotient : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[dividend.length])
        (some (divCleanCfg .zeroLoop false dividend divisor remainder quotient [])) =
      some (divCleanCfg .zeroLoop false [] divisor remainder
        ((dividend.map fun _ => false).reverse ++ quotient) []) := by
  induction dividend generalizing quotient with
  | nil => rfl
  | cons b dividend ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_zero_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_outer_cons (b : Bool)
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step
        (divCleanCfg .outer true (b :: dividend) divisor remainder quotient []) =
      some (divPhaseCfg .shiftFirst b false dividend divisor remainder quotient
        [] [] [] []) := by
  simp [divMachine, divCleanCfg, divPhaseCfg, divCfg, divStacks,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_shiftFirst_cons (selected borrow x : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp : List Bool) :
    divMachine.step (divPhaseCfg .shiftFirst selected borrow dividend divisor
        (x :: remainder) quotient divisorBackup remainderBackup differenceReverse
        shiftTemp) =
      some (divPhaseCfg .shiftFirst selected borrow dividend divisor remainder quotient
        divisorBackup remainderBackup differenceReverse (x :: shiftTemp)) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_shiftFirst_nil (selected borrow : Bool)
    (dividend divisor quotient divisorBackup remainderBackup differenceReverse
      shiftTemp : List Bool) :
    divMachine.step (divPhaseCfg .shiftFirst selected borrow dividend divisor []
        quotient divisorBackup remainderBackup differenceReverse shiftTemp) =
      some (divPhaseCfg .shiftDiscard selected borrow dividend divisor [] quotient
        divisorBackup remainderBackup differenceReverse shiftTemp) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_shiftFirst_iterate (selected borrow : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[remainder.length])
      (some (divPhaseCfg .shiftFirst selected borrow dividend divisor remainder quotient
        divisorBackup remainderBackup differenceReverse shiftTemp)) =
      some (divPhaseCfg .shiftFirst selected borrow dividend divisor [] quotient
        divisorBackup remainderBackup differenceReverse
        (remainder.reverse ++ shiftTemp)) := by
  induction remainder generalizing shiftTemp with
  | nil => rfl
  | cons x remainder ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_shiftFirst_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_shiftDiscard_cons (selected borrow x : Bool)
    (dividend divisor quotient divisorBackup remainderBackup differenceReverse
      shiftTemp : List Bool) :
    divMachine.step (divPhaseCfg .shiftDiscard selected borrow dividend divisor []
        quotient divisorBackup remainderBackup differenceReverse (x :: shiftTemp)) =
      some (divPhaseCfg .shiftSecond selected borrow dividend divisor [] quotient
        divisorBackup remainderBackup differenceReverse shiftTemp) := by
  simp [divMachine, divPhaseCfg, divCfg, divStacks, DivControl.clearHeld,
    Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_shiftSecond_cons (selected borrow x : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp : List Bool) :
    divMachine.step (divPhaseCfg .shiftSecond selected borrow dividend divisor remainder
        quotient divisorBackup remainderBackup differenceReverse (x :: shiftTemp)) =
      some (divPhaseCfg .shiftSecond selected borrow dividend divisor (x :: remainder)
        quotient divisorBackup remainderBackup differenceReverse shiftTemp) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_shiftSecond_nil (selected borrow : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .shiftSecond selected borrow dividend divisor remainder
        quotient divisorBackup remainderBackup differenceReverse []) =
      some (divPhaseCfg .shiftPrepend selected borrow dividend divisor remainder quotient
        divisorBackup remainderBackup differenceReverse []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_shiftSecond_iterate (selected borrow : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse shiftTemp : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[shiftTemp.length])
      (some (divPhaseCfg .shiftSecond selected borrow dividend divisor remainder quotient
        divisorBackup remainderBackup differenceReverse shiftTemp)) =
      some (divPhaseCfg .shiftSecond selected borrow dividend divisor
        (shiftTemp.reverse ++ remainder) quotient divisorBackup remainderBackup
        differenceReverse []) := by
  induction shiftTemp generalizing remainder with
  | nil => rfl
  | cons x shiftTemp ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_shiftSecond_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_shiftPrepend (selected borrow : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .shiftPrepend selected borrow dividend divisor remainder
        quotient divisorBackup remainderBackup differenceReverse []) =
      some (divPhaseCfg .subtract selected false dividend divisor (selected :: remainder)
        quotient divisorBackup remainderBackup differenceReverse []) := by
  simp [divMachine, divPhaseCfg, divCfg, divStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_shift_pipeline (b x : Bool)
    (dividend divisor remainder quotient : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      2 * (x :: remainder).length + 4])
      (some (divCleanCfg .outer true (b :: dividend) divisor (x :: remainder)
        quotient [])) =
      some (divPhaseCfg .subtract b false dividend divisor
        (shiftInBit b (x :: remainder)) quotient [] [] [] []) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  have chain {m n : ℕ} {a c d : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) a = c) (h₂ : (stepO^[n]) c = d) :
      (stepO^[n + m]) a = d := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have houter : (stepO^[1])
      (some (divCleanCfg .outer true (b :: dividend) divisor (x :: remainder)
        quotient [])) =
      some (divPhaseCfg .shiftFirst b false dividend divisor (x :: remainder)
        quotient [] [] [] []) := by
    simpa [stepO] using div_step_outer_cons b dividend divisor (x :: remainder) quotient
  have hfirst := div_shiftFirst_iterate b false dividend divisor (x :: remainder)
    quotient [] [] [] []
  simp only [List.append_nil] at hfirst
  have hfirst0 : (stepO^[1])
      (some (divPhaseCfg .shiftFirst b false dividend divisor [] quotient [] [] []
        (x :: remainder).reverse)) =
      some (divPhaseCfg .shiftDiscard b false dividend divisor [] quotient [] [] []
        (x :: remainder).reverse) := by
    simpa [stepO] using div_step_shiftFirst_nil b false dividend divisor quotient
      [] [] [] (x :: remainder).reverse
  have hdiscard : (stepO^[1])
      (some (divPhaseCfg .shiftDiscard b false dividend divisor [] quotient [] [] []
        (x :: remainder).reverse)) =
      some (divPhaseCfg .shiftSecond b false dividend divisor [] quotient [] [] []
        (x :: remainder).reverse.tail) := by
    cases hrev : (x :: remainder).reverse with
    | nil => simp at hrev
    | cons y ys =>
        simpa [stepO, hrev] using
          div_step_shiftDiscard_cons b false y dividend divisor quotient [] [] [] ys
  have hsecond := div_shiftSecond_iterate b false dividend divisor [] quotient [] [] []
    (x :: remainder).reverse.tail
  simp only [List.append_nil] at hsecond
  have hsecond0 : (stepO^[1])
      (some (divPhaseCfg .shiftSecond b false dividend divisor
        ((x :: remainder).reverse.tail.reverse) quotient [] [] [] [])) =
      some (divPhaseCfg .shiftPrepend b false dividend divisor
        ((x :: remainder).reverse.tail.reverse) quotient [] [] [] []) := by
    simpa [stepO] using div_step_shiftSecond_nil b false dividend divisor
      ((x :: remainder).reverse.tail.reverse) quotient [] [] []
  have hprepend : (stepO^[1])
      (some (divPhaseCfg .shiftPrepend b false dividend divisor
        ((x :: remainder).reverse.tail.reverse) quotient [] [] [] [])) =
      some (divPhaseCfg .subtract b false dividend divisor
        (b :: (x :: remainder).reverse.tail.reverse) quotient [] [] [] []) := by
    simpa [stepO] using div_step_shiftPrepend b false dividend divisor
      ((x :: remainder).reverse.tail.reverse) quotient [] [] []
  have h := chain (chain (chain (chain (chain (chain houter hfirst) hfirst0)
    hdiscard) hsecond) hsecond0) hprepend
  have htime :
      1 + (1 + ((x :: remainder).reverse.tail.length +
        (1 + (1 + ((x :: remainder).length + 1))))) =
        2 * (x :: remainder).length + 4 := by
    simp
    omega
  rw [htime] at h
  have hout : (x :: remainder).reverse.tail.reverse =
      (x :: remainder).take remainder.length := by
    rw [List.tail_reverse, List.reverse_reverse, List.dropLast_eq_take]
    simp
  rw [hout] at h
  simpa [stepO, shiftInBit] using h

@[simp] theorem div_step_subtract_cons (selected borrow x y : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse : List Bool) :
    divMachine.step (divSubCfg selected borrow none none dividend (y :: divisor)
        (x :: remainder) quotient divisorBackup remainderBackup differenceReverse) =
      some (divSubCfg selected (fullSubtractor x y borrow).2 none none dividend divisor
        remainder quotient (y :: divisorBackup) (x :: remainderBackup)
        ((fullSubtractor x y borrow).1 :: differenceReverse)) := by
  simp [divMachine, divSubCfg, divCfg, divStacks, DivControl.diffBit,
    DivControl.subAdvance, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_subtract_nil (selected borrow : Bool)
    (dividend quotient divisorBackup remainderBackup differenceReverse : List Bool) :
    divMachine.step (divSubCfg selected borrow none none dividend [] [] quotient
        divisorBackup remainderBackup differenceReverse) =
      some (divPhaseCfg .restoreDivisor selected borrow dividend [] [] quotient
        divisorBackup remainderBackup differenceReverse []) := by
  simp [divMachine, divSubCfg, divPhaseCfg, divCfg, divStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_subtract_iterate (selected borrow : Bool)
    (dividend divisor remainder quotient divisorBackup remainderBackup
      differenceReverse : List Bool) (hlen : remainder.length = divisor.length) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[remainder.length])
      (some (divSubCfg selected borrow none none dividend divisor remainder quotient
        divisorBackup remainderBackup differenceReverse)) =
      some (divSubCfg selected (subBorrowOut remainder divisor borrow) none none dividend
        [] [] quotient (divisor.reverse ++ divisorBackup)
        (remainder.reverse ++ remainderBackup)
        ((subBits remainder divisor borrow).reverse ++ differenceReverse)) := by
  induction remainder generalizing divisor borrow divisorBackup remainderBackup
      differenceReverse with
  | nil =>
      cases divisor with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x remainder ih =>
      cases divisor with
      | nil => simp at hlen
      | cons y divisor =>
          simp at hlen
          rw [List.length_cons, Function.iterate_succ_apply]
          simp only [Option.bind_some, div_step_subtract_cons]
          rw [ih (borrow := (fullSubtractor x y borrow).2)
            (divisor := divisor) (hlen := hlen)]
          simp [subBorrowOut, subBits, List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_restoreDivisor_cons (selected borrow y : Bool)
    (dividend divisor quotient divisorBackup remainderBackup differenceReverse :
      List Bool) :
    divMachine.step (divPhaseCfg .restoreDivisor selected borrow dividend divisor []
        quotient (y :: divisorBackup) remainderBackup differenceReverse []) =
      some (divPhaseCfg .restoreDivisor selected borrow dividend (y :: divisor) []
        quotient divisorBackup remainderBackup differenceReverse []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_restoreDivisor_nil (selected borrow : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .restoreDivisor selected borrow dividend divisor []
        quotient [] remainderBackup differenceReverse []) =
      some (divPhaseCfg .choose selected borrow dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_restoreDivisor_iterate (selected borrow : Bool)
    (dividend divisor quotient divisorBackup remainderBackup differenceReverse :
      List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[divisorBackup.length])
      (some (divPhaseCfg .restoreDivisor selected borrow dividend divisor [] quotient
        divisorBackup remainderBackup differenceReverse [])) =
      some (divPhaseCfg .restoreDivisor selected borrow dividend
        (divisorBackup.reverse ++ divisor) [] quotient [] remainderBackup
        differenceReverse []) := by
  induction divisorBackup generalizing divisor with
  | nil => rfl
  | cons y divisorBackup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_restoreDivisor_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_choose_true (selected : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .choose selected true dividend divisor [] quotient []
        remainderBackup differenceReverse []) =
      some (divPhaseCfg .discardDifference selected true dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
  rfl

@[simp] theorem div_step_choose_false (selected : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .choose selected false dividend divisor [] quotient []
        remainderBackup differenceReverse []) =
      some (divPhaseCfg .discardOldRemainder selected false dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
  rfl

@[simp] theorem div_step_discardDifference_cons (selected x : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .discardDifference selected true dividend divisor []
        quotient [] remainderBackup (x :: differenceReverse) []) =
      some (divPhaseCfg .discardDifference selected true dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
  simp [divMachine, divDiscardIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_discardDifference_nil (selected : Bool)
    (dividend divisor quotient remainderBackup : List Bool) :
    divMachine.step (divPhaseCfg .discardDifference selected true dividend divisor []
        quotient [] remainderBackup [] []) =
      some (divPhaseCfg .restoreRemainder selected true dividend divisor [] quotient []
        remainderBackup [] []) := by
  simp [divMachine, divDiscardIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_discardDifference_iterate (selected : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[differenceReverse.length])
      (some (divPhaseCfg .discardDifference selected true dividend divisor [] quotient []
        remainderBackup differenceReverse [])) =
      some (divPhaseCfg .discardDifference selected true dividend divisor [] quotient []
        remainderBackup [] []) := by
  induction differenceReverse with
  | nil => rfl
  | cons x differenceReverse ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_discardDifference_cons, ih]

@[simp] theorem div_step_restoreRemainder_cons (selected x : Bool)
    (dividend divisor remainder quotient remainderBackup : List Bool) :
    divMachine.step (divPhaseCfg .restoreRemainder selected true dividend divisor
        remainder quotient [] (x :: remainderBackup) [] []) =
      some (divPhaseCfg .restoreRemainder selected true dividend divisor
        (x :: remainder) quotient [] remainderBackup [] []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_restoreRemainder_nil (selected : Bool)
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step (divPhaseCfg .restoreRemainder selected true dividend divisor
        remainder quotient [] [] [] []) =
      some (divPhaseCfg .emit selected true dividend divisor remainder quotient
        [] [] [] []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_restoreRemainder_iterate (selected : Bool)
    (dividend divisor remainder quotient remainderBackup : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[remainderBackup.length])
      (some (divPhaseCfg .restoreRemainder selected true dividend divisor remainder
        quotient [] remainderBackup [] [])) =
      some (divPhaseCfg .restoreRemainder selected true dividend divisor
        (remainderBackup.reverse ++ remainder) quotient [] [] [] []) := by
  induction remainderBackup generalizing remainder with
  | nil => rfl
  | cons x remainderBackup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_restoreRemainder_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_discardOldRemainder_cons (selected x : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .discardOldRemainder selected false dividend divisor []
        quotient [] (x :: remainderBackup) differenceReverse []) =
      some (divPhaseCfg .discardOldRemainder selected false dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
  simp [divMachine, divDiscardIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_discardOldRemainder_nil (selected : Bool)
    (dividend divisor quotient differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .discardOldRemainder selected false dividend divisor []
        quotient [] [] differenceReverse []) =
      some (divPhaseCfg .restoreDifference selected false dividend divisor [] quotient []
        [] differenceReverse []) := by
  simp [divMachine, divDiscardIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_discardOldRemainder_iterate (selected : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[remainderBackup.length])
      (some (divPhaseCfg .discardOldRemainder selected false dividend divisor [] quotient []
        remainderBackup differenceReverse [])) =
      some (divPhaseCfg .discardOldRemainder selected false dividend divisor [] quotient []
        [] differenceReverse []) := by
  induction remainderBackup with
  | nil => rfl
  | cons x remainderBackup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_discardOldRemainder_cons, ih]

@[simp] theorem div_step_restoreDifference_cons (selected x : Bool)
    (dividend divisor remainder quotient differenceReverse : List Bool) :
    divMachine.step (divPhaseCfg .restoreDifference selected false dividend divisor
        remainder quotient [] [] (x :: differenceReverse) []) =
      some (divPhaseCfg .restoreDifference selected false dividend divisor
        (x :: remainder) quotient [] [] differenceReverse []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem div_step_restoreDifference_nil (selected : Bool)
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step (divPhaseCfg .restoreDifference selected false dividend divisor
        remainder quotient [] [] [] []) =
      some (divPhaseCfg .emit selected false dividend divisor remainder quotient
        [] [] [] []) := by
  simp [divMachine, divMoveIteration, divPhaseCfg, divCfg, divStacks,
    DivControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_restoreDifference_iterate (selected : Bool)
    (dividend divisor remainder quotient differenceReverse : List Bool) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[differenceReverse.length])
      (some (divPhaseCfg .restoreDifference selected false dividend divisor remainder
        quotient [] [] differenceReverse [])) =
      some (divPhaseCfg .restoreDifference selected false dividend divisor
        (differenceReverse.reverse ++ remainder) quotient [] [] [] []) := by
  induction differenceReverse generalizing remainder with
  | nil => rfl
  | cons x differenceReverse ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, div_step_restoreDifference_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem div_step_emit (selected borrow : Bool)
    (dividend divisor remainder quotient : List Bool) :
    divMachine.step (divPhaseCfg .emit selected borrow dividend divisor remainder quotient
        [] [] [] []) =
      some (divCleanCfg .outer true dividend divisor remainder
        ((!borrow) :: quotient) []) := by
  simp [divMachine, divPhaseCfg, divCleanCfg, divCfg, divStacks, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem div_finalize_true (selected : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool)
    (hlen : differenceReverse.length = remainderBackup.length) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      2 * remainderBackup.length + 4])
      (some (divPhaseCfg .choose selected true dividend divisor [] quotient []
        remainderBackup differenceReverse [])) =
      some (divCleanCfg .outer true dividend divisor remainderBackup.reverse
        (false :: quotient) []) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  have chain {m n : ℕ} {a c d : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) a = c) (h₂ : (stepO^[n]) c = d) :
      (stepO^[n + m]) a = d := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hc : (stepO^[1])
      (some (divPhaseCfg .choose selected true dividend divisor [] quotient []
        remainderBackup differenceReverse [])) =
      some (divPhaseCfg .discardDifference selected true dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
    simpa [stepO] using div_step_choose_true selected dividend divisor quotient
      remainderBackup differenceReverse
  have hd := div_discardDifference_iterate selected dividend divisor quotient
    remainderBackup differenceReverse
  have hd0 : (stepO^[1])
      (some (divPhaseCfg .discardDifference selected true dividend divisor [] quotient []
        remainderBackup [] [])) =
      some (divPhaseCfg .restoreRemainder selected true dividend divisor [] quotient []
        remainderBackup [] []) := by
    simpa [stepO] using div_step_discardDifference_nil selected dividend divisor quotient
      remainderBackup
  have hr := div_restoreRemainder_iterate selected dividend divisor [] quotient
    remainderBackup
  simp only [List.append_nil] at hr
  have hr0 : (stepO^[1])
      (some (divPhaseCfg .restoreRemainder selected true dividend divisor
        remainderBackup.reverse quotient [] [] [] [])) =
      some (divPhaseCfg .emit selected true dividend divisor remainderBackup.reverse
        quotient [] [] [] []) := by
    simpa [stepO] using div_step_restoreRemainder_nil selected dividend divisor
      remainderBackup.reverse quotient
  have he : (stepO^[1])
      (some (divPhaseCfg .emit selected true dividend divisor remainderBackup.reverse
        quotient [] [] [] [])) =
      some (divCleanCfg .outer true dividend divisor remainderBackup.reverse
        (false :: quotient) []) := by
    simpa [stepO] using div_step_emit selected true dividend divisor
      remainderBackup.reverse quotient
  have h := chain (chain (chain (chain (chain hc hd) hd0) hr) hr0) he
  have htime :
      1 + (1 + (remainderBackup.length +
        (1 + (differenceReverse.length + 1)))) =
        2 * remainderBackup.length + 4 := by omega
  rw [htime] at h
  simpa [stepO] using h

theorem div_finalize_false (selected : Bool)
    (dividend divisor quotient remainderBackup differenceReverse : List Bool)
    (hlen : remainderBackup.length = differenceReverse.length) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      2 * remainderBackup.length + 4])
      (some (divPhaseCfg .choose selected false dividend divisor [] quotient []
        remainderBackup differenceReverse [])) =
      some (divCleanCfg .outer true dividend divisor differenceReverse.reverse
        (true :: quotient) []) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  have chain {m n : ℕ} {a c d : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) a = c) (h₂ : (stepO^[n]) c = d) :
      (stepO^[n + m]) a = d := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hc : (stepO^[1])
      (some (divPhaseCfg .choose selected false dividend divisor [] quotient []
        remainderBackup differenceReverse [])) =
      some (divPhaseCfg .discardOldRemainder selected false dividend divisor [] quotient []
        remainderBackup differenceReverse []) := by
    simpa [stepO] using div_step_choose_false selected dividend divisor quotient
      remainderBackup differenceReverse
  have hd := div_discardOldRemainder_iterate selected dividend divisor quotient
    remainderBackup differenceReverse
  have hd0 : (stepO^[1])
      (some (divPhaseCfg .discardOldRemainder selected false dividend divisor [] quotient []
        [] differenceReverse [])) =
      some (divPhaseCfg .restoreDifference selected false dividend divisor [] quotient []
        [] differenceReverse []) := by
    simpa [stepO] using div_step_discardOldRemainder_nil selected dividend divisor quotient
      differenceReverse
  have hr := div_restoreDifference_iterate selected dividend divisor [] quotient
    differenceReverse
  simp only [List.append_nil] at hr
  have hr0 : (stepO^[1])
      (some (divPhaseCfg .restoreDifference selected false dividend divisor
        differenceReverse.reverse quotient [] [] [] [])) =
      some (divPhaseCfg .emit selected false dividend divisor differenceReverse.reverse
        quotient [] [] [] []) := by
    simpa [stepO] using div_step_restoreDifference_nil selected dividend divisor
      differenceReverse.reverse quotient
  have he : (stepO^[1])
      (some (divPhaseCfg .emit selected false dividend divisor differenceReverse.reverse
        quotient [] [] [] [])) =
      some (divCleanCfg .outer true dividend divisor differenceReverse.reverse
        (true :: quotient) []) := by
    simpa [stepO] using div_step_emit selected false dividend divisor
      differenceReverse.reverse quotient
  have h := chain (chain (chain (chain (chain hc hd) hd0) hr) hr0) he
  have htime :
      1 + (1 + (differenceReverse.length +
        (1 + (remainderBackup.length + 1)))) =
        2 * remainderBackup.length + 4 := by omega
  rw [htime] at h
  simpa [stepO] using h

theorem div_subtract_pipeline (selected : Bool)
    (dividend divisor candidate quotient : List Bool)
    (hlen : candidate.length = divisor.length) :
    let borrow := subBorrowOut candidate divisor false
    let nextRemainder := if borrow then candidate else subBits candidate divisor false
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      4 * candidate.length + 6])
      (some (divPhaseCfg .subtract selected false dividend divisor candidate quotient
        [] [] [] [])) =
      some (divCleanCfg .outer true dividend divisor nextRemainder
        ((!borrow) :: quotient) []) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  let borrow := subBorrowOut candidate divisor false
  let difference := subBits candidate divisor false
  have chain {m n : ℕ} {a c d : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) a = c) (h₂ : (stepO^[n]) c = d) :
      (stepO^[n + m]) a = d := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hs := div_subtract_iterate selected false dividend divisor candidate quotient
    [] [] [] hlen
  change (stepO^[candidate.length])
      (some (divPhaseCfg .subtract selected false dividend divisor candidate quotient
        [] [] [] [])) = _ at hs
  simp only [List.append_nil] at hs
  change _ = some (divSubCfg selected borrow none none dividend [] [] quotient
    divisor.reverse candidate.reverse difference.reverse) at hs
  have hs0 : (stepO^[1])
      (some (divSubCfg selected borrow none none dividend [] [] quotient
        divisor.reverse candidate.reverse difference.reverse)) =
      some (divPhaseCfg .restoreDivisor selected borrow dividend [] [] quotient
        divisor.reverse candidate.reverse difference.reverse []) := by
    simpa [stepO] using div_step_subtract_nil selected borrow dividend quotient
      divisor.reverse candidate.reverse difference.reverse
  have hr := div_restoreDivisor_iterate selected borrow dividend [] quotient
    divisor.reverse candidate.reverse difference.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hr
  have hr0 : (stepO^[1])
      (some (divPhaseCfg .restoreDivisor selected borrow dividend divisor [] quotient
        [] candidate.reverse difference.reverse [])) =
      some (divPhaseCfg .choose selected borrow dividend divisor [] quotient []
        candidate.reverse difference.reverse []) := by
    simpa [stepO] using div_step_restoreDivisor_nil selected borrow dividend divisor
      quotient candidate.reverse difference.reverse
  have hp : (stepO^[2 * candidate.length + 4])
      (some (divPhaseCfg .choose selected borrow dividend divisor [] quotient []
        candidate.reverse difference.reverse [])) =
      some (divCleanCfg .outer true dividend divisor
        (if borrow then candidate else difference) ((!borrow) :: quotient) []) := by
    cases hb : borrow with
    | false =>
        have hdlen : candidate.reverse.length = difference.reverse.length := by
          simp [difference, subBits_length_of_eq false hlen]
        simpa [hb, stepO] using div_finalize_false selected dividend divisor quotient
          candidate.reverse difference.reverse hdlen
    | true =>
        have hdlen : difference.reverse.length = candidate.reverse.length := by
          simp [difference, subBits_length_of_eq false hlen]
        simpa [hb, stepO] using div_finalize_true selected dividend divisor quotient
          candidate.reverse difference.reverse hdlen
  have h := chain (chain (chain (chain hs hs0) hr) hr0) hp
  have htime :
      2 * candidate.length + 4 +
        (1 + (divisor.length + (1 + candidate.length))) =
        4 * candidate.length + 6 := by omega
  rw [htime] at h
  simpa [stepO, borrow, difference] using h

theorem div_round (b x : Bool)
    (dividend divisor remainder quotient : List Bool)
    (hlen : (x :: remainder).length = divisor.length) :
    let candidate := shiftInBit b (x :: remainder)
    let borrow := subBorrowOut candidate divisor false
    let nextRemainder := if borrow then candidate else subBits candidate divisor false
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      6 * (x :: remainder).length + 10])
      (some (divCleanCfg .outer true (b :: dividend) divisor (x :: remainder)
        quotient [])) =
      some (divCleanCfg .outer true dividend divisor nextRemainder
        ((!borrow) :: quotient) []) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  let candidate := shiftInBit b (x :: remainder)
  let borrow := subBorrowOut candidate divisor false
  have hs := div_shift_pipeline b x dividend divisor remainder quotient
  change (stepO^[2 * (x :: remainder).length + 4]) _ = _ at hs
  change _ = some (divPhaseCfg .subtract b false dividend divisor candidate quotient
    [] [] [] []) at hs
  have hcandidate : candidate.length = divisor.length := by
    simp [candidate, hlen]
  have hd := div_subtract_pipeline b dividend divisor candidate quotient hcandidate
  change (stepO^[4 * candidate.length + 6]) _ = _ at hd
  have chain {m n : ℕ} {a c d : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) a = c) (h₂ : (stepO^[n]) c = d) :
      (stepO^[n + m]) a = d := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have h := chain hs hd
  have htime :
      4 * candidate.length + 6 + (2 * (x :: remainder).length + 4) =
        6 * (x :: remainder).length + 10 := by
    simp [candidate]
    omega
  rw [htime] at h
  simpa [stepO, candidate, borrow] using h

theorem div_round_fixed (w d : ℕ) (s : DivisionScan) (b : Bool)
    (bits : List Bool)
    (hd : d < 2 ^ w) (hr : s.remainder < d) :
    let s' := divisionScanStep d s b
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      6 * (w + 1) + 10])
      (some (divCleanCfg .outer true (b :: bits) (fixedBits (w + 1) d)
        (fixedBits (w + 1) s.remainder) s.quotient [])) =
      some (divCleanCfg .outer true bits (fixedBits (w + 1) d)
        (fixedBits (w + 1) s'.remainder) s'.quotient []) := by
  let candidate := 2 * s.remainder + b.toNat
  have hc : candidate < 2 ^ (w + 1) :=
    divisionScan_candidate_lt_extra_bit b hd hr
  have hdextra : d < 2 ^ (w + 1) := by
    rw [pow_succ]
    omega
  have hround := div_round b s.remainder.bodd bits (fixedBits (w + 1) d)
    (fixedBits w s.remainder.div2) s.quotient (by simp)
  dsimp only at hround
  simp only [fixedBits_length, List.length_cons] at hround
  change ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      6 * (w + 1) + 10])
      (some (divCleanCfg .outer true (b :: bits) (fixedBits (w + 1) d)
        (fixedBits (w + 1) s.remainder) s.quotient [])) = _ at hround
  rw [show s.remainder.bodd :: fixedBits w s.remainder.div2 =
    fixedBits (w + 1) s.remainder by rfl] at hround
  rw [shiftInBit_fixed] at hround
  change _ = some (divCleanCfg .outer true bits (fixedBits (w + 1) d)
    (if subBorrowOut (fixedBits (w + 1) candidate) (fixedBits (w + 1) d) false
      then fixedBits (w + 1) candidate
      else subBits (fixedBits (w + 1) candidate) (fixedBits (w + 1) d) false)
    ((!subBorrowOut (fixedBits (w + 1) candidate) (fixedBits (w + 1) d) false) ::
      s.quotient) []) at hround
  rw [subBorrowOut_fixed_eq_decide_lt (w + 1) candidate d hc hdextra] at hround
  by_cases hle : d ≤ candidate
  · have hnlt : ¬ candidate < d := by omega
    have hsub := fixedBits_sub_of_le (w + 1) hle
    simp [divisionScanStep, candidate, hle, hnlt, hsub] at hround ⊢
    exact hround
  · have hlt : candidate < d := by omega
    simp [divisionScanStep, candidate, hle, hlt] at hround ⊢
    exact hround

theorem div_rounds_fixed (w d : ℕ) (bits : List Bool) (s : DivisionScan)
    (hd0 : 0 < d) (hd : d < 2 ^ w) (hr : s.remainder < d) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      bits.length * (6 * (w + 1) + 10)])
      (some (divCleanCfg .outer true bits (fixedBits (w + 1) d)
        (fixedBits (w + 1) s.remainder) s.quotient [])) =
      some (divCleanCfg .outer true [] (fixedBits (w + 1) d)
        (fixedBits (w + 1) (divisionScan d s bits).remainder)
        (divisionScan d s bits).quotient []) := by
  induction bits generalizing s with
  | nil => simp [divisionScan]
  | cons b bits ih =>
      let s' := divisionScanStep d s b
      have hr' : s'.remainder < d :=
        (divisionScanStep_invariant hd0 s b hr).2
      have hround := div_round_fixed w d s b bits hd hr
      have htail := ih s' hr'
      have hchain :
          ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
            bits.length * (6 * (w + 1) + 10) + (6 * (w + 1) + 10)])
            (some (divCleanCfg .outer true (b :: bits) (fixedBits (w + 1) d)
              (fixedBits (w + 1) s.remainder) s.quotient [])) =
            some (divCleanCfg .outer true [] (fixedBits (w + 1) d)
              (fixedBits (w + 1) (divisionScan d s' bits).remainder)
              (divisionScan d s' bits).quotient []) := by
        rw [Function.iterate_add_apply, hround, htail]
      simpa [divisionScan, s', List.length_cons, Nat.add_mul, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using hchain

/-- Exact intended cost of the zero-divisor execution on `w` dividend bits.
The divisor and remainder have the required extra bit. -/
def divZeroRunTime (w : ℕ) : ℕ := 2 * (w + 1) + 3 + (w + 1)

/-- Exact intended cost of a nonzero restoring-division execution.  Every
one of the `w` rounds scans only `w+1`-bit work words. -/
def divPositiveRunTime (w : ℕ) : ℕ :=
  2 * (w + 1) + 3 + w * (6 * (w + 1) + 10) + 1

/-- A single quadratic bound covering both branches. -/
def divRunTimeBound (w : ℕ) : ℕ :=
  (w + 1) * (6 * (w + 1) + 14) + 5

theorem divZeroRunTime_le_bound (w : ℕ) :
    divZeroRunTime w ≤ divRunTimeBound w := by
  simp [divZeroRunTime, divRunTimeBound]
  nlinarith

theorem divPositiveRunTime_le_bound (w : ℕ) :
    divPositiveRunTime w ≤ divRunTimeBound w := by
  simp [divPositiveRunTime, divRunTimeBound]
  nlinarith

theorem divMachine_zero_correct (w a : ℕ) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[divZeroRunTime w])
        (some (divInitialCfg (fixedBits w a).reverse (fixedBits (w + 1) 0)
          (fixedBits (w + 1) 0))) =
      some (divDoneCfg false (fixedBits (w + 1) 0) (fixedBits (w + 1) 0)
        (fixedBits w 0)) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  have chain {m n : ℕ} {x y z : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) x = y) (h₂ : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, h₁, h₂]
  let dividend := (fixedBits w a).reverse
  let divisor := fixedBits (w + 1) 0
  let remainder := fixedBits (w + 1) 0
  have hfalse : containsTrue divisor = false := by
    simp [divisor, fixedBits_zero]
    induction w with
    | zero => decide
    | succ w ih => simpa [List.replicate_succ, containsTrue] using ih
  have hi := div_inspect_iterate false dividend divisor remainder []
  simp only [Bool.false_or, hfalse, List.append_nil] at hi
  have hi0 : (stepO^[1])
      (some (divCleanCfg .inspectDivisor false dividend [] remainder []
        divisor.reverse)) =
      some (divCleanCfg .restoreInspectedDivisor false dividend [] remainder []
        divisor.reverse) := by
    simpa [stepO] using
      div_step_inspect_nil false dividend remainder divisor.reverse
  have hr := div_restore_inspected_iterate false dividend [] remainder [] divisor.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hr
  have hr0 : (stepO^[1])
      (some (divCleanCfg .restoreInspectedDivisor false dividend divisor remainder [] [])) =
      some (divCleanCfg .dispatch false dividend divisor remainder [] []) := by
    simpa [stepO] using
      div_step_restore_inspected_nil false dividend divisor remainder ([] : List Bool)
  have hd : (stepO^[1])
      (some (divCleanCfg .dispatch false dividend divisor remainder [] [])) =
      some (divCleanCfg .zeroLoop false dividend divisor remainder [] []) := by
    simpa [stepO] using div_step_dispatch_false dividend divisor remainder []
  have hz := div_zero_iterate dividend divisor remainder []
  simp only [List.append_nil] at hz
  have hz0 : (stepO^[1])
      (some (divCleanCfg .zeroLoop false [] divisor remainder
        (dividend.map fun _ => false).reverse [])) =
      some (divDoneCfg false divisor remainder
        (dividend.map fun _ => false).reverse) := by
    simpa [stepO] using div_step_zero_nil divisor remainder
      (dividend.map fun _ => false).reverse
  have h := chain (chain (chain (chain (chain (chain hi hi0) hr) hr0) hd) hz) hz0
  have htime :
      1 + (dividend.length + (1 + (1 + (divisor.length +
        (1 + divisor.length))))) = divZeroRunTime w := by
    simp [dividend, divisor, divZeroRunTime]
    omega
  rw [htime] at h
  have hquot : (dividend.map fun _ => false).reverse = fixedBits w 0 := by
    simp [dividend, fixedBits_zero]
  simpa [stepO, divInitialCfg, divCleanCfg, dividend, divisor, remainder, hquot] using h

theorem divMachine_positive_correct (w a d : ℕ)
    (ha : a < 2 ^ w) (hd0 : 0 < d) (hd : d < 2 ^ w) :
    ((fun o : Option divMachine.Cfg => o.bind divMachine.step)^[
      divPositiveRunTime w])
      (some (divInitialCfg (fixedBits w a).reverse (fixedBits (w + 1) d)
        (fixedBits (w + 1) 0))) =
      some (divDoneCfg true (fixedBits (w + 1) d) (fixedBits (w + 1) (a % d))
        (fixedBits w (a / d))) := by
  let stepO := fun o : Option divMachine.Cfg => o.bind divMachine.step
  have chain {m n : ℕ} {x y z : Option divMachine.Cfg}
      (h₁ : (stepO^[m]) x = y) (h₂ : (stepO^[n]) y = z) :
      (stepO^[n + m]) x = z := by
    rw [Function.iterate_add_apply, h₁, h₂]
  let dividend := (fixedBits w a).reverse
  let divisor := fixedBits (w + 1) d
  let remainder := fixedBits (w + 1) 0
  let initialScan : DivisionScan := ⟨[], 0⟩
  let finalScan := divisionScan d initialScan dividend
  have hdextra : d < 2 ^ (w + 1) := by
    rw [pow_succ]
    omega
  have htrue : containsTrue divisor = true := by
    cases hc : containsTrue divisor with
    | false =>
        have hz := containsTrue_false_bitsValue_zero hc
        rw [bitsValue_fixedBits_of_lt hdextra] at hz
        omega
    | true => rfl
  have hi := div_inspect_iterate false dividend divisor remainder []
  simp only [Bool.false_or, htrue, List.append_nil] at hi
  have hi0 : (stepO^[1])
      (some (divCleanCfg .inspectDivisor true dividend [] remainder [] divisor.reverse)) =
      some (divCleanCfg .restoreInspectedDivisor true dividend [] remainder []
        divisor.reverse) := by
    simpa [stepO] using div_step_inspect_nil true dividend remainder divisor.reverse
  have hr := div_restore_inspected_iterate true dividend [] remainder [] divisor.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hr
  have hr0 : (stepO^[1])
      (some (divCleanCfg .restoreInspectedDivisor true dividend divisor remainder [] [])) =
      some (divCleanCfg .dispatch true dividend divisor remainder [] []) := by
    simpa [stepO] using
      div_step_restore_inspected_nil true dividend divisor remainder ([] : List Bool)
  have hdsp : (stepO^[1])
      (some (divCleanCfg .dispatch true dividend divisor remainder [] [])) =
      some (divCleanCfg .outer true dividend divisor remainder [] []) := by
    simpa [stepO] using div_step_dispatch_true dividend divisor remainder []
  have hlo := div_rounds_fixed w d dividend initialScan hd0 hd hd0
  change (stepO^[dividend.length * (6 * (w + 1) + 10)])
      (some (divCleanCfg .outer true dividend divisor remainder [] [])) =
      some (divCleanCfg .outer true [] divisor
        (fixedBits (w + 1) finalScan.remainder) finalScan.quotient []) at hlo
  have hdone : (stepO^[1])
      (some (divCleanCfg .outer true [] divisor
        (fixedBits (w + 1) finalScan.remainder) finalScan.quotient [])) =
      some (divDoneCfg true divisor (fixedBits (w + 1) finalScan.remainder)
        finalScan.quotient) := by
    simpa [stepO] using div_step_outer_nil divisor
      (fixedBits (w + 1) finalScan.remainder) finalScan.quotient
  have h := chain (chain (chain (chain (chain (chain hi hi0) hr) hr0) hdsp) hlo) hdone
  have htime :
      1 + (dividend.length * (6 * (w + 1) + 10) +
        (1 + (1 + (divisor.length + (1 + divisor.length))))) =
        divPositiveRunTime w := by
    simp [dividend, divisor, divPositiveRunTime]
    omega
  rw [htime] at h
  have hscan := divisionScan_fixed_correct w a d ha hd0
  change bitsValue finalScan.quotient = a / d ∧ finalScan.remainder = a % d at hscan
  have hlen : finalScan.quotient.length = w := by
    dsimp [finalScan, initialScan, dividend]
    rw [divisionScan_quotient_length]
    simp
  have hquot : finalScan.quotient = fixedBits w (a / d) := by
    calc
      finalScan.quotient = fixedBits finalScan.quotient.length
          (bitsValue finalScan.quotient) := (fixedBits_bitsValue _).symm
      _ = fixedBits w (a / d) := by rw [hlen, hscan.1]
  rw [hscan.2, hquot] at h
  simpa [stepO, divInitialCfg, divCleanCfg, dividend, divisor, remainder] using h

end Lax51Proofs.RamToTM
end

-- Module 308/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMSparseBitMacros20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Sparse-symbol versions of the Boolean arithmetic components.  These are
not new algorithms: their exact executions are transported from the already
verified Boolean machines by the alphabet embedding theorem. -/

def sparseAddProgram :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode addMachine.m

def sparseAddCfg (carry : Bool) (left right result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (addCfg carry left right result)

def sparseAddDoneCfg (carry : Bool) (right result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (addDoneCfg carry right result)

theorem sparseAdd_reaches_done (carry : Bool) (as bs result : List Bool)
    (hlen : as.length = bs.length) :
    ((fun o => o.bind (TM2.step sparseAddProgram))^[as.length + 1])
        (some (sparseAddCfg carry as bs result)) =
      some (sparseAddDoneCfg (addCarryOut as bs carry) []
        ((addBits as bs carry).reverse ++ result)) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode addMachine.m
    (addMachine_reaches_done carry as bs result hlen)

def sparseZipProgram (f : Bool → Bool → Bool) :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode (zipMachine f).m

def sparseZipCfg (f : Bool → Bool → Bool) (left right result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (zipCfg f left right result)

def sparseZipDoneCfg (f : Bool → Bool → Bool) (result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (zipDoneCfg f result)

theorem sparseZip_reaches_done (f : Bool → Bool → Bool)
    (as bs result : List Bool) (hlen : as.length = bs.length) :
    ((fun o => o.bind (TM2.step (sparseZipProgram f)))^[as.length + 1])
        (some (sparseZipCfg f as bs result)) =
      some (sparseZipDoneCfg f ((zipBits f as bs).reverse ++ result)) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode (zipMachine f).m
    (zipMachine_reaches_done f as bs result hlen)

def sparseSubProgram :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode subMachine.m

def sparseSubCfg (borrow : Bool) (left right result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (subCfg borrow left right result)

def sparseSubDoneCfg (borrow : Bool) (result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (subDoneCfg borrow result)

def sparseShiftCfg (label : ShiftLabel) (source temp result : List Bool) :=
  mapAlphabetCfg sparseBitEncode (shiftCfg label source temp result)

def sparseMulProgram :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode mulMachine.m

def sparseMulOuterCfg (multiplier multiplicand accumulator : List Bool) :=
  mapAlphabetCfg sparseBitEncode (mulOuterCfg multiplier multiplicand accumulator)

def sparseMulDoneCfg (multiplicand accumulator : List Bool) :=
  mapAlphabetCfg sparseBitEncode (mulDoneCfg multiplicand accumulator)

theorem sparseMul_fixed_correct_with_length (w a b : ℕ) (hw : 0 < w)
    (hb : b < 2 ^ w) :
    ∃ finalMultiplicand : List Bool, finalMultiplicand.length = w ∧
      ((fun o => o.bind (TM2.step sparseMulProgram))^[
        mulRunTime (fixedBits w b) w])
        (some (sparseMulOuterCfg (fixedBits w b) (fixedBits w a) (fixedBits w 0))) =
      some (sparseMulDoneCfg finalMultiplicand (fixedBits w (a * b))) := by
  rcases mulMachine_fixed_correct_with_length w a b hw hb with
    ⟨final, hlen, hrun⟩
  refine ⟨final, hlen, ?_⟩
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode mulMachine.m hrun

def sparseDivProgram :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode divMachine.m

def sparseDivInitialCfg (dividend divisor remainder : List Bool) :=
  mapAlphabetCfg sparseBitEncode (divInitialCfg dividend divisor remainder)

def sparseDivDoneCfg (divisorNonzero : Bool)
    (divisor remainder quotient : List Bool) :=
  mapAlphabetCfg sparseBitEncode
    (divDoneCfg divisorNonzero divisor remainder quotient)

theorem sparseDiv_zero_correct (w a : ℕ) :
    ((fun o => o.bind (TM2.step sparseDivProgram))^[divZeroRunTime w])
      (some (sparseDivInitialCfg (fixedBits w a).reverse (fixedBits (w + 1) 0)
        (fixedBits (w + 1) 0))) =
      some (sparseDivDoneCfg false (fixedBits (w + 1) 0) (fixedBits (w + 1) 0)
        (fixedBits w 0)) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode divMachine.m (divMachine_zero_correct w a)

theorem sparseDiv_positive_correct (w a d : ℕ)
    (ha : a < 2 ^ w) (hd0 : 0 < d) (hd : d < 2 ^ w) :
    ((fun o => o.bind (TM2.step sparseDivProgram))^[divPositiveRunTime w])
      (some (sparseDivInitialCfg (fixedBits w a).reverse (fixedBits (w + 1) d)
        (fixedBits (w + 1) 0))) =
      some (sparseDivDoneCfg true (fixedBits (w + 1) d)
        (fixedBits (w + 1) (a % d)) (fixedBits w (a / d))) := by
  exact transport_iterate_mapAlphabetProgram sparseBitEncode sparseBitDecode
    sparseBitDecode_encode divMachine.m
    (divMachine_positive_correct w a d ha hd0 hd)

end Lax51Proofs.RamToTM
end

-- Module 309/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMDispatcherControl20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51Proofs.Microcode

/-! Finite control used by the RAM interpreter.  For a fixed program all
in-range program counters are finite; every out-of-range counter has the same
observable behavior (instruction fetch fails), so they share one sentinel. -/

abbrev BoundedPC (p : Program) := Fin (p.length + 1)

def boundPC (p : Program) (pc : ℕ) : BoundedPC p :=
  if h : pc < p.length then ⟨pc, by omega⟩ else ⟨p.length, by omega⟩

def BoundedPC.fetch {p : Program} (pc : BoundedPC p) : Option Instr :=
  if pc.val < p.length then p[pc.val]? else none

@[simp] theorem boundPC_val_of_lt {p : Program} {pc : ℕ} (h : pc < p.length) :
    (boundPC p pc).val = pc := by
  simp [boundPC, h]

@[simp] theorem fetch_boundPC (p : Program) (pc : ℕ) :
    (boundPC p pc).fetch = p[pc]? := by
  by_cases h : pc < p.length
  · simp [BoundedPC.fetch, boundPC, h]
  · have hout : p[pc]? = none := List.getElem?_eq_none (by omega)
    simp [BoundedPC.fetch, boundPC, h, hout]

def nextPC (p : Program) (pc : BoundedPC p) : BoundedPC p :=
  boundPC p (pc.val + 1)

def jumpPC (p : Program) (target : ℕ) : BoundedPC p :=
  boundPC p target

theorem nextPC_boundPC_of_lt {p : Program} {pc : ℕ} (h : pc < p.length) :
    nextPC p (boundPC p pc) = boundPC p (pc + 1) := by
  apply Fin.ext
  simp [nextPC, h]

/-- The finite dispatcher only needs the constructor class in its dynamic
control; operands and jump targets are recovered from the fixed program table. -/
inductive InstrClass
  | read | write | load | store | storeInd
  | add | sub | mul | div | and | or | xor | compl | shiftl | shiftr
  | jump | jzero | jgtz | halt
  deriving DecidableEq, Fintype, Inhabited

def instrClass : Instr → InstrClass
  | .read _ => .read
  | .write _ => .write
  | .load _ => .load
  | .store _ => .store
  | .storeInd _ => .storeInd
  | .add _ => .add
  | .sub _ => .sub
  | .mul _ => .mul
  | .div _ => .div
  | .and _ => .and
  | .or _ => .or
  | .xor _ => .xor
  | .compl _ => .compl
  | .shiftl _ => .shiftl
  | .shiftr _ => .shiftr
  | .jump _ => .jump
  | .jzero _ => .jzero
  | .jgtz _ => .jgtz
  | .halt => .halt

/-- The control location at which the next RAM instruction is fetched. -/
inductive DispatchLabel (p : Program)
  | fetch (pc : BoundedPC p)
  | stopped
  deriving DecidableEq, Fintype, Inhabited

def initialDispatchLabel (p : Program) : DispatchLabel p :=
  .fetch (boundPC p 0)

def stateDispatchLabel (p : Program) (s : SparseState) : DispatchLabel p :=
  .fetch (boundPC p s.pc)

theorem fetch_some_pc_lt {p : Program} {pc : ℕ} {i : Instr}
    (h : p[pc]? = some i) : pc < p.length := by
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  contradiction

end Lax51Proofs.RamToTM
end

-- Module 310/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMInterpreterState20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51Proofs.Microcode

/-! Canonical stacks at instruction boundaries.  Work stacks are empty there;
individual verified macros may use them between dispatcher labels. -/

inductive CoreStack
  | accumulator | memory | input | output
  | work0 | work1 | work2 | work3 | work4 | work5 | work6 | work7
  deriving DecidableEq, Fintype, Inhabited

def encodeAccumulator (w a : ℕ) : List SparseSymbol :=
  (fixedBits w a).map SparseSymbol.bit

def encodeInputStack (w : ℕ) (input : List ℕ) : List SparseSymbol :=
  encodeWordList w input ++ [.inputEnd]

/-- The output is reversed so appending one RAM word becomes pushing one
reversed encoded word at the top of the stack. -/
def encodeOutputStack (w : ℕ) (output : List ℕ) : List SparseSymbol :=
  (encodeWordList w output).reverse ++ [.outputEnd]

def encodeMemoryStack (w : ℕ) (memory : SparseMemory) : List SparseSymbol :=
  encodeSparseMemory w memory ++ [.memoryEnd]

def coreStacks (w : ℕ) (s : SparseState) : CoreStack → List SparseSymbol
  | .accumulator => encodeAccumulator w s.acc
  | .memory => encodeMemoryStack w s.mem
  | .input => encodeInputStack w s.inp
  | .output => encodeOutputStack w s.out
  | .work0 | .work1 | .work2 | .work3 | .work4 | .work5 | .work6 | .work7 => []

@[simp] theorem coreStacks_set_pc (w pc : ℕ) (s : SparseState) :
    coreStacks w { s with pc := pc } = coreStacks w s := by
  funext k
  cases k <;> rfl

@[simp] theorem encodeAccumulator_length (w a : ℕ) :
    (encodeAccumulator w a).length = w := by
  simp [encodeAccumulator]

@[simp] theorem encodeMemoryStack_length (w : ℕ) (m : SparseMemory) :
    (encodeMemoryStack w m).length = m.length * (2 * w + 3) + 1 := by
  simp [encodeMemoryStack]

@[simp] theorem encodeInputStack_length (w : ℕ) (input : List ℕ) :
    (encodeInputStack w input).length = input.length * (w + 1) + 1 := by
  simp [encodeInputStack]

@[simp] theorem encodeOutputStack_length (w : ℕ) (output : List ℕ) :
    (encodeOutputStack w output).length = output.length * (w + 1) + 1 := by
  simp [encodeOutputStack]

def coreSize (w : ℕ) (s : SparseState) : ℕ :=
  (coreStacks w s .accumulator).length +
    (coreStacks w s .memory).length +
    (coreStacks w s .input).length +
    (coreStacks w s .output).length

theorem coreSize_eq (w : ℕ) (s : SparseState) :
    coreSize w s = w + s.mem.length * (2 * w + 3) +
      s.inp.length * (w + 1) + s.out.length * (w + 1) + 3 := by
  simp [coreSize, coreStacks]
  omega

/-- Boundary representation used in the one-step simulation theorem. -/
structure RepresentsSparseState (p : Program) (w : ℕ)
    (label : DispatchLabel p) (tapes : CoreStack → List SparseSymbol)
    (s : SparseState) : Prop where
  label_eq : label = stateDispatchLabel p s
  stacks_eq : tapes = coreStacks w s

theorem RepresentsSparseState.initial (p : Program) (w : ℕ) (input : List ℕ) :
    RepresentsSparseState p w (initialDispatchLabel p)
      (coreStacks w (sparseInitState input)) (sparseInitState input) := by
  constructor
  · apply congrArg DispatchLabel.fetch
    apply Fin.ext
    simp [initialDispatchLabel, stateDispatchLabel, sparseInitState]
  · rfl

end Lax51Proofs.RamToTM
end

-- Module 311/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMControlDispatcherMachine20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode

structure DispatchControl where
  held : Option SparseSymbol
  anyTrue : Bool
  deriving DecidableEq, Fintype, Inhabited

private theorem dispatchControl_default : (default : DispatchControl) = ⟨none, false⟩ := rfl

attribute [local simp] dispatchControl_default

def DispatchControl.observe (s : DispatchControl) (a : Option SparseSymbol) :
    DispatchControl :=
  { s with
    held := a,
    anyTrue := s.anyTrue || match a with | some (.bit true) => true | _ => false }

def DispatchControl.clearHeld (s : DispatchControl) : DispatchControl :=
  { s with held := none }

inductive ControlDispatchLabel (p : Program)
  | fetch (pc : BoundedPC p)
  | scanAccumulator (pc target : BoundedPC p) (jumpOnZero : Bool)
  | restoreAccumulator (pc target : BoundedPC p) (jumpOnZero : Bool)
  | data (pc : BoundedPC p) (kind : InstrClass)
  | stopped
  deriving DecidableEq, Fintype, Inhabited

def controlDispatchMachine (p : Program) : Turing.FinTM2 where
  K := CoreStack
  k₀ := .input
  k₁ := .output
  Γ _ := SparseSymbol
  Λ := ControlDispatchLabel p
  main := .fetch (boundPC p 0)
  σ := DispatchControl
  initialState := default
  m
    | .fetch pc =>
        match pc.fetch with
        | none | some .halt => .goto fun _ => .stopped
        | some (.jump target) => .goto fun _ => .fetch (jumpPC p target)
        | some (.jzero target) =>
            .load (fun _ => default) <|
              .goto fun _ => .scanAccumulator pc (jumpPC p target) true
        | some (.jgtz target) =>
            .load (fun _ => default) <|
              .goto fun _ => .scanAccumulator pc (jumpPC p target) false
        | some i => .goto fun _ => .data pc (instrClass i)
    | .scanAccumulator pc target jumpOnZero =>
        .pop .accumulator DispatchControl.observe <|
          .branch (fun s => s.held.isNone)
            (.load DispatchControl.clearHeld <|
              .goto fun _ => .restoreAccumulator pc target jumpOnZero)
            (.push .work0 (fun s => s.held.getD default) <|
              .load DispatchControl.clearHeld <|
                .goto fun _ => .scanAccumulator pc target jumpOnZero)
    | .restoreAccumulator pc target jumpOnZero =>
        .pop .work0 (fun s a => { s with held := a }) <|
          .branch (fun s => s.held.isNone)
            (.load DispatchControl.clearHeld <|
              .branch (fun s => s.anyTrue == !jumpOnZero)
                (.load (fun _ => default) <| .goto fun _ => .fetch target)
                (.load (fun _ => default) <| .goto fun _ => .fetch (nextPC p pc)))
            (.push .accumulator (fun s => s.held.getD default) <|
              .load DispatchControl.clearHeld <|
                .goto fun _ => .restoreAccumulator pc target jumpOnZero)
    | .data _ _ => .halt
    | .stopped => .halt

def controlDispatchCfg (p : Program) (label : ControlDispatchLabel p)
    (state : DispatchControl) (tapes : CoreStack → List SparseSymbol) :
    (controlDispatchMachine p).Cfg where
  l := some label
  var := state
  stk := tapes

def controlBoundaryCfg (p : Program) (pc : ℕ) (w : ℕ) (s : SparseState) :
    (controlDispatchMachine p).Cfg :=
  controlDispatchCfg p (.fetch (boundPC p pc)) default (coreStacks w s)

def controlWorkTapes (base : CoreStack → List SparseSymbol)
    (accumulator work : List SparseSymbol) : CoreStack → List SparseSymbol
  | .accumulator => accumulator
  | .work0 => work
  | k => base k

def controlScanCfg (p : Program) (pc target : BoundedPC p) (jumpOnZero any : Bool)
    (accumulator work : List SparseSymbol)
    (base : CoreStack → List SparseSymbol) : (controlDispatchMachine p).Cfg :=
  controlDispatchCfg p (.scanAccumulator pc target jumpOnZero)
    { held := none, anyTrue := any } (controlWorkTapes base accumulator work)

def controlRestoreCfg (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any : Bool) (accumulator work : List SparseSymbol)
    (base : CoreStack → List SparseSymbol) : (controlDispatchMachine p).Cfg :=
  controlDispatchCfg p (.restoreAccumulator pc target jumpOnZero)
    { held := none, anyTrue := any } (controlWorkTapes base accumulator work)

@[simp] theorem control_step_scan_bit (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any bit : Bool) (bits work : List SparseSymbol)
    (base : CoreStack → List SparseSymbol) :
    (controlDispatchMachine p).step
      (controlScanCfg p pc target jumpOnZero any (.bit bit :: bits) work base) =
      some (controlScanCfg p pc target jumpOnZero (any || bit) bits
        (.bit bit :: work) base) := by
  cases bit <;>
  simp [controlDispatchMachine, controlScanCfg, controlDispatchCfg, controlWorkTapes,
    DispatchControl.observe, DispatchControl.clearHeld, Function.update]
  all_goals
    all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem control_step_scan_nil (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any : Bool) (work : List SparseSymbol)
    (base : CoreStack → List SparseSymbol) :
    (controlDispatchMachine p).step
      (controlScanCfg p pc target jumpOnZero any [] work base) =
      some (controlRestoreCfg p pc target jumpOnZero any [] work base) := by
  simp [controlDispatchMachine, controlScanCfg, controlRestoreCfg,
    controlDispatchCfg, controlWorkTapes, DispatchControl.observe,
    DispatchControl.clearHeld]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem control_scan_iterate (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any : Bool) (bits : List Bool) (work : List SparseSymbol)
    (base : CoreStack → List SparseSymbol) :
    ((fun o : Option (controlDispatchMachine p).Cfg =>
      o.bind (controlDispatchMachine p).step)^[bits.length])
      (some (controlScanCfg p pc target jumpOnZero any
        (bits.map SparseSymbol.bit) work base)) =
      some (controlScanCfg p pc target jumpOnZero (any || containsTrue bits) []
        ((bits.reverse.map SparseSymbol.bit) ++ work) base) := by
  induction bits generalizing any work with
  | nil => simp [containsTrue]
  | cons bit bits ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.map_cons, Option.bind_some, control_step_scan_bit]
      rw [ih]
      simp [containsTrue, List.reverse_cons, List.append_assoc, Bool.or_assoc]

@[simp] theorem control_step_restore_bit (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any bit : Bool) (accumulator : List SparseSymbol) (bits : List Bool)
    (base : CoreStack → List SparseSymbol) :
    (controlDispatchMachine p).step
      (controlRestoreCfg p pc target jumpOnZero any accumulator
        (.bit bit :: bits.map SparseSymbol.bit) base) =
      some (controlRestoreCfg p pc target jumpOnZero any
        (.bit bit :: accumulator) (bits.map SparseSymbol.bit) base) := by
  simp [controlDispatchMachine, controlRestoreCfg, controlDispatchCfg,
    controlWorkTapes, DispatchControl.clearHeld, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem control_restore_iterate (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any : Bool) (accumulator : List SparseSymbol) (bits : List Bool)
    (base : CoreStack → List SparseSymbol) :
    ((fun o : Option (controlDispatchMachine p).Cfg =>
      o.bind (controlDispatchMachine p).step)^[bits.length])
      (some (controlRestoreCfg p pc target jumpOnZero any accumulator
        (bits.map SparseSymbol.bit) base)) =
      some (controlRestoreCfg p pc target jumpOnZero any
        (bits.reverse.map SparseSymbol.bit ++ accumulator) [] base) := by
  induction bits generalizing accumulator with
  | nil => rfl
  | cons bit bits ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.map_cons, Option.bind_some, control_step_restore_bit]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

def conditionalDestination (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any : Bool) : BoundedPC p :=
  if any == !jumpOnZero then target else nextPC p pc

@[simp] theorem control_step_restore_nil (p : Program) (pc target : BoundedPC p)
    (jumpOnZero any : Bool) (accumulator : List SparseSymbol)
    (base : CoreStack → List SparseSymbol) :
    (controlDispatchMachine p).step
      (controlRestoreCfg p pc target jumpOnZero any accumulator [] base) =
      some (controlDispatchCfg p
        (.fetch (conditionalDestination p pc target jumpOnZero any)) default
        (controlWorkTapes base accumulator [])) := by
  by_cases h : any == !jumpOnZero <;>
    simp [controlDispatchMachine, controlRestoreCfg, controlDispatchCfg,
      controlWorkTapes, DispatchControl.clearHeld, conditionalDestination, h]
  all_goals
    all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem controlWorkTapes_boundary (w : ℕ) (s : SparseState) :
    controlWorkTapes (coreStacks w s) (encodeAccumulator w s.acc) [] =
      coreStacks w s := by
  funext k
  cases k <;> rfl

theorem containsTrue_fixedBits (w a : ℕ) (ha : a < 2 ^ w) :
    containsTrue (fixedBits w a) = decide (0 < a) := by
  by_cases hp : 0 < a
  · cases hc : containsTrue (fixedBits w a) with
    | false =>
        have hz := containsTrue_false_bitsValue_zero hc
        rw [bitsValue_fixedBits_of_lt ha] at hz
        omega
    | true => simp [hp]
  · have hz : a = 0 := by omega
    subst a
    simp [fixedBits_zero]
    induction w with
    | zero => rfl
    | succ w ih => simpa [List.replicate_succ, containsTrue] using ih

@[simp] theorem control_step_jzero_fetch {p : Program} {pc target w : ℕ}
    {s : SparseState} (hfetch : p[pc]? = some (.jzero target)) :
    (controlDispatchMachine p).step (controlBoundaryCfg p pc w s) =
      some (controlScanCfg p (boundPC p pc) (jumpPC p target) true false
        (fixedBits w s.acc |>.map SparseSymbol.bit) [] (coreStacks w s)) := by
  simp [controlDispatchMachine, controlBoundaryCfg, controlScanCfg,
    controlDispatchCfg, controlWorkTapes, encodeAccumulator, fetch_boundPC, hfetch]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem control_jzero_correct {p : Program} {pc target w : ℕ} {s : SparseState}
    (hfetch : p[pc]? = some (.jzero target)) (hacc : s.acc < 2 ^ w) :
    let next := if s.acc = 0 then target else pc + 1
    ((fun o : Option (controlDispatchMachine p).Cfg =>
      o.bind (controlDispatchMachine p).step)^[2 * w + 3])
      (some (controlBoundaryCfg p pc w s)) =
      some (controlBoundaryCfg p next w { s with pc := next }) := by
  let stepO := fun o : Option (controlDispatchMachine p).Cfg =>
    o.bind fun a => (controlDispatchMachine p).step a
  let bits := fixedBits w s.acc
  let sourcePC := boundPC p pc
  let targetPC := jumpPC p target
  change (stepO^[2 * w + 3]) (some (controlBoundaryCfg p pc w s)) = _
  have hpc : pc < p.length := fetch_some_pc_lt hfetch
  have chain {m n : ℕ} {a b c : Option (controlDispatchMachine p).Cfg}
      (h₁ : (stepO^[m]) a = b) (h₂ : (stepO^[n]) b = c) :
      (stepO^[n + m]) a = c := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hf : (stepO^[1]) (some (controlBoundaryCfg p pc w s)) =
      some (controlScanCfg p sourcePC targetPC true false
        (bits.map SparseSymbol.bit) [] (coreStacks w s)) := by
    simpa [stepO, bits, sourcePC, targetPC] using
      control_step_jzero_fetch (w := w) (s := s) hfetch
  have hs := control_scan_iterate p sourcePC targetPC true false bits []
    (coreStacks w s)
  simp only [List.append_nil, Bool.false_or] at hs
  have hs0 : (stepO^[1])
      (some (controlScanCfg p sourcePC targetPC true (containsTrue bits) []
        (bits.reverse.map SparseSymbol.bit) (coreStacks w s))) =
      some (controlRestoreCfg p sourcePC targetPC true (containsTrue bits) []
        (bits.reverse.map SparseSymbol.bit) (coreStacks w s)) := by
    simpa [stepO] using control_step_scan_nil p sourcePC targetPC true
      (containsTrue bits) (bits.reverse.map SparseSymbol.bit) (coreStacks w s)
  have hr := control_restore_iterate p sourcePC targetPC true (containsTrue bits) []
    bits.reverse (coreStacks w s)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hr
  have hr0 := control_step_restore_nil p sourcePC targetPC true (containsTrue bits)
    (bits.map SparseSymbol.bit) (coreStacks w s)
  have h := chain (chain (chain (chain hf hs) hs0) hr)
    (show (stepO^[1]) _ = _ by simpa [stepO] using hr0)
  have htime : 1 + (bits.length + (1 + (bits.length + 1))) = 2 * w + 3 := by
    simp [bits]
    omega
  rw [htime] at h
  have htapes :
      controlWorkTapes (coreStacks w s) (bits.map SparseSymbol.bit) [] =
        coreStacks w s := by
    simpa [bits, encodeAccumulator] using controlWorkTapes_boundary w s
  rw [htapes] at h
  rw [containsTrue_fixedBits w s.acc hacc] at h
  by_cases hz : s.acc = 0
  · rw [← coreStacks_set_pc w target s] at h
    simpa [conditionalDestination, sourcePC, targetPC, jumpPC, hz,
      controlBoundaryCfg, bits, encodeAccumulator, controlWorkTapes_boundary,
      ] using h
  · have hp : 0 < s.acc := by omega
    rw [← coreStacks_set_pc w (pc + 1) s] at h
    simpa [conditionalDestination, sourcePC, targetPC, hz, hp,
      controlBoundaryCfg, bits, encodeAccumulator, controlWorkTapes_boundary,
      nextPC_boundPC_of_lt hpc] using h

@[simp] theorem control_step_jgtz_fetch {p : Program} {pc target w : ℕ}
    {s : SparseState} (hfetch : p[pc]? = some (.jgtz target)) :
    (controlDispatchMachine p).step (controlBoundaryCfg p pc w s) =
      some (controlScanCfg p (boundPC p pc) (jumpPC p target) false false
        (fixedBits w s.acc |>.map SparseSymbol.bit) [] (coreStacks w s)) := by
  simp [controlDispatchMachine, controlBoundaryCfg, controlScanCfg,
    controlDispatchCfg, controlWorkTapes, fetch_boundPC, hfetch]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem control_jgtz_correct {p : Program} {pc target w : ℕ} {s : SparseState}
    (hfetch : p[pc]? = some (.jgtz target)) (hacc : s.acc < 2 ^ w) :
    let next := if 0 < s.acc then target else pc + 1
    ((fun o : Option (controlDispatchMachine p).Cfg =>
      o.bind (controlDispatchMachine p).step)^[2 * w + 3])
      (some (controlBoundaryCfg p pc w s)) =
      some (controlBoundaryCfg p next w { s with pc := next }) := by
  let stepO := fun o : Option (controlDispatchMachine p).Cfg =>
    o.bind fun a => (controlDispatchMachine p).step a
  let bits := fixedBits w s.acc
  let sourcePC := boundPC p pc
  let targetPC := jumpPC p target
  change (stepO^[2 * w + 3]) (some (controlBoundaryCfg p pc w s)) = _
  have hpc : pc < p.length := fetch_some_pc_lt hfetch
  have chain {m n : ℕ} {a b c : Option (controlDispatchMachine p).Cfg}
      (h₁ : (stepO^[m]) a = b) (h₂ : (stepO^[n]) b = c) :
      (stepO^[n + m]) a = c := by
    rw [Function.iterate_add_apply, h₁, h₂]
  have hf : (stepO^[1]) (some (controlBoundaryCfg p pc w s)) =
      some (controlScanCfg p sourcePC targetPC false false
        (bits.map SparseSymbol.bit) [] (coreStacks w s)) := by
    simpa [stepO, bits, sourcePC, targetPC] using
      control_step_jgtz_fetch (w := w) (s := s) hfetch
  have hs := control_scan_iterate p sourcePC targetPC false false bits []
    (coreStacks w s)
  simp only [List.append_nil, Bool.false_or] at hs
  have hs0 : (stepO^[1])
      (some (controlScanCfg p sourcePC targetPC false (containsTrue bits) []
        (bits.reverse.map SparseSymbol.bit) (coreStacks w s))) =
      some (controlRestoreCfg p sourcePC targetPC false (containsTrue bits) []
        (bits.reverse.map SparseSymbol.bit) (coreStacks w s)) := by
    simpa [stepO] using control_step_scan_nil p sourcePC targetPC false
      (containsTrue bits) (bits.reverse.map SparseSymbol.bit) (coreStacks w s)
  have hr := control_restore_iterate p sourcePC targetPC false (containsTrue bits) []
    bits.reverse (coreStacks w s)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hr
  have hr0 := control_step_restore_nil p sourcePC targetPC false (containsTrue bits)
    (bits.map SparseSymbol.bit) (coreStacks w s)
  have h := chain (chain (chain (chain hf hs) hs0) hr)
    (show (stepO^[1]) _ = _ by simpa [stepO] using hr0)
  have htime : 1 + (bits.length + (1 + (bits.length + 1))) = 2 * w + 3 := by
    simp [bits]
    omega
  rw [htime] at h
  have htapes :
      controlWorkTapes (coreStacks w s) (bits.map SparseSymbol.bit) [] =
        coreStacks w s := by
    simpa [bits, encodeAccumulator] using controlWorkTapes_boundary w s
  rw [htapes] at h
  rw [containsTrue_fixedBits w s.acc hacc] at h
  by_cases hp : 0 < s.acc
  · rw [← coreStacks_set_pc w target s] at h
    simpa [conditionalDestination, sourcePC, targetPC, jumpPC, hp,
      controlBoundaryCfg, bits, encodeAccumulator, controlWorkTapes_boundary] using h
  · have hz : s.acc = 0 := by omega
    rw [← coreStacks_set_pc w (pc + 1) s] at h
    simpa [conditionalDestination, sourcePC, targetPC, hp, hz,
      controlBoundaryCfg, bits, encodeAccumulator, controlWorkTapes_boundary,
      nextPC_boundPC_of_lt hpc] using h

@[simp] theorem control_step_stopped (p : Program) (state : DispatchControl)
    (tapes : CoreStack → List SparseSymbol) :
    (controlDispatchMachine p).step
      (controlDispatchCfg p .stopped state tapes) =
      some { l := none, var := state, stk := tapes } := by
  rfl

end Lax51Proofs.RamToTM
end

-- Module 312/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMacroSplice20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A verified macro can be spliced into a larger finite-stack machine.  Its
ordinary labels execute exactly the original program; its distinguished done
label performs one return step into the ambient controller. -/

def AvoidsDone {α K Λ σ : Type} [DecidableEq K]
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (done : Λ) : ℕ → TM2.Cfg (fun _ : K => α) Λ σ → Prop
  | 0, _ => True
  | n + 1, c => c.l ≠ some done ∧
      match TM2.step program c with
      | none => True
      | some c' => AvoidsDone program done n c'

theorem step_at_halt_label {K Λ σ : Type} {α : K → Type} [DecidableEq K]
    (program : Λ → TM2.Stmt α Λ σ) (done : Λ)
    (hdone : program done = .halt)
    (state : σ) (stk : (k : K) → List (α k)) :
    TM2.step program
      ({ l := some done, var := state, stk := stk } :
        TM2.Cfg α Λ σ) =
      some { l := none, var := state, stk := stk } := by
  simp [TM2.step, hdone]

theorem avoidsDone_of_reaches_done {α K Λ σ : Type} [DecidableEq K]
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (hdone : program done = .halt) {n : ℕ}
    {c d : TM2.Cfg (fun _ : K => α) Λ σ}
    (hrun : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d)
    (hd : d.l = some done) : AvoidsDone program done n c := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hrun
      simp only [Option.bind_some] at hrun
      cases hstep : TM2.step program c with
      | none =>
          rw [hstep, iterate_optionBind_none] at hrun
          contradiction
      | some c' =>
          rw [hstep] at hrun
          have hc : c.l ≠ some done := by
            intro hcDone
            rcases c with ⟨label, state, stk⟩
            simp only at hcDone
            subst label
            have hs := step_at_halt_label program done hdone state stk
            rw [hstep] at hs
            have hc'eq := Option.some.inj hs
            subst c'
            cases n with
            | zero =>
                simp only [Function.iterate_zero_apply] at hrun
                have heq := Option.some.inj hrun
                rw [← heq] at hd
                simp at hd
            | succ n =>
                rw [Function.iterate_succ_apply] at hrun
                simp only [Option.bind_some] at hrun
                change ((fun o => o.bind (TM2.step program))^[n + 1]) none =
                  some d at hrun
                rw [iterate_optionBind_none] at hrun
                contradiction
          refine ⟨hc, ?_⟩
          simpa [AvoidsDone, hstep] using ih hrun

end Lax51Proofs.RamToTM
end

-- Module 313/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMacroSpliceInstances20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Ready-to-use spliced forms of the two macros used by operand evaluation. -/

def lookupScanProgram : LookupScanLabel →
    TM2.Stmt (fun _ : LookupScanStack => SparseSymbol) LookupScanLabel
      LookupCellControl :=
  lookupScanMachine.m

def lookupScanMacroCfg (label : LookupScanLabel) (equal : Bool)
    (source address value cellBackup query addressBackup queryBackup processed trash :
      List SparseSymbol) :
    TM2.Cfg (fun _ : LookupScanStack => SparseSymbol) LookupScanLabel
      LookupCellControl where
  l := some label
  var := ⟨none, equal, none, none⟩
  stk := lookupScanStacks source address value cellBackup query addressBackup queryBackup
    processed trash

end Lax51Proofs.RamToTM
end

-- Module 314/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMStackRenaming20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A finite local macro may reuse selected stacks of a larger interpreter.
The partial inverse makes this renaming executable and gives the exact update
law needed by the step simulation proof. -/

structure StackRenaming (K K' : Type) where
  encode : K → K'
  decode : K' → Option K
  decode_encode : ∀ k, decode (encode k) = some k
  encode_decode : ∀ {k' k}, decode k' = some k → encode k = k'

theorem StackRenaming.encode_injective {K K' : Type} (e : StackRenaming K K') :
    Function.Injective e.encode := by
  intro a b h
  have := congrArg e.decode h
  simpa [e.decode_encode] using this

def renamedStacks {α K K' : Type} (e : StackRenaming K K')
    (inner : K → List α) (ambient : K' → List α) : K' → List α :=
  fun k' => match e.decode k' with
    | some k => inner k
    | none => ambient k'

@[simp] theorem renamedStacks_encode {α K K' : Type} (e : StackRenaming K K')
    (inner : K → List α) (ambient : K' → List α) (k : K) :
    renamedStacks e inner ambient (e.encode k) = inner k := by
  simp [renamedStacks, e.decode_encode]

theorem update_renamedStacks {α K K' : Type} [DecidableEq K]
    [DecidableEq K'] (e : StackRenaming K K')
    (inner : K → List α) (ambient : K' → List α) (k : K) (xs : List α) :
    Function.update (renamedStacks e inner ambient) (e.encode k) xs =
      renamedStacks e (Function.update inner k xs) ambient := by
  funext j
  cases hdecode : e.decode j with
  | none =>
      have hne : j ≠ e.encode k := by
        intro h
        subst j
        rw [e.decode_encode] at hdecode
        contradiction
      simp [renamedStacks, hdecode, hne]
  | some jlocal =>
      have hj : e.encode jlocal = j := e.encode_decode hdecode
      by_cases h : jlocal = k
      · subst jlocal
        subst j
        simp [renamedStacks, e.decode_encode]
      · have hne : j ≠ e.encode k := by
          intro heq
          rw [← hj] at heq
          exact h (e.encode_injective heq)
        simp [renamedStacks, hdecode, h, hne]

end Lax51Proofs.RamToTM
end

-- Module 315/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMInterpreterStackRenamings20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Concrete, collision-free placements of operand-evaluation macro stacks
inside the global RAM-interpreter stack set. -/

def literalWordCoreEncode : LiteralWordStack → CoreStack
  | .query => .accumulator
  | .backup => .work7
  | .result => .work0

def literalWordCoreDecode : CoreStack → Option LiteralWordStack
  | .accumulator => some .query
  | .work7 => some .backup
  | .work0 => some .result
  | _ => none

def literalWordCoreRenaming : StackRenaming LiteralWordStack CoreStack where
  encode := literalWordCoreEncode
  decode := literalWordCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [literalWordCoreDecode,
      literalWordCoreEncode] at h ⊢

def literalQueryCoreEncode : LiteralWordStack → CoreStack
  | .query => .accumulator
  | .backup => .work7
  | .result => .work1

def literalQueryCoreDecode : CoreStack → Option LiteralWordStack
  | .accumulator => some .query
  | .work7 => some .backup
  | .work1 => some .result
  | _ => none

def literalQueryCoreRenaming : StackRenaming LiteralWordStack CoreStack where
  encode := literalQueryCoreEncode
  decode := literalQueryCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [literalQueryCoreDecode,
      literalQueryCoreEncode] at h ⊢

def zeroWordCoreEncode : ZeroWordStack → CoreStack
  | .query => .accumulator
  | .backup => .work7
  | .result => .work0

def zeroWordCoreDecode : CoreStack → Option ZeroWordStack
  | .accumulator => some .query
  | .work7 => some .backup
  | .work0 => some .result
  | _ => none

def zeroWordCoreRenaming : StackRenaming ZeroWordStack CoreStack where
  encode := zeroWordCoreEncode
  decode := zeroWordCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [zeroWordCoreDecode,
      zeroWordCoreEncode] at h ⊢

def lookupCoreEncode : LookupScanStack → CoreStack
  | .source => .memory
  | .value => .work0
  | .query => .work1
  | .address => .work2
  | .cellBackup => .work3
  | .addressBackup => .work4
  | .queryBackup => .work5
  | .processed => .work6
  | .trash => .work7

def lookupCoreDecode : CoreStack → Option LookupScanStack
  | .memory => some .source
  | .work0 => some .value
  | .work1 => some .query
  | .work2 => some .address
  | .work3 => some .cellBackup
  | .work4 => some .addressBackup
  | .work5 => some .queryBackup
  | .work6 => some .processed
  | .work7 => some .trash
  | _ => none

def lookupCoreRenaming : StackRenaming LookupScanStack CoreStack where
  encode := lookupCoreEncode
  decode := lookupCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [lookupCoreDecode, lookupCoreEncode] at h ⊢

@[simp] theorem renamedStacks_literal_accumulator
    (inner : LiteralWordStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks literalWordCoreRenaming inner ambient .accumulator =
      inner .query := by rfl

@[simp] theorem renamedStacks_literal_result
    (inner : LiteralWordStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks literalWordCoreRenaming inner ambient .work0 =
      inner .result := by rfl

@[simp] theorem renamedStacks_literalQuery_result
    (inner : LiteralWordStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks literalQueryCoreRenaming inner ambient .work1 =
      inner .result := by rfl

@[simp] theorem renamedStacks_zero_query
    (inner : ZeroWordStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks zeroWordCoreRenaming inner ambient .accumulator =
      inner .query := by rfl

@[simp] theorem renamedStacks_zero_result
    (inner : ZeroWordStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks zeroWordCoreRenaming inner ambient .work0 =
      inner .result := by rfl

@[simp] theorem renamedStacks_lookup_memory
    (inner : LookupScanStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks lookupCoreRenaming inner ambient .memory = inner .source := by rfl

@[simp] theorem renamedStacks_lookup_value
    (inner : LookupScanStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks lookupCoreRenaming inner ambient .work0 = inner .value := by rfl

@[simp] theorem renamedStacks_lookup_query
    (inner : LookupScanStack → List SparseSymbol)
    (ambient : CoreStack → List SparseSymbol) :
    renamedStacks lookupCoreRenaming inner ambient .work1 = inner .query := by rfl

end Lax51Proofs.RamToTM
end

-- Module 316/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMArithmeticStackRenamings20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

/-! Concrete placements of the arithmetic macro stacks in `CoreStack`. -/

def binaryCoreEncode : AddStack → CoreStack
  | .left => .accumulator
  | .right => .work1
  | .result => .work0

def binaryCoreDecode : CoreStack → Option AddStack
  | .accumulator => some .left
  | .work1 => some .right
  | .work0 => some .result
  | _ => none

def binaryCoreRenaming : StackRenaming AddStack CoreStack where
  encode := binaryCoreEncode
  decode := binaryCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [binaryCoreDecode, binaryCoreEncode] at h ⊢

def mulCoreEncode : MulStack → CoreStack
  | .multiplier => .work1
  | .multiplicand => .accumulator
  | .accumulator => .work0
  | .multiplicandBackup => .work2
  | .sumReverse => .work3
  | .shiftTemp => .work4

def mulCoreDecode : CoreStack → Option MulStack
  | .work1 => some .multiplier
  | .accumulator => some .multiplicand
  | .work0 => some .accumulator
  | .work2 => some .multiplicandBackup
  | .work3 => some .sumReverse
  | .work4 => some .shiftTemp
  | _ => none

def mulCoreRenaming : StackRenaming MulStack CoreStack where
  encode := mulCoreEncode
  decode := mulCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [mulCoreDecode, mulCoreEncode] at h ⊢

def divCoreEncode : DivStack → CoreStack
  | .dividend => .accumulator
  | .divisor => .work1
  | .remainder => .work2
  | .quotient => .work0
  | .divisorBackup => .work3
  | .remainderBackup => .work4
  | .differenceReverse => .work5
  | .shiftTemp => .work6

def divCoreDecode : CoreStack → Option DivStack
  | .accumulator => some .dividend
  | .work1 => some .divisor
  | .work2 => some .remainder
  | .work0 => some .quotient
  | .work3 => some .divisorBackup
  | .work4 => some .remainderBackup
  | .work5 => some .differenceReverse
  | .work6 => some .shiftTemp
  | _ => none

def divCoreRenaming : StackRenaming DivStack CoreStack where
  encode := divCoreEncode
  decode := divCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [divCoreDecode, divCoreEncode] at h ⊢

@[simp] theorem renamedStacks_binary_left
    (inner : AddStack → List SparseSymbol) (ambient : CoreStack → List SparseSymbol) :
    renamedStacks binaryCoreRenaming inner ambient .accumulator = inner .left := by rfl

@[simp] theorem renamedStacks_binary_result
    (inner : AddStack → List SparseSymbol) (ambient : CoreStack → List SparseSymbol) :
    renamedStacks binaryCoreRenaming inner ambient .work0 = inner .result := by rfl

@[simp] theorem renamedStacks_mul_result
    (inner : MulStack → List SparseSymbol) (ambient : CoreStack → List SparseSymbol) :
    renamedStacks mulCoreRenaming inner ambient .work0 = inner .accumulator := by rfl

@[simp] theorem renamedStacks_div_quotient
    (inner : DivStack → List SparseSymbol) (ambient : CoreStack → List SparseSymbol) :
    renamedStacks divCoreRenaming inner ambient .work0 = inner .quotient := by rfl

end Lax51Proofs.RamToTM
end

-- Module 317/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMBinaryCoreMacros20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def sparseAddCoreProgram : AddLabel →
    TM2.Stmt (fun _ : AddStack => SparseSymbol) AddLabel AddControl
  | .loop => mapAlphabetStmt sparseBitEncode sparseBitDecode
      (addIteration .left .right .result .loop .done)
  | .done => .halt

def sparseAddLocalCfg (carry : Bool) (left right result : List Bool) :
    TM2.Cfg (fun _ : AddStack => SparseSymbol) AddLabel AddControl where
  l := some .loop
  var := ⟨carry, none, none⟩
  stk := mapAlphabetStacks sparseBitEncode (addStackFamily left right result)

def sparseAddLocalDoneCfg (carry : Bool) (right result : List Bool) :
    TM2.Cfg (fun _ : AddStack => SparseSymbol) AddLabel AddControl where
  l := some .done
  var := ⟨carry, none, none⟩
  stk := mapAlphabetStacks sparseBitEncode (addStackFamily [] right result)

theorem sparseAddLocal_correct (carry : Bool) (left right result : List Bool)
    (hlen : left.length = right.length) :
    ((fun o => o.bind (TM2.step sparseAddCoreProgram))^[left.length + 1])
      (some (sparseAddLocalCfg carry left right result)) =
      some (sparseAddLocalDoneCfg (addCarryOut left right carry) []
        ((addBits left right carry).reverse ++ result)) := by
  have hp : sparseAddCoreProgram = sparseAddProgram := by
    funext l
    cases l <;> rfl
  rw [hp]
  simpa [sparseAddLocalCfg, sparseAddLocalDoneCfg, sparseAddCfg,
    sparseAddDoneCfg, addCfg, addDoneCfg, mapAlphabetCfg, addMachine, Turing.FinTM2.Cfg] using
      sparseAdd_reaches_done carry left right result hlen

def sparseZipCoreProgram (f : Bool → Bool → Bool) : AddLabel →
    TM2.Stmt (fun _ : AddStack => SparseSymbol) AddLabel ZipControl
  | .loop => mapAlphabetStmt sparseBitEncode sparseBitDecode
      (zipIteration f .left .right .result .loop .done)
  | .done => .halt

def sparseZipLocalCfg (f : Bool → Bool → Bool)
    (left right result : List Bool) :
    TM2.Cfg (fun _ : AddStack => SparseSymbol) AddLabel ZipControl where
  l := some .loop
  var := ⟨none, none⟩
  stk := mapAlphabetStacks sparseBitEncode (addStackFamily left right result)

def sparseZipLocalDoneCfg (f : Bool → Bool → Bool) (result : List Bool) :
    TM2.Cfg (fun _ : AddStack => SparseSymbol) AddLabel ZipControl where
  l := some .done
  var := ⟨none, none⟩
  stk := mapAlphabetStacks sparseBitEncode (addStackFamily [] [] result)

theorem sparseZipLocal_correct (f : Bool → Bool → Bool)
    (left right result : List Bool) (hlen : left.length = right.length) :
    ((fun o => o.bind (TM2.step (sparseZipCoreProgram f)))^[left.length + 1])
      (some (sparseZipLocalCfg f left right result)) =
      some (sparseZipLocalDoneCfg f ((zipBits f left right).reverse ++ result)) := by
  have hp : sparseZipCoreProgram f = sparseZipProgram f := by
    funext l
    cases l <;> rfl
  rw [hp]
  simpa [sparseZipLocalCfg, sparseZipLocalDoneCfg, sparseZipCfg,
    sparseZipDoneCfg, zipCfg, zipDoneCfg, zipPartialDoneCfg,
    mapAlphabetCfg, zipMachine, Turing.FinTM2.Cfg] using
      sparseZip_reaches_done f left right result hlen

def sparseSubCoreProgram : AddLabel →
    TM2.Stmt (fun _ : AddStack => SparseSymbol) AddLabel SubControl
  | .loop => mapAlphabetStmt sparseBitEncode sparseBitDecode
      (subIteration .left .right .result .loop .done)
  | .done => .halt

def sparseSubLocalCfg (borrow : Bool) (left right result : List Bool) :
    TM2.Cfg (fun _ : AddStack => SparseSymbol) AddLabel SubControl where
  l := some .loop
  var := ⟨borrow, none, none⟩
  stk := mapAlphabetStacks sparseBitEncode (addStackFamily left right result)

def sparseSubLocalDoneCfg (borrow : Bool) (result : List Bool) :
    TM2.Cfg (fun _ : AddStack => SparseSymbol) AddLabel SubControl where
  l := some .done
  var := ⟨borrow, none, none⟩
  stk := mapAlphabetStacks sparseBitEncode (addStackFamily [] [] result)

end Lax51Proofs.RamToTM
end

-- Module 318/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMultiplyCoreMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def mulBaseProgram : MulLabel →
    TM2.Stmt (fun _ : MulStack => Bool) MulLabel MulControl
  | .outer =>
      .pop .multiplier (fun s a => { s with selected := a }) <|
        .branch (fun s => s.selected.isNone)
          (.goto fun _ => .done) (.goto fun _ => .select)
  | .select => .branch (fun s => s.selected.getD false)
      (.load (fun s => { s with carry := false, left := none, right := none }) <|
        .goto fun _ => .add)
      (.goto fun _ => .shiftFirst)
  | .add =>
      .pop .multiplicand (fun s a => { s with left := a }) <|
        .branch (fun s => s.left.isNone)
          (.goto fun _ => .restoreMultiplicand)
          (.pop .accumulator (fun s b => { s with right := b }) <|
            .push .multiplicandBackup (fun s => s.left.getD false) <|
              .push .sumReverse MulControl.sumBit <|
                .load MulControl.addAdvance <| .goto fun _ => .add)
  | .restoreMultiplicand => mulMoveIteration .multiplicandBackup .multiplicand
      .restoreMultiplicand .restoreSum
  | .restoreSum => mulMoveIteration .sumReverse .accumulator
      .restoreSum .shiftFirst
  | .shiftFirst => mulMoveIteration .multiplicand .shiftTemp
      .shiftFirst .shiftDiscard
  | .shiftDiscard =>
      .pop .shiftTemp (fun s _ => MulControl.clearHeld s) <|
        .goto fun _ => .shiftSecond
  | .shiftSecond => mulMoveIteration .shiftTemp .multiplicand
      .shiftSecond .shiftPrepend
  | .shiftPrepend => .push .multiplicand (fun _ => false) <|
      .load (fun _ => default) <| .goto fun _ => .outer
  | .done => .halt

def sparseMulCoreProgram : MulLabel →
    TM2.Stmt (fun _ : MulStack => SparseSymbol) MulLabel MulControl :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode mulBaseProgram

def sparseMulLocalOuterCfg (multiplier multiplicand accumulator : List Bool) :
    TM2.Cfg (fun _ : MulStack => SparseSymbol) MulLabel MulControl where
  l := some .outer
  var := default
  stk := mapAlphabetStacks sparseBitEncode
    (mulStacks multiplier multiplicand accumulator [] [] [])

def sparseMulLocalDoneCfg (multiplicand accumulator : List Bool) :
    TM2.Cfg (fun _ : MulStack => SparseSymbol) MulLabel MulControl where
  l := some .done
  var := default
  stk := mapAlphabetStacks sparseBitEncode
    (mulStacks [] multiplicand accumulator [] [] [])

theorem sparseMulLocal_fixed_correct_with_length (w a b : ℕ) (hw : 0 < w)
    (hb : b < 2 ^ w) :
    ∃ finalMultiplicand : List Bool, finalMultiplicand.length = w ∧
      ((fun o => o.bind (TM2.step sparseMulCoreProgram))^[
        mulRunTime (fixedBits w b) w])
        (some (sparseMulLocalOuterCfg
          (fixedBits w b) (fixedBits w a) (fixedBits w 0))) =
      some (sparseMulLocalDoneCfg finalMultiplicand (fixedBits w (a * b))) := by
  rcases sparseMul_fixed_correct_with_length w a b hw hb with
    ⟨final, hlen, hrun⟩
  refine ⟨final, hlen, ?_⟩
  have hp : sparseMulCoreProgram = sparseMulProgram := by
    funext l
    cases l <;> rfl
  rw [hp]
  simpa [sparseMulLocalOuterCfg, sparseMulLocalDoneCfg, sparseMulOuterCfg,
    sparseMulDoneCfg, mulOuterCfg, mulDoneCfg, mapAlphabetCfg, mulMachine, Turing.FinTM2.Cfg] using hrun

end Lax51Proofs.RamToTM
end

-- Module 319/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMDivideCoreMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def divBaseProgram : DivLabel →
    TM2.Stmt (fun _ : DivStack => Bool) DivLabel DivControl :=
  fun label => divMachine.m label

def sparseDivCoreProgram : DivLabel →
    TM2.Stmt (fun _ : DivStack => SparseSymbol) DivLabel DivControl :=
  mapAlphabetProgram sparseBitEncode sparseBitDecode divBaseProgram

def sparseDivLocalInitialCfg (dividend divisor remainder : List Bool) :
    TM2.Cfg (fun _ : DivStack => SparseSymbol) DivLabel DivControl where
  l := some .inspectDivisor
  var := default
  stk := mapAlphabetStacks sparseBitEncode
    (divStacks dividend divisor remainder [] [] [] [] [])

def sparseDivLocalDoneCfg (divisorNonzero : Bool)
    (divisor remainder quotient : List Bool) :
    TM2.Cfg (fun _ : DivStack => SparseSymbol) DivLabel DivControl where
  l := some .done
  var := { (default : DivControl) with divisorNonzero := divisorNonzero }
  stk := mapAlphabetStacks sparseBitEncode
    (divStacks [] divisor remainder quotient [] [] [] [])

theorem sparseDivLocal_zero_correct (w a : ℕ) :
    ((fun o => o.bind (TM2.step sparseDivCoreProgram))^[divZeroRunTime w])
      (some (sparseDivLocalInitialCfg (fixedBits w a).reverse
        (fixedBits (w + 1) 0) (fixedBits (w + 1) 0))) =
      some (sparseDivLocalDoneCfg false (fixedBits (w + 1) 0)
        (fixedBits (w + 1) 0) (fixedBits w 0)) := by
  have hp : sparseDivCoreProgram = sparseDivProgram := by
    funext l
    cases l <;> rfl
  rw [hp]
  simpa [sparseDivLocalInitialCfg, sparseDivLocalDoneCfg, sparseDivInitialCfg,
    sparseDivDoneCfg, divInitialCfg, divDoneCfg, divCfg, mapAlphabetCfg, divMachine, Turing.FinTM2.Cfg] using
      sparseDiv_zero_correct w a

theorem sparseDivLocal_positive_correct (w a d : ℕ)
    (ha : a < 2 ^ w) (hd0 : 0 < d) (hd : d < 2 ^ w) :
    ((fun o => o.bind (TM2.step sparseDivCoreProgram))^[divPositiveRunTime w])
      (some (sparseDivLocalInitialCfg (fixedBits w a).reverse
        (fixedBits (w + 1) d) (fixedBits (w + 1) 0))) =
      some (sparseDivLocalDoneCfg true (fixedBits (w + 1) d)
        (fixedBits (w + 1) (a % d)) (fixedBits w (a / d))) := by
  have hp : sparseDivCoreProgram = sparseDivProgram := by
    funext l
    cases l <;> rfl
  rw [hp]
  simpa [sparseDivLocalInitialCfg, sparseDivLocalDoneCfg, sparseDivInitialCfg,
    sparseDivDoneCfg, divInitialCfg, divDoneCfg, divCfg, mapAlphabetCfg, divMachine, Turing.FinTM2.Cfg] using
      sparseDiv_positive_correct w a d ha hd0 hd

end Lax51Proofs.RamToTM
end

-- Module 320/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMemoryWriteCoreMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def prependCoreEncode : PrependCellStack → CoreStack
  | .address => .work0
  | .value => .work1
  | .memory => .memory

def prependCoreDecode : CoreStack → Option PrependCellStack
  | .work0 => some .address
  | .work1 => some .value
  | .memory => some .memory
  | _ => none

def prependCoreRenaming : StackRenaming PrependCellStack CoreStack where
  encode := prependCoreEncode
  decode := prependCoreDecode
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp [prependCoreDecode, prependCoreEncode] at h ⊢

def prependCoreProgram : PrependCellLabel →
    TM2.Stmt (fun _ : PrependCellStack => SparseSymbol)
      PrependCellLabel PrependCellControl :=
  fun label => prependCellMachine.m label

def prependLocalCfg (label : PrependCellLabel)
    (address value memory : List SparseSymbol) :
    TM2.Cfg (fun _ : PrependCellStack => SparseSymbol)
      PrependCellLabel PrependCellControl where
  l := some label
  var := default
  stk := prependCellStacks address value memory

theorem prependLocal_fixed_correct (w a v : ℕ) (memory : List SparseSymbol) :
    ((fun o => o.bind (TM2.step prependCoreProgram))^[2 * w + 5])
      (some (prependLocalCfg .cellEnd
        ((fixedBits w a).reverse.map SparseSymbol.bit)
        ((fixedBits w v).reverse.map SparseSymbol.bit) memory)) =
      some (prependLocalCfg .done [] [] (encodeSparseCell w (a, v) ++ memory)) := by
  have hp : prependCoreProgram = prependCellMachine.m := by
    funext l
    rfl
  rw [hp]
  simpa [prependLocalCfg, prependCellCfg, prependCellMachine, Turing.FinTM2.Cfg] using
    prependCell_fixed_correct w a v memory

end Lax51Proofs.RamToTM
end

-- Module 321/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCoreMoveMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def symbolMoveCoreEncode (source target : CoreStack) : SymbolMoveStack → CoreStack
  | .source => source
  | .target => target

def symbolMoveCoreDecode (source target : CoreStack) : CoreStack → Option SymbolMoveStack :=
  fun k => if k = source then some .source
    else if k = target then some .target else none

def symbolMoveCoreRenaming (source target : CoreStack) (hne : source ≠ target) :
    StackRenaming SymbolMoveStack CoreStack where
  encode := symbolMoveCoreEncode source target
  decode := symbolMoveCoreDecode source target
  decode_encode := by
    intro k
    cases k
    · simp [symbolMoveCoreDecode, symbolMoveCoreEncode]
    · simp [symbolMoveCoreDecode, symbolMoveCoreEncode, hne, Ne.symm hne]
  encode_decode := by
    intro k' k h
    cases k with
    | source =>
        have hs : k' = source := by
          by_cases hs : k' = source
          · exact hs
          · simp [symbolMoveCoreDecode, hs] at h
        exact hs.symm
    | target =>
        have ht : k' = target := by
          by_cases hs : k' = source
          · subst k'
            simp [symbolMoveCoreDecode, hne] at h
          · by_cases ht : k' = target
            · exact ht
            · simp [symbolMoveCoreDecode, hs, ht] at h
        exact ht.symm

def symbolMoveCoreProgram : SymbolMoveLabel →
    TM2.Stmt (fun _ : SymbolMoveStack => SparseSymbol)
      SymbolMoveLabel SymbolMoveControl :=
  fun label => symbolMoveMachine.m label

def symbolMoveLocalCfg (label : SymbolMoveLabel)
    (source target : List SparseSymbol) :
    TM2.Cfg (fun _ : SymbolMoveStack => SparseSymbol)
      SymbolMoveLabel SymbolMoveControl where
  l := some label
  var := default
  stk := symbolMoveStacks source target

def symbolMoveLocalCfgState (label : SymbolMoveLabel)
    (state : SymbolMoveControl) (source target : List SparseSymbol) :
    TM2.Cfg (fun _ : SymbolMoveStack => SparseSymbol)
      SymbolMoveLabel SymbolMoveControl where
  l := some label
  var := state
  stk := symbolMoveStacks source target

theorem symbolMoveLocal_correct_from (state : SymbolMoveControl)
    (source target : List SparseSymbol) :
    ((fun o => o.bind (TM2.step symbolMoveCoreProgram))^[source.length + 1])
      (some (symbolMoveLocalCfgState .loop state source target)) =
      some (symbolMoveLocalCfg .done [] (source.reverse ++ target)) := by
  change ((fun o : Option symbolMoveMachine.Cfg =>
      o.bind symbolMoveMachine.step)^[source.length + 1])
      (some (symbolMoveCfgState state source target)) =
      some (symbolMoveDoneCfg (source.reverse ++ target))
  exact symbolMove_reaches_done_from state source target

theorem symbolMoveLocal_correct (source target : List SparseSymbol) :
    ((fun o => o.bind (TM2.step symbolMoveCoreProgram))^[source.length + 1])
      (some (symbolMoveLocalCfg .loop source target)) =
      some (symbolMoveLocalCfg .done [] (source.reverse ++ target)) := by
  have hp : symbolMoveCoreProgram = symbolMoveMachine.m := by
    funext l
    rfl
  rw [hp]
  simpa [symbolMoveLocalCfg, symbolMoveCfg, symbolMoveDoneCfg,
    symbolMoveMachine, Turing.FinTM2.Cfg] using
    symbolMove_reaches_done source target

end Lax51Proofs.RamToTM
end

-- Module 322/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMStateLensEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

structure StateLens (σ Ω : Type) where
  get : Ω → σ
  put : Ω → σ → Ω
  get_put : ∀ outer inner, get (put outer inner) = inner
  put_get : ∀ outer, put outer (get outer) = outer
  put_put : ∀ outer first second, put (put outer first) second = put outer second

def StateLens.first (σ τ : Type) : StateLens σ (σ × τ) where
  get := Prod.fst
  put := fun outer inner => (inner, outer.2)
  get_put := by intros; rfl
  put_get := by intro outer; cases outer; rfl
  put_put := by intros; rfl

def StateLens.second (σ τ : Type) : StateLens τ (σ × τ) where
  get := Prod.snd
  put := fun outer inner => (outer.1, inner)
  get_put := by intros; rfl
  put_get := by intro outer; cases outer; rfl
  put_put := by intros; rfl

def StateLens.comp {σ τ Ω : Type} (inner : StateLens σ τ)
    (outer : StateLens τ Ω) : StateLens σ Ω where
  get := fun state => inner.get (outer.get state)
  put := fun state value => outer.put state (inner.put (outer.get state) value)
  get_put := by
    intro state value
    rw [outer.get_put, inner.get_put]
  put_get := by
    intro state
    rw [inner.put_get, outer.put_get]
  put_put := by
    intro state first second
    rw [outer.put_put, outer.get_put, inner.put_put]

def lensRenameStmt {α K K' Λ Λx σ Ω : Type} [DecidableEq K]
    [DecidableEq K'] (stackMap : StackRenaming K K') (state : StateLens σ Ω) :
    TM2.Stmt (fun _ : K => α) Λ σ →
      TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω
  | .push k f q => .push (stackMap.encode k) (fun s => f (state.get s))
      (lensRenameStmt stackMap state q)
  | .peek k f q => .peek (stackMap.encode k)
      (fun s a => state.put s (f (state.get s) a))
      (lensRenameStmt stackMap state q)
  | .pop k f q => .pop (stackMap.encode k)
      (fun s a => state.put s (f (state.get s) a))
      (lensRenameStmt stackMap state q)
  | .load f q => .load (fun s => state.put s (f (state.get s)))
      (lensRenameStmt stackMap state q)
  | .branch f q₁ q₂ => .branch (fun s => f (state.get s))
      (lensRenameStmt stackMap state q₁) (lensRenameStmt stackMap state q₂)
  | .goto f => .goto (fun s => .inl (f (state.get s)))
  | .halt => .halt

def lensRenamedCfg {α K K' Λ Λx σ Ω : Type}
    (stackMap : StackRenaming K K') (state : StateLens σ Ω)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) (ambientState : Ω)
    (ambientStacks : K' → List α) :
    TM2.Cfg (fun _ : K' => α) (Sum Λ Λx) Ω where
  l := c.l.map Sum.inl
  var := state.put ambientState c.var
  stk := renamedStacks stackMap c.stk ambientStacks

theorem stepAux_lensRenameStmt {α K K' Λ Λx σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] (stackMap : StackRenaming K K')
    (lens : StateLens σ Ω) (q : TM2.Stmt (fun _ : K => α) Λ σ)
    (localState : σ) (ambientState : Ω) (inner : K → List α)
    (ambientStacks : K' → List α) :
    TM2.stepAux (lensRenameStmt (Λx := Λx) stackMap lens q)
        (lens.put ambientState localState)
        (renamedStacks stackMap inner ambientStacks) =
      lensRenamedCfg stackMap lens (TM2.stepAux q localState inner)
        ambientState ambientStacks := by
  induction q generalizing localState inner with
  | push k f q ih =>
      simp only [lensRenameStmt, TM2.stepAux, lens.get_put, renamedStacks_encode]
      rw [update_renamedStacks]
      exact ih _ _
  | peek k f q ih =>
      simp only [lensRenameStmt, TM2.stepAux, lens.get_put, renamedStacks_encode,
        lens.put_put]
      exact ih _ _
  | pop k f q ih =>
      simp only [lensRenameStmt, TM2.stepAux, lens.get_put, renamedStacks_encode,
        lens.put_put]
      rw [update_renamedStacks]
      exact ih _ _
  | load f q ih =>
      simp only [lensRenameStmt, TM2.stepAux, lens.get_put, lens.put_put]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lensRenameStmt, TM2.stepAux, lens.get_put]
      cases h : f localState <;> simp [h]
      · exact ih₂ _ _
      · exact ih₁ _ _
  | goto f =>
      simp [lensRenameStmt, TM2.stepAux, lensRenamedCfg, lens.get_put]
  | halt =>
      simp [lensRenameStmt, TM2.stepAux, lensRenamedCfg]

def lensRenamedProgram {α K K' Λ Λx σ Ω : Type} [DecidableEq K]
    [DecidableEq K'] (stackMap : StackRenaming K K') (state : StateLens σ Ω)
    (left : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (right : Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω) :
    Sum Λ Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω
  | .inl l => lensRenameStmt stackMap state (left l)
  | .inr l => right l

def lensSpliceProgram {α K K' Λ Λx σ Ω : Type} [DecidableEq K]
    [DecidableEq K'] [DecidableEq Λ] (stackMap : StackRenaming K K')
    (lens : StateLens σ Ω)
    (left : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (returnLabel : Λx)
    (right : Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω) :
    Sum Λ Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω
  | .inl l => if l = done then .goto fun _ => .inr returnLabel
      else lensRenameStmt stackMap lens (left l)
  | .inr l => right l

def lensReturnCfg {α K K' Λ Λx σ Ω : Type}
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (returnLabel : Λx) (c : TM2.Cfg (fun _ : K => α) Λ σ)
    (ambientState : Ω) (ambientStacks : K' → List α) :
    TM2.Cfg (fun _ : K' => α) (Sum Λ Λx) Ω :=
  { lensRenamedCfg (Λx := Λx) stackMap lens c ambientState ambientStacks with
      l := some (.inr returnLabel) }

theorem step_lensSpliceProgram {α K K' Λ Λx σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] [DecidableEq Λ]
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (left : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (returnLabel : Λx)
    (right : Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) (hc : c.l ≠ some done)
    (ambientState : Ω) (ambientStacks : K' → List α) :
    TM2.step (lensSpliceProgram stackMap lens left done returnLabel right)
        (lensRenamedCfg stackMap lens c ambientState ambientStacks) =
      (TM2.step left c).map
        (fun c' => lensRenamedCfg stackMap lens c' ambientState ambientStacks) := by
  rcases c with ⟨label, localState, inner⟩
  cases label with
  | none => rfl
  | some label =>
      have hlabel : label ≠ done := by
        intro h
        subst label
        exact hc rfl
      simp only [lensRenamedCfg, Option.map_some, TM2.step, lensSpliceProgram,
        hlabel, if_false]
      rw [stepAux_lensRenameStmt]
      rfl

theorem step_lensSpliceProgram_done {α K K' Λ Λx σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] [DecidableEq Λ]
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (left : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (returnLabel : Λx)
    (right : Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) (hc : c.l = some done)
    (ambientState : Ω) (ambientStacks : K' → List α) :
    TM2.step (lensSpliceProgram stackMap lens left done returnLabel right)
        (lensRenamedCfg stackMap lens c ambientState ambientStacks) =
      some (lensReturnCfg stackMap lens returnLabel c ambientState ambientStacks) := by
  rcases c with ⟨label, localState, inner⟩
  simp only at hc
  subst label
  simp [TM2.step, lensSpliceProgram, lensRenamedCfg, lensReturnCfg]

def lensRenamedOption {α K K' Λ Λx σ Ω : Type}
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (c : Option (TM2.Cfg (fun _ : K => α) Λ σ))
    (ambientState : Ω) (ambientStacks : K' → List α) :
    Option (TM2.Cfg (fun _ : K' => α) (Sum Λ Λx) Ω) :=
  c.map fun d => lensRenamedCfg stackMap lens d ambientState ambientStacks

theorem iterate_lensSpliceProgram {α K K' Λ Λx σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] [DecidableEq Λ]
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (left : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (returnLabel : Λx)
    (right : Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω)
    (n : ℕ) (c : TM2.Cfg (fun _ : K => α) Λ σ)
    (ambientState : Ω) (ambientStacks : K' → List α)
    (havoid : AvoidsDone left done n c) :
    ((fun o => o.bind (TM2.step
      (lensSpliceProgram stackMap lens left done returnLabel right)))^[n])
        (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
      lensRenamedOption stackMap lens
        (((fun o => o.bind (TM2.step left))^[n]) (some c))
        ambientState ambientStacks := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [Option.bind_some]
      rw [step_lensSpliceProgram stackMap lens left done returnLabel right c
        havoid.1 ambientState ambientStacks]
      cases hstep : TM2.step left c with
      | none =>
          simp only [hstep, Option.map_none, Option.bind_none]
          rw [iterate_optionBind_none, iterate_optionBind_none]
          rfl
      | some c' =>
          simp only [hstep, Option.map_some, Option.bind_some]
          apply ih c'
          simpa [AvoidsDone, hstep] using havoid.2

theorem transport_lensHaltingMacro_and_return {α K K' Λ Λx σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] [DecidableEq Λ]
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (left : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (hdone : left done = .halt) (returnLabel : Λx)
    (right : Λx → TM2.Stmt (fun _ : K' => α) (Sum Λ Λx) Ω)
    {n : ℕ} {c d : TM2.Cfg (fun _ : K => α) Λ σ}
    (hrun : ((fun o => o.bind (TM2.step left))^[n]) (some c) = some d)
    (hd : d.l = some done) (ambientState : Ω)
    (ambientStacks : K' → List α) :
    ((fun o => o.bind (TM2.step
      (lensSpliceProgram stackMap lens left done returnLabel right)))^[n + 1])
        (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
      some (lensReturnCfg stackMap lens returnLabel d ambientState ambientStacks) := by
  let stepO := fun o : Option
      (TM2.Cfg (fun _ : K' => α) (Sum Λ Λx) Ω) =>
    o.bind (TM2.step (lensSpliceProgram stackMap lens left done returnLabel right))
  have hAvoid := avoidsDone_of_reaches_done left done hdone hrun hd
  have hmacro := iterate_lensSpliceProgram stackMap lens left done returnLabel right
    n c ambientState ambientStacks hAvoid
  have hreturn := step_lensSpliceProgram_done stackMap lens left done returnLabel
    right d hd ambientState ambientStacks
  have hmacro' :
      ((fun o => o.bind (TM2.step
        (lensSpliceProgram stackMap lens left done returnLabel right)))^[n])
          (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
        some (lensRenamedCfg stackMap lens d ambientState ambientStacks) := by
    rw [hmacro]
    simp [lensRenamedOption, hrun]
  change (stepO^[n + 1])
    (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) = _
  rw [Nat.add_comm, Function.iterate_add_apply, hmacro']
  simpa [stepO] using hreturn

end Lax51Proofs.RamToTM
end

-- Module 323/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMInterpreterMacroState20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

set_option maxRecDepth 10000
set_option maxSynthPendingDepth 10000

/-! The monolithic interpreter carries every fixed-size macro controller.
Each phase accesses only its field through a lawful lens. -/

structure InterpreterMacroStateA where
  dispatch : DispatchControl := default
  lookup : LookupCellControl := default
  add : AddControl := default
  zip : ZipControl := default
  deriving DecidableEq, Fintype, Inhabited

structure InterpreterMacroStateB where
  sub : SubControl := default
  mul : MulControl := default
  div : DivControl := default
  move : SymbolMoveControl := default
  deriving DecidableEq, Fintype, Inhabited

structure InterpreterMacroStateC where
  prepend : PrependCellControl := default
  shift : MoveControl := default
  compare : CompareControl := default
  zero : ZeroWordControl := default
  transfer : WordTransferControl := default
  deriving DecidableEq, Fintype, Inhabited

structure InterpreterMacroState where
  a : InterpreterMacroStateA := default
  b : InterpreterMacroStateB := default
  c : InterpreterMacroStateC := default
  deriving DecidableEq, Fintype, Inhabited

def InterpreterMacroState.dispatchLens :
    StateLens DispatchControl InterpreterMacroState where
  get := fun s => s.a.dispatch
  put := fun s v => { s with a := { s.a with dispatch := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.lookupLens :
    StateLens LookupCellControl InterpreterMacroState where
  get := fun s => s.a.lookup
  put := fun s v => { s with a := { s.a with lookup := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.addLens : StateLens AddControl InterpreterMacroState where
  get := fun s => s.a.add
  put := fun s v => { s with a := { s.a with add := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.zipLens : StateLens ZipControl InterpreterMacroState where
  get := fun s => s.a.zip
  put := fun s v => { s with a := { s.a with zip := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.subLens : StateLens SubControl InterpreterMacroState where
  get := fun s => s.b.sub
  put := fun s v => { s with b := { s.b with sub := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.mulLens : StateLens MulControl InterpreterMacroState where
  get := fun s => s.b.mul
  put := fun s v => { s with b := { s.b with mul := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.divLens : StateLens DivControl InterpreterMacroState where
  get := fun s => s.b.div
  put := fun s v => { s with b := { s.b with div := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.moveLens :
    StateLens SymbolMoveControl InterpreterMacroState where
  get := fun s => s.b.move
  put := fun s v => { s with b := { s.b with move := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.prependLens :
    StateLens PrependCellControl InterpreterMacroState where
  get := fun s => s.c.prepend
  put := fun s v => { s with c := { s.c with prepend := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.shiftLens : StateLens MoveControl InterpreterMacroState where
  get := fun s => s.c.shift
  put := fun s v => { s with c := { s.c with shift := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def InterpreterMacroState.zeroLens :
    StateLens ZeroWordControl InterpreterMacroState where
  get := fun s => s.c.zero
  put := fun s v => { s with c := { s.c with zero := v } }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

end Lax51Proofs.RamToTM
end

-- Module 324/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLabelEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def mapLabelStmt {K Λ Λ' σ : Type} {α : K → Type} [DecidableEq K]
    (encode : Λ → Λ') :
    TM2.Stmt α Λ σ → TM2.Stmt α Λ' σ
  | .push k f q => .push k f (mapLabelStmt encode q)
  | .peek k f q => .peek k f (mapLabelStmt encode q)
  | .pop k f q => .pop k f (mapLabelStmt encode q)
  | .load f q => .load f (mapLabelStmt encode q)
  | .branch f q₁ q₂ => .branch f (mapLabelStmt encode q₁) (mapLabelStmt encode q₂)
  | .goto f => .goto fun s => encode (f s)
  | .halt => .halt

def mapLabelCfg {K Λ Λ' σ : Type} {α : K → Type} (encode : Λ → Λ')
    (c : TM2.Cfg α Λ σ) : TM2.Cfg α Λ' σ where
  l := c.l.map encode
  var := c.var
  stk := c.stk

@[simp] theorem mapLabelCfg_var {K Λ Λ' σ : Type} {α : K → Type}
    (encode : Λ → Λ') (c : TM2.Cfg α Λ σ) :
    (mapLabelCfg encode c).var = c.var := rfl

@[simp] theorem mapLabelCfg_stk {K Λ Λ' σ : Type} {α : K → Type}
    (encode : Λ → Λ') (c : TM2.Cfg α Λ σ) :
    (mapLabelCfg encode c).stk = c.stk := rfl

theorem stepAux_mapLabelStmt {K Λ Λ' σ : Type} {α : K → Type} [DecidableEq K]
    (encode : Λ → Λ') (q : TM2.Stmt α Λ σ)
    (state : σ) (tapes : (k : K) → List (α k)) :
    TM2.stepAux (mapLabelStmt encode q) state tapes =
      mapLabelCfg encode (TM2.stepAux q state tapes) := by
  induction q generalizing state tapes with
  | push k f q ih => simp only [mapLabelStmt, TM2.stepAux]; exact ih _ _
  | peek k f q ih => simp only [mapLabelStmt, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [mapLabelStmt, TM2.stepAux]; exact ih _ _
  | load f q ih => simp only [mapLabelStmt, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [mapLabelStmt, TM2.stepAux]
      cases h : f state <;> simp [h]
      · exact ih₂ _ _
      · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

def liftRightProgram {α K Λx Λ σ : Type} [DecidableEq K]
    (left : Λx → TM2.Stmt (fun _ : K => α) (Sum Λx Λ) σ)
    (right : Λ → TM2.Stmt (fun _ : K => α) Λ σ) :
    Sum Λx Λ → TM2.Stmt (fun _ : K => α) (Sum Λx Λ) σ
  | .inl l => left l
  | .inr l => mapLabelStmt Sum.inr (right l)

theorem step_liftRightProgram {α K Λx Λ σ : Type} [DecidableEq K]
    (left : Λx → TM2.Stmt (fun _ : K => α) (Sum Λx Λ) σ)
    (right : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) :
    TM2.step (liftRightProgram left right) (mapLabelCfg Sum.inr c) =
      (TM2.step right c).map (mapLabelCfg Sum.inr) := by
  rcases c with ⟨label, state, tapes⟩
  cases label with
  | none => rfl
  | some label =>
      simp only [mapLabelCfg, Option.map_some, TM2.step, liftRightProgram]
      rw [stepAux_mapLabelStmt]
      rfl

def mapLabelOption {α K Λ Λ' σ : Type} (encode : Λ → Λ')
    (c : Option (TM2.Cfg (fun _ : K => α) Λ σ)) :
    Option (TM2.Cfg (fun _ : K => α) Λ' σ) := c.map (mapLabelCfg encode)

theorem iterate_liftRightProgram {α K Λx Λ σ : Type} [DecidableEq K]
    (left : Λx → TM2.Stmt (fun _ : K => α) (Sum Λx Λ) σ)
    (right : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (n : ℕ) (c : TM2.Cfg (fun _ : K => α) Λ σ) :
    ((fun o => o.bind (TM2.step (liftRightProgram left right)))^[n])
      (some (mapLabelCfg Sum.inr c)) =
      mapLabelOption Sum.inr
        (((fun o => o.bind (TM2.step right))^[n]) (some c)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [Option.bind_some, step_liftRightProgram]
      cases hstep : TM2.step right c with
      | none =>
          simp only [Option.map_none, Option.bind_none]
          rw [iterate_optionBind_none, iterate_optionBind_none]
          rfl
      | some c' =>
          simp only [Option.map_some, Option.bind_some]
          exact ih c'

theorem transport_iterate_liftRightProgram {α K Λx Λ σ : Type}
    [DecidableEq K]
    (left : Λx → TM2.Stmt (fun _ : K => α) (Sum Λx Λ) σ)
    (right : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    {n : ℕ} {c d : TM2.Cfg (fun _ : K => α) Λ σ}
    (hrun : ((fun o => o.bind (TM2.step right))^[n]) (some c) = some d) :
    ((fun o => o.bind (TM2.step (liftRightProgram left right)))^[n])
      (some (mapLabelCfg Sum.inr c)) = some (mapLabelCfg Sum.inr d) := by
  rw [iterate_liftRightProgram]
  simp [mapLabelOption, hrun]

theorem chain_liftRightProgram {α K Λx Λ σ : Type} [DecidableEq K]
    (left : Λx → TM2.Stmt (fun _ : K => α) (Sum Λx Λ) σ)
    (right : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    {m n : ℕ} {a : TM2.Cfg (fun _ : K => α) (Sum Λx Λ) σ}
    {b c : TM2.Cfg (fun _ : K => α) Λ σ}
    (hfirst :
      ((fun o => o.bind (TM2.step (liftRightProgram left right)))^[m])
        (some a) = some (mapLabelCfg Sum.inr b))
    (hright : ((fun o => o.bind (TM2.step right))^[n]) (some b) = some c) :
    ((fun o => o.bind (TM2.step (liftRightProgram left right)))^[m + n])
      (some a) = some (mapLabelCfg Sum.inr c) := by
  have hlift := transport_iterate_liftRightProgram left right hright
  rw [Nat.add_comm, Function.iterate_add_apply, hfirst, hlift]

end Lax51Proofs.RamToTM
end

-- Module 325/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMPhaseComposition20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def lensPhaseLeft {α K K' Λ R σ Ω : Type} [DecidableEq K]
    [DecidableEq K'] [DecidableEq Λ] (stackMap : StackRenaming K K')
    (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (entry : R) :
    Λ → TM2.Stmt (fun _ : K' => α) (Sum Λ R) Ω :=
  fun label => if label = done then .goto fun _ => .inr entry
    else lensRenameStmt stackMap lens (program label)

def phaseReturnCfg {α K K' Λ R σ Ω : Type}
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (entry : R) (c : TM2.Cfg (fun _ : K => α) Λ σ)
    (ambientState : Ω) (ambientStacks : K' → List α) :
    TM2.Cfg (fun _ : K' => α) R Ω where
  l := some entry
  var := lens.put ambientState c.var
  stk := renamedStacks stackMap c.stk ambientStacks

theorem lensSplice_eq_liftRightProgram {α K K' Λ R σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] [DecidableEq Λ]
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (entry : R) (right : R → TM2.Stmt (fun _ : K' => α) R Ω) :
    lensSpliceProgram stackMap lens program done entry
        (fun label => mapLabelStmt Sum.inr (right label)) =
      liftRightProgram (lensPhaseLeft stackMap lens program done entry) right := by
  funext label
  cases label <;> rfl

theorem run_lensPhase_to_right {α K K' Λ R σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] [DecidableEq Λ]
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ) (done : Λ)
    (hdone : program done = .halt) (entry : R)
    (right : R → TM2.Stmt (fun _ : K' => α) R Ω)
    {n : ℕ} {c d : TM2.Cfg (fun _ : K => α) Λ σ}
    (hrun : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d)
    (hd : d.l = some done) (ambientState : Ω)
    (ambientStacks : K' → List α) :
    ((fun o => o.bind (TM2.step
      (liftRightProgram (lensPhaseLeft stackMap lens program done entry) right)))^[n + 1])
      (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
      some (mapLabelCfg Sum.inr
        (phaseReturnCfg stackMap lens entry d ambientState ambientStacks)) := by
  rw [← lensSplice_eq_liftRightProgram stackMap lens program done entry right]
  have h := transport_lensHaltingMacro_and_return stackMap lens program done hdone
    entry (fun label => mapLabelStmt Sum.inr (right label)) hrun hd
    ambientState ambientStacks
  simpa [lensReturnCfg, phaseReturnCfg, mapLabelCfg, lensRenamedCfg] using h

end Lax51Proofs.RamToTM
end

-- Module 326/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMMultiExitPhase20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A phase may have several halting exits.  This is needed for lookup:
`found` and `missing` are both genuine runtime outcomes of one finite
program. -/

def AvoidsHalts {K Λ σ : Type} {α : K → Type} [DecidableEq K]
    (program : Λ → TM2.Stmt α Λ σ) :
    ℕ → TM2.Cfg α Λ σ → Prop
  | 0, _ => True
  | n + 1, c =>
      (∀ l, c.l = some l → program l ≠ .halt) ∧
        match TM2.step program c with
        | none => True
        | some c' => AvoidsHalts program n c'

theorem avoidsHalts_of_reaches_labeled {K Λ σ : Type} {α : K → Type}
    [DecidableEq K] (program : Λ → TM2.Stmt α Λ σ)
    {n : ℕ} {c d : TM2.Cfg α Λ σ}
    (hrun : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d)
    (hd : d.l.isSome) : AvoidsHalts program n c := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hrun
      simp only [Option.bind_some] at hrun
      cases hstep : TM2.step program c with
      | none =>
          rw [hstep, iterate_optionBind_none] at hrun
          contradiction
      | some c' =>
          rw [hstep] at hrun
          constructor
          · intro l hlabel hhalt
            rcases c with ⟨label, state, tapes⟩
            simp only at hlabel
            subst label
            have hs := step_at_halt_label program l hhalt state tapes
            rw [hstep] at hs
            have hc' := Option.some.inj hs
            subst c'
            have hnone : TM2.step program
                ({ l := none, var := state, stk := tapes } :
                  TM2.Cfg α Λ σ) = none := rfl
            cases n with
            | zero =>
                simp only [Function.iterate_zero_apply] at hrun
                have heq := Option.some.inj hrun
                subst d
                simp at hd
            | succ n =>
                rw [Function.iterate_succ_apply] at hrun
                simp only [Option.bind_some, hnone]
                  at hrun
                rw [iterate_optionBind_none] at hrun
                contradiction
          · simpa [AvoidsHalts, hstep] using ih hrun

def lensMultiPhaseLeft {α K K' Λ R σ Ω : Type}
    [DecidableEq K] [DecidableEq K']
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (exit : Λ → Option R) (onExit : Λ → Ω → Ω) :
    Λ → TM2.Stmt (fun _ : K' => α) (Sum Λ R) Ω :=
  fun label => match exit label with
    | some next => .load (onExit label) <| .goto fun _ => .inr next
    | none => lensRenameStmt stackMap lens (program label)

def multiPhaseReturnCfg {α K K' Λ R σ Ω : Type}
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (next : R) (onExit : Ω → Ω)
    (c : TM2.Cfg (fun _ : K => α) Λ σ) (ambientState : Ω)
    (ambientStacks : K' → List α) :
    TM2.Cfg (fun _ : K' => α) R Ω where
  l := some next
  var := onExit (lens.put ambientState c.var)
  stk := renamedStacks stackMap c.stk ambientStacks

theorem step_lensMultiPhase_nonexit {α K K' Λ R σ Ω : Type}
    [DecidableEq K] [DecidableEq K']
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (exit : Λ → Option R) (onExit : Λ → Ω → Ω)
    (right : R → TM2.Stmt (fun _ : K' => α) R Ω)
    (c : TM2.Cfg (fun _ : K => α) Λ σ)
    (ambientState : Ω) (ambientStacks : K' → List α)
    (hnone : ∀ l, c.l = some l → exit l = none) :
    TM2.step (liftRightProgram
        (lensMultiPhaseLeft stackMap lens program exit onExit) right)
        (lensRenamedCfg (Λx := R) stackMap lens c ambientState ambientStacks) =
      (TM2.step program c).map
        (fun c' => lensRenamedCfg stackMap lens c' ambientState ambientStacks) := by
  rcases c with ⟨label, localState, tapes⟩
  cases label with
  | none => rfl
  | some label =>
      have h := hnone label rfl
      simp [TM2.step, liftRightProgram, lensMultiPhaseLeft, h, lensRenamedCfg]
      rw [stepAux_lensRenameStmt]
      rfl

theorem iterate_lensMultiPhase {α K K' Λ R σ Ω : Type}
    [DecidableEq K] [DecidableEq K']
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (exit : Λ → Option R) (onExit : Λ → Ω → Ω)
    (hexitHalt : ∀ l, (exit l).isSome → program l = .halt)
    (right : R → TM2.Stmt (fun _ : K' => α) R Ω)
    (n : ℕ) (c : TM2.Cfg (fun _ : K => α) Λ σ)
    (ambientState : Ω) (ambientStacks : K' → List α)
    (havoid : AvoidsHalts program n c) :
    ((fun o => o.bind (TM2.step
      (liftRightProgram
        (lensMultiPhaseLeft stackMap lens program exit onExit) right)))^[n])
      (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
    lensRenamedOption stackMap lens
      (((fun o => o.bind (TM2.step program))^[n]) (some c))
      ambientState ambientStacks := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [Option.bind_some]
      have hnone : ∀ l, c.l = some l → exit l = none := by
        intro l hl
        cases he : exit l with
        | none => rfl
        | some r =>
            have hh := hexitHalt l (by simp [he])
            exact False.elim (havoid.1 l hl hh)
      rw [step_lensMultiPhase_nonexit stackMap lens program exit onExit right c
        ambientState ambientStacks hnone]
      cases hstep : TM2.step program c with
      | none =>
          simp only [hstep, Option.map_none, Option.bind_none]
          rw [iterate_optionBind_none, iterate_optionBind_none]
          rfl
      | some c' =>
          simp only [hstep, Option.map_some, Option.bind_some]
          apply ih c'
          simpa [AvoidsHalts, hstep] using havoid.2

theorem run_lensMultiPhase_to_right {α K K' Λ R σ Ω : Type}
    [DecidableEq K] [DecidableEq K']
    (stackMap : StackRenaming K K') (lens : StateLens σ Ω)
    (program : Λ → TM2.Stmt (fun _ : K => α) Λ σ)
    (exit : Λ → Option R) (onExit : Λ → Ω → Ω)
    (hexitHalt : ∀ l, (exit l).isSome → program l = .halt)
    (right : R → TM2.Stmt (fun _ : K' => α) R Ω)
    {n : ℕ} {c d : TM2.Cfg (fun _ : K => α) Λ σ}
    (hrun : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d)
    {done : Λ} {next : R} (hd : d.l = some done)
    (hexit : exit done = some next)
    (ambientState : Ω) (ambientStacks : K' → List α) :
    ((fun o => o.bind (TM2.step
      (liftRightProgram
        (lensMultiPhaseLeft stackMap lens program exit onExit) right)))^[n + 1])
      (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
    some (mapLabelCfg Sum.inr
      (multiPhaseReturnCfg stackMap lens next (onExit done) d
        ambientState ambientStacks)) := by
  have hAvoid := avoidsHalts_of_reaches_labeled program hrun (by simp [hd])
  have hiter := iterate_lensMultiPhase stackMap lens program exit onExit
    hexitHalt right n c ambientState ambientStacks hAvoid
  have hiter' :
      ((fun o => o.bind (TM2.step
        (liftRightProgram
          (lensMultiPhaseLeft stackMap lens program exit onExit) right)))^[n])
        (some (lensRenamedCfg stackMap lens c ambientState ambientStacks)) =
      some (lensRenamedCfg stackMap lens d ambientState ambientStacks) := by
    simpa [lensRenamedOption, hrun] using hiter
  rw [Nat.add_comm, Function.iterate_add_apply, hiter']
  rcases d with ⟨label, localState, tapes⟩
  simp only at hd
  subst label
  simp [TM2.step, liftRightProgram, lensMultiPhaseLeft, hexit,
    lensRenamedCfg, multiPhaseReturnCfg, mapLabelCfg]

end Lax51Proofs.RamToTM
end

-- Module 328/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMWordCountdownMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive CountdownStack | count | temp
  deriving DecidableEq, Fintype, Inhabited

inductive CountdownLabel | scan | restore | zero | positive
  deriving DecidableEq, Fintype, Inhabited

structure CountdownControl where
  held : Option Bool := none
  borrow : Bool := true
  positiveSeen : Bool := false
  deriving DecidableEq, Fintype

instance : Inhabited CountdownControl :=
  ⟨{ held := none, borrow := true, positiveSeen := false }⟩

def countdownOutput (s : CountdownControl) : Bool :=
  (fullSubtractor (s.held.getD false) false s.borrow).1

def countdownAdvance (s : CountdownControl) : CountdownControl :=
  let bit := s.held.getD false
  { held := none
    borrow := (fullSubtractor bit false s.borrow).2
    positiveSeen := s.positiveSeen || bit }

def countdownClearHeld (s : CountdownControl) : CountdownControl :=
  { s with held := none }

def countdownMachine : Turing.FinTM2 where
  K := CountdownStack
  k₀ := .count
  k₁ := .temp
  Γ _ := Bool
  Λ := CountdownLabel
  main := .scan
  σ := CountdownControl
  initialState := default
  m
    | .scan =>
        .pop .count (fun s a => { s with held := a }) <|
        .branch (fun s => s.held.isNone)
          (.branch (fun s => s.positiveSeen)
            (.goto fun _ => .restore) (.goto fun _ => .zero))
          (.push .temp countdownOutput <|
            .load countdownAdvance <| .goto fun _ => .scan)
    | .restore =>
        .pop .temp (fun s a => { s with held := a }) <|
        .branch (fun s => s.held.isNone)
          (.goto fun _ => .positive)
          (.push .count (fun s => s.held.getD false) <|
            .load countdownClearHeld <| .goto fun _ => .restore)
    | .zero | .positive => .halt

def countdownStacks (count temp : List Bool) : CountdownStack -> List Bool
  | .count => count
  | .temp => temp

def countdownCfg (label : CountdownLabel) (state : CountdownControl)
    (count temp : List Bool) : countdownMachine.Cfg where
  l := some label
  var := state
  stk := countdownStacks count temp

def countdownBits : Bool -> List Bool -> List Bool
  | _, [] => []
  | borrow, bit :: bits =>
      let r := fullSubtractor bit false borrow
      r.1 :: countdownBits r.2 bits

@[simp] theorem countdownBits_length (borrow : Bool) (bits : List Bool) :
    (countdownBits borrow bits).length = bits.length := by
  induction bits generalizing borrow with
  | nil => rfl
  | cons bit bits ih => simp [countdownBits, ih]

theorem countdownBits_eq_subBits_zero (borrow : Bool) (bits : List Bool) :
    countdownBits borrow bits =
      subBits bits (List.replicate bits.length false) borrow := by
  induction bits generalizing borrow with
  | nil => rfl
  | cons bit bits ih =>
      simp [countdownBits, subBits, ih, List.replicate_succ]

@[simp] theorem countdown_step_scan_cons (state : CountdownControl)
    (bit : Bool) (bits temp : List Bool) :
    countdownMachine.step (countdownCfg .scan state (bit :: bits) temp) =
      some (countdownCfg .scan
        { held := none
          borrow := (fullSubtractor bit false state.borrow).2
          positiveSeen := state.positiveSeen || bit }
        bits ((fullSubtractor bit false state.borrow).1 :: temp)) := by
  rcases state with ⟨held, borrow, positiveSeen⟩
  cases bit <;> cases borrow <;>
    simp [countdownMachine, countdownCfg, countdownStacks,
      countdownOutput, countdownAdvance, fullSubtractor, Function.update]
  all_goals
    all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem countdown_step_scan_nil (state : CountdownControl)
    (temp : List Bool) :
    countdownMachine.step (countdownCfg .scan state [] temp) =
      some (countdownCfg
        (if state.positiveSeen then .restore else .zero)
        { state with held := none } [] temp) := by
  cases h : state.positiveSeen <;>
    simp [countdownMachine, countdownCfg, countdownStacks, h]
  all_goals
    all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem countdown_scan_iterate (state : CountdownControl)
    (bits temp : List Bool) (hheld : state.held = none) :
    ((fun x : Option countdownMachine.Cfg =>
      x.bind countdownMachine.step)^[bits.length])
      (some (countdownCfg .scan state bits temp)) =
    some (countdownCfg .scan
      { held := none
        borrow := (subBorrowOut bits
          (List.replicate bits.length false) state.borrow)
        positiveSeen := state.positiveSeen || containsTrue bits }
      [] ((countdownBits state.borrow bits).reverse ++ temp)) := by
  induction bits generalizing state temp with
  | nil =>
      cases state
      simp_all [countdownBits, subBorrowOut, containsTrue]
  | cons bit bits ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, countdown_step_scan_cons]
      rw [ih _ _ rfl]
      cases bit <;> cases state.borrow <;>
        simp [countdownBits, subBorrowOut, containsTrue, List.replicate_succ,
          List.reverse_cons,
          List.append_assoc, fullSubtractor, Bool.or_assoc]

@[simp] theorem countdown_step_restore_cons (state : CountdownControl)
    (count : List Bool) (bit : Bool) (bits : List Bool) :
    countdownMachine.step
      (countdownCfg .restore state count (bit :: bits)) =
    some (countdownCfg .restore { state with held := none }
      (bit :: count) bits) := by
  cases bit <;>
    simp [countdownMachine, countdownCfg, countdownStacks,
      countdownClearHeld, Function.update]
  all_goals
    all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem countdown_step_restore_nil (state : CountdownControl)
    (count : List Bool) :
    countdownMachine.step (countdownCfg .restore state count []) =
      some (countdownCfg .positive { state with held := none } count []) := by
  simp [countdownMachine, countdownCfg, countdownStacks]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

theorem countdown_restore_iterate (state : CountdownControl)
    (count temp : List Bool) (hheld : state.held = none) :
    ((fun x : Option countdownMachine.Cfg =>
      x.bind countdownMachine.step)^[temp.length])
      (some (countdownCfg .restore state count temp)) =
    some (countdownCfg .restore { state with held := none }
      (temp.reverse ++ count) []) := by
  induction temp generalizing state count with
  | nil =>
      cases state
      simp_all
  | cons bit bits ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, countdown_step_restore_cons]
      rw [ih _ _ rfl]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem countdownBits_zero_word (w : Nat) :
    countdownBits true (List.replicate w false) = List.replicate w true := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, countdownBits, fullSubtractor, ih]

@[simp] theorem subBorrowOut_zero_word (w : Nat) :
    subBorrowOut (List.replicate w false) (List.replicate w false) true = true := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, subBorrowOut, fullSubtractor, ih]

@[simp] theorem containsTrue_zero_word (w : Nat) :
    containsTrue (List.replicate w false) = false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, containsTrue, ih]

theorem countdownMachine_zero_correct (w : Nat) :
    ((fun x : Option countdownMachine.Cfg =>
      x.bind countdownMachine.step)^[w + 1])
      (some (countdownCfg .scan default (fixedBits w 0) [])) =
    some (countdownCfg .zero
      { held := none, borrow := true, positiveSeen := false }
      [] (List.replicate w true)) := by
  have hscan := countdown_scan_iterate default (fixedBits w 0) [] rfl
  simp only [fixedBits_length] at hscan
  simp only [show (default : CountdownControl).borrow = true by rfl,
    show (default : CountdownControl).positiveSeen = false by rfl,
    Bool.false_or] at hscan
  have hstep := countdown_step_scan_nil
    ({ held := none, borrow := true, positiveSeen := false } : CountdownControl)
    (List.replicate w true)
  rw [Nat.add_comm, Function.iterate_add_apply]
  have hscan' :
      ((fun x : Option countdownMachine.Cfg =>
        x.bind countdownMachine.step)^[w])
        (some (countdownCfg .scan default (fixedBits w 0) [])) =
      some (countdownCfg .scan
        { held := none, borrow := true, positiveSeen := false }
        [] (List.replicate w true)) := by
    simpa [fixedBits_zero] using hscan
  rw [hscan']
  simpa using hstep

theorem countdownMachine_positive_correct (w d : Nat)
    (hd0 : 0 < d) (hd : d < 2 ^ w) :
    ∃ finalState,
      ((fun x : Option countdownMachine.Cfg =>
        x.bind countdownMachine.step)^[2 * w + 2])
        (some (countdownCfg .scan default (fixedBits w d) [])) =
      some (countdownCfg .positive finalState (fixedBits w (d - 1)) []) := by
  have htrue : containsTrue (fixedBits w d) = true := by
    cases h : containsTrue (fixedBits w d) with
    | true => rfl
    | false =>
        have hz := containsTrue_false_bitsValue_zero h
        rw [bitsValue_fixedBits_of_lt hd] at hz
        omega
  have hscan := countdown_scan_iterate default (fixedBits w d) [] rfl
  simp only [List.append_nil, htrue, Bool.false_or, List.length_replicate,
    fixedBits_length,
    show (default : CountdownControl).borrow = true by rfl,
    show (default : CountdownControl).positiveSeen = false by rfl] at hscan
  let scanState : CountdownControl :=
    { held := none
      borrow := subBorrowOut (fixedBits w d) (List.replicate w false) true
      positiveSeen := true }
  have htoRestore := countdown_step_scan_nil scanState
    (countdownBits true (fixedBits w d)).reverse
  have hrestore := countdown_restore_iterate { scanState with held := none } []
    (countdownBits true (fixedBits w d)).reverse rfl
  simp only [List.length_reverse, countdownBits_length,
    fixedBits_length, List.reverse_reverse, List.append_nil] at hrestore
  have hdone := countdown_step_restore_nil
    { scanState with held := none }
    (countdownBits true (fixedBits w d))
  let stepO := fun x : Option countdownMachine.Cfg =>
    x.bind countdownMachine.step
  have hchain {m n : Nat} {a b c : Option countdownMachine.Cfg}
      (h₁ : (stepO^[m]) a = b) (h₂ : (stepO^[n]) b = c) :
      (stepO^[m + n]) a = c := by
    rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]
  have hall := hchain (hchain (hchain hscan
    (show (stepO^[1]) _ = _ by simpa [stepO, scanState] using htoRestore))
    hrestore) (show (stepO^[1]) _ = _ by simpa [stepO] using hdone)
  have hbits : countdownBits true (fixedBits w d) = fixedBits w (d - 1) := by
    rw [countdownBits_eq_subBits_zero]
    simp only [fixedBits_length]
    rw [← fixedBits_zero w]
    rw [← fixedBits_sub_borrow w d 0 true
      (show 0 + true.toNat ≤ d by simpa using (Nat.succ_le_iff.mpr hd0))]
    simp
  refine ⟨{ scanState with held := none }, ?_⟩
  have ht : w + 1 + w + 1 = 2 * w + 2 := by omega
  rw [ht] at hall
  simpa only [hbits,stepO] using hall

end Lax51Proofs.RamToTM
end

-- Module 329/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullInterpreterState20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

structure FullInterpreterState (N : ℕ) where
  macros : InterpreterMacroState := default
  /-- Dispatcher control is kept outside the resettable arithmetic macro
  bundle, so instruction-local cleanup cannot overwrite the global control
  invariant. -/
  dispatch : DispatchControl := default
  literal : BoundedLiteralControl N := ⟨none, 0⟩
  lookupFound : Bool := false
  subtractForceZero : Bool := false
  countdown : CountdownControl := default
  deriving DecidableEq, Fintype, Inhabited

def FullInterpreterState.macroLens {N : ℕ} :
    StateLens InterpreterMacroState (FullInterpreterState N) where
  get := FullInterpreterState.macros
  put := fun s v => { s with macros := v }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def FullInterpreterState.literalLens {N : ℕ} :
    StateLens (BoundedLiteralControl N) (FullInterpreterState N) where
  get := FullInterpreterState.literal
  put := fun s v => { s with literal := v }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def FullInterpreterState.countdownLens {N : ℕ} :
    StateLens CountdownControl (FullInterpreterState N) where
  get := FullInterpreterState.countdown
  put := fun s v => { s with countdown := v }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def FullInterpreterState.lookupLens {N : ℕ} :
    StateLens LookupCellControl (FullInterpreterState N) :=
  InterpreterMacroState.lookupLens.comp FullInterpreterState.macroLens

def FullInterpreterState.dispatchLens {N : ℕ} :
    StateLens DispatchControl (FullInterpreterState N) where
  get := FullInterpreterState.dispatch
  put := fun s v => { s with dispatch := v }
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def FullInterpreterState.zeroLens {N : ℕ} :
    StateLens ZeroWordControl (FullInterpreterState N) :=
  InterpreterMacroState.zeroLens.comp FullInterpreterState.macroLens

def FullInterpreterState.moveLens {N : ℕ} :
    StateLens SymbolMoveControl (FullInterpreterState N) :=
  InterpreterMacroState.moveLens.comp FullInterpreterState.macroLens

def FullInterpreterState.prependLens {N : ℕ} :
    StateLens PrependCellControl (FullInterpreterState N) :=
  InterpreterMacroState.prependLens.comp FullInterpreterState.macroLens

def FullInterpreterState.shiftLens {N : ℕ} :
    StateLens MoveControl (FullInterpreterState N) :=
  InterpreterMacroState.shiftLens.comp FullInterpreterState.macroLens

def FullInterpreterState.subLens {N : ℕ} :
    StateLens SubControl (FullInterpreterState N) :=
  InterpreterMacroState.subLens.comp FullInterpreterState.macroLens

def FullInterpreterState.divLens {N : ℕ} :
    StateLens DivControl (FullInterpreterState N) :=
  InterpreterMacroState.divLens.comp FullInterpreterState.macroLens

def coreIdentityRenaming : StackRenaming CoreStack CoreStack where
  encode := id
  decode := some
  decode_encode := by intro k; rfl
  encode_decode := by
    intro k' k h
    simpa using h.symm

@[simp] theorem renamedStacks_coreIdentity
    (inner ambient : CoreStack → List SparseSymbol) :
    renamedStacks coreIdentityRenaming inner ambient = inner := by
  funext k
  rfl

end Lax51Proofs.RamToTM
end

-- Module 330/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMDiscardStackMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! A small but important cleanup macro.  Unlike `SymbolMoveMacro`, this
macro consumes a work stack without leaving its contents on another tape.
This gives the compound interpreter honest clean phase boundaries. -/

inductive DiscardStack
  | data
  deriving DecidableEq, Fintype, Inhabited

inductive DiscardLabel
  | loop | done
  deriving DecidableEq, Fintype, Inhabited

def discardProgram : DiscardLabel →
    TM2.Stmt (fun _ : DiscardStack => SparseSymbol)
      DiscardLabel SymbolMoveControl
  | .loop =>
      .pop .data (fun _ a => ⟨a⟩) <|
        .branch (fun s => s.held.isNone)
          (.load (fun _ => default) <| .goto fun _ => .done)
          (.load (fun _ => default) <| .goto fun _ => .loop)
  | .done => .halt

def discardStacks (data : List SparseSymbol) :
    DiscardStack → List SparseSymbol
  | .data => data

def discardCfg (label : DiscardLabel) (data : List SparseSymbol) :
    TM2.Cfg (fun _ : DiscardStack => SparseSymbol)
      DiscardLabel SymbolMoveControl where
  l := some label
  var := default
  stk := discardStacks data

def discardCfgState (label : DiscardLabel) (state : SymbolMoveControl)
    (data : List SparseSymbol) :
    TM2.Cfg (fun _ : DiscardStack => SparseSymbol)
      DiscardLabel SymbolMoveControl where
  l := some label
  var := state
  stk := discardStacks data

theorem discardCfgState_default (label : DiscardLabel)
    (data : List SparseSymbol) :
    discardCfgState label default data = discardCfg label data := rfl

@[simp] theorem discard_step_state_nil (state : SymbolMoveControl) :
    TM2.step discardProgram (discardCfgState .loop state []) =
      some (discardCfg .done []) := by
  simp [TM2.step, discardProgram, discardCfgState, discardCfg, discardStacks]

@[simp] theorem discard_step_state_cons (state : SymbolMoveControl)
    (a : SparseSymbol) (data : List SparseSymbol) :
    TM2.step discardProgram (discardCfgState .loop state (a :: data)) =
      some (discardCfg .loop data) := by
  simp [TM2.step, discardProgram, discardCfgState, discardCfg, discardStacks]
  congr 2
  funext k
  cases k
  rfl

@[simp] theorem discard_step_nil :
    TM2.step discardProgram (discardCfg .loop []) =
      some (discardCfg .done []) := by
  simp [TM2.step, discardProgram, discardCfg, discardStacks]

@[simp] theorem discard_step_cons (a : SparseSymbol)
    (data : List SparseSymbol) :
    TM2.step discardProgram (discardCfg .loop (a :: data)) =
      some (discardCfg .loop data) := by
  simp [TM2.step, discardProgram, discardCfg, discardStacks]
  congr 2
  funext k
  cases k
  rfl

theorem discard_iterate (data : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : DiscardStack => SparseSymbol)
        DiscardLabel SymbolMoveControl) => o.bind (TM2.step discardProgram))^[data.length])
      (some (discardCfg .loop data)) =
        some (discardCfg .loop []) := by
  induction data with
  | nil => rfl
  | cons a data ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, discard_step_cons]
      exact ih

theorem discard_correct (data : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : DiscardStack => SparseSymbol)
        DiscardLabel SymbolMoveControl) => o.bind (TM2.step discardProgram))^[data.length + 1])
      (some (discardCfg .loop data)) =
        some (discardCfg .done []) := by
  rw [Nat.add_comm, Function.iterate_add_apply, discard_iterate]
  simp only [Function.iterate_one, Option.bind_some, discard_step_nil]

theorem discard_correct_from (state : SymbolMoveControl)
    (data : List SparseSymbol) :
    ((fun o : Option (TM2.Cfg (fun _ : DiscardStack => SparseSymbol)
        DiscardLabel SymbolMoveControl) => o.bind (TM2.step discardProgram))^[data.length + 1])
      (some (discardCfgState .loop state data)) =
        some (discardCfg .done []) := by
  cases data with
  | nil => simpa using discard_step_state_nil state
  | cons a data =>
      rw [List.length_cons, show data.length + 1 + 1 = (data.length + 1) + 1 by omega,
        Function.iterate_succ_apply]
      simp only [Option.bind_some, discard_step_state_cons]
      exact discard_correct data

def discardCoreRenaming (target : CoreStack) :
    StackRenaming DiscardStack CoreStack where
  encode := fun _ => target
  decode := fun k => if k = target then some .data else none
  decode_encode := by intro k; cases k; simp
  encode_decode := by
    intro k' k h
    cases k
    by_cases hk : k' = target
    · exact hk.symm
    · simp [hk] at h

end Lax51Proofs.RamToTM
end

-- Module 331/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCleanLookupPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Lookup plus cleanup, expressed as composable global phases.  The input
query is on `work1`; the successful result is returned reversed on `work0`,
and every other work tape is empty. -/

def operandBoundaryBase (w accumulator : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work0 | .work1 | .work2 | .work3
  | .work4 | .work5 | .work6 | .work7 => []
  | k => base k

def operandResultBase (w accumulator value : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work0 => (fixedBits w value).reverse.map SparseSymbol.bit
  | .work1 | .work2 | .work3 | .work4
  | .work5 | .work6 | .work7 => []
  | k => base k

@[simp] theorem operandBoundaryBase_coreStacks (w value : Nat)
    (s : SparseState) :
    operandBoundaryBase w value s.mem (coreStacks w s) =
      coreStacks w { s with acc := value } := by
  funext k
  cases k <;> rfl

end Lax51Proofs.RamToTM
end

-- Module 332/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMUnifiedLookupPhase20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

abbrev UnifiedLookupTail (R : Type) := Sum DiscardLabel R
abbrev UnifiedLookupLabel (R : Type) :=
  Sum LookupScanLabel (UnifiedLookupTail R)

def lookupExit {R : Type} : LookupScanLabel → Option (UnifiedLookupTail R)
  | .found | .missing => some (Sum.inl DiscardLabel.loop)
  | _ => none

def lookupRecordOutcome {N : ℕ} (label : LookupScanLabel)
    (state : FullInterpreterState N) : FullInterpreterState N :=
  { state with lookupFound := decide (label = .found) }

theorem lookupExit_halts {R : Type} (label : LookupScanLabel)
    (h : (lookupExit (R := R) label).isSome) :
    lookupScanProgram label = .halt := by
  cases label <;> simp [lookupExit, lookupScanProgram, lookupScanMachine] at h ⊢

def unifiedLookupProgram {N : ℕ} {R : Type}
    (right : UnifiedLookupTail R →
      TM2.Stmt (fun _ : CoreStack => SparseSymbol)
        (UnifiedLookupTail R) (FullInterpreterState N)) :
    UnifiedLookupLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (UnifiedLookupLabel R) (FullInterpreterState N) :=
  liftRightProgram
    (lensMultiPhaseLeft lookupCoreRenaming FullInterpreterState.lookupLens
      lookupScanProgram lookupExit lookupRecordOutcome)
    right

theorem unifiedLookup_found_bridge {N : ℕ} {R : Type}
    (w accumulator query value : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    multiPhaseReturnCfg lookupCoreRenaming FullInterpreterState.lookupLens
      (Sum.inl DiscardLabel.loop : UnifiedLookupTail R)
      (lookupRecordOutcome LookupScanLabel.found)
      (lookupScanMacroCfg .found true
        (encodeSparseMemory w m ++ [.memoryEnd]) []
        ((fixedBits w value).reverse.map SparseSymbol.bit) []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
      state (operandBoundaryBase w accumulator m base) =
    lensRenamedCfg (Λx := R) (discardCoreRenaming .work1)
      FullInterpreterState.moveLens
      (discardCfgState .loop
        (FullInterpreterState.moveLens.get
          (lookupRecordOutcome .found
            (FullInterpreterState.lookupLens.put state
              ⟨none, true, none, none⟩)))
        ((fixedBits w query).reverse.map SparseSymbol.bit))
      (lookupRecordOutcome .found
        (FullInterpreterState.lookupLens.put state
          ⟨none, true, none, none⟩))
      (operandResultBase w accumulator value m base) := by
  simp [multiPhaseReturnCfg, lensRenamedCfg, lookupRecordOutcome,
    operandBoundaryBase, operandResultBase, renamedStacks,
    lookupCoreRenaming, lookupCoreDecode, lookupScanMacroCfg,
    lookupScanCfg, lookupScanStacks, discardCoreRenaming,
    discardCfgState, discardStacks]
  constructor
  · rw [FullInterpreterState.moveLens.put_get]
  · funext k
    cases k <;> simp [renamedStacks, lookupCoreRenaming, lookupCoreDecode,
      lookupScanMacroCfg, lookupScanCfg, lookupScanStacks,
      discardCoreRenaming, discardCfgState, discardStacks,
      operandBoundaryBase, operandResultBase, List.map_reverse]

theorem unifiedLookup_missing_bridge {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    multiPhaseReturnCfg lookupCoreRenaming FullInterpreterState.lookupLens
      (Sum.inl DiscardLabel.loop : UnifiedLookupTail R)
      (lookupRecordOutcome LookupScanLabel.missing)
      (lookupScanMacroCfg .missing (decide m.isEmpty)
        (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
      state (operandBoundaryBase w accumulator m base) =
    lensRenamedCfg (Λx := R) (discardCoreRenaming .work1)
      FullInterpreterState.moveLens
      (discardCfgState .loop
        (FullInterpreterState.moveLens.get
          (lookupRecordOutcome .missing
            (FullInterpreterState.lookupLens.put state
              ⟨none, decide m.isEmpty, none, none⟩)))
        ((fixedBits w query).reverse.map SparseSymbol.bit))
      (lookupRecordOutcome .missing
        (FullInterpreterState.lookupLens.put state
          ⟨none, decide m.isEmpty, none, none⟩))
      (operandBoundaryBase w accumulator m base) := by
  simp [multiPhaseReturnCfg, lensRenamedCfg, lookupRecordOutcome,
    operandBoundaryBase, renamedStacks, lookupCoreRenaming, lookupCoreDecode,
    lookupScanMacroCfg, lookupScanCfg, lookupScanStacks,
    discardCoreRenaming, discardCfgState, discardStacks]
  constructor
  · rw [FullInterpreterState.moveLens.put_get]
  · funext k
    cases k <;> simp [renamedStacks, lookupCoreRenaming, lookupCoreDecode,
      lookupScanMacroCfg, lookupScanCfg, lookupScanStacks,
      discardCoreRenaming, discardCfgState, discardStacks,
      operandBoundaryBase, List.map_reverse]

theorem unifiedLookup_found {N : ℕ} {R : Type}
    (w accumulator query value : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? query = some value)
    (right : UnifiedLookupTail R →
      TM2.Stmt (fun _ : CoreStack => SparseSymbol)
        (UnifiedLookupTail R) (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ m.length * (12 * w + 22) + 11 * w + 23,
      ((fun o => o.bind (TM2.step (unifiedLookupProgram right)))^[steps])
        (some (lensRenamedCfg lookupCoreRenaming
          FullInterpreterState.lookupLens
          (lookupScanMacroCfg .scan true
            (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
          state (operandBoundaryBase w accumulator m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg (Λx := R) (discardCoreRenaming .work1)
          FullInterpreterState.moveLens
          (discardCfgState .loop
            (FullInterpreterState.moveLens.get
              (lookupRecordOutcome .found
                (FullInterpreterState.lookupLens.put state
                  ⟨none, true, none, none⟩)))
            ((fixedBits w query).reverse.map SparseSymbol.bit))
          (lookupRecordOutcome .found
            (FullInterpreterState.lookupLens.put state
              ⟨none, true, none, none⟩))
          (operandResultBase w accumulator value m base))) := by
  rcases lookupScan_found w query value hq m hm hfind [] with
    ⟨steps, hbound, hrun⟩
  simp only [List.length_nil, Nat.add_zero] at hbound
  refine ⟨steps + 1, by omega, ?_⟩
  have h := run_lensMultiPhase_to_right lookupCoreRenaming
    FullInterpreterState.lookupLens lookupScanProgram lookupExit
    lookupRecordOutcome lookupExit_halts right hrun rfl (by rfl)
    state (operandBoundaryBase w accumulator m base)
  simp only [List.reverse_nil, List.nil_append, lookupScanMacroCfg,
    lookupScanCfg] at h
  have hb := unifiedLookup_found_bridge (R := R) w accumulator query value m
    base state
  simp only [lookupScanMacroCfg, lookupScanCfg] at hb
  have hout := congrArg (fun c => some (mapLabelCfg
    (fun l : UnifiedLookupTail R =>
      (Sum.inr l : UnifiedLookupLabel R)) c)) hb
  simpa [unifiedLookupProgram, lookupScanMacroCfg, lookupScanCfg] using
    h.trans hout

theorem unifiedLookup_missing {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? query = none)
    (right : UnifiedLookupTail R →
      TM2.Stmt (fun _ : CoreStack => SparseSymbol)
        (UnifiedLookupTail R) (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step (unifiedLookupProgram right)))^[
      m.length * (12 * w + 22) + 3])
      (some (lensRenamedCfg lookupCoreRenaming
        FullInterpreterState.lookupLens
        (lookupScanMacroCfg .scan true
          (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
          ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
        state (operandBoundaryBase w accumulator m base))) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg (Λx := R) (discardCoreRenaming .work1)
        FullInterpreterState.moveLens
        (discardCfgState .loop
          (FullInterpreterState.moveLens.get
            (lookupRecordOutcome .missing
              (FullInterpreterState.lookupLens.put state
                ⟨none, decide m.isEmpty, none, none⟩)))
          ((fixedBits w query).reverse.map SparseSymbol.bit))
        (lookupRecordOutcome .missing
          (FullInterpreterState.lookupLens.put state
            ⟨none, decide m.isEmpty, none, none⟩))
        (operandBoundaryBase w accumulator m base))) := by
  have hrun :
      ((fun o : Option
          (TM2.Cfg (fun _ : LookupScanStack => SparseSymbol)
            LookupScanLabel LookupCellControl) =>
        o.bind (TM2.step lookupScanProgram))^[
          m.length * (12 * w + 22) + 2])
        (some (lookupScanMacroCfg .scan true
          (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
          ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])) =
      some (lookupScanMacroCfg .missing (decide m.isEmpty)
        (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
        ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] []) := by
    simpa [lookupScanProgram, lookupScanMacroCfg, lookupScanCfg,
      lookupScanMachine, Turing.FinTM2.Cfg] using
      lookupScan_all_missing w query hq m hm hmissing true []
  have h := run_lensMultiPhase_to_right lookupCoreRenaming
    FullInterpreterState.lookupLens lookupScanProgram lookupExit
    lookupRecordOutcome lookupExit_halts right hrun rfl (by rfl)
    state (operandBoundaryBase w accumulator m base)
  simp only [lookupScanMacroCfg, lookupScanCfg] at h
  have hb := unifiedLookup_missing_bridge (R := R) w accumulator query m
    base state
  simp only [lookupScanMacroCfg, lookupScanCfg] at hb
  have hout := congrArg (fun c => some (mapLabelCfg
    (fun l : UnifiedLookupTail R =>
      (Sum.inr l : UnifiedLookupLabel R)) c)) hb
  simpa [unifiedLookupProgram, lookupScanMacroCfg, lookupScanCfg] using
    h.trans hout

end Lax51Proofs.RamToTM
end

-- Module 333/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMUnifiedCleanLookup20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive LookupDecisionLabel
  | decide
  deriving DecidableEq, Fintype, Inhabited

abbrev UnifiedCleanFinish (R : Type) := Sum ZeroWordLabel R
abbrev UnifiedCleanAfter (R : Type) :=
  Sum LookupDecisionLabel (UnifiedCleanFinish R)
abbrev UnifiedCleanTail (R : Type) :=
  Sum DiscardLabel (UnifiedCleanAfter R)
abbrev UnifiedCleanLookupLabel (R : Type) :=
  Sum LookupScanLabel (UnifiedCleanTail R)

def unifiedCleanFinishProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    UnifiedCleanFinish R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (UnifiedCleanFinish R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft zeroWordCoreRenaming FullInterpreterState.zeroLens
      zeroWordProgram .done returnLabel)
    right

def lookupDecisionProgram {N : ℕ} {R : Type} (returnLabel : R) :
    LookupDecisionLabel → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (UnifiedCleanAfter R) (FullInterpreterState N)
  | .decide =>
      .branch FullInterpreterState.lookupFound
        (.goto fun _ => .inr (.inr returnLabel))
        (.goto fun _ => .inr (.inl ZeroWordLabel.fill))

def unifiedCleanAfterProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    UnifiedCleanAfter R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (UnifiedCleanAfter R) (FullInterpreterState N) :=
  liftRightProgram (lookupDecisionProgram returnLabel)
    (unifiedCleanFinishProgram returnLabel right)

def unifiedCleanTailProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    UnifiedCleanTail R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (UnifiedCleanTail R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl LookupDecisionLabel.decide))
    (unifiedCleanAfterProgram returnLabel right)

def unifiedCleanLookupProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    UnifiedCleanLookupLabel R → TM2.Stmt
      (fun _ : CoreStack => SparseSymbol)
      (UnifiedCleanLookupLabel R) (FullInterpreterState N) :=
  unifiedLookupProgram (unifiedCleanTailProgram returnLabel right)

def cleanDecisionCfg {N : ℕ} {R : Type}
    (state : FullInterpreterState N)
    (tapes : CoreStack → List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (UnifiedCleanAfter R) (FullInterpreterState N) where
  l := some (.inl .decide)
  var := state
  stk := tapes

def cleanReturnCfg {N : ℕ} {R : Type} (returnLabel : R)
    (state : FullInterpreterState N)
    (tapes : CoreStack → List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N) where
  l := some returnLabel
  var := state
  stk := tapes

@[simp] theorem lookupDecision_found_step {N : ℕ} {R : Type}
    (returnLabel : R) (right : R → TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) R (FullInterpreterState N))
    (state : FullInterpreterState N) (hfound : state.lookupFound = true)
    (tapes : CoreStack → List SparseSymbol) :
    TM2.step (unifiedCleanAfterProgram returnLabel right)
      (cleanDecisionCfg (R := R) state tapes) =
    some (mapLabelCfg Sum.inr
      (mapLabelCfg Sum.inr (cleanReturnCfg returnLabel state tapes))) := by
  simp [unifiedCleanAfterProgram, lookupDecisionProgram, cleanDecisionCfg,
    cleanReturnCfg, liftRightProgram, mapLabelCfg, TM2.step, hfound]

theorem lookupDecision_missing_step {N : ℕ} {R : Type}
    (returnLabel : R) (right : R → TM2.Stmt
      (fun _ : CoreStack => SparseSymbol) R (FullInterpreterState N))
    (w accumulator : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) (hmissing : state.lookupFound = false) :
    TM2.step (unifiedCleanAfterProgram returnLabel right)
      (cleanDecisionCfg (R := R) state
        (operandBoundaryBase w accumulator m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg (Λx := R) zeroWordCoreRenaming
        FullInterpreterState.zeroLens
        (zeroWordCfgState .fill
          (FullInterpreterState.zeroLens.get state)
          ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
        state (operandBoundaryBase w accumulator m base))) := by
  simp [unifiedCleanAfterProgram, lookupDecisionProgram, cleanDecisionCfg,
    liftRightProgram, mapLabelCfg, TM2.step, hmissing,
    lensRenamedCfg, zeroWordCoreRenaming, zeroWordCoreDecode,
    zeroWordCfgState, zeroWordStacks, operandBoundaryBase, renamedStacks]
  constructor
  · rw [FullInterpreterState.zeroLens.put_get]
  · funext k
    cases k <;> rfl

theorem discard_decision_bridge {N : ℕ} {R : Type}
    (state : FullInterpreterState N)
    (tapes : CoreStack → List SparseSymbol)
    (hwork : tapes .work1 = []) :
    phaseReturnCfg (discardCoreRenaming .work1)
      FullInterpreterState.moveLens
      (Sum.inl LookupDecisionLabel.decide : UnifiedCleanAfter R)
      (discardCfg .done []) state tapes =
    cleanDecisionCfg (R := R)
      (FullInterpreterState.moveLens.put state default) tapes := by
  simp [phaseReturnCfg, cleanDecisionCfg, discardCoreRenaming,
    discardCfg, discardStacks, renamedStacks]
  funext k
  cases k <;> simp [renamedStacks, discardCoreRenaming,
    discardCfg, discardStacks, hwork]

theorem zero_return_bridge {N : ℕ} {R : Type}
    (returnLabel : R) (w accumulator : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg zeroWordCoreRenaming FullInterpreterState.zeroLens
      returnLabel
      (zeroWordCfg .done
        ((fixedBits w accumulator).map SparseSymbol.bit) []
        ((fixedBits w 0).reverse.map SparseSymbol.bit))
      state (operandBoundaryBase w accumulator m base) =
    cleanReturnCfg returnLabel
      (FullInterpreterState.zeroLens.put state default)
      (operandResultBase w accumulator 0 m base) := by
  simp [phaseReturnCfg, cleanReturnCfg, lensRenamedCfg,
    zeroWordCoreRenaming, zeroWordCoreDecode, zeroWordCfg,
    zeroWordStacks, operandBoundaryBase, operandResultBase,
    renamedStacks, fixedBits_zero, List.map_reverse]
  funext k
  cases k <;> simp [renamedStacks, zeroWordCoreRenaming,
    zeroWordCoreDecode, zeroWordCfg, zeroWordStacks,
    operandBoundaryBase, operandResultBase, fixedBits_zero,
    List.map_reverse]

theorem unifiedCleanLookup_found {N : ℕ} {R : Type}
    (w accumulator query value : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? query = some value)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ m.length * (12 * w + 22) + 12 * w + 26,
      ((fun o => o.bind (TM2.step
        (unifiedCleanLookupProgram returnLabel right)))^[steps])
        (some (lensRenamedCfg lookupCoreRenaming
          FullInterpreterState.lookupLens
          (lookupScanMacroCfg .scan true
            (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
          state (operandBoundaryBase w accumulator m base))) =
      some (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
          (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
            (mapLabelCfg (fun l : R => Sum.inr l)
              (cleanReturnCfg returnLabel
                (FullInterpreterState.moveLens.put
                  (lookupRecordOutcome .found
                    (FullInterpreterState.lookupLens.put state
                      ⟨none, true, none, none⟩)) default)
                (operandResultBase w accumulator value m base)))))) := by
  let foundState := lookupRecordOutcome LookupScanLabel.found
    (FullInterpreterState.lookupLens.put state
      ⟨none, true, none, none⟩)
  rcases unifiedLookup_found (R := UnifiedCleanAfter R)
      w accumulator query value hq m hm hfind
      (unifiedCleanTailProgram returnLabel right) state base with
    ⟨lookupSteps, hbound, hlookup⟩
  have hdiscard := run_lensPhase_to_right
    (discardCoreRenaming .work1) FullInterpreterState.moveLens
    discardProgram .done (by rfl)
    (Sum.inl LookupDecisionLabel.decide)
    (unifiedCleanAfterProgram returnLabel right)
    (discard_correct_from
      (FullInterpreterState.moveLens.get foundState)
      ((fixedBits w query).reverse.map SparseSymbol.bit)) rfl
    foundState (operandResultBase w accumulator value m base)
  simp only [List.length_map, List.length_reverse, fixedBits_length] at hdiscard
  rw [discard_decision_bridge (R := R) foundState
    (operandResultBase w accumulator value m base) (by rfl)] at hdiscard
  have houtcome := lookupDecision_found_step returnLabel right
    (FullInterpreterState.moveLens.put foundState default) (by rfl)
    (operandResultBase w accumulator value m base)
  have houtcome' :
      ((fun o => o.bind (TM2.step
        (unifiedCleanAfterProgram returnLabel right)))^[1])
        (some (cleanDecisionCfg
          (FullInterpreterState.moveLens.put foundState default)
          (operandResultBase w accumulator value m base))) =
      some (mapLabelCfg Sum.inr
        (mapLabelCfg Sum.inr
          (cleanReturnCfg returnLabel
            (FullInterpreterState.moveLens.put foundState default)
            (operandResultBase w accumulator value m base)))) := by
    simpa using houtcome
  have htail := chain_liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl LookupDecisionLabel.decide))
    (unifiedCleanAfterProgram returnLabel right) hdiscard houtcome'
  have hchain := chain_liftRightProgram
    (lensMultiPhaseLeft lookupCoreRenaming FullInterpreterState.lookupLens
      lookupScanProgram lookupExit lookupRecordOutcome)
    (unifiedCleanTailProgram returnLabel right) hlookup htail
  refine ⟨lookupSteps + (w + 2 + 1), ?_, ?_⟩
  · omega
  · simpa [unifiedCleanLookupProgram, unifiedLookupProgram, foundState] using hchain

theorem unifiedCleanLookup_missing {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? query = none)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (unifiedCleanLookupProgram returnLabel right)))^[
        m.length * (12 * w + 22) + 3 * w + 9])
      (some (lensRenamedCfg lookupCoreRenaming
        FullInterpreterState.lookupLens
        (lookupScanMacroCfg .scan true
          (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
          ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
        state (operandBoundaryBase w accumulator m base))) =
    some (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
      (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (phaseReturnCfg zeroWordCoreRenaming
              FullInterpreterState.zeroLens returnLabel
              (zeroWordCfg .done
                ((fixedBits w accumulator).map SparseSymbol.bit) []
                ((fixedBits w 0).reverse.map SparseSymbol.bit))
              (FullInterpreterState.moveLens.put
                (lookupRecordOutcome .missing
                  (FullInterpreterState.lookupLens.put state
                    ⟨none, decide m.isEmpty, none, none⟩)) default)
              (operandBoundaryBase w accumulator m base)))))) := by
  let missingState := lookupRecordOutcome LookupScanLabel.missing
    (FullInterpreterState.lookupLens.put state
      ⟨none, decide m.isEmpty, none, none⟩)
  have hlookup := unifiedLookup_missing (R := UnifiedCleanAfter R)
    w accumulator query hq m hm hmissing
    (unifiedCleanTailProgram returnLabel right) state base
  have hdiscard := run_lensPhase_to_right
    (discardCoreRenaming .work1) FullInterpreterState.moveLens
    discardProgram .done (by rfl)
    (Sum.inl LookupDecisionLabel.decide)
    (unifiedCleanAfterProgram returnLabel right)
    (discard_correct_from
      (FullInterpreterState.moveLens.get missingState)
      ((fixedBits w query).reverse.map SparseSymbol.bit)) rfl
    missingState (operandBoundaryBase w accumulator m base)
  simp only [List.length_map, List.length_reverse, fixedBits_length] at hdiscard
  rw [discard_decision_bridge (R := R) missingState
    (operandBoundaryBase w accumulator m base) (by rfl)] at hdiscard
  have houtcome := lookupDecision_missing_step returnLabel right
    w accumulator m base
    (FullInterpreterState.moveLens.put missingState default) (by rfl)
  have houtcome' :
      ((fun o => o.bind (TM2.step
        (unifiedCleanAfterProgram returnLabel right)))^[1])
        (some (cleanDecisionCfg
          (FullInterpreterState.moveLens.put missingState default)
          (operandBoundaryBase w accumulator m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg (Λx := R) zeroWordCoreRenaming
          FullInterpreterState.zeroLens
          (zeroWordCfgState .fill
            (FullInterpreterState.zeroLens.get
              (FullInterpreterState.moveLens.put missingState default))
            ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          (FullInterpreterState.moveLens.put missingState default)
          (operandBoundaryBase w accumulator m base))) := by
    simpa using houtcome
  have hzero := run_lensPhase_to_right zeroWordCoreRenaming
    FullInterpreterState.zeroLens zeroWordProgram .done (by rfl)
    returnLabel right
    (zeroWord_correct_from
      (FullInterpreterState.zeroLens.get
        (FullInterpreterState.moveLens.put missingState default))
      ((fixedBits w accumulator).map SparseSymbol.bit) []) rfl
    (FullInterpreterState.moveLens.put missingState default)
    (operandBoundaryBase w accumulator m base)
  simp only [List.length_map, fixedBits_length, fixedBits_zero,
    List.map_replicate, List.reverse_replicate, List.append_nil] at hzero
  have hafter := chain_liftRightProgram
    (lookupDecisionProgram returnLabel)
    (unifiedCleanFinishProgram returnLabel right) houtcome' hzero
  have htail := chain_liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl LookupDecisionLabel.decide))
    (unifiedCleanAfterProgram returnLabel right) hdiscard hafter
  have hchain := chain_liftRightProgram
    (lensMultiPhaseLeft lookupCoreRenaming FullInterpreterState.lookupLens
      lookupScanProgram lookupExit lookupRecordOutcome)
    (unifiedCleanTailProgram returnLabel right) hlookup htail
  have htime : m.length * (12 * w + 22) + 3 +
      (w + 2 + (1 + (2 * w + 3))) =
      m.length * (12 * w + 22) + 3 * w + 9 := by omega
  rw [htime] at hchain
  simpa [unifiedCleanLookupProgram, unifiedLookupProgram, missingState] using hchain

theorem unifiedCleanLookup_missing_clean {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? query = none)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (unifiedCleanLookupProgram returnLabel right)))^[
        m.length * (12 * w + 22) + 3 * w + 9])
      (some (lensRenamedCfg lookupCoreRenaming
        FullInterpreterState.lookupLens
        (lookupScanMacroCfg .scan true
          (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
          ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
        state (operandBoundaryBase w accumulator m base))) =
    some (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
      (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l)
            (cleanReturnCfg returnLabel
              (FullInterpreterState.zeroLens.put
                (FullInterpreterState.moveLens.put
                  (lookupRecordOutcome .missing
                    (FullInterpreterState.lookupLens.put state
                      ⟨none, decide m.isEmpty, none, none⟩)) default) default)
              (operandResultBase w accumulator 0 m base)))))) := by
  have h := unifiedCleanLookup_missing w accumulator query hq m hm hmissing
    returnLabel right state base
  have hb := zero_return_bridge returnLabel w accumulator m base
    (FullInterpreterState.moveLens.put
      (lookupRecordOutcome .missing
        (FullInterpreterState.lookupLens.put state
          ⟨none, decide m.isEmpty, none, none⟩)) default)
  have hout := congrArg (fun c => some
    (mapLabelCfg (fun l : UnifiedCleanTail R =>
        (Sum.inr l : UnifiedCleanLookupLabel R))
      (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
          (mapLabelCfg (fun l : R => Sum.inr l) c))))) hb
  exact h.trans hout

end Lax51Proofs.RamToTM
end

-- Module 334/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMQueryTransferPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

/-! Preserve a reversed word while changing its work tape.  One stack move
reverses, so indirect addressing uses two moves via `work2`. -/

def lookupQueryBase (w accumulator query : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol) : CoreStack → List SparseSymbol :=
  fun
  | .accumulator => (fixedBits w accumulator).map SparseSymbol.bit
  | .memory => encodeSparseMemory w m ++ [.memoryEnd]
  | .work1 => (fixedBits w query).reverse.map SparseSymbol.bit
  | .work0 | .work2 | .work3 | .work4
  | .work5 | .work6 | .work7 => []
  | k => base k

abbrev QueryTransferTail (R : Type) := Sum SymbolMoveLabel R
abbrev QueryTransferLabel (R : Type) :=
  Sum SymbolMoveLabel (QueryTransferTail R)

def queryTransferTailProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    QueryTransferTail R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (QueryTransferTail R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work2 .work1 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done returnLabel)
    right

def queryTransferProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    QueryTransferLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (QueryTransferLabel R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (queryTransferTailProgram returnLabel right)

theorem queryTransfer_bridge {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      FullInterpreterState.moveLens
      (Sum.inl SymbolMoveLabel.loop : QueryTransferTail R)
      (symbolMoveLocalCfg .done []
        ((fixedBits w query).map SparseSymbol.bit))
      state (operandResultBase w accumulator query m base) =
    lensRenamedCfg (Λx := R)
      (symbolMoveCoreRenaming .work2 .work1 (by decide))
      FullInterpreterState.moveLens
      (symbolMoveLocalCfg .loop
        ((fixedBits w query).map SparseSymbol.bit) [])
      (FullInterpreterState.moveLens.put state default)
      (lookupQueryBase w accumulator query m base) := by
  simp [phaseReturnCfg, lensRenamedCfg, operandResultBase, lookupQueryBase,
    renamedStacks, symbolMoveCoreRenaming, symbolMoveCoreDecode,
    symbolMoveLocalCfg, symbolMoveStacks, List.map_reverse]
  constructor
  · rfl
  · funext k
    cases k <;> simp [renamedStacks, symbolMoveCoreRenaming,
      symbolMoveCoreDecode, symbolMoveLocalCfg, symbolMoveStacks,
      operandResultBase, lookupQueryBase, List.map_reverse]

theorem queryTransfer_correct {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (m : SparseMemory)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (queryTransferProgram returnLabel right)))^[2 * w + 4])
      (some (lensRenamedCfg
        (symbolMoveCoreRenaming .work0 .work2 (by decide))
        FullInterpreterState.moveLens
        (symbolMoveLocalCfgState .loop
          (FullInterpreterState.moveLens.get state)
          ((fixedBits w query).reverse.map SparseSymbol.bit) [])
        state (operandResultBase w accumulator query m base))) =
    some (mapLabelCfg (fun l : QueryTransferTail R => Sum.inr l)
      (mapLabelCfg (fun l : R => Sum.inr l)
        (phaseReturnCfg
          (symbolMoveCoreRenaming .work2 .work1 (by decide))
          FullInterpreterState.moveLens returnLabel
          (symbolMoveLocalCfg .done []
            ((fixedBits w query).reverse.map SparseSymbol.bit))
          (FullInterpreterState.moveLens.put state default)
          (lookupQueryBase w accumulator query m base)))) := by
  have h₁ := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work0 .work2 (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    (Sum.inl SymbolMoveLabel.loop)
    (queryTransferTailProgram returnLabel right)
    (symbolMoveLocal_correct_from
      (FullInterpreterState.moveLens.get state)
      ((fixedBits w query).reverse.map SparseSymbol.bit) []) rfl
    state (operandResultBase w accumulator query m base)
  simp only [List.length_map, List.length_reverse, fixedBits_length,
    List.append_nil, List.map_reverse, List.reverse_reverse] at h₁
  rw [queryTransfer_bridge (R := R) w accumulator query m base state] at h₁
  have h₂ := run_lensPhase_to_right
    (symbolMoveCoreRenaming .work2 .work1 (by decide))
    FullInterpreterState.moveLens symbolMoveCoreProgram .done (by rfl)
    returnLabel right
    (symbolMoveLocal_correct ((fixedBits w query).map SparseSymbol.bit) []) rfl
    (FullInterpreterState.moveLens.put state default)
    (lookupQueryBase w accumulator query m base)
  simp only [List.length_map, fixedBits_length, List.append_nil,
    List.map_reverse] at h₂
  have hchain := chain_liftRightProgram
    (lensPhaseLeft
      (symbolMoveCoreRenaming .work0 .work2 (by decide))
      FullInterpreterState.moveLens symbolMoveCoreProgram .done
      (Sum.inl SymbolMoveLabel.loop))
    (queryTransferTailProgram returnLabel right) h₁ h₂
  have htime : w + 2 + (w + 2) = 2 * w + 4 := by omega
  rw [htime] at hchain
  simpa [queryTransferProgram] using hchain

end Lax51Proofs.RamToTM
end

-- Module 335/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMDirectOperandPipeline20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive LookupInitLabel
  | init
  deriving DecidableEq, Fintype, Inhabited

abbrev DirectOperandTail (R : Type) :=
  Sum LookupInitLabel (UnifiedCleanLookupLabel R)
abbrev DirectOperandLabel (R : Type) :=
  Sum LiteralWordLabel (DirectOperandTail R)

def lookupInitialControl : LookupCellControl :=
  ⟨none, true, none, none⟩

def lookupInitProgram {N : ℕ} {R : Type} :
    LookupInitLabel → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (DirectOperandTail R) (FullInterpreterState N)
  | .init =>
      .load (fun state =>
        FullInterpreterState.lookupLens.put state lookupInitialControl) <|
      .goto fun _ => .inr (Sum.inl LookupScanLabel.scan)

def directOperandTailProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DirectOperandTail R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (DirectOperandTail R) (FullInterpreterState N) :=
  liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right)

def directOperandProgram {N : ℕ} {R : Type} (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    DirectOperandLabel R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (DirectOperandLabel R) (FullInterpreterState N) :=
  liftRightProgram
    (lensPhaseLeft literalQueryCoreRenaming
      FullInterpreterState.literalLens (boundedLiteralWordProgram N)
      .done (Sum.inl LookupInitLabel.init))
    (directOperandTailProgram returnLabel right)

def lookupInitCfg {N : ℕ} {R : Type}
    (state : FullInterpreterState N)
    (tapes : CoreStack → List SparseSymbol) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (DirectOperandTail R) (FullInterpreterState N) where
  l := some (.inl .init)
  var := state
  stk := tapes

theorem literalQuery_init_bridge {N : ℕ} {R : Type}
    (n : ℕ) (hn : n ≤ N) (w accumulator : ℕ)
    (m : SparseMemory) (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N) :
    phaseReturnCfg literalQueryCoreRenaming
      FullInterpreterState.literalLens
      (Sum.inl LookupInitLabel.init : DirectOperandTail R)
      (boundedLiteralWordCfg N .done
        ⟨n / 2 ^ w, by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
        ((fixedBits w accumulator).map SparseSymbol.bit) []
        ((fixedBits w n).reverse.map SparseSymbol.bit))
      state (operandBoundaryBase w accumulator m base) =
    lookupInitCfg (R := R)
      (FullInterpreterState.literalLens.put state
        ⟨none, ⟨n / 2 ^ w, by
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
      (lookupQueryBase w accumulator (n % 2 ^ w) m base) := by
  simp [phaseReturnCfg, lookupInitCfg, lensRenamedCfg,
    literalQueryCoreRenaming, literalQueryCoreDecode,
    boundedLiteralWordCfg, literalWordStacks,
    operandBoundaryBase, lookupQueryBase, renamedStacks,
    fixedBits_mod_word]
  funext k
  cases k <;> simp [renamedStacks, literalQueryCoreRenaming,
    literalQueryCoreDecode, boundedLiteralWordCfg, literalWordStacks,
    operandBoundaryBase, lookupQueryBase, fixedBits_mod_word,
    List.map_reverse]

theorem lookupInit_step {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (m : SparseMemory)
    (base : CoreStack → List SparseSymbol)
    (state : FullInterpreterState N)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.step (directOperandTailProgram returnLabel right)
      (lookupInitCfg (R := R) state
        (lookupQueryBase w accumulator query m base)) =
    some (mapLabelCfg Sum.inr
      (lensRenamedCfg lookupCoreRenaming
        FullInterpreterState.lookupLens
        (lookupScanMacroCfg .scan true
          (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
          ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
        state (operandBoundaryBase w accumulator m base))) := by
  simp [directOperandTailProgram, lookupInitProgram, lookupInitCfg,
    liftRightProgram, TM2.step, mapLabelCfg, lensRenamedCfg,
    lookupScanMacroCfg, lookupScanCfg, lookupScanStacks,
    lookupCoreRenaming, lookupCoreDecode, lookupInitialControl,
    lookupQueryBase, operandBoundaryBase, renamedStacks]
  funext k
  cases k <;> simp [lookupQueryBase, operandBoundaryBase,
    renamedStacks, lookupCoreRenaming, lookupCoreDecode,
    lookupScanMacroCfg, lookupScanCfg, lookupScanStacks,
    List.map_reverse]

theorem directOperand_found {N : ℕ} {R : Type}
    (address : ℕ) (haN : address ≤ N)
    (w accumulator value : ℕ)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? (address % 2 ^ w) = some value)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ m.length * (12 * w + 22) + 14 * w + 30,
      ((fun o => o.bind (TM2.step
        (directOperandProgram returnLabel right)))^[steps])
        (some (lensRenamedCfg literalQueryCoreRenaming
          FullInterpreterState.literalLens
          (boundedLiteralWordCfg N .emit ⟨address, by omega⟩
            ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          state (operandBoundaryBase w accumulator m base))) =
      some (mapLabelCfg (fun l : DirectOperandTail R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanLookupLabel R => Sum.inr l)
          (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
            (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
              (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
                (mapLabelCfg (fun l : R => Sum.inr l)
                  (cleanReturnCfg returnLabel
                    (FullInterpreterState.moveLens.put
                      (lookupRecordOutcome .found
                        (FullInterpreterState.lookupLens.put
                          (FullInterpreterState.literalLens.put state
                            ⟨none, ⟨address / 2 ^ w, by
                              exact lt_of_le_of_lt
                                (Nat.div_le_self _ _) (by omega)⟩⟩)
                          ⟨none, true, none, none⟩)) default)
                    (operandResultBase w accumulator value m base)))))))) := by
  let literalState := FullInterpreterState.literalLens.put state
    ⟨none, ⟨address / 2 ^ w, by
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩
  let query := address % 2 ^ w
  have hquery : query < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hliteral := run_lensPhase_to_right literalQueryCoreRenaming
    FullInterpreterState.literalLens (boundedLiteralWordProgram N)
    .done (by rfl) (Sum.inl LookupInitLabel.init)
    (directOperandTailProgram returnLabel right)
    (boundedLiteralWord_correct_exact N address haN
      ((fixedBits w accumulator).map SparseSymbol.bit) []) rfl
    state (operandBoundaryBase w accumulator m base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at hliteral
  rw [literalQuery_init_bridge (R := R) address haN w accumulator m base
    state] at hliteral
  have hinitStep := lookupInit_step (R := R) w accumulator query m base
    literalState returnLabel right
  have hinit :
      ((fun o => o.bind (TM2.step
        (directOperandTailProgram returnLabel right)))^[1])
        (some (lookupInitCfg (R := R) literalState
          (lookupQueryBase w accumulator query m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg lookupCoreRenaming
          FullInterpreterState.lookupLens
          (lookupScanMacroCfg .scan true
            (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
          literalState (operandBoundaryBase w accumulator m base))) := by
    simpa using hinitStep
  rcases unifiedCleanLookup_found w accumulator query value hquery m hm hfind
      returnLabel right literalState base with
    ⟨lookupSteps, hbound, hlookup⟩
  have htail := chain_liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right) hinit hlookup
  have hchain := chain_liftRightProgram
    (lensPhaseLeft literalQueryCoreRenaming
      FullInterpreterState.literalLens (boundedLiteralWordProgram N)
      .done (Sum.inl LookupInitLabel.init))
    (directOperandTailProgram returnLabel right) hliteral htail
  refine ⟨2 * w + 3 + (1 + lookupSteps), ?_, ?_⟩
  · omega
  · simpa [directOperandProgram, literalState, query] using hchain

theorem directOperand_missing {N : ℕ} {R : Type}
    (address : ℕ) (haN : address ≤ N)
    (w accumulator : ℕ)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? (address % 2 ^ w) = none)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (directOperandProgram returnLabel right)))^[
        m.length * (12 * w + 22) + 5 * w + 13])
      (some (lensRenamedCfg literalQueryCoreRenaming
        FullInterpreterState.literalLens
        (boundedLiteralWordCfg N .emit ⟨address, by omega⟩
          ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
        state (operandBoundaryBase w accumulator m base))) =
    some (mapLabelCfg (fun l : DirectOperandTail R => Sum.inr l)
      (mapLabelCfg (fun l : UnifiedCleanLookupLabel R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
          (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
            (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (phaseReturnCfg zeroWordCoreRenaming
                  FullInterpreterState.zeroLens returnLabel
                  (zeroWordCfg .done
                    ((fixedBits w accumulator).map SparseSymbol.bit) []
                    ((fixedBits w 0).reverse.map SparseSymbol.bit))
                  (FullInterpreterState.moveLens.put
                    (lookupRecordOutcome .missing
                      (FullInterpreterState.lookupLens.put
                        (FullInterpreterState.literalLens.put state
                          ⟨none, ⟨address / 2 ^ w, by
                            exact lt_of_le_of_lt
                              (Nat.div_le_self _ _) (by omega)⟩⟩)
                        ⟨none, decide m.isEmpty, none, none⟩)) default)
                  (operandBoundaryBase w accumulator m base)))))))) := by
  let literalState := FullInterpreterState.literalLens.put state
    ⟨none, ⟨address / 2 ^ w, by
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩
  let query := address % 2 ^ w
  have hquery : query < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hliteral := run_lensPhase_to_right literalQueryCoreRenaming
    FullInterpreterState.literalLens (boundedLiteralWordProgram N)
    .done (by rfl) (Sum.inl LookupInitLabel.init)
    (directOperandTailProgram returnLabel right)
    (boundedLiteralWord_correct_exact N address haN
      ((fixedBits w accumulator).map SparseSymbol.bit) []) rfl
    state (operandBoundaryBase w accumulator m base)
  simp only [List.length_map, fixedBits_length, List.append_nil] at hliteral
  rw [literalQuery_init_bridge (R := R) address haN w accumulator m base
    state] at hliteral
  have hinitStep := lookupInit_step (R := R) w accumulator query m base
    literalState returnLabel right
  have hinit :
      ((fun o => o.bind (TM2.step
        (directOperandTailProgram returnLabel right)))^[1])
        (some (lookupInitCfg (R := R) literalState
          (lookupQueryBase w accumulator query m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg lookupCoreRenaming
          FullInterpreterState.lookupLens
          (lookupScanMacroCfg .scan true
            (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
          literalState (operandBoundaryBase w accumulator m base))) := by
    simpa using hinitStep
  have hlookup := unifiedCleanLookup_missing w accumulator query hquery
    m hm hmissing returnLabel right literalState base
  have htail := chain_liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right) hinit hlookup
  have hchain := chain_liftRightProgram
    (lensPhaseLeft literalQueryCoreRenaming
      FullInterpreterState.literalLens (boundedLiteralWordProgram N)
      .done (Sum.inl LookupInitLabel.init))
    (directOperandTailProgram returnLabel right) hliteral htail
  have htime : 2 * w + 3 +
      (1 + (m.length * (12 * w + 22) + 3 * w + 9)) =
      m.length * (12 * w + 22) + 5 * w + 13 := by omega
  rw [htime] at hchain
  simpa [directOperandProgram, literalState, query] using hchain

def embedDirectReturnCfg {N : ℕ} {R : Type}
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)) :
    TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (DirectOperandLabel R) (FullInterpreterState N) :=
  mapLabelCfg Sum.inr <| mapLabelCfg Sum.inr <|
    mapLabelCfg Sum.inr <| mapLabelCfg Sum.inr <|
      mapLabelCfg Sum.inr <| mapLabelCfg Sum.inr c

theorem transport_iterate_direct_right {N : ℕ} {R : Type}
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    {steps : ℕ}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N)}
    (hrun : ((fun o => o.bind (TM2.step right))^[steps])
      (some c) = some d) :
    ((fun o => o.bind (TM2.step
      (directOperandProgram returnLabel right)))^[steps])
      (some (embedDirectReturnCfg c)) =
    some (embedDirectReturnCfg d) := by
  have h₁ := transport_iterate_liftRightProgram
    (lensPhaseLeft zeroWordCoreRenaming FullInterpreterState.zeroLens
      zeroWordProgram .done returnLabel) right hrun
  have h₂ := transport_iterate_liftRightProgram
    (lookupDecisionProgram returnLabel)
    (unifiedCleanFinishProgram returnLabel right) h₁
  have h₃ := transport_iterate_liftRightProgram
    (lensPhaseLeft (discardCoreRenaming .work1)
      FullInterpreterState.moveLens discardProgram .done
      (Sum.inl LookupDecisionLabel.decide))
    (unifiedCleanAfterProgram returnLabel right) h₂
  have h₄ := transport_iterate_liftRightProgram
    (lensMultiPhaseLeft lookupCoreRenaming FullInterpreterState.lookupLens
      lookupScanProgram lookupExit lookupRecordOutcome)
    (unifiedCleanTailProgram returnLabel right) h₃
  have h₅ := transport_iterate_liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right) h₄
  have h₆ := transport_iterate_liftRightProgram
    (lensPhaseLeft literalQueryCoreRenaming
      FullInterpreterState.literalLens (boundedLiteralWordProgram N)
      .done (Sum.inl LookupInitLabel.init))
    (directOperandTailProgram returnLabel right) h₅
  simpa [directOperandProgram, directOperandTailProgram,
    unifiedCleanLookupProgram, unifiedLookupProgram,
    unifiedCleanTailProgram, unifiedCleanAfterProgram,
    unifiedCleanFinishProgram, embedDirectReturnCfg] using h₆

theorem directOperandTail_found {N : ℕ} {R : Type}
    (w accumulator query value : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? query = some value)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ m.length * (12 * w + 22) + 12 * w + 27,
      ((fun o => o.bind (TM2.step
        (directOperandTailProgram returnLabel right)))^[steps])
        (some (lookupInitCfg (R := R) state
          (lookupQueryBase w accumulator query m base))) =
      some (mapLabelCfg (fun l : UnifiedCleanLookupLabel R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
          (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
            (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
              (mapLabelCfg (fun l : R => Sum.inr l)
                (cleanReturnCfg returnLabel
                  (FullInterpreterState.moveLens.put
                    (lookupRecordOutcome .found
                      (FullInterpreterState.lookupLens.put state
                        lookupInitialControl)) default)
                  (operandResultBase w accumulator value m base))))))) := by
  have hinitStep := lookupInit_step (R := R) w accumulator query m base
    state returnLabel right
  have hinit :
      ((fun o => o.bind (TM2.step
        (directOperandTailProgram returnLabel right)))^[1])
        (some (lookupInitCfg (R := R) state
          (lookupQueryBase w accumulator query m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg lookupCoreRenaming FullInterpreterState.lookupLens
          (lookupScanMacroCfg .scan true
            (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
          state (operandBoundaryBase w accumulator m base))) := by
    simpa using hinitStep
  rcases unifiedCleanLookup_found w accumulator query value hq m hm hfind
      returnLabel right state base with ⟨steps, hbound, hlookup⟩
  have hchain := chain_liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right) hinit hlookup
  refine ⟨1 + steps, by omega, ?_⟩
  simpa [directOperandTailProgram, lookupInitialControl] using hchain

theorem directOperandTail_missing {N : ℕ} {R : Type}
    (w accumulator query : ℕ) (hq : query < 2 ^ w)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? query = none)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (directOperandTailProgram returnLabel right)))^[
        m.length * (12 * w + 22) + 3 * w + 10])
      (some (lookupInitCfg (R := R) state
        (lookupQueryBase w accumulator query m base))) =
    some (mapLabelCfg (fun l : UnifiedCleanLookupLabel R => Sum.inr l)
      (mapLabelCfg (fun l : UnifiedCleanTail R => Sum.inr l)
        (mapLabelCfg (fun l : UnifiedCleanAfter R => Sum.inr l)
          (mapLabelCfg (fun l : UnifiedCleanFinish R => Sum.inr l)
            (mapLabelCfg (fun l : R => Sum.inr l)
              (cleanReturnCfg returnLabel
                (FullInterpreterState.zeroLens.put
                  (FullInterpreterState.moveLens.put
                    (lookupRecordOutcome .missing
                      (FullInterpreterState.lookupLens.put state
                        ⟨none, decide m.isEmpty, none, none⟩)) default) default)
                (operandResultBase w accumulator 0 m base))))))) := by
  have hinitStep := lookupInit_step (R := R) w accumulator query m base
    state returnLabel right
  have hinit :
      ((fun o => o.bind (TM2.step
        (directOperandTailProgram returnLabel right)))^[1])
        (some (lookupInitCfg (R := R) state
          (lookupQueryBase w accumulator query m base))) =
      some (mapLabelCfg Sum.inr
        (lensRenamedCfg lookupCoreRenaming FullInterpreterState.lookupLens
          (lookupScanMacroCfg .scan true
            (encodeSparseMemory w m ++ [.memoryEnd]) [] [] []
            ((fixedBits w query).reverse.map SparseSymbol.bit) [] [] [] [])
          state (operandBoundaryBase w accumulator m base))) := by
    simpa using hinitStep
  have hlookup := unifiedCleanLookup_missing_clean w accumulator query hq
    m hm hmissing returnLabel right state base
  have hchain := chain_liftRightProgram lookupInitProgram
    (unifiedCleanLookupProgram returnLabel right) hinit hlookup
  have htime : 1 + (m.length * (12 * w + 22) + 3 * w + 9) =
      m.length * (12 * w + 22) + 3 * w + 10 := by omega
  rw [htime] at hchain
  simpa only [directOperandTailProgram, lookupInitialControl] using hchain

theorem directOperand_found_clean {N : ℕ} {R : Type}
    (address : ℕ) (haN : address ≤ N)
    (w accumulator value : ℕ)
    (m : SparseMemory) (hm : m.Normalized w)
    (hfind : m.find? (address % 2 ^ w) = some value)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ∃ steps ≤ m.length * (12 * w + 22) + 14 * w + 30,
      ((fun o => o.bind (TM2.step
        (directOperandProgram returnLabel right)))^[steps])
        (some (lensRenamedCfg literalQueryCoreRenaming
          FullInterpreterState.literalLens
          (boundedLiteralWordCfg N .emit ⟨address, by omega⟩
            ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
          state (operandBoundaryBase w accumulator m base))) =
      some (embedDirectReturnCfg
        (cleanReturnCfg returnLabel
          (FullInterpreterState.moveLens.put
            (lookupRecordOutcome .found
              (FullInterpreterState.lookupLens.put
                (FullInterpreterState.literalLens.put state
                  ⟨none, ⟨address / 2 ^ w, by
                    exact lt_of_le_of_lt
                      (Nat.div_le_self _ _) (by omega)⟩⟩)
                ⟨none, true, none, none⟩)) default)
          (operandResultBase w accumulator value m base))) := by
  simpa [embedDirectReturnCfg] using directOperand_found address haN w
    accumulator value m hm hfind returnLabel right state base

theorem directOperand_missing_clean {N : ℕ} {R : Type}
    (address : ℕ) (haN : address ≤ N)
    (w accumulator : ℕ)
    (m : SparseMemory) (hm : m.Normalized w)
    (hmissing : m.find? (address % 2 ^ w) = none)
    (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol) R
      (FullInterpreterState N))
    (state : FullInterpreterState N)
    (base : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step
      (directOperandProgram returnLabel right)))^[
        m.length * (12 * w + 22) + 5 * w + 13])
      (some (lensRenamedCfg literalQueryCoreRenaming
        FullInterpreterState.literalLens
        (boundedLiteralWordCfg N .emit ⟨address, by omega⟩
          ((fixedBits w accumulator).map SparseSymbol.bit) [] [])
        state (operandBoundaryBase w accumulator m base))) =
    some (embedDirectReturnCfg
      (cleanReturnCfg returnLabel
        (FullInterpreterState.zeroLens.put
          (FullInterpreterState.moveLens.put
            (lookupRecordOutcome .missing
              (FullInterpreterState.lookupLens.put
                (FullInterpreterState.literalLens.put state
                  ⟨none, ⟨address / 2 ^ w, by
                    exact lt_of_le_of_lt
                      (Nat.div_le_self _ _) (by omega)⟩⟩)
                ⟨none, decide m.isEmpty, none, none⟩)) default) default)
        (operandResultBase w accumulator 0 m base))) := by
  have h := directOperand_missing address haN w accumulator m hm hmissing
    returnLabel right state base
  have hb := zero_return_bridge returnLabel w accumulator m base
    (FullInterpreterState.moveLens.put
      (lookupRecordOutcome .missing
        (FullInterpreterState.lookupLens.put
          (FullInterpreterState.literalLens.put state
            ⟨none, ⟨address / 2 ^ w, by
              exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩⟩)
          ⟨none, decide m.isEmpty, none, none⟩)) default)
  have hout := congrArg (fun c => some (embedDirectReturnCfg c)) hb
  simpa [embedDirectReturnCfg] using h.trans hout

end Lax51Proofs.RamToTM
end

