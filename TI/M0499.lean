/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0405

@[expose] public section
set_option linter.all false

-- Module 386/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMWrapperEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Lax51.BinaryWordEncoding

noncomputable section

inductive WrapperStack
  | input
  | output
  | core (stack : CoreStack)
  deriving DecidableEq, Fintype, Inhabited

def WrapperAlphabet : WrapperStack -> Type
  | .input | .output => Symbol
  | .core _ => SparseSymbol

instance (k : WrapperStack) : DecidableEq (WrapperAlphabet k) := by
  cases k <;> simp [WrapperAlphabet] <;> infer_instance

instance (k : WrapperStack) : Fintype (WrapperAlphabet k) := by
  cases k <;> simp [WrapperAlphabet] <;> infer_instance

structure WrapperState (N : Nat) where
  core : FullInterpreterState N := default
  heldInput : Option Symbol := none
  heldSparse : Option SparseSymbol := none
  flag : Bool := false
  active : Bool := false
  deriving DecidableEq, Fintype, Inhabited

def WrapperState.coreLens {N : Nat} :
    StateLens (FullInterpreterState N) (WrapperState N) where
  get := WrapperState.core
  put := fun s core => {s with core}
  get_put := by intros; rfl
  put_get := by intro s; cases s; rfl
  put_put := by intros; rfl

def wrapperCoreStacks (inner : CoreStack -> List SparseSymbol)
    (externalInput externalOutput : List Symbol) :
    (k : WrapperStack) -> List (WrapperAlphabet k)
  | .input => externalInput
  | .output => externalOutput
  | .core k => inner k

theorem update_wrapperCoreStacks (inner : CoreStack → List SparseSymbol)
    (externalInput externalOutput : List Symbol) (k : CoreStack)
    (xs : List SparseSymbol) :
    Function.update (wrapperCoreStacks inner externalInput externalOutput)
        (.core k) xs =
      wrapperCoreStacks (Function.update inner k xs)
        externalInput externalOutput := by
  funext stack
  cases stack with
  | input | output => simp [wrapperCoreStacks, Function.update]
  | core stack =>
      by_cases h : stack = k
      · subst stack
        simp [wrapperCoreStacks, Function.update]
      · simp [wrapperCoreStacks, Function.update, h]

def liftCoreStmt {N : Nat} {L X : Type}
    (stmt : TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N)) :
    TM2.Stmt WrapperAlphabet (Sum L X) (WrapperState N) :=
  match stmt with
  | .push k f q => .push (.core k) (fun s => f s.core) (liftCoreStmt q)
  | .peek k f q => .peek (.core k)
      (fun s a => WrapperState.coreLens.put s (f s.core a)) (liftCoreStmt q)
  | .pop k f q => .pop (.core k)
      (fun s a => WrapperState.coreLens.put s (f s.core a)) (liftCoreStmt q)
  | .load f q => .load
      (fun s => WrapperState.coreLens.put s (f s.core)) (liftCoreStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.core)
      (liftCoreStmt q₁) (liftCoreStmt q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.core))
  | .halt => .halt

def liftCoreCfg {N : Nat} {L X : Type}
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (ambient : WrapperState N) (externalInput externalOutput : List Symbol) :
    TM2.Cfg WrapperAlphabet (Sum L X) (WrapperState N) where
  l := c.l.map Sum.inl
  var := WrapperState.coreLens.put ambient c.var
  stk := wrapperCoreStacks c.stk externalInput externalOutput

theorem stepAux_liftCoreStmt {N : Nat} {L X : Type}
    (stmt : TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (core : FullInterpreterState N) (inner : CoreStack -> List SparseSymbol)
    (ambient : WrapperState N) (externalInput externalOutput : List Symbol) :
    TM2.stepAux (liftCoreStmt (X := X) stmt)
        (WrapperState.coreLens.put ambient core)
        (wrapperCoreStacks inner externalInput externalOutput) =
      liftCoreCfg (X := X) (TM2.stepAux stmt core inner)
        ambient externalInput externalOutput := by
  induction stmt generalizing core inner with
  | push k f q ih =>
      simp only [liftCoreStmt, TM2.stepAux, WrapperState.coreLens]
      simpa only [update_wrapperCoreStacks, wrapperCoreStacks, WrapperState.coreLens] using ih _ _
  | peek k f q ih =>
      simp only [liftCoreStmt, TM2.stepAux, WrapperState.coreLens]
      simpa only [wrapperCoreStacks, WrapperState.coreLens] using ih _ _
  | pop k f q ih =>
      simp only [liftCoreStmt, TM2.stepAux, WrapperState.coreLens]
      simpa only [wrapperCoreStacks, update_wrapperCoreStacks, WrapperState.coreLens] using ih _ _
  | load f q ih =>
      simp only [liftCoreStmt, TM2.stepAux, WrapperState.coreLens]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftCoreStmt, TM2.stepAux, WrapperState.coreLens]
      cases h : f core <;> simp [h]
      · exact ih₂ _ _
      · exact ih₁ _ _
  | goto f =>
      simp [liftCoreStmt, TM2.stepAux, liftCoreCfg, WrapperState.coreLens]
  | halt =>
      simp [liftCoreStmt, TM2.stepAux, liftCoreCfg, WrapperState.coreLens]

def liftCoreProgram {N : Nat} {L X : Type}
    (coreProgram : L -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (adapterProgram : X -> TM2.Stmt WrapperAlphabet (Sum L X)
      (WrapperState N)) :
    Sum L X -> TM2.Stmt WrapperAlphabet (Sum L X) (WrapperState N)
  | .inl label => liftCoreStmt (coreProgram label)
  | .inr label => adapterProgram label

theorem step_liftCoreProgram {N : Nat} {L X : Type}
    (coreProgram : L -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (adapterProgram : X -> TM2.Stmt WrapperAlphabet (Sum L X)
      (WrapperState N))
    (c : TM2.Cfg (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (ambient : WrapperState N) (externalInput externalOutput : List Symbol) :
    TM2.step (liftCoreProgram coreProgram adapterProgram)
      (liftCoreCfg (X := X) c ambient externalInput externalOutput) =
    (TM2.step coreProgram c).map
      (fun d => liftCoreCfg (X := X) d ambient externalInput externalOutput) := by
  rcases c with ⟨label, core, inner⟩
  cases label with
  | none => rfl
  | some label =>
      simp only [liftCoreCfg, Option.map_some, TM2.step, liftCoreProgram]
      rw [stepAux_liftCoreStmt]
      rfl

theorem iterate_liftCoreProgram {N n : Nat} {L X : Type}
    (coreProgram : L -> TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (adapterProgram : X -> TM2.Stmt WrapperAlphabet (Sum L X)
      (WrapperState N))
    (c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (ambient : WrapperState N) (externalInput externalOutput : List Symbol)
    (hrun : ((fun x => x.bind (TM2.step coreProgram))^[n]) (some c) = some d) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram coreProgram adapterProgram)))^[n])
      (some (liftCoreCfg (X := X) c ambient externalInput externalOutput)) =
    some (liftCoreCfg (X := X) d ambient externalInput externalOutput) := by
  induction n generalizing c with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun ⊢
      subst d
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hrun ⊢
      simp only [Option.bind_some]
      rw [step_liftCoreProgram]
      cases hs : TM2.step coreProgram c with
      | none =>
          change ((fun x => x.bind (TM2.step coreProgram))^[n])
            (TM2.step coreProgram c) = some d at hrun
          rw [hs] at hrun
          rw [iterate_optionBind_none] at hrun
          contradiction
      | some c' =>
          simp only [hs, Option.map_some, Option.bind_some] at hrun ⊢
          exact ih c' hrun

end

end Lax51Proofs.RamToTM
end

-- Module 387/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMOutputAdapter20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Lax51.BinaryWordEncoding

noncomputable section

theorem fixedBits_eq_bits_append_replicate {w n : Nat} (h : n < 2 ^ w) :
    fixedBits w n = n.bits ++ List.replicate (w - n.bits.length) false := by
  induction w generalizing n with
  | zero =>
      have hn : n = 0 := by simpa using h
      subst n
      rfl
  | succ w ih =>
      by_cases hn : n = 0
      · subst n
        simp [fixedBits, List.replicate_succ]
      · have hd : n.div2 < 2 ^ w := by
          rw [← Nat.bit_bodd_div2 n] at h
          simp only [pow_succ] at h
          cases n.bodd <;> simp [Nat.bit_val] at h ⊢ <;> omega
        have htail := ih hd
        have hbits : n.bits = n.bodd :: n.div2.bits := by
          rw [← Nat.bit_bodd_div2 n]
          simpa [Nat.bodd_bit, Nat.div2_bit] using
            (Nat.bits_append_bit n.div2 n.bodd (by
          intro hz
          have : n.bodd = true := by
            have hbit : Nat.bit n.bodd 0 = n := by
              simpa [hz] using Nat.bit_bodd_div2 n
            cases hb : n.bodd
            · simp [Nat.bit, hb] at hbit
              exact False.elim (hn hbit.symm)
            · rfl
          exact this))
        have hlen : n.div2.bits.length <= w := by
          have := congrArg List.length htail
          simp only [fixedBits_length, List.length_append,
            List.length_replicate] at this
          omega
        rw [fixedBits, htail, hbits]
        simp only [List.cons_append, List.length_cons]
        congr 2
        simpa [Nat.add_comm] using congrArg
          (fun k => List.replicate k false)
          (Nat.succ_sub_succ_eq_sub w n.div2.bits.length).symm

def trimHighZeros (bitsMSB : List Bool) : List Bool :=
  (bitsMSB.dropWhile (· = false)).reverse

theorem dropWhile_false_reverse_bits (n : Nat) :
    (n.bits.reverse.dropWhile (· = false)).reverse = n.bits := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n
        simp
      · have hdiv : n.div2 < n := by
          rw [Nat.div2_val]
          exact Nat.div_lt_self (Nat.zero_lt_of_ne_zero hn) (by omega)
        have htail := ih n.div2 hdiv
        have hbit : n.bits = n.bodd :: n.div2.bits := by
          calc
            n.bits = (Nat.bit n.bodd n.div2).bits :=
              congrArg Nat.bits (Nat.bit_bodd_div2 n).symm
            _ = n.bodd :: n.div2.bits := Nat.bits_append_bit _ _ (by
              intro hz
              have heq : Nat.bit n.bodd 0 = n := by
                simpa [hz] using Nat.bit_bodd_div2 n
              cases hb : n.bodd
              · simp [Nat.bit, hb] at heq
                exact False.elim (hn heq.symm)
              · rfl)
        by_cases hz : n.div2 = 0
        · have hb : n.bodd = true := by
            have heq : Nat.bit n.bodd 0 = n := by
              simpa [hz] using Nat.bit_bodd_div2 n
            cases hb : n.bodd
            · simp [Nat.bit, hb] at heq
              exact False.elim (hn heq.symm)
            · rfl
          simp [hbit, hz, hb]
        · rw [hbit, List.reverse_cons, List.dropWhile_append]
          have hnonempty : n.div2.bits.reverse.isEmpty = false := by
            have hne : n.div2.bits ≠ [] := by
              have hmBits : n.div2.bits =
                  n.div2.bodd :: n.div2.div2.bits := by
                calc
                  n.div2.bits = (Nat.bit n.div2.bodd n.div2.div2).bits :=
                    congrArg Nat.bits (Nat.bit_bodd_div2 n.div2).symm
                  _ = _ := Nat.bits_append_bit _ _ (by
                    intro hzero
                    have heq : Nat.bit n.div2.bodd 0 = n.div2 := by
                      simpa [hzero] using Nat.bit_bodd_div2 n.div2
                    cases hb : n.div2.bodd
                    · simp [Nat.bit, hb] at heq
                      exact False.elim (hz heq.symm)
                    · rfl)
              rw [hmBits]
              simp
            simp [hne]
          rw [show n.div2.bits.reverse.dropWhile (· = false) =
              n.div2.bits.reverse by
            have := congrArg List.reverse htail
            simpa using this]
          simp [hnonempty]

theorem trimHighZeros_fixedBits_reverse {w n : Nat} (h : n < 2 ^ w) :
    trimHighZeros (fixedBits w n).reverse = n.bits := by
  rw [fixedBits_eq_bits_append_replicate h]
  unfold trimHighZeros
  rw [List.reverse_append, List.reverse_replicate]
  rw [List.dropWhile_append_of_pos (by intro a ha; simp at ha ⊢; exact ha.2)]
  exact dropWhile_false_reverse_bits n

inductive CleanupStack
  | input
  | core (stack : CoreStack)
  deriving DecidableEq, Fintype, Inhabited

def cleanupStack : CleanupStack -> WrapperStack
  | .input => .input
  | .core stack => .core stack

def nextCleanupStack : CleanupStack -> Option CleanupStack
  | .input => some (.core .accumulator)
  | .core .accumulator => some (.core .memory)
  | .core .memory => some (.core .input)
  | .core .input => some (.core .output)
  | .core .output => some (.core .work0)
  | .core .work0 => some (.core .work1)
  | .core .work1 => some (.core .work2)
  | .core .work2 => some (.core .work3)
  | .core .work3 => some (.core .work4)
  | .core .work4 => some (.core .work5)
  | .core .work5 => some (.core .work6)
  | .core .work6 => some (.core .work7)
  | .core .work7 => none

inductive OutputAdapterLabel
  | initialize
  | scan
  | decide
  | bit
  | delimiter
  | finish
  | cleanupPeek (stack : CleanupStack)
  | cleanupPop (stack : CleanupStack)
  | halt
  deriving DecidableEq, Fintype, Inhabited

def outputAdapterProgram {N : Nat} {L : Type} : OutputAdapterLabel ->
    TM2.Stmt WrapperAlphabet (Sum L OutputAdapterLabel) (WrapperState N)
  | .initialize =>
      .load (fun s => {s with heldSparse := none, flag := false, active := false}) <|
      .goto fun _ => .inr .scan
  | .scan =>
      .pop (.core .output) (fun s a => {s with heldSparse := a}) <|
      .goto fun _ => .inr .decide
  | .decide =>
      .branch (fun s => s.heldSparse = some .outputEnd)
        (.goto fun _ => .inr .finish) <|
      .branch (fun s => s.heldSparse = some .wordEnd)
        (.goto fun _ => .inr .delimiter) <|
      .goto fun _ => .inr .bit
  | .bit =>
      .branch (fun s => s.heldSparse = some (.bit true))
        (.push .output (fun _ => .one) <|
          .load (fun s => {s with heldSparse := none, flag := true}) <|
          .goto fun _ => .inr .scan) <|
      .branch (fun s => s.flag)
        (.push .output (fun _ => .zero) <|
          .load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .inr .scan)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .inr .scan)
  | .delimiter =>
      .branch (fun s => s.active)
        (.push .output (fun _ => .separator) <|
          .load (fun s => {s with heldSparse := none, flag := false, active := true}) <|
          .goto fun _ => .inr .scan)
        (.load (fun s => {s with heldSparse := none, flag := false, active := true}) <|
          .goto fun _ => .inr .scan)
  | .finish =>
      .branch (fun s => s.active)
        (.push .output (fun _ => .separator) <|
          .goto fun _ => .inr (.cleanupPeek .input))
        (.goto fun _ => .inr (.cleanupPeek .input))
  | .cleanupPeek stack =>
      .peek (cleanupStack stack)
        (fun s a => {s with flag := a.isSome}) <|
      .branch (fun s => s.flag)
        (.goto fun _ => .inr (.cleanupPop stack)) <|
      match nextCleanupStack stack with
      | some next => .goto fun _ => .inr (.cleanupPeek next)
      | none => .goto fun _ => .inr .halt
  | .cleanupPop stack =>
      .pop (cleanupStack stack) (fun s _ => s) <|
      .goto fun _ => .inr (.cleanupPeek stack)
  | .halt =>
      .load (fun _ => default) .halt

def outputAdapterCfg {N : Nat} {L : Type} (label : OutputAdapterLabel)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.Cfg WrapperAlphabet (Sum L OutputAdapterLabel) (WrapperState N) :=
  ⟨some (.inr label), state, tapes⟩

@[simp] theorem output_scan_step {N : Nat} {L : Type}
    (state : WrapperState N) (symbol : SparseSymbol)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .scan state
        (Function.update tapes (.core .output)
          (symbol :: tapes (.core .output)))) =
    some (outputAdapterCfg (L := Empty) .decide
      {state with heldSparse := some symbol}
      (Function.update tapes (.core .output) (tapes (.core .output)))) := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step] <;> rfl

@[simp] theorem output_decide_bit_step {N : Nat}
    (state : WrapperState N) (bit : Bool)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .decide
        {state with heldSparse := some (.bit bit)} tapes) =
    some (outputAdapterCfg (L := Empty) .bit
      {state with heldSparse := some (.bit bit)} tapes) := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step]

@[simp] theorem output_bit_true_step {N : Nat}
    (state : WrapperState N)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .bit
        {state with heldSparse := some (.bit true)} tapes) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none, flag := true}
      (Function.update tapes .output (.one :: tapes .output))) := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step]

@[simp] theorem output_bit_false_seen_step {N : Nat}
    (state : WrapperState N) (hseen : state.flag = true)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .bit
        {state with heldSparse := some (.bit false)} tapes) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none}
      (Function.update tapes .output (.zero :: tapes .output))) := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step, hseen]

@[simp] theorem output_bit_false_unseen_step {N : Nat}
    (state : WrapperState N) (hseen : state.flag = false)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .bit
        {state with heldSparse := some (.bit false)} tapes) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none} tapes) := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step, hseen]

def outputAdapterStacks (coreOutput : List SparseSymbol)
    (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    (k : WrapperStack) -> List (WrapperAlphabet k) :=
  Function.update (Function.update base (.core .output) coreOutput) .output output

theorem outputAdapterStacks_cons (symbol : SparseSymbol)
    (rest : List SparseSymbol) (output : List Symbol)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    outputAdapterStacks (symbol :: rest) output base =
      Function.update (outputAdapterStacks rest output base) (.core .output)
        (symbol :: outputAdapterStacks rest output base (.core .output)) := by
  funext k
  cases k with
  | input => simp [outputAdapterStacks, Function.update]
  | output => simp [outputAdapterStacks, Function.update]
  | core k =>
      cases k <;> simp [outputAdapterStacks, Function.update] <;> rfl

theorem update_coreOutput_same
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    Function.update tapes (.core .output) (tapes (.core .output)) = tapes := by
  funext k
  cases k with
  | input | output => simp [Function.update]
  | core k => cases k <;> simp [Function.update] <;> rfl

def scanOutputBits : Bool -> List Bool -> List Symbol -> Bool × List Symbol
  | seen, [], output => (seen, output)
  | seen, bit :: bits, output =>
      if bit then scanOutputBits true bits (.one :: output)
      else if seen then scanOutputBits true bits (.zero :: output)
      else scanOutputBits false bits output

@[simp] theorem scanOutputBits_nil (seen : Bool) (output : List Symbol) :
    scanOutputBits seen [] output = (seen, output) := rfl

def canonicalBitSymbol (bit : Bool) : Symbol :=
  if bit then .one else .zero

theorem scanOutputBits_true (bits : List Bool) (output : List Symbol) :
    scanOutputBits true bits output =
      (true, bits.reverse.map canonicalBitSymbol ++ output) := by
  induction bits generalizing output with
  | nil => rfl
  | cons bit bits ih =>
      cases bit <;>
        simp [scanOutputBits, ih, canonicalBitSymbol, List.map_reverse,
          List.append_assoc]

theorem scanOutputBits_false (bits : List Bool) (output : List Symbol) :
    (scanOutputBits false bits output).2 =
      (trimHighZeros bits).map canonicalBitSymbol ++ output := by
  induction bits generalizing output with
  | nil => rfl
  | cons bit bits ih =>
      cases bit
      · simpa [scanOutputBits, trimHighZeros] using ih output
      · simp [scanOutputBits, scanOutputBits_true, trimHighZeros,
          canonicalBitSymbol, List.map_reverse, List.append_assoc]

theorem scanOutputBits_fst (seen : Bool) (bits : List Bool)
    (output₁ output₂ : List Symbol) :
    (scanOutputBits seen bits output₁).1 =
      (scanOutputBits seen bits output₂).1 := by
  induction bits generalizing seen output₁ output₂ with
  | nil => rfl
  | cons bit bits ih =>
      cases bit <;> cases seen <;> simp only [scanOutputBits, ↓reduceIte] <;>
        apply ih

def outputFinalSeen (w : Nat) (words : List Nat) : Bool :=
  (scanOutputBits false
    (fixedBits w (words.getLast?.getD 0)).reverse []).1

theorem scanOutputBits_fixedBits {w n : Nat} (h : n < 2 ^ w)
    (output : List Symbol) :
    (scanOutputBits false (fixedBits w n).reverse output).2 =
      n.bits.map canonicalBitSymbol ++ output := by
  rw [scanOutputBits_false, trimHighZeros_fixedBits_reverse h]

theorem output_bits_run {N : Nat} (state : WrapperState N)
    (seen : Bool) (bits : List Bool) (rest : List SparseSymbol)
    (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    let result := scanOutputBits seen bits output
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[3 * bits.length])
      (some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, flag := seen}
        (outputAdapterStacks (bits.map SparseSymbol.bit ++ rest) output base))) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none, flag := result.1}
      (outputAdapterStacks rest result.2 base)) := by
  induction bits generalizing state seen output with
  | nil =>
      simp [scanOutputBits, outputAdapterStacks]
  | cons bit bits ih =>
      simp only [List.length_cons, List.map_cons, List.cons_append]
      rw [show 3 * (bits.length + 1) = 3 * bits.length + 3 by omega,
        Function.iterate_add_apply]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        Option.bind_some]
      rw [outputAdapterStacks_cons]
      rw [output_scan_step]
      rw [update_coreOutput_same]
      simp only [Option.bind_some]
      rw [output_decide_bit_step (state := {state with flag := seen})]
      simp only [Option.bind_some]
      cases bit with
      | false =>
          cases seen with
          | false =>
              rw [output_bit_false_unseen_step
                (state := {state with flag := false}) rfl]
              simpa [scanOutputBits, outputAdapterStacks] using
                ih state false output
          | true =>
              rw [output_bit_false_seen_step
                (state := {state with flag := true}) rfl]
              simpa [scanOutputBits, outputAdapterStacks] using
                ih state true (.zero :: output)
      | true =>
          cases seen with
          | false =>
              rw [output_bit_true_step (state := {state with flag := false})]
              simpa [scanOutputBits, outputAdapterStacks] using
                ih state true (.one :: output)
          | true =>
              rw [output_bit_true_step (state := {state with flag := true})]
              simpa [scanOutputBits, outputAdapterStacks] using
                ih state true (.one :: output)
      all_goals exact Symbol

theorem output_delimiter_run {N : Nat} (state : WrapperState N)
    (active : Bool) (rest : List SparseSymbol) (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[3])
      (some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, active := active}
        (outputAdapterStacks (.wordEnd :: rest) output base))) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none, flag := false, active := true}
      (outputAdapterStacks rest
        (if active then .separator :: output else output) base)) := by
  simp only [show 3 = Nat.succ (Nat.succ (Nat.succ 0)) by rfl,
    Function.iterate_succ_apply, Function.iterate_zero_apply,
    Option.bind_some]
  rw [outputAdapterStacks_cons]
  rw [output_scan_step]
  rw [update_coreOutput_same]
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram,
    outputAdapterStacks, TM2.step]
  cases active <;> rfl
  all_goals exact Symbol

theorem output_word_run {N w n : Nat} (h : n < 2 ^ w)
    (state : WrapperState N) (rest : List SparseSymbol)
    (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[3 * w + 3])
      (some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, flag := false, active := true}
        (outputAdapterStacks
          ((fixedBits w n).reverse.map SparseSymbol.bit ++ .wordEnd :: rest)
          output base))) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none, flag := false, active := true}
      (outputAdapterStacks rest (encodeNat n ++ output) base)) := by
  have hbits := output_bits_run {state with active := true} false (fixedBits w n).reverse
    (.wordEnd :: rest) output base
  have hscan := scanOutputBits_fixedBits h output
  change (scanOutputBits false (fixedBits w n).reverse output).2 =
    n.bits.map (fun bit => if bit then Symbol.one else Symbol.zero) ++ output at hscan
  let middleState : WrapperState N := {state with heldSparse := none, flag := (scanOutputBits false (fixedBits w n).reverse output).1, active := true}
  have hdelimiter := output_delimiter_run middleState true rest
    (scanOutputBits false (fixedBits w n).reverse output).2 base
  have hchain := chain_iterations
    (fun x : Option (TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
      (WrapperState N)) => x.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty))))) hbits hdelimiter
  rw [show 3 * w + 3 = 3 * (fixedBits w n).reverse.length + 3 by simp]
  simpa [middleState, hscan, encodeNat, canonicalBitSymbol,
    List.map_map, Function.comp_def, List.append_assoc] using hchain

theorem output_finish_run {N : Nat} (state : WrapperState N)
    (active : Bool) (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[3])
      (some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, active := active}
        (outputAdapterStacks [.outputEnd] output base))) =
    some (outputAdapterCfg (L := Empty) (.cleanupPeek .input)
      {state with heldSparse := some .outputEnd, active := active}
      (outputAdapterStacks []
        (if active then .separator :: output else output) base)) := by
  simp only [show 3 = Nat.succ (Nat.succ (Nat.succ 0)) by rfl,
    Function.iterate_succ_apply, Function.iterate_zero_apply,
    Option.bind_some]
  rw [outputAdapterStacks_cons]
  rw [output_scan_step]
  rw [update_coreOutput_same]
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram,
    outputAdapterStacks, TM2.step]
  cases active <;> rfl
  all_goals exact Symbol

theorem output_final_word_run {N w n : Nat} (h : n < 2 ^ w)
    (state : WrapperState N) (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[3 * w + 3])
      (some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, flag := false, active := true}
        (outputAdapterStacks
          ((fixedBits w n).reverse.map SparseSymbol.bit ++ [.outputEnd])
          output base))) =
    some (outputAdapterCfg (L := Empty) (.cleanupPeek .input)
      {state with heldSparse := some .outputEnd, flag := (scanOutputBits false (fixedBits w n).reverse output).1, active := true}
      (outputAdapterStacks [] (encodeNat n ++ output) base)) := by
  have hbits := output_bits_run {state with active := true} false (fixedBits w n).reverse
    [.outputEnd] output base
  let middleState : WrapperState N := {state with heldSparse := none, flag := (scanOutputBits false (fixedBits w n).reverse output).1, active := true}
  have hfinish := output_finish_run middleState true
    (scanOutputBits false (fixedBits w n).reverse output).2 base
  have hchain := chain_iterations
    (fun x : Option (TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
      (WrapperState N)) => x.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty))))) hbits hfinish
  have hscan := scanOutputBits_fixedBits h output
  change (scanOutputBits false (fixedBits w n).reverse output).2 =
    n.bits.map (fun bit => if bit then Symbol.one else Symbol.zero) ++ output at hscan
  rw [show 3 * w + 3 = 3 * (fixedBits w n).reverse.length + 3 by simp]
  simpa [middleState, hscan, encodeNat, canonicalBitSymbol,
    List.map_map, Function.comp_def, List.append_assoc] using hchain

def cleanupSuccessor (stack : CleanupStack) : OutputAdapterLabel :=
  match nextCleanupStack stack with
  | some next => .cleanupPeek next
  | none => .halt

theorem cleanup_stack_run {N : Nat} (stack : CleanupStack)
    (state : WrapperState N) (xs : List (WrapperAlphabet (cleanupStack stack)))
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[2 * xs.length + 1])
      (some (outputAdapterCfg (L := Empty) (.cleanupPeek stack) state
        (Function.update base (cleanupStack stack) xs))) =
    some (outputAdapterCfg (L := Empty) (cleanupSuccessor stack)
      {state with flag := false}
      (Function.update base (cleanupStack stack) [])) := by
  induction xs generalizing state with
  | nil =>
      simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram,
        cleanupSuccessor, TM2.step]
      cases h : nextCleanupStack stack <;> simp [h]
  | cons x xs ih =>
      have hpeek :
          ((fun z => z.bind (TM2.step
            (liftCoreProgram (fun _ : Empty => .halt)
              (outputAdapterProgram (N := N) (L := Empty)))))^[1])
            (some (outputAdapterCfg (L := Empty) (.cleanupPeek stack) state
              (Function.update base (cleanupStack stack) (x :: xs)))) =
          some (outputAdapterCfg (L := Empty) (.cleanupPop stack)
            {state with flag := true}
            (Function.update base (cleanupStack stack) (x :: xs))) := by
        simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step]
      have hpop :
          ((fun z => z.bind (TM2.step
            (liftCoreProgram (fun _ : Empty => .halt)
              (outputAdapterProgram (N := N) (L := Empty)))))^[1])
            (some (outputAdapterCfg (L := Empty) (.cleanupPop stack)
              {state with flag := true}
              (Function.update base (cleanupStack stack) (x :: xs)))) =
          some (outputAdapterCfg (L := Empty) (.cleanupPeek stack)
            {state with flag := true}
            (Function.update base (cleanupStack stack) xs)) := by
        simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step]
      have htwo := chain_iterations
        (fun z : Option (TM2.Cfg WrapperAlphabet
          (Sum Empty OutputAdapterLabel) (WrapperState N)) =>
          z.bind (TM2.step (liftCoreProgram (fun _ : Empty => .halt)
            (outputAdapterProgram (N := N) (L := Empty))))) hpeek hpop
      have hall := chain_iterations _ htwo (ih {state with flag := true})
      have hcost : 2 + (2 * xs.length + 1) = 2 * (xs.length + 1) + 1 := by
        omega
      simpa only [List.length_cons, hcost] using hall

def outputScanPayload (w : Nat) : List Nat -> List SparseSymbol
  | [] => [.outputEnd]
  | n :: ns =>
      (fixedBits w n).reverse.map SparseSymbol.bit ++
        match ns with
        | [] => [.outputEnd]
        | _ :: _ => .wordEnd :: outputScanPayload w ns

theorem encodeOutputStack_eq_payload (w : Nat) : ∀ ys : List Nat,
    encodeOutputStack w ys =
      match ys.reverse with
      | [] => [.outputEnd]
      | _ :: _ => .wordEnd :: outputScanPayload w ys.reverse := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
      simp [encodeOutputStack, encodeWordList, encodeFixedWord,
        outputScanPayload, List.map_reverse, List.append_assoc]
      simpa [encodeOutputStack, encodeWordList] using ih

theorem output_words_run {N w : Nat} (state : WrapperState N)
    (words : List Nat) (hne : words ≠ [])
    (hfit : ∀ n ∈ words, n < 2 ^ w)
    (output : List Symbol)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[
          words.length * (3 * w + 3)])
      (some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, flag := false, active := true}
        (outputAdapterStacks (outputScanPayload w words) output base))) =
    some (outputAdapterCfg (L := Empty) (.cleanupPeek .input)
      { core := state.core, heldInput := state.heldInput,
        heldSparse := some SparseSymbol.outputEnd,
        flag := outputFinalSeen w words,
        active := true}
      (outputAdapterStacks [] (encode words.reverse ++ output) base)) := by
  induction words generalizing output state with
  | nil => contradiction
  | cons n words ih =>
      cases words with
      | nil =>
          have hfinal := output_final_word_run (N := N)
            (hfit n (by simp)) state output base
          have hflag := scanOutputBits_fst false (fixedBits w n).reverse output []
          simpa [outputScanPayload, outputFinalSeen, hflag] using hfinal
      | cons m words =>
          have hn : n < 2 ^ w := hfit n (by simp)
          have htail : ∀ a ∈ m :: words, a < 2 ^ w := by
            intro a ha
            exact hfit a (by simp [ha])
          have hfirst := output_word_run hn state
            (outputScanPayload w (m :: words)) output base
          have hrest := ih
            {state with heldSparse := none, flag := false, active := true}
            (by simp) htail (encodeNat n ++ output)
          have hchain := chain_iterations
            (fun x : Option (TM2.Cfg WrapperAlphabet
              (Sum Empty OutputAdapterLabel) (WrapperState N)) =>
              x.bind (TM2.step
                (liftCoreProgram (fun _ : Empty => .halt)
                  (outputAdapterProgram (N := N) (L := Empty))))) hfirst hrest
          have hcost : (n :: m :: words).length * (3 * w + 3) =
              (3 * w + 3) + (m :: words).length * (3 * w + 3) := by
            simp
            ring
          rw [hcost]
          simpa [outputScanPayload, outputFinalSeen, encode, List.append_assoc] using hchain

theorem output_initialize_step {N : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .initialize state tapes) =
    some (outputAdapterCfg (L := Empty) .scan
      {state with heldSparse := none, flag := false, active := false} tapes) := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step]

theorem output_decode_run {N w : Nat} (state : WrapperState N)
    (ys : List Nat) (hfit : ∀ n ∈ ys, n < 2 ^ w)
    (base : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ∃ finalState,
      ((fun x => x.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty)))))^[
            4 + ys.length * (3 * w + 3)])
        (some (outputAdapterCfg (L := Empty) .initialize state
          (outputAdapterStacks (encodeOutputStack w ys) [] base))) =
      some (outputAdapterCfg (L := Empty) (.cleanupPeek .input) finalState
        (outputAdapterStacks [] (encode ys) base)) := by
  have hinit :
      ((fun x => x.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty)))))^[1])
        (some (outputAdapterCfg (L := Empty) .initialize state
          (outputAdapterStacks (encodeOutputStack w ys) [] base))) =
      some (outputAdapterCfg (L := Empty) .scan
        {state with heldSparse := none, flag := false, active := false}
        (outputAdapterStacks (encodeOutputStack w ys) [] base)) := by
    simpa using output_initialize_step state
      (outputAdapterStacks (encodeOutputStack w ys) [] base)
  cases ys with
  | nil =>
      have hfinish := output_finish_run
        {state with heldSparse := none, flag := false, active := false}
        false [] base
      let finalState : WrapperState N :=
        {state with heldSparse := some SparseSymbol.outputEnd, flag := false, active := false}
      refine ⟨finalState, ?_⟩
      have hchain := chain_iterations
        (fun x : Option (TM2.Cfg WrapperAlphabet
          (Sum Empty OutputAdapterLabel) (WrapperState N)) =>
          x.bind (TM2.step
            (liftCoreProgram (fun _ : Empty => .halt)
              (outputAdapterProgram (N := N) (L := Empty))))) hinit hfinish
      simpa [encodeOutputStack, encode, outputAdapterStacks] using hchain
  | cons y ys =>
      let words := (y :: ys).reverse
      have hwordsNe : words ≠ [] := by simp [words]
      have hwordsFit : ∀ n ∈ words, n < 2 ^ w := by
        intro n hn
        exact hfit n (by simpa [words, or_comm] using hn)
      have hdelimiter := output_delimiter_run
        {state with heldSparse := none, flag := false, active := false}
        false (outputScanPayload w words) [] base
      have hstack : encodeOutputStack w (y :: ys) =
          SparseSymbol.wordEnd :: outputScanPayload w words := by
        rw [encodeOutputStack_eq_payload]
        split <;> simp_all [words]
      have hinit' := hinit
      rw [hstack] at hinit'
      have hwords := output_words_run
        {state with heldSparse := none, flag := false, active := true}
        words hwordsNe hwordsFit [] base
      let finalState : WrapperState N :=
        { core := state.core, heldInput := state.heldInput,
          heldSparse := some SparseSymbol.outputEnd,
          flag := outputFinalSeen w words, active := true}
      refine ⟨finalState, ?_⟩
      have hchain₁ := chain_iterations
        (fun x : Option (TM2.Cfg WrapperAlphabet
          (Sum Empty OutputAdapterLabel) (WrapperState N)) =>
          x.bind (TM2.step
            (liftCoreProgram (fun _ : Empty => .halt)
              (outputAdapterProgram (N := N) (L := Empty))))) hinit' hdelimiter
      have hchain₂ := chain_iterations
        (fun x : Option (TM2.Cfg WrapperAlphabet
          (Sum Empty OutputAdapterLabel) (WrapperState N)) =>
          x.bind (TM2.step
            (liftCoreProgram (fun _ : Empty => .halt)
              (outputAdapterProgram (N := N) (L := Empty))))) hchain₁ hwords
      rw [hstack]
      simpa [finalState, words, List.length_reverse,
        List.append_assoc] using hchain₂

/-- The exact cost of the final sanitation pass.  The public output stack is
left alone; every other stack is traversed and emptied. -/
def cleanupTotalCost
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) : Nat :=
  2 * (tapes .input).length + 1 +
  2 * (tapes (.core .accumulator)).length + 1 +
  2 * (tapes (.core .memory)).length + 1 +
  2 * (tapes (.core .input)).length + 1 +
  2 * (tapes (.core .output)).length + 1 +
  2 * (tapes (.core .work0)).length + 1 +
  2 * (tapes (.core .work1)).length + 1 +
  2 * (tapes (.core .work2)).length + 1 +
  2 * (tapes (.core .work3)).length + 1 +
  2 * (tapes (.core .work4)).length + 1 +
  2 * (tapes (.core .work5)).length + 1 +
  2 * (tapes (.core .work6)).length + 1 +
  2 * (tapes (.core .work7)).length + 1

def cleanedStacks
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    (k : WrapperStack) -> List (WrapperAlphabet k)
  | .output => tapes .output
  | _ => []

theorem update_same_value {α : Type} {β : α → Type} [DecidableEq α]
    (f : (a : α) → β a) (i : α) :
    Function.update f i (f i) = f := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update, h]

theorem output_halt_step {N : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    TM2.step (liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty)))
      (outputAdapterCfg (L := Empty) .halt state tapes) =
    some ⟨none, default, tapes⟩ := by
  simp [outputAdapterCfg, liftCoreProgram, outputAdapterProgram, TM2.step]

/-- Starting at the first cleanup label, the adapter empties every private
stack and then takes its halting step.  The public output stack is unchanged. -/
theorem output_cleanup_run {N : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) -> List (WrapperAlphabet k)) :
    ((fun x => x.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[
          cleanupTotalCost tapes + 1])
      (some (outputAdapterCfg (L := Empty) (.cleanupPeek .input) state tapes)) =
    some ⟨none, default, cleanedStacks tapes⟩ := by
  let s1 := Function.update tapes .input []
  let s2 := Function.update s1 (.core .accumulator) []
  let s3 := Function.update s2 (.core .memory) []
  let s4 := Function.update s3 (.core .input) []
  let s5 := Function.update s4 (.core .output) []
  let s6 := Function.update s5 (.core .work0) []
  let s7 := Function.update s6 (.core .work1) []
  let s8 := Function.update s7 (.core .work2) []
  let s9 := Function.update s8 (.core .work3) []
  let s10 := Function.update s9 (.core .work4) []
  let s11 := Function.update s10 (.core .work5) []
  let s12 := Function.update s11 (.core .work6) []
  let s13 := Function.update s12 (.core .work7) []
  have h1 := cleanup_stack_run (N := N) .input state (tapes .input) tapes
  have h2 := cleanup_stack_run (N := N) (.core .accumulator)
    {state with flag := false} (s1 (.core .accumulator)) s1
  have h3 := cleanup_stack_run (N := N) (.core .memory)
    {state with flag := false} (s2 (.core .memory)) s2
  have h4 := cleanup_stack_run (N := N) (.core .input)
    {state with flag := false} (s3 (.core .input)) s3
  have h5 := cleanup_stack_run (N := N) (.core .output)
    {state with flag := false} (s4 (.core .output)) s4
  have h6 := cleanup_stack_run (N := N) (.core .work0)
    {state with flag := false} (s5 (.core .work0)) s5
  have h7 := cleanup_stack_run (N := N) (.core .work1)
    {state with flag := false} (s6 (.core .work1)) s6
  have h8 := cleanup_stack_run (N := N) (.core .work2)
    {state with flag := false} (s7 (.core .work2)) s7
  have h9 := cleanup_stack_run (N := N) (.core .work3)
    {state with flag := false} (s8 (.core .work3)) s8
  have h10 := cleanup_stack_run (N := N) (.core .work4)
    {state with flag := false} (s9 (.core .work4)) s9
  have h11 := cleanup_stack_run (N := N) (.core .work5)
    {state with flag := false} (s10 (.core .work5)) s10
  have h12 := cleanup_stack_run (N := N) (.core .work6)
    {state with flag := false} (s11 (.core .work6)) s11
  have h13 := cleanup_stack_run (N := N) (.core .work7)
    {state with flag := false} (s12 (.core .work7)) s12
  simp only [cleanupStack] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [update_same_value] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hall := chain_iterations
    (fun x : Option (TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
      (WrapperState N)) => x.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty))))) h1 h2
  have hall := chain_iterations _ hall h3
  have hall := chain_iterations _ hall h4
  have hall := chain_iterations _ hall h5
  have hall := chain_iterations _ hall h6
  have hall := chain_iterations _ hall h7
  have hall := chain_iterations _ hall h8
  have hall := chain_iterations _ hall h9
  have hall := chain_iterations _ hall h10
  have hall := chain_iterations _ hall h11
  have hall := chain_iterations _ hall h12
  have hall := chain_iterations _ hall h13
  have hhalt :
      ((fun x => x.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty)))))^[1])
        (some (outputAdapterCfg (L := Empty) .halt
          {state with flag := false} s13)) =
      some ⟨none, default, s13⟩ := by
    simpa using output_halt_step (N := N) {state with flag := false} s13
  have hall := chain_iterations _ hall hhalt
  have hs13 : s13 = cleanedStacks tapes := by
    funext k
    cases k with
    | input | output => simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
        s11, s12, s13, cleanedStacks, Function.update]
    | core k =>
        cases k <;> simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
          s11, s12, s13, cleanedStacks, Function.update]
  rw [hs13] at hall
  simpa [cleanupTotalCost, cleanupSuccessor, nextCleanupStack, s1, s2, s3,
    s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, cleanedStacks,
    Function.update_self, Function.update_of_ne, Nat.add_assoc] using hall

end

end Lax51Proofs.RamToTM
end

-- Module 388/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMInputAdapter20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Lax51.BinaryWordEncoding Lax51.RamPolytime
open Polynomial

noncomputable section

/-- The RAM width selected by the TM simulator.  The extra bit makes the
strict positivity required by the fixed-width interpreter unconditional. -/
def simulationWordWidth (wordBound : Polynomial Nat) (x : List Nat) : Nat :=
  (polynomialSimpleMajorant wordBound).eval (bitSize x) + 1

/-! The first executable preprocessing phase consumes the canonical input,
keeps a reversed sparse copy on `work0`, records its symbol length in unary
on `work1`, and records the number of encoded words on `work2`.  All three
are later used by the fixed-width padding phase. -/

inductive InputScanLabel
  | scan
  | decide
  | separator
  | zero
  | one
  | counted
  | done
  deriving DecidableEq, Fintype, Inhabited

def inputScanProgram {N : Nat} {L : Type} : InputScanLabel →
    Turing.TM2.Stmt WrapperAlphabet (Sum L InputScanLabel) (WrapperState N)
  | .scan =>
      .pop .input (fun s a => {s with heldInput := a}) <|
      .goto fun _ => .inr .decide
  | .decide =>
      .branch (fun s => s.heldInput.isNone)
        (.goto fun _ => .inr .done) <|
      .branch (fun s => match s.heldInput with
        | some .separator => true
        | _ => false)
        (.goto fun _ => .inr .separator) <|
      .branch (fun s => match s.heldInput with
        | some .one => true
        | _ => false)
        (.goto fun _ => .inr .one) <|
      .goto fun _ => .inr .zero
  | .separator =>
      .push (.core .work0) (fun _ => .wordEnd) <|
      .push (.core .work2) (fun _ => .wordEnd) <|
      .goto fun _ => .inr .counted
  | .zero =>
      .push (.core .work0) (fun _ => .bit false) <|
      .goto fun _ => .inr .counted
  | .one =>
      .push (.core .work0) (fun _ => .bit true) <|
      .goto fun _ => .inr .counted
  | .counted =>
      .push (.core .work1) (fun _ => .wordEnd) <|
      .load (fun s => {s with heldInput := none}) <|
      .goto fun _ => .inr .scan
  | .done => .halt

def sparseOfInputSymbol : Symbol → SparseSymbol
  | .separator => .wordEnd
  | .zero => .bit false
  | .one => .bit true

def inputSeparatorCount : List Symbol → Nat
  | [] => 0
  | .separator :: xs => inputSeparatorCount xs + 1
  | _ :: xs => inputSeparatorCount xs

theorem inputSeparatorCount_append (xs ys : List Symbol) :
    inputSeparatorCount (xs ++ ys) =
      inputSeparatorCount xs + inputSeparatorCount ys := by
  induction xs with
  | nil => simp [inputSeparatorCount]
  | cons x xs ih => cases x <;> simp [inputSeparatorCount, ih] <;> omega

theorem inputSeparatorCount_bits (bits : List Bool) :
    inputSeparatorCount
      (bits.map (fun b => if b then Symbol.one else Symbol.zero)) = 0 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [inputSeparatorCount, ih]

theorem inputSeparatorCount_encode (x : List Nat) :
    inputSeparatorCount (encode x) = x.length := by
  induction x with
  | nil => rfl
  | cons n x ih =>
      simp only [encode, List.flatMap_cons, encodeNat]
      change inputSeparatorCount
        (n.bits.map (fun b => if b then Symbol.one else Symbol.zero) ++ encode x) + 1 =
          x.length + 1
      rw [inputSeparatorCount_append, inputSeparatorCount_bits, ih]
      omega

def inputScanStacks (input : List Symbol) (seen : List Symbol)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (k : WrapperStack) → List (WrapperAlphabet k) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update base .input input)
          (.core .work0) (seen.reverse.map sparseOfInputSymbol))
        (.core .work1) (List.replicate seen.length .wordEnd))
      (.core .work2) (List.replicate (inputSeparatorCount seen) .wordEnd)

@[simp] theorem inputScanStacks_input (input seen base) :
    inputScanStacks input seen base .input = input := by
  simp [inputScanStacks]

def inputScanStepStacks (symbol : Symbol) (tail seen : List Symbol)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (k : WrapperStack) → List (WrapperAlphabet k) :=
  let s₀ := Function.update (inputScanStacks (symbol :: tail) seen base) .input tail
  let s₁ := Function.update s₀ (.core .work0)
    (sparseOfInputSymbol symbol :: s₀ (.core .work0))
  let s₂ := match symbol with
    | .separator => Function.update s₁ (.core .work2)
        (.wordEnd :: s₁ (.core .work2))
    | _ => s₁
  Function.update s₂ (.core .work1) (.wordEnd :: s₂ (.core .work1))

theorem inputScanStepStacks_eq (symbol : Symbol) (tail seen : List Symbol)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    inputScanStepStacks symbol tail seen base =
      inputScanStacks tail (seen ++ [symbol]) base := by
  funext k
  cases symbol <;> cases k with
  | input => simp [inputScanStepStacks, inputScanStacks, Function.update]
  | output => simp [inputScanStepStacks, inputScanStacks, Function.update]
  | core k =>
      cases k <;> simp [inputScanStepStacks, inputScanStacks,
        sparseOfInputSymbol, inputSeparatorCount, List.reverse_append,
        inputSeparatorCount_append, Function.update, List.replicate_succ,
        Nat.add_assoc]

def inputScanMachine {N : Nat} :
    Sum Empty InputScanLabel →
      Turing.TM2.Stmt WrapperAlphabet (Sum Empty InputScanLabel)
        (WrapperState N) :=
  liftCoreProgram (fun _ : Empty => .halt)
    (inputScanProgram (N := N) (L := Empty))

def inputScanCfg {N : Nat} (label : InputScanLabel) (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    Turing.TM2.Cfg WrapperAlphabet (Sum Empty InputScanLabel) (WrapperState N) :=
  ⟨some (.inr label), state, tapes⟩

theorem input_scan_symbol_run {N : Nat} (symbol : Symbol)
    (tail seen : List Symbol) (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun x => x.bind (Turing.TM2.step inputScanMachine))^[4])
      (some (inputScanCfg .scan {state with heldInput := none}
        (inputScanStacks (symbol :: tail) seen base))) =
    some (inputScanCfg .scan {state with heldInput := none}
      (inputScanStacks tail (seen ++ [symbol]) base)) := by
  have hst := inputScanStepStacks_eq symbol tail seen base
  rw [← hst]
  cases symbol <;>
    simp [inputScanMachine, inputScanCfg, inputScanProgram,
      liftCoreProgram, Turing.TM2.step, Turing.TM2.stepAux,
      inputScanStepStacks, inputScanStacks, sparseOfInputSymbol, inputSeparatorCount,
      List.reverse_append, Function.update_of_ne, List.head?, List.tail,
      Option.isNone,
      show decide (some Symbol.separator = some Symbol.separator) = true by decide,
      show decide (some Symbol.zero = some Symbol.separator) = false by decide,
      show decide (some Symbol.one = some Symbol.separator) = false by decide,
      show decide (some Symbol.separator = some Symbol.one) = false by decide,
      show decide (some Symbol.zero = some Symbol.one) = false by decide,
      show decide (some Symbol.one = some Symbol.one) = true by decide,
      show decide (some Symbol.zero = some Symbol.zero) = true by decide,
      show decide (some Symbol.one = some Symbol.zero) = false by decide]

theorem input_scan_run {N : Nat} (input seen : List Symbol)
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun x => x.bind (Turing.TM2.step inputScanMachine))^[
        4 * input.length])
      (some (inputScanCfg .scan {state with heldInput := none}
        (inputScanStacks input seen base))) =
    some (inputScanCfg .scan {state with heldInput := none}
      (inputScanStacks [] (seen ++ input) base)) := by
  induction input generalizing seen with
  | nil => simp
  | cons symbol tail ih =>
      rw [List.length_cons, show 4 * (tail.length + 1) = 4 * tail.length + 4 by omega,
        Function.iterate_add_apply]
      rw [input_scan_symbol_run]
      simpa [List.append_assoc] using ih (seen ++ [symbol])

theorem input_scan_finish {N : Nat} (seen : List Symbol)
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun x => x.bind (Turing.TM2.step inputScanMachine))^[2])
      (some (inputScanCfg .scan {state with heldInput := none}
        (inputScanStacks [] seen base))) =
    some (inputScanCfg .done {state with heldInput := none}
      (inputScanStacks [] seen base)) := by
  simp [inputScanMachine, inputScanCfg, inputScanProgram, liftCoreProgram,
    Turing.TM2.step, Turing.TM2.stepAux, List.head?, List.tail, Option.isNone]

theorem input_scan_all {N : Nat} (input : List Symbol)
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun x => x.bind (Turing.TM2.step inputScanMachine))^[
        4 * input.length + 2])
      (some (inputScanCfg .scan {state with heldInput := none}
        (inputScanStacks input [] base))) =
    some (inputScanCfg .done {state with heldInput := none}
      (inputScanStacks [] input base)) := by
  exact chain_iterations _ (input_scan_run input [] state base)
    (input_scan_finish input state base)

end

end Lax51Proofs.RamToTM
end

-- Module 389/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMUnaryMultiplyMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive UnaryMulStack | source | multiplier | destination | backup
  deriving DecidableEq, Fintype, Inhabited

inductive UnaryMulLabel | outer | copy | restore | done
  deriving DecidableEq, Fintype, Inhabited

def unaryMulProgram : UnaryMulLabel →
    TM2.Stmt (fun _ : UnaryMulStack => SparseSymbol)
      UnaryMulLabel SymbolMoveControl
  | .outer =>
      .pop .source (fun _ a => ⟨a⟩) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .done)
        (.load (fun _ => default) <| .goto fun _ => .copy)
  | .copy =>
      .pop .multiplier (fun _ a => ⟨a⟩) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .restore)
        (.push .destination (fun s => s.held.getD default) <|
          .push .backup (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .copy)
  | .restore =>
      .pop .backup (fun _ a => ⟨a⟩) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .outer)
        (.push .multiplier (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .restore)
  | .done => .halt

def unaryMulStacks (source multiplier destination backup : List SparseSymbol) :
    UnaryMulStack → List SparseSymbol
  | .source => source
  | .multiplier => multiplier
  | .destination => destination
  | .backup => backup

def unaryMulCfg (label : UnaryMulLabel)
    (source multiplier destination backup : List SparseSymbol) :
    TM2.Cfg (fun _ : UnaryMulStack => SparseSymbol)
      UnaryMulLabel SymbolMoveControl :=
  ⟨some label, default, unaryMulStacks source multiplier destination backup⟩

@[simp] theorem unaryMul_outer_cons (a : SparseSymbol) (as bs out : List SparseSymbol) :
    TM2.step unaryMulProgram (unaryMulCfg .outer (a :: as) bs out []) =
      some (unaryMulCfg .copy as bs out []) := by
  simp [unaryMulProgram, unaryMulCfg, unaryMulStacks, TM2.step]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem unaryMul_outer_nil (bs out : List SparseSymbol) :
    TM2.step unaryMulProgram (unaryMulCfg .outer [] bs out []) =
      some (unaryMulCfg .done [] bs out []) := by
  simp [unaryMulProgram, unaryMulCfg, unaryMulStacks, TM2.step]

@[simp] theorem unaryMul_copy_cons (a : SparseSymbol) (as bs out backup : List SparseSymbol) :
    TM2.step unaryMulProgram (unaryMulCfg .copy as (a :: bs) out backup) =
      some (unaryMulCfg .copy as bs (a :: out) (a :: backup)) := by
  simp [unaryMulProgram, unaryMulCfg, unaryMulStacks, TM2.step, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem unaryMul_copy_nil (as out backup : List SparseSymbol) :
    TM2.step unaryMulProgram (unaryMulCfg .copy as [] out backup) =
      some (unaryMulCfg .restore as [] out backup) := by
  simp [unaryMulProgram, unaryMulCfg, unaryMulStacks, TM2.step]

@[simp] theorem unaryMul_restore_cons (a : SparseSymbol)
    (as bs out backup : List SparseSymbol) :
    TM2.step unaryMulProgram (unaryMulCfg .restore as bs out (a :: backup)) =
      some (unaryMulCfg .restore as (a :: bs) out backup) := by
  simp [unaryMulProgram, unaryMulCfg, unaryMulStacks, TM2.step, Function.update]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem unaryMul_restore_nil (as bs out : List SparseSymbol) :
    TM2.step unaryMulProgram (unaryMulCfg .restore as bs out []) =
      some (unaryMulCfg .outer as bs out []) := by
  simp [unaryMulProgram, unaryMulCfg, unaryMulStacks, TM2.step]

theorem unaryMul_copy_iterate (as bs out backup : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryMulProgram))^[bs.length])
      (some (unaryMulCfg .copy as bs out backup)) =
    some (unaryMulCfg .copy as [] (bs.reverse ++ out)
      (bs.reverse ++ backup)) := by
  induction bs generalizing out backup with
  | nil => rfl
  | cons a bs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, unaryMul_copy_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem unaryMul_restore_iterate (as bs out backup : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryMulProgram))^[backup.length])
      (some (unaryMulCfg .restore as bs out backup)) =
    some (unaryMulCfg .restore as (backup.reverse ++ bs) out []) := by
  induction backup generalizing bs with
  | nil => rfl
  | cons a backup ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [Option.bind_some, unaryMul_restore_cons]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

theorem unaryMul_copy_restore (as bs out : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryMulProgram))^[2 * bs.length + 2])
      (some (unaryMulCfg .copy as bs out [])) =
    some (unaryMulCfg .outer as bs (bs.reverse ++ out) []) := by
  have h₀ := unaryMul_copy_iterate as bs out []
  simp only [List.append_nil] at h₀
  have h₁ : ((fun o => o.bind (TM2.step unaryMulProgram))^[1])
      (some (unaryMulCfg .copy as [] (bs.reverse ++ out) bs.reverse)) =
      some (unaryMulCfg .restore as [] (bs.reverse ++ out) bs.reverse) := by
    simpa using unaryMul_copy_nil as (bs.reverse ++ out) bs.reverse
  have h₂ := unaryMul_restore_iterate as [] (bs.reverse ++ out) bs.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  have h₃ : ((fun o => o.bind (TM2.step unaryMulProgram))^[1])
      (some (unaryMulCfg .restore as bs (bs.reverse ++ out) [])) =
      some (unaryMulCfg .outer as bs (bs.reverse ++ out) []) := by
    simpa using unaryMul_restore_nil as bs (bs.reverse ++ out)
  have h := chain_iterations _ (chain_iterations _
    (chain_iterations _ h₀ h₁) h₂) h₃
  have ht : 2 * bs.length + 2 = bs.length + 1 + bs.length + 1 := by omega
  rw [ht]
  exact h

def unaryMarkers (n : Nat) : List SparseSymbol :=
  List.replicate n .wordEnd

theorem unaryMul_one_round (a b : Nat) (out : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryMulProgram))^[2 * b + 3])
      (some (unaryMulCfg .outer
        (.wordEnd :: unaryMarkers a) (unaryMarkers b) out [])) =
    some (unaryMulCfg .outer (unaryMarkers a) (unaryMarkers b)
      (unaryMarkers b ++ out) []) := by
  have houter : ((fun o => o.bind (TM2.step unaryMulProgram))^[1])
      (some (unaryMulCfg .outer (.wordEnd :: unaryMarkers a)
        (unaryMarkers b) out [])) =
      some (unaryMulCfg .copy (unaryMarkers a) (unaryMarkers b) out []) := by
    simpa using unaryMul_outer_cons .wordEnd (unaryMarkers a)
      (unaryMarkers b) out
  have hcopy := unaryMul_copy_restore (unaryMarkers a) (unaryMarkers b) out
  have h := chain_iterations _ houter hcopy
  rw [show 2 * b + 3 = 1 + (2 * b + 2) by omega]
  simpa [unaryMarkers, List.reverse_replicate] using h

theorem unaryMul_iterate (a b : Nat) (out : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryMulProgram))^[a * (2 * b + 3)])
      (some (unaryMulCfg .outer (unaryMarkers a) (unaryMarkers b) out [])) =
    some (unaryMulCfg .outer [] (unaryMarkers b)
      (unaryMarkers (a * b) ++ out) []) := by
  induction a generalizing out with
  | zero => simp [unaryMarkers]
  | succ a ih =>
      have hs : unaryMarkers (a + 1) = .wordEnd :: unaryMarkers a := by
        rw [show a + 1 = Nat.succ a by omega]
        rfl
      rw [hs]
      have hround := unaryMul_one_round a b out
      have hrest := ih (unaryMarkers b ++ out)
      have h := chain_iterations _ hround hrest
      have hcost : (a + 1) * (2 * b + 3) =
          (2 * b + 3) + a * (2 * b + 3) := by ring
      rw [hcost]
      have hout : unaryMarkers (a * b) ++ (unaryMarkers b ++ out) =
          unaryMarkers ((a + 1) * b) ++ out := by
        have hp : (a + 1) * b = a * b + b := by ring
        rw [hp]
        simp only [unaryMarkers, List.replicate_add, List.append_assoc]
      rw [← hout]
      exact h

theorem unaryMul_correct (a b : Nat) :
    ((fun o => o.bind (TM2.step unaryMulProgram))^[a * (2 * b + 3) + 1])
      (some (unaryMulCfg .outer (unaryMarkers a) (unaryMarkers b) [] [])) =
    some (unaryMulCfg .done [] (unaryMarkers b)
      (unaryMarkers (a * b)) []) := by
  have hrun := unaryMul_iterate a b []
  have hdone : ((fun o => o.bind (TM2.step unaryMulProgram))^[1])
      (some (unaryMulCfg .outer [] (unaryMarkers b)
        (unaryMarkers (a * b) ++ []) [])) =
      some (unaryMulCfg .done [] (unaryMarkers b)
        (unaryMarkers (a * b) ++ []) []) := by
    simpa using unaryMul_outer_nil (unaryMarkers b)
      (unaryMarkers (a * b) ++ [])
  simpa using chain_iterations _ hrun hdone

def unaryMulCoreRenaming : StackRenaming UnaryMulStack CoreStack where
  encode
    | .source => .work3
    | .multiplier => .work1
    | .destination => .work4
    | .backup => .work5
  decode
    | .work3 => some .source
    | .work1 => some .multiplier
    | .work4 => some .destination
    | .work5 => some .backup
    | _ => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k <;> cases k' <;> simp_all

end Lax51Proofs.RamToTM
end

-- Module 390/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMUnaryPowerMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive UnaryPowerLabel : Nat → Type
  | done : UnaryPowerLabel 0
  | mul {d : Nat} (label : UnaryMulLabel) : UnaryPowerLabel (d + 1)
  | move {d : Nat} : UnaryPowerLabel (d + 1)
  | next {d : Nat} (label : UnaryPowerLabel d) : UnaryPowerLabel (d + 1)

deriving instance DecidableEq for UnaryPowerLabel

def unaryPowerLabelSuccEquiv (d : Nat) :
    UnaryPowerLabel (d + 1) ≃ Option (UnaryMulLabel ⊕ UnaryPowerLabel d) where
  toFun
    | .mul l => some (.inl l)
    | .move => none
    | .next l => some (.inr l)
  invFun
    | some (.inl l) => .mul l
    | none => .move
    | some (.inr l) => .next l
  left_inv := by intro l; cases l <;> rfl
  right_inv := by
    intro l
    cases l with
    | none => rfl
    | some l => cases l <;> rfl

instance unaryPowerLabelFintype : (d : Nat) → Fintype (UnaryPowerLabel d)
  | 0 => Fintype.ofEquiv Unit
      { toFun := fun _ => .done
        invFun := fun _ => ()
        left_inv := by intro x; cases x; rfl
        right_inv := by intro x; cases x; rfl }
  | d + 1 => by
      letI := unaryPowerLabelFintype d
      exact Fintype.ofEquiv (Option (UnaryMulLabel ⊕ UnaryPowerLabel d))
        (unaryPowerLabelSuccEquiv d).symm

def unaryPowerStart : (d : Nat) → UnaryPowerLabel d
  | 0 => .done
  | _ + 1 => .mul .outer

def unaryPowerFinish : (d : Nat) → UnaryPowerLabel d
  | 0 => .done
  | d + 1 => .next (unaryPowerFinish d)

def unaryPowerProgram : (d : Nat) → UnaryPowerLabel d →
    TM2.Stmt (fun _ : UnaryMulStack => SparseSymbol)
      (UnaryPowerLabel d) SymbolMoveControl
  | 0, .done => .halt
  | d + 1, .mul .done => .goto fun _ => .move
  | d + 1, .mul label => mapLabelStmt .mul (unaryMulProgram label)
  | d + 1, .move =>
      .pop .destination (fun _ a => ⟨a⟩) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .next (unaryPowerStart d))
        (.push .source (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .move)
  | d + 1, .next label => mapLabelStmt .next (unaryPowerProgram d label)

def unaryPowerCfg {d : Nat} (label : UnaryPowerLabel d)
    (source multiplier destination backup : List SparseSymbol) :
    TM2.Cfg (fun _ : UnaryMulStack => SparseSymbol)
      (UnaryPowerLabel d) SymbolMoveControl :=
  ⟨some label, default, unaryMulStacks source multiplier destination backup⟩

def unaryPowerCost (a b : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 =>
      a * (2 * b + 3) + 2 + a * b + 1 + unaryPowerCost (a * b) b d

theorem unaryPower_mul_phase {d a b : Nat} :
    ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[
        a * (2 * b + 3) + 2])
      (some (unaryPowerCfg (.mul .outer)
        (unaryMarkers a) (unaryMarkers b) [] [])) =
    some (unaryPowerCfg (.move : UnaryPowerLabel (d + 1)) []
      (unaryMarkers b) (unaryMarkers (a * b)) []) := by
  have h := unaryMul_correct a b
  have hm :
      ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[
          a * (2 * b + 3) + 1])
        (some (unaryPowerCfg (.mul .outer)
          (unaryMarkers a) (unaryMarkers b) [] [])) =
      some (unaryPowerCfg (.mul .done)
        [] (unaryMarkers b) (unaryMarkers (a * b)) []) := by
    have hembed := iterate_mapLabelProgram_until_exit unaryMulProgram
      (unaryPowerProgram (d + 1)) UnaryPowerLabel.mul
      (fun l hl => by
        cases l with
        | done => exact (hl rfl).elim
        | outer | copy | restore => rfl) h
      (by simp [unaryMulCfg])
    simpa [mapLabelCfg, unaryMulCfg, unaryPowerCfg] using hembed
  have hnext :
      ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[1])
        (some (unaryPowerCfg (.mul .done) [] (unaryMarkers b)
          (unaryMarkers (a * b)) [])) =
      some (unaryPowerCfg (.move : UnaryPowerLabel (d + 1)) []
        (unaryMarkers b) (unaryMarkers (a * b)) []) := by
    simp [unaryPowerProgram, unaryPowerCfg, TM2.step]
  simpa using chain_iterations _ hm hnext

theorem unaryPower_move_phase_aux {d a b : Nat} (acc : List SparseSymbol) :
    ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[a + 1])
      (some (unaryPowerCfg (.move : UnaryPowerLabel (d + 1)) acc
        (unaryMarkers b) (unaryMarkers a) [])) =
    some (unaryPowerCfg (.next (unaryPowerStart d))
      (unaryMarkers a ++ acc) (unaryMarkers b) [] []) := by
  induction a generalizing acc with
  | zero =>
      simp [unaryMarkers, unaryPowerProgram, unaryPowerCfg, unaryMulStacks,
        TM2.step]
  | succ a ih =>
      have hs : unaryMarkers (a + 1) = .wordEnd :: unaryMarkers a := by
        rw [show a + 1 = Nat.succ a by omega]
        rfl
      rw [hs]
      have hstep :
          ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[1])
            (some (unaryPowerCfg (.move : UnaryPowerLabel (d + 1)) acc
              (unaryMarkers b) (.wordEnd :: unaryMarkers a) [])) =
          some (unaryPowerCfg (.move : UnaryPowerLabel (d + 1))
            (.wordEnd :: acc) (unaryMarkers b) (unaryMarkers a) []) := by
        simp [unaryPowerProgram, unaryPowerCfg, unaryMulStacks, TM2.step,
          Function.update]
        all_goals (congr 2 <;> funext k <;> cases k <;> rfl)
      have hrest := ih (.wordEnd :: acc)
      have h := chain_iterations _ hstep hrest
      rw [show a + 1 + 1 = 1 + (a + 1) by omega]
      have hout : unaryMarkers a ++ (.wordEnd :: acc) =
          .wordEnd :: (unaryMarkers a ++ acc) := by
        change List.replicate a .wordEnd ++
            (List.replicate 1 .wordEnd ++ acc) =
          List.replicate 1 .wordEnd ++
            (List.replicate a .wordEnd ++ acc)
        rw [← List.append_assoc, ← List.replicate_add,
          ← List.append_assoc, ← List.replicate_add, Nat.add_comm a 1]
      simpa only [List.cons_append, hout] using h

theorem unaryPower_move_phase {d a b : Nat} :
    ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[a + 1])
      (some (unaryPowerCfg (.move : UnaryPowerLabel (d + 1)) []
        (unaryMarkers b) (unaryMarkers a) [])) =
    some (unaryPowerCfg (.next (unaryPowerStart d))
      (unaryMarkers a) (unaryMarkers b) [] []) := by
  simpa using unaryPower_move_phase_aux (d := d) (a := a) (b := b) []

theorem unaryPower_correct (d a b : Nat) :
    ((fun o => o.bind (TM2.step (unaryPowerProgram d)))^[
        unaryPowerCost a b d])
      (some (unaryPowerCfg (unaryPowerStart d)
        (unaryMarkers a) (unaryMarkers b) [] [])) =
    some (unaryPowerCfg (unaryPowerFinish d)
      (unaryMarkers (a * b ^ d)) (unaryMarkers b) [] []) := by
  induction d generalizing a with
  | zero => simp [unaryPowerCost, unaryPowerStart, unaryPowerFinish]
  | succ d ih =>
      rw [unaryPowerCost]
      have hmul := unaryPower_mul_phase (d := d) (a := a) (b := b)
      have hmove := unaryPower_move_phase (d := d) (a := a * b) (b := b)
      have htail := ih (a * b)
      have htail' :
          ((fun o => o.bind (TM2.step (unaryPowerProgram (d + 1))))^[
              unaryPowerCost (a * b) b d])
            (some (unaryPowerCfg (.next (unaryPowerStart d))
              (unaryMarkers (a * b)) (unaryMarkers b) [] [])) =
          some (unaryPowerCfg (.next (unaryPowerFinish d))
            (unaryMarkers ((a * b) * b ^ d)) (unaryMarkers b) [] []) := by
        have hembed := iterate_mapLabelProgram (unaryPowerProgram d)
          (unaryPowerProgram (d + 1)) UnaryPowerLabel.next
          (fun l => by simp [unaryPowerProgram])
          (unaryPowerCost (a * b) b d)
          (unaryPowerCfg (unaryPowerStart d) (unaryMarkers (a * b))
            (unaryMarkers b) [] [])
        rw [htail] at hembed
        simpa [mapLabelCfg, unaryPowerCfg] using hembed
      have h := chain_iterations _ (chain_iterations _ hmul hmove) htail'
      have hp : a * (b * b ^ d) = a * (b ^ d * b) := by ring
      rw [pow_succ]
      rw [← hp]
      simpa [unaryPowerStart, unaryPowerFinish, mul_assoc,
        Nat.add_assoc] using h

theorem unaryPowerProgram_finish_halt (d : Nat) :
    unaryPowerProgram d (unaryPowerFinish d) = .halt := by
  induction d with
  | zero => rfl
  | succ d ih => rw [unaryPowerFinish, unaryPowerProgram, ih]; rfl

noncomputable def unaryPowerCostPolynomial
    (accumulator multiplier : Polynomial Nat) : Nat → Polynomial Nat
  | 0 => 0
  | d + 1 =>
      accumulator * (2 * multiplier + 3) + 2 + accumulator * multiplier + 1 +
        unaryPowerCostPolynomial (accumulator * multiplier) multiplier d

@[simp] theorem unaryPowerCostPolynomial_eval
    (accumulator multiplier : Polynomial Nat) (d n : Nat) :
    (unaryPowerCostPolynomial accumulator multiplier d).eval n =
      unaryPowerCost (accumulator.eval n) (multiplier.eval n) d := by
  induction d generalizing accumulator with
  | zero => simp [unaryPowerCostPolynomial, unaryPowerCost]
  | succ d ih =>
      simp [unaryPowerCostPolynomial, unaryPowerCost, ih]

/-- Exact running-time polynomial for evaluation of the simple majorant
`C * (n + 1)^d`. -/
noncomputable def simpleMajorantEvalCostPolynomial
    (p : Polynomial Nat) : Polynomial Nat :=
  unaryPowerCostPolynomial (Polynomial.C (polyCoeffSum p))
    (Polynomial.X + 1) p.natDegree

@[simp] theorem simpleMajorantEvalCostPolynomial_eval
    (p : Polynomial Nat) (n : Nat) :
    (simpleMajorantEvalCostPolynomial p).eval n =
      unaryPowerCost (polyCoeffSum p) (n + 1) p.natDegree := by
  simp [simpleMajorantEvalCostPolynomial]

theorem unaryPower_simpleMajorant_correct (p : Polynomial Nat) (n : Nat) :
    ((fun o => o.bind (TM2.step (unaryPowerProgram p.natDegree)))^[
        (simpleMajorantEvalCostPolynomial p).eval n])
      (some (unaryPowerCfg (unaryPowerStart p.natDegree)
        (unaryMarkers (polyCoeffSum p)) (unaryMarkers (n + 1)) [] [])) =
    some (unaryPowerCfg (unaryPowerFinish p.natDegree)
      (unaryMarkers ((polynomialSimpleMajorant p).eval n))
      (unaryMarkers (n + 1)) [] []) := by
  simpa [polynomialSimpleMajorant_eval] using
    unaryPower_correct p.natDegree (polyCoeffSum p) (n + 1)

theorem unaryPower_core_simpleMajorant_correct {N : Nat} {R : Type}
    (p : Polynomial Nat) (n : Nat) (returnLabel : R)
    (right : R → TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (Sum (UnaryPowerLabel p.natDegree) R) (FullInterpreterState N))
    (ambientState : FullInterpreterState N)
    (ambientStacks : CoreStack → List SparseSymbol) :
    ((fun o => o.bind (TM2.step (lensSpliceProgram unaryMulCoreRenaming
      FullInterpreterState.moveLens (unaryPowerProgram p.natDegree)
      (unaryPowerFinish p.natDegree) returnLabel right)))^[
        (simpleMajorantEvalCostPolynomial p).eval n + 1])
      (some (lensRenamedCfg unaryMulCoreRenaming
        FullInterpreterState.moveLens
        (unaryPowerCfg (unaryPowerStart p.natDegree)
          (unaryMarkers (polyCoeffSum p)) (unaryMarkers (n + 1)) [] [])
        ambientState ambientStacks)) =
    some (lensReturnCfg unaryMulCoreRenaming FullInterpreterState.moveLens
      returnLabel
      (unaryPowerCfg (unaryPowerFinish p.natDegree)
        (unaryMarkers ((polynomialSimpleMajorant p).eval n))
        (unaryMarkers (n + 1)) [] [])
      ambientState ambientStacks) := by
  apply transport_lensHaltingMacro_and_return unaryMulCoreRenaming
    FullInterpreterState.moveLens (unaryPowerProgram p.natDegree)
    (unaryPowerFinish p.natDegree) (unaryPowerProgram_finish_halt _) returnLabel right
    (unaryPower_simpleMajorant_correct p n) rfl ambientState ambientStacks

end Lax51Proofs.RamToTM
end

-- Module 391/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMInputWidthAdapter20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Polynomial
open Lax51.BinaryWordEncoding Lax51.RamPolytime

noncomputable section

def unaryPowerWrapperRenaming : StackRenaming UnaryMulStack WrapperStack where
  encode k := .core (unaryMulCoreRenaming.encode k)
  decode
    | .core k => unaryMulCoreRenaming.decode k
    | _ => none
  decode_encode := unaryMulCoreRenaming.decode_encode
  encode_decode := by
    intro k' k h
    cases k' with
    | input => simp at h
    | output => simp at h
    | core k' =>
        simp only at h ⊢
        exact congrArg WrapperStack.core (unaryMulCoreRenaming.encode_decode h)

def unaryPowerWrapperLens {N : Nat} :
    StateLens SymbolMoveControl (WrapperState N) :=
  StateLens.comp FullInterpreterState.moveLens WrapperState.coreLens

def pushUnaryMarkers {N : Nat} {L : Type} (stack : CoreStack) : Nat →
    TM2.Stmt WrapperAlphabet L (WrapperState N) →
      TM2.Stmt WrapperAlphabet L (WrapperState N)
  | 0, q => q
  | n + 1, q => .push (.core stack) (fun _ => .wordEnd)
      (pushUnaryMarkers stack n q)

theorem stepAux_pushUnaryMarkers_work3 {N : Nat} {L : Type}
    (n : Nat) (q : TM2.Stmt WrapperAlphabet L (WrapperState N))
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.stepAux (pushUnaryMarkers .work3 n q) state tapes =
      TM2.stepAux q state (Function.update tapes (.core .work3)
        (List.replicate n SparseSymbol.wordEnd ++
          (show List SparseSymbol from tapes (.core .work3)))) := by
  induction n generalizing tapes with
  | zero => simp [pushUnaryMarkers, update_same_value]
  | succ n ih =>
      simp only [pushUnaryMarkers, TM2.stepAux]
      rw [ih]
      simp only [Function.update_self]
      have hlist : List.replicate n SparseSymbol.wordEnd ++
          (SparseSymbol.wordEnd ::
            (show List SparseSymbol from tapes (.core .work3))) =
          List.replicate (n + 1) SparseSymbol.wordEnd ++
            (show List SparseSymbol from tapes (.core .work3)) := by
        change List.replicate n SparseSymbol.wordEnd ++
            (List.replicate 1 SparseSymbol.wordEnd ++
              (show List SparseSymbol from tapes (.core .work3))) = _
        rw [← List.append_assoc, ← List.replicate_add]
      have heq :
          Function.update
              (Function.update tapes (.core .work3)
                (.wordEnd :: tapes (.core .work3)))
              (.core .work3)
              (List.replicate n .wordEnd ++
                (.wordEnd :: tapes (.core .work3))) =
            Function.update tapes (.core .work3)
              (List.replicate (n + 1) .wordEnd ++ tapes (.core .work3)) := by
        funext k
        cases k with
        | input | output => simp [Function.update]
        | core k =>
            cases k <;> simp [Function.update]
            exact hlist
      exact congrArg (TM2.stepAux q state) heq

inductive WidthBoundaryLabel | addOne | ready
  deriving DecidableEq, Fintype, Inhabited

abbrev InputWidthLabel (p : Polynomial Nat) :=
  Sum InputScanLabel (Sum (UnaryPowerLabel p.natDegree) WidthBoundaryLabel)

def widthBoundaryCoreProgram {N : Nat} {d : Nat} : WidthBoundaryLabel →
    TM2.Stmt (fun _ : CoreStack => SparseSymbol)
      (Sum (UnaryPowerLabel d) WidthBoundaryLabel) (FullInterpreterState N)
  | .addOne =>
      .push .work3 (fun _ => .wordEnd) <|
      .goto fun _ => .inr .ready
  | .ready => .halt

def widthPowerCoreSpliceProgram {N : Nat} (p : Polynomial Nat) :=
  lensSpliceProgram unaryMulCoreRenaming FullInterpreterState.moveLens
    (unaryPowerProgram p.natDegree) (unaryPowerFinish p.natDegree)
    WidthBoundaryLabel.addOne (widthBoundaryCoreProgram (N := N))

def embedLiftedWidthPowerLabel {p : Polynomial Nat} :
    Sum (Sum (UnaryPowerLabel p.natDegree) WidthBoundaryLabel) Empty →
      InputWidthLabel p
  | .inl (.inl label) => .inr (.inl label)
  | .inl (.inr label) => .inr (.inr label)
  | .inr impossible => nomatch impossible

def inputWidthProgram {N : Nat} (p : Polynomial Nat) :
    InputWidthLabel p → TM2.Stmt WrapperAlphabet (InputWidthLabel p) (WrapperState N)
  | .inl .done =>
      .load (fun s => unaryPowerWrapperLens.put s default) <|
      .push (.core .work1) (fun _ => .wordEnd) <|
      pushUnaryMarkers .work3 (polyCoeffSum p) <|
      .goto fun _ => .inr (.inl (unaryPowerStart p.natDegree))
  | .inl label =>
      mapLabelStmt
        (fun label : Sum Empty InputScanLabel => match label with
          | Sum.inl impossible => nomatch impossible
          | Sum.inr next => Sum.inl next)
        (inputScanProgram (N := N) (L := Empty) label)
  | .inr label =>
      mapLabelStmt (embedLiftedWidthPowerLabel (p := p)) <|
        liftCoreStmt (N := N) (X := Empty) (widthPowerCoreSpliceProgram p label)

def inputWidthCfg {N : Nat} {p : Polynomial Nat} (label : InputWidthLabel p)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.Cfg WrapperAlphabet (InputWidthLabel p) (WrapperState N) :=
  ⟨some label, state, tapes⟩

theorem inputWidth_scan_bridge {N : Nat} (p : Polynomial Nat)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.step (inputWidthProgram p)
      (inputWidthCfg (.inl .done) state tapes) =
    some (inputWidthCfg (.inr (.inl (unaryPowerStart p.natDegree)))
      (unaryPowerWrapperLens.put state default)
      (Function.update
        (Function.update tapes (.core .work1)
          (.wordEnd :: tapes (.core .work1)))
        (.core .work3)
          (unaryMarkers (polyCoeffSum p) ++
            (show List SparseSymbol from tapes (.core .work3))))) := by
  simp only [inputWidthCfg, TM2.step, inputWidthProgram, TM2.stepAux]
  rw [stepAux_pushUnaryMarkers_work3]
  simp [unaryMarkers]

theorem inputWidth_power_run {N : Nat} (p : Polynomial Nat) (n : Nat)
    (ambientState : WrapperState N)
    (ambientStacks : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step (inputWidthProgram p)))^[
        (simpleMajorantEvalCostPolynomial p).eval n + 1])
      (some (mapLabelCfg (embedLiftedWidthPowerLabel (p := p))
        (liftCoreCfg (X := Empty)
          (lensRenamedCfg unaryMulCoreRenaming FullInterpreterState.moveLens
            (unaryPowerCfg (unaryPowerStart p.natDegree)
              (unaryMarkers (polyCoeffSum p)) (unaryMarkers (n + 1)) [] [])
            ambientState.core (fun k => ambientStacks (.core k)))
          ambientState (ambientStacks .input) (ambientStacks .output)))) =
    some (mapLabelCfg (embedLiftedWidthPowerLabel (p := p))
      (liftCoreCfg (X := Empty)
        (lensReturnCfg unaryMulCoreRenaming FullInterpreterState.moveLens
          WidthBoundaryLabel.addOne
          (unaryPowerCfg (unaryPowerFinish p.natDegree)
            (unaryMarkers ((polynomialSimpleMajorant p).eval n))
            (unaryMarkers (n + 1)) [] [])
          ambientState.core (fun k => ambientStacks (.core k)))
        ambientState (ambientStacks .input) (ambientStacks .output))) := by
  have hcore := unaryPower_core_simpleMajorant_correct (N := N) p n
    WidthBoundaryLabel.addOne (widthBoundaryCoreProgram (N := N))
    ambientState.core (fun k => ambientStacks (.core k))
  have hlift := iterate_liftCoreProgram
    (widthPowerCoreSpliceProgram (N := N) p)
    (fun impossible : Empty => nomatch impossible) _ _ ambientState
    (ambientStacks .input) (ambientStacks .output) hcore
  have hembed := iterate_mapLabelProgram
    (liftCoreProgram (widthPowerCoreSpliceProgram (N := N) p)
      (fun impossible : Empty => nomatch impossible))
    (inputWidthProgram p) (embedLiftedWidthPowerLabel (p := p))
    (fun label => by cases label with
      | inl label => cases label <;> rfl
      | inr impossible => nomatch impossible)
    ((simpleMajorantEvalCostPolynomial p).eval n + 1)
    (liftCoreCfg (X := Empty)
      (lensRenamedCfg unaryMulCoreRenaming FullInterpreterState.moveLens
        (unaryPowerCfg (unaryPowerStart p.natDegree)
          (unaryMarkers (polyCoeffSum p)) (unaryMarkers (n + 1)) [] [])
        ambientState.core (fun k => ambientStacks (.core k)))
      ambientState (ambientStacks .input) (ambientStacks .output))
  rw [hlift] at hembed
  exact hembed

def inputWidthInitialStacks (input : List Symbol) :
    (k : WrapperStack) → List (WrapperAlphabet k)
  | .input => input
  | .output => []
  | .core _ => []

def inputWidthScannedStacks (input : List Symbol) :
    (k : WrapperStack) → List (WrapperAlphabet k)
  | .input => []
  | .output => []
  | .core .work0 => input.reverse.map sparseOfInputSymbol
  | .core .work1 => List.replicate input.length .wordEnd
  | .core .work2 => List.replicate (inputSeparatorCount input) .wordEnd
  | .core _ => []

theorem inputScanStacks_initial (input : List Symbol) :
    inputScanStacks input [] (inputWidthInitialStacks input) =
      inputWidthInitialStacks input := by
  funext k
  cases k with
  | input => simp [inputScanStacks, inputWidthInitialStacks]
  | output => simp [inputScanStacks, inputWidthInitialStacks]
  | core k => cases k <;> simp [inputScanStacks, inputWidthInitialStacks]
    <;> rfl

theorem inputScanStacks_scanned (input : List Symbol) :
    inputScanStacks [] input (inputWidthInitialStacks input) =
      inputWidthScannedStacks input := by
  have hzero : inputSeparatorCount [] = 0 := rfl
  funext k
  cases k with
  | input => simp [inputScanStacks, inputWidthInitialStacks,
      inputWidthScannedStacks]
  | output => simp [inputScanStacks, inputWidthInitialStacks,
      inputWidthScannedStacks]
  | core k => cases k <;> simp [inputScanStacks, inputWidthInitialStacks,
      inputWidthScannedStacks, hzero]
    <;> rfl

theorem inputWidth_scan_bridge_powerStart {N : Nat} (p : Polynomial Nat)
    (input : List Symbol) (n : Nat) (hlen : input.length = n)
    (state : WrapperState N) :
    TM2.step (inputWidthProgram p)
      (inputWidthCfg (.inl .done) state (inputWidthScannedStacks input)) =
    some (mapLabelCfg (embedLiftedWidthPowerLabel (p := p))
      (liftCoreCfg (X := Empty)
        (lensRenamedCfg unaryMulCoreRenaming FullInterpreterState.moveLens
          (unaryPowerCfg (unaryPowerStart p.natDegree)
            (unaryMarkers (polyCoeffSum p)) (unaryMarkers (n + 1)) [] [])
          state.core (fun k => inputWidthScannedStacks input (.core k)))
        state (inputWidthScannedStacks input .input)
          (inputWidthScannedStacks input .output))) := by
  have h := inputWidth_scan_bridge (N := N) p state
    (inputWidthScannedStacks input)
  convert h using 1 <;>
    simp [inputWidthCfg, mapLabelCfg, liftCoreCfg, lensRenamedCfg,
      unaryMulCoreRenaming, unaryMulStacks, unaryPowerWrapperLens,
      unaryPowerCfg, embedLiftedWidthPowerLabel, WrapperState.coreLens,
      StateLens.comp, inputWidthScannedStacks, unaryMarkers, hlen,
      List.replicate_succ]
  funext k
  cases k with
  | input | output => rfl
  | core k =>
      cases k <;> simp [renamedStacks, unaryMulCoreRenaming,
        unaryMulStacks, inputWidthScannedStacks, wrapperCoreStacks,
        Function.update, List.append_nil] <;>
        first | exact rfl | exact (List.append_nil _).symm

def embedInputScanLabel {p : Polynomial Nat} :
    Sum Empty InputScanLabel → InputWidthLabel p
  | .inl impossible => nomatch impossible
  | .inr label => .inl label

theorem inputWidth_scan_run {N : Nat} (p : Polynomial Nat)
    (input : List Symbol) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (inputWidthProgram p)))^[4 * input.length + 2])
      (some (inputWidthCfg (.inl .scan) {state with heldInput := none}
        (inputWidthInitialStacks input))) =
    some (inputWidthCfg (.inl .done) {state with heldInput := none}
      (inputWidthScannedStacks input)) := by
  have hrun := input_scan_all (N := N) input state
    (inputWidthInitialStacks input)
  rw [inputScanStacks_initial, inputScanStacks_scanned] at hrun
  apply iterate_mapLabelProgram_until_exit inputScanMachine
    (inputWidthProgram p) embedInputScanLabel
    (fun label hnonhalt => by
      cases label with
      | inl impossible => nomatch impossible
      | inr label =>
          cases label <;>
            simp [inputScanMachine, liftCoreProgram, inputScanProgram,
              embedInputScanLabel, inputWidthProgram, mapLabelStmt] at hnonhalt ⊢)
    hrun
  rfl

theorem inputWidth_addOne_step {N : Nat} (p : Polynomial Nat)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.step (inputWidthProgram p)
      (inputWidthCfg (.inr (.inr .addOne)) state tapes) =
    some (inputWidthCfg (.inr (.inr .ready)) state
      (Function.update tapes (.core .work3)
        (.wordEnd :: tapes (.core .work3)))) := by
  simp [inputWidthCfg, inputWidthProgram, widthPowerCoreSpliceProgram,
    lensSpliceProgram, widthBoundaryCoreProgram, liftCoreStmt,
    mapLabelStmt, embedLiftedWidthPowerLabel, TM2.step]

def inputWidthPowerFinalCfg {N : Nat} (p : Polynomial Nat) (n : Nat)
    (ambientState : WrapperState N)
    (ambientStacks : (k : WrapperStack) → List (WrapperAlphabet k)) :=
  mapLabelCfg (embedLiftedWidthPowerLabel (p := p)) <|
    liftCoreCfg (X := Empty)
      (lensReturnCfg unaryMulCoreRenaming FullInterpreterState.moveLens
        WidthBoundaryLabel.addOne
        (unaryPowerCfg (unaryPowerFinish p.natDegree)
          (unaryMarkers ((polynomialSimpleMajorant p).eval n))
          (unaryMarkers (n + 1)) [] [])
        ambientState.core (fun k => ambientStacks (.core k)))
      ambientState (ambientStacks .input) (ambientStacks .output)

def inputWidthReadyCfg {N : Nat} (p : Polynomial Nat) (n : Nat)
    (ambientState : WrapperState N)
    (ambientStacks : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.Cfg WrapperAlphabet (InputWidthLabel p) (WrapperState N) :=
  let c := inputWidthPowerFinalCfg p n ambientState ambientStacks
  { c with
    l := some (.inr (.inr .ready))
    stk := Function.update c.stk (.core .work3)
      (.wordEnd :: c.stk (.core .work3)) }

theorem inputWidth_power_addOne {N : Nat} (p : Polynomial Nat) (n : Nat)
    (ambientState : WrapperState N)
    (ambientStacks : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.step (inputWidthProgram p)
      (inputWidthPowerFinalCfg p n ambientState ambientStacks) =
    some (inputWidthReadyCfg p n ambientState ambientStacks) := by
  let c := inputWidthPowerFinalCfg p n ambientState ambientStacks
  have hc : c.l = some (.inr (.inr .addOne)) := by
    simp [c, inputWidthPowerFinalCfg, mapLabelCfg, liftCoreCfg,
      lensReturnCfg, embedLiftedWidthPowerLabel]
  have heq : c = inputWidthCfg (.inr (.inr .addOne)) c.var c.stk := by
    cases hcfg : c with
    | mk l v s =>
        have hl : l = some (.inr (.inr .addOne)) := by
          simpa [hcfg] using hc
        subst l
        rfl
  have hadd := inputWidth_addOne_step p c.var c.stk
  rw [← heq] at hadd
  change TM2.step (inputWidthProgram p) c = some
    { c with
      l := some (.inr (.inr .ready))
      stk := Function.update c.stk (.core .work3)
        (.wordEnd :: c.stk (.core .work3)) }
  exact hadd

theorem inputWidth_complete_run {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (inputWidthProgram p)))^[
        4 * bitSize x + (simpleMajorantEvalCostPolynomial p).eval (bitSize x) + 5])
      (some (inputWidthCfg (.inl .scan) {state with heldInput := none}
        (inputWidthInitialStacks (encode x)))) =
    some (inputWidthReadyCfg p (bitSize x)
      {state with heldInput := none} (inputWidthScannedStacks (encode x))) := by
  have hscan := inputWidth_scan_run (N := N) p (encode x) state
  have hbridge := inputWidth_scan_bridge_powerStart (N := N) p
    (encode x) (bitSize x) (by simp [bitSize]) {state with heldInput := none}
  have hpower := inputWidth_power_run (N := N) p (bitSize x)
    {state with heldInput := none} (inputWidthScannedStacks (encode x))
  have hadd := inputWidth_power_addOne (N := N) p (bitSize x)
    {state with heldInput := none} (inputWidthScannedStacks (encode x))
  have liftStep {a b : TM2.Cfg WrapperAlphabet (InputWidthLabel p)
      (WrapperState N)} (hs : TM2.step (inputWidthProgram p) a = some b) :
      ((fun o => o.bind (TM2.step (inputWidthProgram p)))^[1])
        (some a) = some b := by
    simpa
  have hbridge' := liftStep hbridge
  have hadd' := liftStep hadd
  have hbridgePower := chain_iterations _ hbridge' hpower
  have htail := chain_iterations _ hbridgePower hadd'
  have h := chain_iterations _ hscan htail
  rw [simpleMajorantEvalCostPolynomial_eval] at h
  rw [show (4 * (encode x).length + 2) +
      (1 + (unaryPowerCost (polyCoeffSum p) (bitSize x + 1)
        p.natDegree + 1) + 1) =
      4 * (encode x).length +
        unaryPowerCost (polyCoeffSum p) (bitSize x + 1)
          p.natDegree + 5 by omega] at h
  simpa only [bitSize, simpleMajorantEvalCostPolynomial_eval] using h

@[simp] theorem inputWidthReadyCfg_work0 {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    (inputWidthReadyCfg p (bitSize x) state
      (inputWidthScannedStacks (encode x))).stk (.core .work0) =
      (encode x).reverse.map sparseOfInputSymbol := by
  simp [inputWidthReadyCfg, inputWidthPowerFinalCfg, mapLabelCfg,
    liftCoreCfg, wrapperCoreStacks, lensReturnCfg, lensRenamedCfg,
    renamedStacks, unaryMulCoreRenaming, unaryMulStacks,
    unaryPowerCfg, inputWidthScannedStacks, Function.update] <;> rfl

@[simp] theorem inputWidthReadyCfg_work3 {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    (inputWidthReadyCfg p (bitSize x) state
      (inputWidthScannedStacks (encode x))).stk (.core .work3) =
      unaryMarkers (simulationWordWidth p x) := by
  simp [inputWidthReadyCfg, inputWidthPowerFinalCfg, mapLabelCfg,
    liftCoreCfg, wrapperCoreStacks, lensReturnCfg, lensRenamedCfg,
    renamedStacks, unaryMulCoreRenaming, unaryMulStacks,
    unaryPowerCfg, inputWidthScannedStacks, unaryMarkers,
    simulationWordWidth, List.replicate_succ, Function.update] <;> rfl

end

end Lax51Proofs.RamToTM
end

-- Module 392/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMIncrementWordMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def incrementBits : Bool → List Bool → List Bool
  | _, [] => []
  | carry, bit :: bits =>
      Bool.xor bit carry :: incrementBits (bit && carry) bits

theorem incrementBits_eq_addBits (carry : Bool) (bits : List Bool) :
    incrementBits carry bits =
      addBits bits (List.replicate bits.length false) carry := by
  induction bits generalizing carry with
  | nil => rfl
  | cons bit bits ih =>
      cases bit <;> cases carry <;>
        simp [incrementBits, addBits, fullAdder, ih, List.replicate_succ]

theorem incrementBits_fixedBits (w n : Nat) :
    incrementBits true (fixedBits w n) = fixedBits w (n + 1) := by
  rw [incrementBits_eq_addBits]
  have hz : List.replicate (fixedBits w n).length false = fixedBits w 0 := by
    simp [fixedBits_zero]
  rw [hz, ← fixedBits_add_carry]
  simp

structure IncrementControl where
  carry : Bool := true
  held : Option SparseSymbol := none
  deriving DecidableEq, Fintype

instance : Inhabited IncrementControl := ⟨⟨true, none⟩⟩

inductive IncrementStack | word | temp
  deriving DecidableEq, Fintype, Inhabited

inductive IncrementLabel | scan | restore | done
  deriving DecidableEq, Fintype, Inhabited

def incrementProgram : IncrementLabel →
    TM2.Stmt (fun _ : IncrementStack => SparseSymbol)
      IncrementLabel IncrementControl
  | .scan =>
      .pop .word (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.goto fun _ => .restore) <|
      .push .temp (fun s => .bit
        (Bool.xor (s.held.getD (.bit false)).bitValue s.carry)) <|
      .load (fun s => {s with
        carry := (s.held.getD (.bit false)).bitValue && s.carry,
        held := none}) <|
      .goto fun _ => .scan
  | .restore =>
      .pop .temp (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .done) <|
      .push .word (fun s => s.held.getD default) <|
      .load (fun s => {s with held := none}) <|
      .goto fun _ => .restore
  | .done => .halt

def incrementStacks (word temp : List SparseSymbol) :
    IncrementStack → List SparseSymbol
  | .word => word
  | .temp => temp

def incrementCfg (label : IncrementLabel) (carry : Bool)
    (word temp : List SparseSymbol) :
    TM2.Cfg (fun _ : IncrementStack => SparseSymbol)
      IncrementLabel IncrementControl :=
  ⟨some label, ⟨carry, none⟩, incrementStacks word temp⟩

theorem increment_scan_step (carry bit : Bool) (bits : List Bool)
    (temp : List SparseSymbol) :
    TM2.step incrementProgram
      (incrementCfg .scan carry (.bit bit :: bits.map SparseSymbol.bit) temp) =
    some (incrementCfg .scan (bit && carry) (bits.map SparseSymbol.bit)
      (.bit (Bool.xor bit carry) :: temp)) := by
  simp [incrementProgram, incrementCfg, incrementStacks, TM2.step,
    Function.update]
  funext k
  cases k <;> rfl

theorem increment_scan_from (carry : Bool) (bits : List Bool)
    (temp : List SparseSymbol) :
    ((fun o => o.bind (TM2.step incrementProgram))^[bits.length + 1])
      (some (incrementCfg .scan carry (bits.map SparseSymbol.bit) temp)) =
    some (incrementCfg .restore
      (addCarryOut bits (List.replicate bits.length false) carry) []
      ((incrementBits carry bits).reverse.map SparseSymbol.bit ++ temp)) := by
  induction bits generalizing carry temp with
  | nil => simp [incrementProgram, incrementCfg, incrementStacks, TM2.step,
      incrementBits, addCarryOut]
  | cons bit bits ih =>
      have hs := increment_scan_step carry bit bits temp
      have hs' : ((fun o => o.bind (TM2.step incrementProgram))^[1])
          (some (incrementCfg .scan carry
            (.bit bit :: bits.map SparseSymbol.bit) temp)) =
          some (incrementCfg .scan (bit && carry)
            (bits.map SparseSymbol.bit)
            (.bit (Bool.xor bit carry) :: temp)) := by simpa using hs
      have hr := ih (bit && carry)
        (.bit (Bool.xor bit carry) :: temp)
      have h := chain_iterations _ hs' hr
      rw [List.length_cons,
        show bits.length + 1 + 1 = 1 + (bits.length + 1) by omega]
      cases bit <;> cases carry <;>
        simpa [incrementBits, addCarryOut, fullAdder,
          List.reverse_cons, List.append_assoc, List.replicate_succ] using h

theorem increment_scan (carry : Bool) (bits : List Bool) :
    ((fun o => o.bind (TM2.step incrementProgram))^[bits.length + 1])
      (some (incrementCfg .scan carry (bits.map SparseSymbol.bit) [])) =
    some (incrementCfg .restore
      (addCarryOut bits (List.replicate bits.length false) carry) []
      ((incrementBits carry bits).reverse.map SparseSymbol.bit)) := by
  simpa using increment_scan_from carry bits []

theorem increment_restore_from (carry : Bool) (source target : List SparseSymbol) :
    ((fun o => o.bind (TM2.step incrementProgram))^[source.length + 1])
      (some (incrementCfg .restore carry target source)) =
    some (incrementCfg .done true (source.reverse ++ target) []) := by
  induction source generalizing carry target with
  | nil =>
      cases carry <;>
        simp [incrementProgram, incrementCfg, incrementStacks, TM2.step]
      all_goals change (default : IncrementControl) = ⟨true, none⟩
      all_goals rfl
  | cons a source ih =>
      have hs : TM2.step incrementProgram
          (incrementCfg .restore carry target (a :: source)) =
          some (incrementCfg .restore carry (a :: target) source) := by
        simp [incrementProgram, incrementCfg, incrementStacks, TM2.step,
          Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step incrementProgram))^[1])
          (some (incrementCfg .restore carry target (a :: source))) =
          some (incrementCfg .restore carry (a :: target) source) := by
        simpa using hs
      have h := chain_iterations _ hs' (ih carry (a :: target))
      rw [List.length_cons,
        show source.length + 1 + 1 = 1 + (source.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem increment_restore (carry : Bool) (bits : List Bool) :
    ((fun o => o.bind (TM2.step incrementProgram))^[bits.length + 1])
      (some (incrementCfg .restore carry []
        (bits.reverse.map SparseSymbol.bit))) =
    some (incrementCfg .done true (bits.map SparseSymbol.bit) []) := by
  have h := increment_restore_from carry
    (bits.reverse.map SparseSymbol.bit) []
  simpa [List.map_reverse] using h

theorem increment_correct (carry : Bool) (bits : List Bool) :
    ((fun o => o.bind (TM2.step incrementProgram))^[2 * bits.length + 2])
      (some (incrementCfg .scan carry (bits.map SparseSymbol.bit) [])) =
    some (incrementCfg .done true
      ((incrementBits carry bits).map SparseSymbol.bit) []) := by
  have hs := increment_scan carry bits
  have hr := increment_restore
    (addCarryOut bits (List.replicate bits.length false) carry)
    (incrementBits carry bits)
  have h := chain_iterations _ hs hr
  have hlen : (incrementBits carry bits).length = bits.length := by
    simp [incrementBits_eq_addBits, addBits_length_of_eq]
  rw [hlen] at h
  rw [show (bits.length + 1) + (bits.length + 1) =
    2 * bits.length + 2 by omega] at h
  exact h

theorem increment_fixed_correct (w n : Nat) :
    ((fun o => o.bind (TM2.step incrementProgram))^[2 * w + 2])
      (some (incrementCfg .scan true
        ((fixedBits w n).map SparseSymbol.bit) [])) =
    some (incrementCfg .done true
      ((fixedBits w (n + 1)).map SparseSymbol.bit) []) := by
  simpa [incrementBits_fixedBits] using
    increment_correct true (fixedBits w n)

end Lax51Proofs.RamToTM
end

-- Module 393/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMUnaryCountIncrementMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive CountIncrementStack | count | word | temp
  deriving DecidableEq, Fintype, Inhabited

inductive CountIncrementOuterLabel | loop | done
  deriving DecidableEq, Fintype, Inhabited

abbrev CountIncrementLabel := Sum IncrementLabel CountIncrementOuterLabel

def incrementCountRenaming : StackRenaming IncrementStack CountIncrementStack where
  encode
    | .word => .word
    | .temp => .temp
  decode
    | .word => some .word
    | .temp => some .temp
    | .count => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k' <;> cases k <;> simp_all

def incrementControlLens : StateLens IncrementControl IncrementControl where
  get := id
  put := fun _ inner => inner
  get_put := by intros; rfl
  put_get := by intros; rfl
  put_put := by intros; rfl

def countIncrementOuterProgram : CountIncrementOuterLabel →
    TM2.Stmt (fun _ : CountIncrementStack => SparseSymbol)
      CountIncrementLabel IncrementControl
  | .loop =>
      .pop .count (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .inr .done)
        (.load (fun _ => default) <| .goto fun _ => .inl .scan)
  | .done => .halt

def countIncrementProgram : CountIncrementLabel →
    TM2.Stmt (fun _ : CountIncrementStack => SparseSymbol)
      CountIncrementLabel IncrementControl :=
  lensSpliceProgram incrementCountRenaming incrementControlLens
    incrementProgram .done CountIncrementOuterLabel.loop
    countIncrementOuterProgram

def countIncrementStacks (count word temp : List SparseSymbol) :
    CountIncrementStack → List SparseSymbol
  | .count => count
  | .word => word
  | .temp => temp

def countIncrementCfg (label : CountIncrementLabel)
    (count word temp : List SparseSymbol) :
    TM2.Cfg (fun _ : CountIncrementStack => SparseSymbol)
      CountIncrementLabel IncrementControl :=
  ⟨some label, default, countIncrementStacks count word temp⟩

def countIncrementCfgState (label : CountIncrementLabel) (control : IncrementControl)
    (count word temp : List SparseSymbol) :
    TM2.Cfg (fun _ : CountIncrementStack => SparseSymbol)
      CountIncrementLabel IncrementControl :=
  ⟨some label, control, countIncrementStacks count word temp⟩

@[simp] theorem countIncrement_outer_cons_from (control : IncrementControl)
    (count word : List SparseSymbol) :
    TM2.step countIncrementProgram
      (countIncrementCfgState (.inr .loop) control (.wordEnd :: count) word []) =
    some (countIncrementCfg (.inl .scan) count word []) := by
  simp [countIncrementProgram, lensSpliceProgram, countIncrementOuterProgram,
    countIncrementCfgState, countIncrementCfg, countIncrementStacks, TM2.step]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem countIncrement_outer_nil_from (control : IncrementControl)
    (word : List SparseSymbol) :
    TM2.step countIncrementProgram
      (countIncrementCfgState (.inr .loop) control [] word []) =
    some (countIncrementCfg (.inr .done) [] word []) := by
  simp [countIncrementProgram, lensSpliceProgram, countIncrementOuterProgram,
    countIncrementCfgState, countIncrementCfg, countIncrementStacks, TM2.step]

@[simp] theorem countIncrement_outer_cons (count word : List SparseSymbol) :
    TM2.step countIncrementProgram
      (countIncrementCfg (.inr .loop) (.wordEnd :: count) word []) =
    some (countIncrementCfg (.inl .scan) count word []) := by
  simp [countIncrementProgram, lensSpliceProgram, countIncrementOuterProgram,
    countIncrementCfg, countIncrementStacks, TM2.step]
  all_goals (congr 2 <;> funext k <;> cases k <;> rfl)

@[simp] theorem countIncrement_outer_nil (word : List SparseSymbol) :
    TM2.step countIncrementProgram
      (countIncrementCfg (.inr .loop) [] word []) =
    some (countIncrementCfg (.inr .done) [] word []) := by
  simp [countIncrementProgram, lensSpliceProgram, countIncrementOuterProgram,
    countIncrementCfg, countIncrementStacks, TM2.step]

theorem countIncrement_one {count : List SparseSymbol} (w n : Nat) :
    ((fun o => o.bind (TM2.step countIncrementProgram))^[2 * w + 4])
      (some (countIncrementCfg (.inr .loop) (.wordEnd :: count)
        ((fixedBits w n).map SparseSymbol.bit) [])) =
    some (countIncrementCfg (.inr .loop) count
      ((fixedBits w (n + 1)).map SparseSymbol.bit) []) := by
  have houter :
      ((fun o => o.bind (TM2.step countIncrementProgram))^[1])
        (some (countIncrementCfg (.inr .loop) (.wordEnd :: count)
          ((fixedBits w n).map SparseSymbol.bit) [])) =
      some (countIncrementCfg (.inl .scan) count
        ((fixedBits w n).map SparseSymbol.bit) []) := by
    simpa using countIncrement_outer_cons count
      ((fixedBits w n).map SparseSymbol.bit)
  have hlocal := transport_lensHaltingMacro_and_return
    incrementCountRenaming incrementControlLens incrementProgram .done (by rfl)
    CountIncrementOuterLabel.loop countIncrementOuterProgram
    (increment_fixed_correct w n) rfl default
    (countIncrementStacks count [] [])
  have hlocal' :
      ((fun o => o.bind (TM2.step countIncrementProgram))^[2 * w + 3])
        (some (countIncrementCfg (.inl .scan) count
          ((fixedBits w n).map SparseSymbol.bit) [])) =
      some (countIncrementCfg (.inr .loop) count
        ((fixedBits w (n + 1)).map SparseSymbol.bit) []) := by
    convert hlocal using 1
    case e'_2 =>
      unfold countIncrementProgram
      rw [show 2 * w + 3 = 2 * w + 2 + 1 by omega]
      congr 2
      simp [countIncrementCfg, lensRenamedCfg, incrementCfg,
        incrementStacks, renamedStacks, incrementCountRenaming,
        incrementControlLens, countIncrementStacks]
      constructor
      · change (default : IncrementControl) = ⟨true, none⟩
        rfl
      · funext k
        cases k <;> rfl
    case e'_3 =>
      congr 1
      simp [countIncrementCfg, lensReturnCfg, incrementCfg,
        incrementStacks, renamedStacks, incrementCountRenaming,
        incrementControlLens, countIncrementStacks]
      constructor
      · change (default : IncrementControl) = ⟨true, none⟩
        rfl
      · funext k
        cases k <;> rfl
  have h := chain_iterations _ houter hlocal'
  rw [show 1 + (2 * w + 3) = 2 * w + 4 by omega] at h
  exact h

theorem countIncrement_iterate (count w n : Nat) :
    ((fun o => o.bind (TM2.step countIncrementProgram))^[count * (2 * w + 4)])
      (some (countIncrementCfg (.inr .loop) (unaryMarkers count)
        ((fixedBits w n).map SparseSymbol.bit) [])) =
    some (countIncrementCfg (.inr .loop) []
      ((fixedBits w (n + count)).map SparseSymbol.bit) []) := by
  induction count generalizing n with
  | zero => simp [unaryMarkers]
  | succ count ih =>
      rw [Nat.add_mul count 1 (2 * w + 4), one_mul,
        Nat.add_comm (count * (2 * w + 4)) (2 * w + 4)]
      have hone := countIncrement_one (count := unaryMarkers count) w n
      have h := chain_iterations _ hone (ih (n + 1))
      simpa only [unaryMarkers, List.replicate_succ, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using h

theorem countIncrement_correct (count w : Nat) :
    ((fun o => o.bind (TM2.step countIncrementProgram))^[
        count * (2 * w + 4) + 1])
      (some (countIncrementCfg (.inr .loop) (unaryMarkers count)
        ((fixedBits w 0).map SparseSymbol.bit) [])) =
    some (countIncrementCfg (.inr .done) []
      ((fixedBits w count).map SparseSymbol.bit) []) := by
  rw [Nat.add_comm, Function.iterate_add_apply, countIncrement_iterate]
  simp only [zero_add, Function.iterate_one, Option.bind_some,
    countIncrement_outer_nil]

theorem countIncrement_correct_from (control : IncrementControl)
    (count w : Nat) :
    ((fun o => o.bind (TM2.step countIncrementProgram))^[
        count * (2 * w + 4) + 1])
      (some (countIncrementCfgState (.inr .loop) control (unaryMarkers count)
        ((fixedBits w 0).map SparseSymbol.bit) [])) =
    some (countIncrementCfg (.inr .done) []
      ((fixedBits w count).map SparseSymbol.bit) []) := by
  cases count with
  | zero =>
      simpa [unaryMarkers] using countIncrement_outer_nil_from control
        ((fixedBits w 0).map SparseSymbol.bit)
  | succ count =>
      have htail := countIncrement_correct (count + 1) w
      have hcost : (count + 1) * (2 * w + 4) + 1 =
        1 + ((2 * w + 3) + count * (2 * w + 4) + 1) := by
          rw [Nat.add_mul count 1 (2 * w + 4), one_mul]
          omega
      rw [hcost, Function.iterate_add_apply] at htail ⊢
      simp only [Function.iterate_one, Option.bind_some,
        countIncrement_outer_cons_from, countIncrement_outer_cons] at htail ⊢
      simpa [unaryMarkers, List.replicate_succ] using htail

end Lax51Proofs.RamToTM
end

-- Module 394/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMUnaryZeroWordMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive UnaryZeroStack | width | word | backup
  deriving DecidableEq, Fintype, Inhabited

inductive UnaryZeroLabel | copy | restore | done
  deriving DecidableEq, Fintype, Inhabited

def unaryZeroProgram : UnaryZeroLabel →
    TM2.Stmt (fun _ : UnaryZeroStack => SparseSymbol)
      UnaryZeroLabel SymbolMoveControl
  | .copy =>
      .pop .width (fun _ a => ⟨a⟩) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .restore)
        (.push .word (fun _ => .bit false) <|
          .push .backup (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .copy)
  | .restore =>
      .pop .backup (fun _ a => ⟨a⟩) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .done)
        (.push .width (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .restore)
  | .done => .halt

def unaryZeroStacks (width word backup : List SparseSymbol) :
    UnaryZeroStack → List SparseSymbol
  | .width => width
  | .word => word
  | .backup => backup

def unaryZeroCfg (label : UnaryZeroLabel)
    (width word backup : List SparseSymbol) :
    TM2.Cfg (fun _ : UnaryZeroStack => SparseSymbol)
      UnaryZeroLabel SymbolMoveControl :=
  ⟨some label, default, unaryZeroStacks width word backup⟩

theorem unaryZero_copy_from (width word backup : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryZeroProgram))^[width.length + 1])
      (some (unaryZeroCfg .copy width word backup)) =
    some (unaryZeroCfg .restore []
      (List.replicate width.length (.bit false) ++ word)
      (width.reverse ++ backup)) := by
  induction width generalizing word backup with
  | nil => simp [unaryZeroProgram, unaryZeroCfg, unaryZeroStacks, TM2.step]
  | cons a width ih =>
      have hs : TM2.step unaryZeroProgram
          (unaryZeroCfg .copy (a :: width) word backup) =
          some (unaryZeroCfg .copy width (.bit false :: word)
            (a :: backup)) := by
        simp [unaryZeroProgram, unaryZeroCfg, unaryZeroStacks, TM2.step,
          Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step unaryZeroProgram))^[1])
          (some (unaryZeroCfg .copy (a :: width) word backup)) =
          some (unaryZeroCfg .copy width (.bit false :: word)
            (a :: backup)) := by simpa using hs
      have h := chain_iterations _ hs'
        (ih (.bit false :: word) (a :: backup))
      rw [show List.replicate width.length (.bit false) ++
          .bit false :: word =
          List.replicate (width.length + 1) (.bit false) ++ word by
        simp [List.replicate_add, List.append_assoc]] at h
      rw [List.length_cons,
        show width.length + 1 + 1 = 1 + (width.length + 1) by omega]
      simpa [List.replicate_succ, List.reverse_cons,
        List.append_assoc] using h

theorem unaryZero_copy (width : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryZeroProgram))^[width.length + 1])
      (some (unaryZeroCfg .copy width [] [])) =
    some (unaryZeroCfg .restore []
      (List.replicate width.length (.bit false)) width.reverse) := by
  simpa using unaryZero_copy_from width [] []

theorem unaryZero_restore_from (source target word : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryZeroProgram))^[source.length + 1])
      (some (unaryZeroCfg .restore target word source)) =
    some (unaryZeroCfg .done (source.reverse ++ target) word []) := by
  induction source generalizing target with
  | nil => simp [unaryZeroProgram, unaryZeroCfg, unaryZeroStacks, TM2.step]
  | cons a source ih =>
      have hs : TM2.step unaryZeroProgram
          (unaryZeroCfg .restore target word (a :: source)) =
          some (unaryZeroCfg .restore (a :: target) word source) := by
        simp [unaryZeroProgram, unaryZeroCfg, unaryZeroStacks, TM2.step,
          Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step unaryZeroProgram))^[1])
          (some (unaryZeroCfg .restore target word (a :: source))) =
          some (unaryZeroCfg .restore (a :: target) word source) := by
        simpa using hs
      have h := chain_iterations _ hs' (ih (a :: target))
      rw [List.length_cons,
        show source.length + 1 + 1 = 1 + (source.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem unaryZero_restore (width word : List SparseSymbol) :
    ((fun o => o.bind (TM2.step unaryZeroProgram))^[width.length + 1])
      (some (unaryZeroCfg .restore [] word width.reverse)) =
    some (unaryZeroCfg .done width word []) := by
  simpa using unaryZero_restore_from width.reverse [] word

theorem unaryZero_correct (w : Nat) :
    ((fun o => o.bind (TM2.step unaryZeroProgram))^[2 * w + 2])
      (some (unaryZeroCfg .copy (unaryMarkers w) [] [])) =
    some (unaryZeroCfg .done (unaryMarkers w)
      ((fixedBits w 0).map SparseSymbol.bit) []) := by
  have hc := unaryZero_copy (unaryMarkers w)
  have hr := unaryZero_restore (unaryMarkers w)
    (List.replicate w (.bit false))
  simp only [unaryMarkers, List.length_replicate] at hc hr
  have h := chain_iterations _ hc hr
  rw [show (w + 1) + (w + 1) = 2 * w + 2 by omega] at h
  simpa [unaryMarkers, fixedBits_zero] using h

end Lax51Proofs.RamToTM
end

-- Module 395/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMLengthPrefixAdapter20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

noncomputable section

def unaryZeroWrapperRenaming : StackRenaming UnaryZeroStack CoreStack where
  encode
    | .width => .work3
    | .word => .work6
    | .backup => .work7
  decode
    | .work3 => some .width
    | .work6 => some .word
    | .work7 => some .backup
    | _ => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k <;> cases k' <;> simp_all

def unaryZeroWrapperLens {N : Nat} :
    StateLens SymbolMoveControl (FullInterpreterState N) :=
  FullInterpreterState.moveLens

def countIncrementWrapperRenaming :
    StackRenaming CountIncrementStack CoreStack where
  encode
    | .count => .work2
    | .word => .work6
    | .temp => .work7
  decode
    | .work2 => some .count
    | .work6 => some .word
    | .work7 => some .temp
    | _ => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k <;> cases k' <;> simp_all

def incrementWrapperLens {N : Nat} :
    StateLens IncrementControl (FullInterpreterState N) where
  get s := ⟨s.lookupFound, (FullInterpreterState.moveLens.get s).held⟩
  put s c := FullInterpreterState.moveLens.put
    {s with lookupFound := c.carry} ⟨c.held⟩
  get_put := by intros; rfl
  put_get := by intro s; cases s <;> rfl
  put_put := by intros; rfl

abbrev LengthPrefixLabel :=
  Sum UnaryZeroLabel (Sum CountIncrementLabel Unit)

def zeroCoreSplice {N : Nat} :
    Sum UnaryZeroLabel Unit →
      TM2.Stmt (fun _ : CoreStack => SparseSymbol)
        (Sum UnaryZeroLabel Unit) (FullInterpreterState N) :=
  lensSpliceProgram unaryZeroWrapperRenaming unaryZeroWrapperLens
    unaryZeroProgram .done () (fun _ => .halt)

def countCoreSplice {N : Nat} :
    Sum CountIncrementLabel Unit →
      TM2.Stmt (fun _ : CoreStack => SparseSymbol)
        (Sum CountIncrementLabel Unit) (FullInterpreterState N) :=
  lensSpliceProgram countIncrementWrapperRenaming incrementWrapperLens
    countIncrementProgram (.inr .done) () (fun _ => .halt)

def embedLiftedZeroLengthLabel : Sum (Sum UnaryZeroLabel Unit) Empty →
    LengthPrefixLabel
  | .inl (.inl label) => .inl label
  | .inl (.inr ()) => .inr (.inl (.inr .loop))
  | .inr impossible => nomatch impossible

def embedLiftedCountLengthLabel : Sum (Sum CountIncrementLabel Unit) Empty →
    LengthPrefixLabel
  | .inl (.inl label) => .inr (.inl label)
  | .inl (.inr ()) => .inr (.inr ())
  | .inr impossible => nomatch impossible

def lengthPrefixProgram {N : Nat} : LengthPrefixLabel →
    TM2.Stmt WrapperAlphabet LengthPrefixLabel (WrapperState N)
  | .inl .done => .goto fun _ => .inr (.inl (.inr .loop))
  | .inl label =>
      mapLabelStmt embedLiftedZeroLengthLabel <|
        liftCoreStmt (N := N) (X := Empty)
          (zeroCoreSplice (.inl label))
  | .inr (.inl (.inr .done)) => .goto fun _ => .inr (.inr ())
  | .inr (.inl label) =>
      mapLabelStmt embedLiftedCountLengthLabel <|
        liftCoreStmt (N := N) (X := Empty)
          (countCoreSplice (.inl label))
  | .inr (.inr ()) => .halt

def lengthPrefixCfg {N : Nat} (label : LengthPrefixLabel)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.Cfg WrapperAlphabet LengthPrefixLabel (WrapperState N) :=
  ⟨some label, state, tapes⟩

def zeroWrapperSplice {N : Nat} :
    Sum (Sum UnaryZeroLabel Unit) Empty →
      TM2.Stmt WrapperAlphabet (Sum (Sum UnaryZeroLabel Unit) Empty)
        (WrapperState N) :=
  liftCoreProgram (zeroCoreSplice (N := N))
    (fun impossible : Empty => nomatch impossible)

theorem lengthPrefix_zero_run {N w : Nat} (state : WrapperState N)
    (ambient : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step lengthPrefixProgram))^[2 * w + 3])
      (some (mapLabelCfg embedLiftedZeroLengthLabel
        (liftCoreCfg (X := Empty)
          (lensRenamedCfg unaryZeroWrapperRenaming unaryZeroWrapperLens
            (unaryZeroCfg .copy (unaryMarkers w) [] []) state.core
            (fun k => ambient (.core k))) state
          (ambient .input) (ambient .output)))) =
    some (mapLabelCfg embedLiftedZeroLengthLabel
      (liftCoreCfg (X := Empty)
        (lensReturnCfg unaryZeroWrapperRenaming unaryZeroWrapperLens ()
        (unaryZeroCfg .done (unaryMarkers w)
          ((fixedBits w 0).map SparseSymbol.bit) []) state.core
          (fun k => ambient (.core k))) state
        (ambient .input) (ambient .output))) := by
  have hcore := transport_lensHaltingMacro_and_return
    unaryZeroWrapperRenaming unaryZeroWrapperLens unaryZeroProgram .done (by rfl)
    () (fun _ => .halt) (unaryZero_correct w) rfl state.core
    (fun k => ambient (.core k))
  rw [show 2 * w + 2 + 1 = 2 * w + 3 by omega] at hcore
  have hlift := iterate_liftCoreProgram (zeroCoreSplice (N := N))
    (fun impossible : Empty => nomatch impossible) _ _ state
    (ambient .input) (ambient .output) hcore
  apply iterate_mapLabelProgram_until_exit (zeroWrapperSplice (N := N))
    lengthPrefixProgram embedLiftedZeroLengthLabel ?_ hlift (by rfl)
  · intro label hnonhalt
    cases label with
    | inl label =>
        cases label with
        | inl label => cases label <;>
            simp [lengthPrefixProgram, zeroWrapperSplice,
              zeroCoreSplice, liftCoreProgram, lensSpliceProgram,
              liftCoreStmt, mapLabelStmt, lensRenameStmt,
              embedLiftedZeroLengthLabel] at hnonhalt ⊢
        | inr unit => cases unit
                      exact (hnonhalt rfl).elim
    | inr impossible => nomatch impossible

def countWrapperSplice {N : Nat} :
    Sum (Sum CountIncrementLabel Unit) Empty →
      TM2.Stmt WrapperAlphabet (Sum (Sum CountIncrementLabel Unit) Empty)
        (WrapperState N) :=
  liftCoreProgram (countCoreSplice (N := N))
    (fun impossible : Empty => nomatch impossible)

theorem lengthPrefix_count_run_from {N count w : Nat} (state : WrapperState N)
    (ambient : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step lengthPrefixProgram))^[
        count * (2 * w + 4) + 2])
      (some (mapLabelCfg embedLiftedCountLengthLabel
        (liftCoreCfg (X := Empty)
          (lensRenamedCfg countIncrementWrapperRenaming incrementWrapperLens
          (countIncrementCfgState (.inr .loop)
            (incrementWrapperLens.get state.core) (unaryMarkers count)
            ((fixedBits w 0).map SparseSymbol.bit) []) state.core
            (fun k => ambient (.core k))) state
          (ambient .input) (ambient .output)))) =
    some (mapLabelCfg embedLiftedCountLengthLabel
      (liftCoreCfg (X := Empty)
        (lensReturnCfg countIncrementWrapperRenaming incrementWrapperLens ()
        (countIncrementCfg (.inr .done) []
          ((fixedBits w count).map SparseSymbol.bit) []) state.core
          (fun k => ambient (.core k))) state
        (ambient .input) (ambient .output))) := by
  have hcore := transport_lensHaltingMacro_and_return
    countIncrementWrapperRenaming incrementWrapperLens countIncrementProgram
    (.inr .done) (by rfl) () (fun _ => .halt)
    (countIncrement_correct_from (incrementWrapperLens.get state.core) count w)
    rfl state.core (fun k => ambient (.core k))
  rw [show count * (2 * w + 4) + 1 + 1 =
    count * (2 * w + 4) + 2 by omega] at hcore
  have hlift := iterate_liftCoreProgram (countCoreSplice (N := N))
    (fun impossible : Empty => nomatch impossible) _ _ state
    (ambient .input) (ambient .output) hcore
  apply iterate_mapLabelProgram_until_exit (countWrapperSplice (N := N))
    lengthPrefixProgram embedLiftedCountLengthLabel ?_ hlift (by rfl)
  · intro label hnonhalt
    cases label with
    | inl label =>
        cases label with
        | inl label =>
            rcases label with label | label <;> cases label <;>
              simp [lengthPrefixProgram, countWrapperSplice,
                countCoreSplice, liftCoreProgram, lensSpliceProgram,
                liftCoreStmt, mapLabelStmt, lensRenameStmt,
                embedLiftedCountLengthLabel] at hnonhalt ⊢
        | inr unit => cases unit
                      exact (hnonhalt rfl).elim
    | inr impossible => nomatch impossible

def lengthPrefixInitialStacks (w count : Nat)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (k : WrapperStack) → List (WrapperAlphabet k) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update base (.core .work2) (unaryMarkers count))
          (.core .work3) (unaryMarkers w))
        (.core .work6) [])
      (.core .work7) []

def lengthPrefixFinalStacks (w count : Nat)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (k : WrapperStack) → List (WrapperAlphabet k) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update base (.core .work2) [])
          (.core .work3) (unaryMarkers w))
        (.core .work6) ((fixedBits w count).map SparseSymbol.bit))
      (.core .work7) []

def lengthPrefixFinalState {N : Nat} (state : WrapperState N) :
    WrapperState N :=
  let afterZero := unaryZeroWrapperLens.put state.core default
  {state with core := incrementWrapperLens.put afterZero default}

theorem lengthPrefix_complete {N w count : Nat} (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step lengthPrefixProgram))^[
        2 * w + 3 + (count * (2 * w + 4) + 2)])
      (some (lengthPrefixCfg (.inl .copy)
        {state with core := unaryZeroWrapperLens.put state.core default}
        (lengthPrefixInitialStacks w count base))) =
    some (lengthPrefixCfg (.inr (.inr ()))
      (lengthPrefixFinalState state)
      (lengthPrefixFinalStacks w count base)) := by
  let state₁ : WrapperState N :=
    {state with core := unaryZeroWrapperLens.put state.core default}
  have hzero := lengthPrefix_zero_run (N := N) (w := w) state
    (lengthPrefixInitialStacks w count base)
  have hcount := lengthPrefix_count_run_from (N := N) (count := count) (w := w)
    state₁ (lengthPrefixInitialStacks w count base)
  have hmid :
      mapLabelCfg embedLiftedZeroLengthLabel
        (liftCoreCfg (X := Empty)
          (lensReturnCfg unaryZeroWrapperRenaming unaryZeroWrapperLens ()
            (unaryZeroCfg .done (unaryMarkers w)
              ((fixedBits w 0).map SparseSymbol.bit) []) state.core
            (fun k => lengthPrefixInitialStacks w count base (.core k)))
          state (lengthPrefixInitialStacks w count base .input)
          (lengthPrefixInitialStacks w count base .output)) =
      mapLabelCfg embedLiftedCountLengthLabel
        (liftCoreCfg (X := Empty)
          (lensRenamedCfg countIncrementWrapperRenaming incrementWrapperLens
            (countIncrementCfgState (.inr .loop)
              (incrementWrapperLens.get state₁.core) (unaryMarkers count)
              ((fixedBits w 0).map SparseSymbol.bit) []) state₁.core
            (fun k => lengthPrefixInitialStacks w count base (.core k)))
          state₁ (lengthPrefixInitialStacks w count base .input)
          (lengthPrefixInitialStacks w count base .output)) := by
    simp [state₁, mapLabelCfg, liftCoreCfg, lensReturnCfg, lensRenamedCfg,
      unaryZeroCfg, unaryZeroStacks, countIncrementCfgState,
      countIncrementStacks, renamedStacks, unaryZeroWrapperRenaming,
      countIncrementWrapperRenaming, lengthPrefixInitialStacks,
      wrapperCoreStacks,
      fixedBits_zero, Function.update]
    constructor
    · rfl
    constructor
    · rw [(incrementWrapperLens (N := N)).put_get]
      rfl
    · funext k
      cases k with
      | input | output => rfl
      | core k =>
          cases k <;> simp [wrapperCoreStacks, renamedStacks,
            unaryZeroWrapperRenaming, countIncrementWrapperRenaming,
            unaryZeroStacks, countIncrementStacks,
            lengthPrefixInitialStacks, Function.update]
  rw [← hmid] at hcount
  have h := chain_iterations _ hzero hcount
  convert h using 1
  case e'_2 =>
    congr 2
    simp [lengthPrefixCfg, mapLabelCfg, liftCoreCfg, lensRenamedCfg,
      unaryZeroCfg, unaryZeroStacks, renamedStacks,
      unaryZeroWrapperRenaming, lengthPrefixInitialStacks,
      wrapperCoreStacks, Function.update]
    constructor
    · rfl
    constructor
    · rfl
    · funext k
      cases k with
      | input | output => rfl
      | core k => cases k <;> simp [renamedStacks, unaryZeroStacks,
          lengthPrefixInitialStacks, wrapperCoreStacks, Function.update] <;> rfl
  case e'_3 =>
    congr 2
    simp [lengthPrefixCfg, lengthPrefixFinalState, lengthPrefixFinalStacks,
      mapLabelCfg, liftCoreCfg, lensReturnCfg, countIncrementCfg,
      countIncrementStacks, renamedStacks, countIncrementWrapperRenaming,
      state₁, wrapperCoreStacks, lengthPrefixInitialStacks,
      Function.update]
    funext k
    cases k with
    | input | output => rfl
    | core k => cases k <;> simp [renamedStacks, countIncrementStacks,
        countIncrementWrapperRenaming, lengthPrefixInitialStacks,
        lengthPrefixFinalStacks, wrapperCoreStacks, Function.update] <;> rfl

end

end Lax51Proofs.RamToTM
end

-- Module 396/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCanonicalPaddingMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Lax51.BinaryWordEncoding

structure PaddingControl where
  held : Option SparseSymbol := none
  more : Bool := false
  deriving DecidableEq, Fintype, Inhabited

inductive PaddingStack | raw | width | counter | backup | output
  deriving DecidableEq, Fintype, Inhabited

inductive PaddingLabel | start | copy | restore | scan | pad | finish | done
  deriving DecidableEq, Fintype, Inhabited

def paddingProgram : PaddingLabel →
    TM2.Stmt (fun _ : PaddingStack => SparseSymbol)
      PaddingLabel PaddingControl
  | .start =>
      .pop .raw (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .done)
        (.load (fun _ => default) <| .goto fun _ => .copy)
  | .copy =>
      .pop .width (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .restore)
        (.push .counter (fun s => s.held.getD default) <|
          .push .backup (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .copy)
  | .restore =>
      .pop .backup (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun _ => default) <| .goto fun _ => .scan)
        (.push .width (fun s => s.held.getD default) <|
          .load (fun _ => default) <| .goto fun _ => .restore)
  | .scan =>
      .pop .raw (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun s => {s with more := false, held := none}) <|
          .goto fun _ => .pad) <|
      .branch (fun s => s.held = some .wordEnd)
        (.load (fun s => {s with more := true, held := none}) <|
          .goto fun _ => .pad) <|
      .pop .counter (fun s _ => s) <|
      .push .output (fun s => s.held.getD (.bit false)) <|
      .load (fun s => {s with held := none}) <|
      .goto fun _ => .scan
  | .pad =>
      .pop .counter (fun s a => {s with held := a}) <|
      .branch (fun s => s.held.isNone)
        (.load (fun s => {s with held := none}) <| .goto fun _ => .finish)
        (.push .output (fun _ => .bit false) <|
          .load (fun s => {s with held := none}) <| .goto fun _ => .pad)
  | .finish =>
      .push .output (fun _ => .wordEnd) <|
      .branch (fun s => s.more)
        (.load (fun _ => default) <| .goto fun _ => .copy)
        (.load (fun _ => default) <| .goto fun _ => .done)
  | .done => .halt

def paddingStacks (raw width counter backup output : List SparseSymbol) :
    PaddingStack → List SparseSymbol
  | .raw => raw
  | .width => width
  | .counter => counter
  | .backup => backup
  | .output => output

def paddingCfg (label : PaddingLabel) (control : PaddingControl)
    (raw width counter backup output : List SparseSymbol) :
    TM2.Cfg (fun _ : PaddingStack => SparseSymbol)
      PaddingLabel PaddingControl :=
  ⟨some label, control, paddingStacks raw width counter backup output⟩

theorem padding_copy_from (control : PaddingControl)
    (source raw counter backup output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[source.length + 1])
      (some (paddingCfg .copy control raw source counter backup output)) =
    some (paddingCfg .restore default raw []
      (source.reverse ++ counter) (source.reverse ++ backup) output) := by
  induction source generalizing control counter backup with
  | nil => simp [paddingProgram, paddingCfg, paddingStacks, TM2.step]
  | cons a source ih =>
      have hs : TM2.step paddingProgram
          (paddingCfg .copy control raw (a :: source) counter backup output) =
          some (paddingCfg .copy default raw source (a :: counter)
            (a :: backup) output) := by
        simp [paddingProgram, paddingCfg, paddingStacks, TM2.step,
          Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step paddingProgram))^[1])
          (some (paddingCfg .copy control raw (a :: source) counter backup output)) =
          some (paddingCfg .copy default raw source (a :: counter)
            (a :: backup) output) := by simpa using hs
      have h := chain_iterations _ hs' (ih default (a :: counter) (a :: backup))
      rw [List.length_cons,
        show source.length + 1 + 1 = 1 + (source.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem padding_restore_from (source target raw counter output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[source.length + 1])
      (some (paddingCfg .restore default raw target counter source output)) =
    some (paddingCfg .scan default raw (source.reverse ++ target)
      counter [] output) := by
  induction source generalizing target with
  | nil => simp [paddingProgram, paddingCfg, paddingStacks, TM2.step]
  | cons a source ih =>
      have hs : TM2.step paddingProgram
          (paddingCfg .restore default raw target counter (a :: source) output) =
          some (paddingCfg .restore default raw (a :: target) counter source output) := by
        simp [paddingProgram, paddingCfg, paddingStacks, TM2.step,
          Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step paddingProgram))^[1])
          (some (paddingCfg .restore default raw target counter (a :: source) output)) =
          some (paddingCfg .restore default raw (a :: target) counter source output) := by
        simpa using hs
      have h := chain_iterations _ hs' (ih (a :: target))
      rw [List.length_cons,
        show source.length + 1 + 1 = 1 + (source.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem padding_copy_width (w : Nat) (control : PaddingControl)
    (raw output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[2 * w + 2])
      (some (paddingCfg .copy control raw (unaryMarkers w) [] [] output)) =
    some (paddingCfg .scan default raw (unaryMarkers w)
      (unaryMarkers w) [] output) := by
  have hc := padding_copy_from control (unaryMarkers w) raw [] [] output
  have hr := padding_restore_from (unaryMarkers w).reverse [] raw
    (unaryMarkers w) output
  simp only [unaryMarkers, List.reverse_replicate, List.append_nil,
    List.length_replicate, List.reverse_reverse] at hc hr
  have h := chain_iterations _ hc hr
  rw [show (w + 1) + (w + 1) = 2 * w + 2 by omega] at h
  simpa [unaryMarkers] using h

theorem padding_scan_bits_from (bits : List Bool) (rest width : List SparseSymbol)
    (remaining : Nat) (hlen : bits.length ≤ remaining)
    (output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[bits.length])
      (some (paddingCfg .scan default
        (bits.map SparseSymbol.bit ++ rest) width
        (unaryMarkers remaining) [] output)) =
    some (paddingCfg .scan default rest width
      (unaryMarkers (remaining - bits.length)) []
      (bits.reverse.map SparseSymbol.bit ++ output)) := by
  induction bits generalizing remaining output with
  | nil => simp
  | cons bit bits ih =>
      simp only [List.length_cons] at hlen
      cases remaining with
      | zero => omega
      | succ remaining =>
          have ht : bits.length ≤ remaining := by omega
          have hs : TM2.step paddingProgram
              (paddingCfg .scan default
                (.bit bit :: bits.map SparseSymbol.bit ++ rest)
                width (unaryMarkers (remaining + 1)) [] output) =
              some (paddingCfg .scan default
                (bits.map SparseSymbol.bit ++ rest) width
                (unaryMarkers remaining) [] (.bit bit :: output)) := by
            simp [unaryMarkers, List.replicate_succ, paddingProgram,
              paddingCfg, paddingStacks, TM2.step, Function.update]
            constructor
            · rfl
            · funext k
              cases k <;> rfl
          have hs' : ((fun o => o.bind (TM2.step paddingProgram))^[1])
              (some (paddingCfg .scan default
                (.bit bit :: bits.map SparseSymbol.bit ++ rest)
                width (unaryMarkers (remaining + 1)) [] output)) =
              some (paddingCfg .scan default
                (bits.map SparseSymbol.bit ++ rest) width
                (unaryMarkers remaining) [] (.bit bit :: output)) := by simpa using hs
          have hr := ih remaining ht (.bit bit :: output)
          have h := chain_iterations _ hs' hr
          rw [List.length_cons,
            show bits.length + 1 = 1 + bits.length by omega]
          rw [show remaining + 1 - (1 + bits.length) =
            remaining - bits.length by omega]
          simpa [List.reverse_cons, List.append_assoc] using h

theorem padding_scan_bits (bits : List Bool) (rest : List SparseSymbol)
    (w : Nat) (hlen : bits.length ≤ w) (output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[bits.length])
      (some (paddingCfg .scan default
        (bits.map SparseSymbol.bit ++ rest) (unaryMarkers w)
        (unaryMarkers w) [] output)) =
    some (paddingCfg .scan default rest (unaryMarkers w)
      (unaryMarkers (w - bits.length)) []
      (bits.reverse.map SparseSymbol.bit ++ output)) :=
  padding_scan_bits_from bits rest (unaryMarkers w) w hlen output

theorem padding_pad (remaining : Nat) (more : Bool)
    (raw width output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[remaining + 1])
      (some (paddingCfg .pad ⟨none, more⟩ raw width
        (unaryMarkers remaining) [] output)) =
    some (paddingCfg .finish ⟨none, more⟩ raw width [] []
      (List.replicate remaining (.bit false) ++ output)) := by
  induction remaining generalizing output with
  | zero => simp [unaryMarkers, paddingProgram, paddingCfg, paddingStacks,
      TM2.step]
  | succ remaining ih =>
      have hs : TM2.step paddingProgram
          (paddingCfg .pad ⟨none, more⟩ raw width
            (unaryMarkers (remaining + 1)) [] output) =
          some (paddingCfg .pad ⟨none, more⟩ raw width
            (unaryMarkers remaining) [] (.bit false :: output)) := by
        simp [unaryMarkers, List.replicate_succ, paddingProgram, paddingCfg,
          paddingStacks, TM2.step, Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step paddingProgram))^[1])
          (some (paddingCfg .pad ⟨none, more⟩ raw width
            (unaryMarkers (remaining + 1)) [] output)) =
          some (paddingCfg .pad ⟨none, more⟩ raw width
            (unaryMarkers remaining) [] (.bit false :: output)) := by
        simpa using hs
      have h := chain_iterations _ hs' (ih (.bit false :: output))
      rw [show remaining + 1 + 1 = 1 + (remaining + 1) by omega]
      rw [show List.replicate remaining (.bit false) ++ .bit false :: output =
          List.replicate (remaining + 1) (.bit false) ++ output by
        simp [List.replicate_add, List.append_assoc]] at h
      exact h

theorem padding_boundary_more (raw width counter output : List SparseSymbol) :
    TM2.step paddingProgram
      (paddingCfg .scan default (.wordEnd :: raw) width counter [] output) =
    some (paddingCfg .pad ⟨none, true⟩ raw width counter [] output) := by
  simp [paddingProgram, paddingCfg, paddingStacks, TM2.step, Function.update]
  funext k
  cases k <;> rfl

theorem padding_boundary_end (width counter output : List SparseSymbol) :
    TM2.step paddingProgram
      (paddingCfg .scan default [] width counter [] output) =
    some (paddingCfg .pad ⟨none, false⟩ [] width counter [] output) := by
  simp [paddingProgram, paddingCfg, paddingStacks, TM2.step]

theorem padding_finish_more (raw width output : List SparseSymbol) :
    TM2.step paddingProgram
      (paddingCfg .finish ⟨none, true⟩ raw width [] [] output) =
    some (paddingCfg .copy default raw width [] [] (.wordEnd :: output)) := by
  simp [paddingProgram, paddingCfg, paddingStacks, TM2.step, Function.update]
  funext k
  cases k <;> rfl

theorem padding_finish_end (width output : List SparseSymbol) :
    TM2.step paddingProgram
      (paddingCfg .finish ⟨none, false⟩ [] width [] [] output) =
    some (paddingCfg .done default [] width [] [] (.wordEnd :: output)) := by
  simp [paddingProgram, paddingCfg, paddingStacks, TM2.step, Function.update]
  funext k
  cases k <;> rfl

theorem padding_word_more (w : Nat) (bits : List Bool)
    (hlen : bits.length ≤ w) (rest output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[3 * w + 5])
      (some (paddingCfg .copy default
        (bits.map SparseSymbol.bit ++ .wordEnd :: rest)
        (unaryMarkers w) [] [] output)) =
    some (paddingCfg .copy default rest (unaryMarkers w) [] []
      (.wordEnd :: List.replicate (w - bits.length) (.bit false) ++
        bits.reverse.map SparseSymbol.bit ++ output)) := by
  have hc := padding_copy_width w default
    (bits.map SparseSymbol.bit ++ .wordEnd :: rest) output
  have hs := padding_scan_bits bits (.wordEnd :: rest) w hlen output
  have hb :
      ((fun o => o.bind (TM2.step paddingProgram))^[1])
        (some (paddingCfg .scan default (.wordEnd :: rest) (unaryMarkers w)
          (unaryMarkers (w - bits.length)) []
          (bits.reverse.map SparseSymbol.bit ++ output))) =
      some (paddingCfg .pad ⟨none, true⟩ rest (unaryMarkers w)
        (unaryMarkers (w - bits.length)) []
        (bits.reverse.map SparseSymbol.bit ++ output)) := by
    simpa using padding_boundary_more rest (unaryMarkers w)
      (unaryMarkers (w - bits.length))
      (bits.reverse.map SparseSymbol.bit ++ output)
  have hp := padding_pad (w - bits.length) true rest (unaryMarkers w)
    (bits.reverse.map SparseSymbol.bit ++ output)
  have hf :
      ((fun o => o.bind (TM2.step paddingProgram))^[1])
        (some (paddingCfg .finish ⟨none, true⟩ rest (unaryMarkers w)
          [] [] (List.replicate (w - bits.length) (.bit false) ++
            (bits.reverse.map SparseSymbol.bit ++ output)))) =
      some (paddingCfg .copy default rest (unaryMarkers w) [] []
        (.wordEnd :: (List.replicate (w - bits.length) (.bit false) ++
          (bits.reverse.map SparseSymbol.bit ++ output)))) := by
    simpa using padding_finish_more rest (unaryMarkers w)
      (List.replicate (w - bits.length) (.bit false) ++
        (bits.reverse.map SparseSymbol.bit ++ output))
  have h := chain_iterations _ (chain_iterations _
    (chain_iterations _ (chain_iterations _ hc hs) hb) hp) hf
  have htime : 3 * w + 5 =
      (2 * w + 2) + bits.length + 1 + (w - bits.length + 1) + 1 := by omega
  rw [htime]
  simpa [List.append_assoc] using h

theorem padding_word_end (w : Nat) (bits : List Bool)
    (hlen : bits.length ≤ w) (output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[3 * w + 5])
      (some (paddingCfg .copy default (bits.map SparseSymbol.bit)
        (unaryMarkers w) [] [] output)) =
    some (paddingCfg .done default [] (unaryMarkers w) [] []
      (.wordEnd :: List.replicate (w - bits.length) (.bit false) ++
        bits.reverse.map SparseSymbol.bit ++ output)) := by
  have hc := padding_copy_width w default (bits.map SparseSymbol.bit) output
  have hs := padding_scan_bits bits [] w hlen output
  simp only [List.append_nil] at hs
  have hb :
      ((fun o => o.bind (TM2.step paddingProgram))^[1])
        (some (paddingCfg .scan default [] (unaryMarkers w)
          (unaryMarkers (w - bits.length)) []
          (bits.reverse.map SparseSymbol.bit ++ output))) =
      some (paddingCfg .pad ⟨none, false⟩ [] (unaryMarkers w)
        (unaryMarkers (w - bits.length)) []
        (bits.reverse.map SparseSymbol.bit ++ output)) := by
    simpa using padding_boundary_end (unaryMarkers w)
      (unaryMarkers (w - bits.length))
      (bits.reverse.map SparseSymbol.bit ++ output)
  have hp := padding_pad (w - bits.length) false [] (unaryMarkers w)
    (bits.reverse.map SparseSymbol.bit ++ output)
  have hf :
      ((fun o => o.bind (TM2.step paddingProgram))^[1])
        (some (paddingCfg .finish ⟨none, false⟩ [] (unaryMarkers w)
          [] [] (List.replicate (w - bits.length) (.bit false) ++
            (bits.reverse.map SparseSymbol.bit ++ output)))) =
      some (paddingCfg .done default [] (unaryMarkers w) [] []
        (.wordEnd :: (List.replicate (w - bits.length) (.bit false) ++
          (bits.reverse.map SparseSymbol.bit ++ output)))) := by
    simpa using padding_finish_end (unaryMarkers w)
      (List.replicate (w - bits.length) (.bit false) ++
        (bits.reverse.map SparseSymbol.bit ++ output))
  have h := chain_iterations _ (chain_iterations _
    (chain_iterations _ (chain_iterations _ hc hs) hb) hp) hf
  have htime : 3 * w + 5 =
      (2 * w + 2) + bits.length + 1 + (w - bits.length + 1) + 1 := by omega
  rw [htime]
  simpa [List.append_assoc] using h

def canonicalPaddingRaw : List Nat → List SparseSymbol
  | [] => []
  | n :: ns => .wordEnd :: n.bits.map SparseSymbol.bit ++ canonicalPaddingRaw ns

theorem canonicalPaddingRaw_eq (x : List Nat) :
    canonicalPaddingRaw x = (encode x).map sparseOfInputSymbol := by
  induction x with
  | nil => rfl
  | cons n x ih =>
      simp [canonicalPaddingRaw, encode, encodeNat, sparseOfInputSymbol, ih,
        List.map_append, List.map_map, Function.comp_def]

theorem padding_words_run (w : Nat) (x : List Nat)
    (hfit : ∀ n ∈ x, n < 2 ^ w) (output : List SparseSymbol) :
    ((fun o => o.bind (TM2.step paddingProgram))^[x.length * (3 * w + 5)])
      (some (paddingCfg .copy default
        (match x with
          | [] => []
          | _ :: _ => (canonicalPaddingRaw x).tail)
        (unaryMarkers w) [] [] output)) =
    some (paddingCfg (if x = [] then .copy else .done) default []
      (unaryMarkers w) [] [] ((encodeWordList w x).reverse ++ output)) := by
  induction x generalizing output with
  | nil => simp [canonicalPaddingRaw, encodeWordList]
  | cons n x ih =>
      have hn := hfit n (by simp)
      have hlen : n.bits.length ≤ w := by
        have hlt : n.bits.length ≤ w := by
          rw [Nat.size_eq_bits_len]
          exact (Nat.size_le.mpr hn)
        exact hlt
      cases x with
      | nil =>
          simpa [canonicalPaddingRaw, encodeWordList, encodeFixedWord,
            fixedBits_eq_bits_append_replicate hn, List.reverse_append,
            List.map_append, List.map_reverse, List.append_assoc] using
            padding_word_end w n.bits hlen output
      | cons m x =>
          have hfirst := padding_word_more w n.bits hlen
            (m.bits.map SparseSymbol.bit ++ canonicalPaddingRaw x) output
          have hout :
              ((.wordEnd :: List.replicate (w - n.bits.length) (.bit false)) ++
                n.bits.reverse.map SparseSymbol.bit) ++ output =
              (encodeFixedWord w n).reverse ++ output := by
            simp [encodeFixedWord, fixedBits_eq_bits_append_replicate hn,
              List.reverse_append, List.map_append, List.map_reverse,
              List.append_assoc]
          rw [hout] at hfirst
          have htail := ih (fun a ha => hfit a (by simp [ha]))
            ((encodeFixedWord w n).reverse ++ output)
          simp [canonicalPaddingRaw] at htail
          have h := chain_iterations _ hfirst htail
          rw [show (3 * w + 5) +
              (x.length + 1) * (3 * w + 5) =
              (x.length + 2) * (3 * w + 5) by ring] at h
          simpa [canonicalPaddingRaw, encodeWordList, encodeFixedWord,
            fixedBits_eq_bits_append_replicate hn, List.reverse_append,
            List.map_append, List.map_reverse, List.append_assoc, Nat.add_mul,
            Nat.add_assoc, two_mul]
            using h

def physicalPaddingRaw (w : Nat) (x : List Nat) : List SparseSymbol :=
  .wordEnd :: (fixedBits w x.length).map SparseSymbol.bit ++
    canonicalPaddingRaw x

theorem padding_physical_input (w : Nat) (x : List Nat)
    (hlen : x.length < 2 ^ w) (hfit : ∀ n ∈ x, n < 2 ^ w) :
    ((fun o => o.bind (TM2.step paddingProgram))^[
        1 + (x.length + 1) * (3 * w + 5)])
      (some (paddingCfg .start default (physicalPaddingRaw w x)
        (unaryMarkers w) [] [] [])) =
    some (paddingCfg .done default [] (unaryMarkers w) [] []
      (encodeWordList w (x.length :: x)).reverse) := by
  have hstart :
      TM2.step paddingProgram
        (paddingCfg .start default (physicalPaddingRaw w x)
          (unaryMarkers w) [] [] []) =
      some (paddingCfg .copy default
        ((fixedBits w x.length).map SparseSymbol.bit ++ canonicalPaddingRaw x)
        (unaryMarkers w) [] [] []) := by
    simp [physicalPaddingRaw, paddingProgram, paddingCfg, paddingStacks,
      TM2.step, Function.update]
    funext k
    cases k <;> rfl
  have hstart' : ((fun o => o.bind (TM2.step paddingProgram))^[1])
      (some (paddingCfg .start default (physicalPaddingRaw w x)
        (unaryMarkers w) [] [] [])) =
      some (paddingCfg .copy default
        ((fixedBits w x.length).map SparseSymbol.bit ++ canonicalPaddingRaw x)
        (unaryMarkers w) [] [] []) := by simpa using hstart
  cases x with
  | nil =>
      have hword := padding_word_end w (fixedBits w 0) (by simp) []
      have hstartNil :
          ((fun o => o.bind (TM2.step paddingProgram))^[1])
            (some (paddingCfg .start default (physicalPaddingRaw w [])
              (unaryMarkers w) [] [] [])) =
          some (paddingCfg .copy default
            ((fixedBits w 0).map SparseSymbol.bit)
            (unaryMarkers w) [] [] []) := by
        simpa [canonicalPaddingRaw] using hstart'
      have h := chain_iterations _ hstartNil hword
      simpa [encodeWordList, encodeFixedWord, physicalPaddingRaw] using h
  | cons n x =>
      have hfirst := padding_word_more w (fixedBits w (n :: x).length)
        (by simp) (n.bits.map SparseSymbol.bit ++ canonicalPaddingRaw x) []
      have hout :
          ((.wordEnd ::
              List.replicate (w - (fixedBits w (n :: x).length).length)
                (.bit false)) ++
              (fixedBits w (n :: x).length).reverse.map SparseSymbol.bit) ++ [] =
            (encodeFixedWord w (n :: x).length).reverse := by
        simp [encodeFixedWord, List.reverse_append, List.map_reverse]
      rw [hout] at hfirst
      have htail := padding_words_run w (n :: x) hfit
        ((encodeFixedWord w (n :: x).length).reverse)
      simp [canonicalPaddingRaw] at htail
      have hwords := chain_iterations _ hfirst htail
      have h := chain_iterations _ hstart' hwords
      rw [show 1 + ((3 * w + 5) +
          (x.length + 1) * (3 * w + 5)) =
          1 + (x.length + 2) * (3 * w + 5) by ring] at h
      simpa [encodeWordList, encodeFixedWord, physicalPaddingRaw,
        canonicalPaddingRaw, List.reverse_append, List.append_assoc,
        Nat.add_mul, Nat.add_assoc, two_mul] using h

end Lax51Proofs.RamToTM
end

-- Module 397/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMPhysicalRawAssembly20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Lax51.BinaryWordEncoding Lax51.RamPolytime

inductive PhysicalRawStack | saved | raw | length | temp
  deriving DecidableEq, Fintype, Inhabited

inductive PhysicalRawLabel | reverseSaved | reverseLength | prependLength | finish | done
  deriving DecidableEq, Fintype, Inhabited

def physicalRawProgram : PhysicalRawLabel →
    TM2.Stmt (fun _ : PhysicalRawStack => SparseSymbol)
      PhysicalRawLabel SymbolMoveControl
  | .reverseSaved => symbolMoveIteration .saved .raw .reverseSaved .reverseLength
  | .reverseLength => symbolMoveIteration .length .temp .reverseLength .prependLength
  | .prependLength => symbolMoveIteration .temp .raw .prependLength .finish
  | .finish =>
      .push .raw (fun _ => .wordEnd) <|
      .goto fun _ => .done
  | .done => .halt

def physicalRawStacks (saved raw length temp : List SparseSymbol) :
    PhysicalRawStack → List SparseSymbol
  | .saved => saved
  | .raw => raw
  | .length => length
  | .temp => temp

def physicalRawCfg (label : PhysicalRawLabel)
    (saved raw length temp : List SparseSymbol) :
    TM2.Cfg (fun _ : PhysicalRawStack => SparseSymbol)
      PhysicalRawLabel SymbolMoveControl :=
  ⟨some label, default, physicalRawStacks saved raw length temp⟩

theorem physicalRaw_reverseSaved (saved raw length : List SparseSymbol) :
    ((fun o => o.bind (TM2.step physicalRawProgram))^[saved.length + 1])
      (some (physicalRawCfg .reverseSaved saved raw length [])) =
    some (physicalRawCfg .reverseLength [] (saved.reverse ++ raw) length []) := by
  induction saved generalizing raw with
  | nil =>
      simp [physicalRawProgram, physicalRawCfg, physicalRawStacks,
        symbolMoveIteration, TM2.step]
      decide
  | cons a saved ih =>
      have hs : TM2.step physicalRawProgram
          (physicalRawCfg .reverseSaved (a :: saved) raw length []) =
          some (physicalRawCfg .reverseSaved saved (a :: raw) length []) := by
        simp [physicalRawProgram, physicalRawCfg, physicalRawStacks,
          symbolMoveIteration, TM2.step, Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step physicalRawProgram))^[1])
          (some (physicalRawCfg .reverseSaved (a :: saved) raw length [])) =
          some (physicalRawCfg .reverseSaved saved (a :: raw) length []) := by simpa using hs
      have h := chain_iterations _ hs' (ih (a :: raw))
      rw [List.length_cons,
        show saved.length + 1 + 1 = 1 + (saved.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem physicalRaw_reverseLength_from (raw length temp : List SparseSymbol) :
    ((fun o => o.bind (TM2.step physicalRawProgram))^[length.length + 1])
      (some (physicalRawCfg .reverseLength [] raw length temp)) =
    some (physicalRawCfg .prependLength [] raw [] (length.reverse ++ temp)) := by
  induction length generalizing temp with
  | nil =>
      simp [physicalRawProgram, physicalRawCfg, physicalRawStacks,
        symbolMoveIteration, TM2.step]
      decide
  | cons a length ih =>
      have hs : TM2.step physicalRawProgram
          (physicalRawCfg .reverseLength [] raw (a :: length) temp) =
          some (physicalRawCfg .reverseLength [] raw length (a :: temp)) := by
        simp [physicalRawProgram, physicalRawCfg, physicalRawStacks,
          symbolMoveIteration, TM2.step, Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step physicalRawProgram))^[1])
          (some (physicalRawCfg .reverseLength [] raw (a :: length) temp)) =
          some (physicalRawCfg .reverseLength [] raw length (a :: temp)) := by simpa using hs
      have h := chain_iterations _ hs' (ih (a :: temp))
      rw [List.length_cons,
        show length.length + 1 + 1 = 1 + (length.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem physicalRaw_reverseLength (raw length : List SparseSymbol) :
    ((fun o => o.bind (TM2.step physicalRawProgram))^[length.length + 1])
      (some (physicalRawCfg .reverseLength [] raw length [])) =
    some (physicalRawCfg .prependLength [] raw [] length.reverse) := by
  simpa using physicalRaw_reverseLength_from raw length []

theorem physicalRaw_prependLength (raw temp : List SparseSymbol) :
    ((fun o => o.bind (TM2.step physicalRawProgram))^[temp.length + 1])
      (some (physicalRawCfg .prependLength [] raw [] temp)) =
    some (physicalRawCfg .finish [] (temp.reverse ++ raw) [] []) := by
  induction temp generalizing raw with
  | nil =>
      simp [physicalRawProgram, physicalRawCfg, physicalRawStacks,
        symbolMoveIteration, TM2.step]
      decide
  | cons a temp ih =>
      have hs : TM2.step physicalRawProgram
          (physicalRawCfg .prependLength [] raw [] (a :: temp)) =
          some (physicalRawCfg .prependLength [] (a :: raw) [] temp) := by
        simp [physicalRawProgram, physicalRawCfg, physicalRawStacks,
          symbolMoveIteration, TM2.step, Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step physicalRawProgram))^[1])
          (some (physicalRawCfg .prependLength [] raw [] (a :: temp))) =
          some (physicalRawCfg .prependLength [] (a :: raw) [] temp) := by simpa using hs
      have h := chain_iterations _ hs' (ih (a :: raw))
      rw [List.length_cons,
        show temp.length + 1 + 1 = 1 + (temp.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem physicalRaw_finish (raw : List SparseSymbol) :
    TM2.step physicalRawProgram (physicalRawCfg .finish [] raw [] []) =
      some (physicalRawCfg .done [] (.wordEnd :: raw) [] []) := by
  simp [physicalRawProgram, physicalRawCfg, physicalRawStacks, TM2.step,
    Function.update]
  funext k
  cases k <;> rfl

theorem physicalRaw_correct (saved length : List SparseSymbol) :
    ((fun o => o.bind (TM2.step physicalRawProgram))^[
        saved.length + 2 * length.length + 4])
      (some (physicalRawCfg .reverseSaved saved [] length [])) =
    some (physicalRawCfg .done []
      (.wordEnd :: length ++ saved.reverse) [] []) := by
  have h₁ := physicalRaw_reverseSaved saved [] length
  rw [List.append_nil] at h₁
  have h₂ := physicalRaw_reverseLength saved.reverse length
  have h₃ := physicalRaw_prependLength saved.reverse length.reverse
  rw [List.reverse_reverse] at h₃
  have h₄ :
      ((fun o => o.bind (TM2.step physicalRawProgram))^[1])
        (some (physicalRawCfg .finish [] (length ++ saved.reverse) [] [])) =
      some (physicalRawCfg .done []
        (.wordEnd :: length ++ saved.reverse) [] []) := by
    simpa using physicalRaw_finish (length ++ saved.reverse)
  have h := chain_iterations _ (chain_iterations _
    (chain_iterations _ h₁ h₂) h₃) h₄
  rw [List.length_reverse] at h
  have hsteps :
      saved.length + 1 + (length.length + 1) + (length.length + 1) + 1 =
        saved.length + 2 * length.length + 4 := by omega
  rw [hsteps] at h
  exact h

theorem physicalRaw_input_correct (w : Nat) (x : List Nat) :
    ((fun o => o.bind (TM2.step physicalRawProgram))^[
        bitSize x + 2 * w + 4])
      (some (physicalRawCfg .reverseSaved
        ((encode x).reverse.map sparseOfInputSymbol) []
        ((fixedBits w x.length).map SparseSymbol.bit) [])) =
    some (physicalRawCfg .done [] (physicalPaddingRaw w x) [] []) := by
  simpa [physicalPaddingRaw, canonicalPaddingRaw_eq, bitSize,
    List.length_map, List.length_reverse, List.map_reverse] using
    physicalRaw_correct ((encode x).reverse.map sparseOfInputSymbol)
      ((fixedBits w x.length).map SparseSymbol.bit)

end Lax51Proofs.RamToTM
end

-- Module 398/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFinalizeInputMacro20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive FinalizeInputStack | source | input
  deriving DecidableEq, Fintype, Inhabited

inductive FinalizeInputLabel | mark | move | done
  deriving DecidableEq, Fintype, Inhabited

def finalizeInputProgram : FinalizeInputLabel →
    TM2.Stmt (fun _ : FinalizeInputStack => SparseSymbol)
      FinalizeInputLabel SymbolMoveControl
  | .mark =>
      .push .source (fun _ => .inputEnd) <|
      .goto fun _ => .move
  | .move => symbolMoveIteration .source .input .move .done
  | .done => .halt

def finalizeInputStacks (source input : List SparseSymbol) :
    FinalizeInputStack → List SparseSymbol
  | .source => source
  | .input => input

def finalizeInputCfg (label : FinalizeInputLabel)
    (source input : List SparseSymbol) :
    TM2.Cfg (fun _ : FinalizeInputStack => SparseSymbol)
      FinalizeInputLabel SymbolMoveControl :=
  ⟨some label, default, finalizeInputStacks source input⟩

theorem finalizeInput_move (source input : List SparseSymbol) :
    ((fun o => o.bind (TM2.step finalizeInputProgram))^[source.length + 1])
      (some (finalizeInputCfg .move source input)) =
    some (finalizeInputCfg .done [] (source.reverse ++ input)) := by
  induction source generalizing input with
  | nil =>
      simp [finalizeInputProgram, finalizeInputCfg, finalizeInputStacks,
        symbolMoveIteration, TM2.step]
      decide
  | cons a source ih =>
      have hs : TM2.step finalizeInputProgram
          (finalizeInputCfg .move (a :: source) input) =
          some (finalizeInputCfg .move source (a :: input)) := by
        simp [finalizeInputProgram, finalizeInputCfg, finalizeInputStacks,
          symbolMoveIteration, TM2.step, Function.update]
        funext k
        cases k <;> rfl
      have hs' : ((fun o => o.bind (TM2.step finalizeInputProgram))^[1])
          (some (finalizeInputCfg .move (a :: source) input)) =
          some (finalizeInputCfg .move source (a :: input)) := by simpa using hs
      have h := chain_iterations _ hs' (ih (a :: input))
      rw [List.length_cons,
        show source.length + 1 + 1 = 1 + (source.length + 1) by omega]
      simpa [List.reverse_cons, List.append_assoc] using h

theorem finalizeInput_correct (payload : List SparseSymbol) :
    ((fun o => o.bind (TM2.step finalizeInputProgram))^[payload.length + 3])
      (some (finalizeInputCfg .mark payload [])) =
    some (finalizeInputCfg .done [] (payload.reverse ++ [.inputEnd])) := by
  have hmark :
      TM2.step finalizeInputProgram (finalizeInputCfg .mark payload []) =
        some (finalizeInputCfg .move (.inputEnd :: payload) []) := by
    simp [finalizeInputProgram, finalizeInputCfg, finalizeInputStacks, TM2.step]
    funext k
    cases k <;> rfl
  have hmark' : ((fun o => o.bind (TM2.step finalizeInputProgram))^[1])
      (some (finalizeInputCfg .mark payload [])) =
      some (finalizeInputCfg .move (.inputEnd :: payload) []) := by
    simpa using hmark
  have hmove := finalizeInput_move (.inputEnd :: payload) []
  have h := chain_iterations _ hmark' hmove
  have hsteps : 1 + ((.inputEnd :: payload).length + 1) =
      payload.length + 3 := by simp; omega
  rw [hsteps] at h
  simpa [List.reverse_cons, List.append_assoc] using h

theorem finalizeInput_encoded (w : Nat) (xs : List Nat) :
    ((fun o => o.bind (TM2.step finalizeInputProgram))^[
        (encodeWordList w xs).length + 3])
      (some (finalizeInputCfg .mark (encodeWordList w xs).reverse [])) =
    some (finalizeInputCfg .done [] (encodeInputStack w xs)) := by
  simpa [encodeInputStack] using finalizeInput_correct (encodeWordList w xs).reverse

end Lax51Proofs.RamToTM
end

-- Module 399/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMInputPreprocessorEmbedding20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Lax51.BinaryWordEncoding Lax51.RamPolytime

noncomputable section

def physicalRawWrapperRenaming : StackRenaming PhysicalRawStack CoreStack where
  encode
    | .saved => .work0
    | .raw => .work4
    | .length => .work6
    | .temp => .work2
  decode
    | .work0 => some .saved
    | .work4 => some .raw
    | .work6 => some .length
    | .work2 => some .temp
    | _ => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k <;> cases k' <;> simp_all

def moveWrapperLens {N : Nat} :
    StateLens SymbolMoveControl (FullInterpreterState N) :=
  FullInterpreterState.moveLens

def paddingWrapperRenaming : StackRenaming PaddingStack CoreStack where
  encode
    | .raw => .work4
    | .width => .work3
    | .counter => .work2
    | .backup => .work7
    | .output => .work5
  decode
    | .work4 => some .raw
    | .work3 => some .width
    | .work2 => some .counter
    | .work7 => some .backup
    | .work5 => some .output
    | _ => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k <;> cases k' <;> simp_all

def paddingWrapperLens {N : Nat} :
    StateLens PaddingControl (FullInterpreterState N) where
  get s := ⟨(FullInterpreterState.moveLens.get s).held, !s.lookupFound⟩
  put s c := FullInterpreterState.moveLens.put
    {s with lookupFound := !c.more} ⟨c.held⟩
  get_put := by
    intro s c
    rcases c with ⟨held, more⟩
    cases more <;> rfl
  put_get := by
    intro s
    cases s with
    | mk macros dispatch literal lookupFound subtractForceZero countdown =>
        cases lookupFound <;> rfl
  put_put := by
    intros
    simp [FullInterpreterState.moveLens, InterpreterMacroState.moveLens,
      FullInterpreterState.macroLens, StateLens.comp]

def finalizeInputWrapperRenaming :
    StackRenaming FinalizeInputStack CoreStack where
  encode
    | .source => .work5
    | .input => .input
  decode
    | .work5 => some .source
    | .input => some .input
    | _ => none
  decode_encode := by intro k; cases k <;> rfl
  encode_decode := by
    intro k' k h
    cases k <;> cases k' <;> simp_all

def physicalRawCoreProgram {N : Nat} : Sum PhysicalRawLabel Unit →
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) (Sum PhysicalRawLabel Unit)
      (FullInterpreterState N) :=
  lensSpliceProgram physicalRawWrapperRenaming moveWrapperLens
    physicalRawProgram .done () (fun _ => .halt)

def paddingCoreProgram {N : Nat} : Sum PaddingLabel Unit →
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) (Sum PaddingLabel Unit)
      (FullInterpreterState N) :=
  lensSpliceProgram paddingWrapperRenaming paddingWrapperLens
    paddingProgram .done () (fun _ => .halt)

def finalizeInputCoreProgram {N : Nat} : Sum FinalizeInputLabel Unit →
    TM2.Stmt (fun _ : CoreStack => SparseSymbol) (Sum FinalizeInputLabel Unit)
      (FullInterpreterState N) :=
  lensSpliceProgram finalizeInputWrapperRenaming moveWrapperLens
    finalizeInputProgram .done () (fun _ => .halt)

def collapseEmptyLabel {L : Type} : Sum L Empty → L
  | .inl label => label
  | .inr impossible => nomatch impossible

def liftCoreProgramSame {N : Nat} {L : Type}
    (program : L → TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N)) :
    L → TM2.Stmt WrapperAlphabet L (WrapperState N) :=
  fun label => mapLabelStmt collapseEmptyLabel
    (liftCoreStmt (X := Empty) (program label))

def liftCoreCfgSame {N : Nat} {L : Type}
    (cfg : TM2.Cfg (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (ambient : WrapperState N) (input output : List Symbol) :
    TM2.Cfg WrapperAlphabet L (WrapperState N) :=
  mapLabelCfg collapseEmptyLabel
    (liftCoreCfg (X := Empty) cfg ambient input output)

theorem iterate_liftCoreProgramSame {N n : Nat} {L : Type}
    (program : L → TM2.Stmt (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol) L
      (FullInterpreterState N))
    (ambient : WrapperState N) (input output : List Symbol)
    (hrun : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d) :
    ((fun o => o.bind (TM2.step (liftCoreProgramSame program)))^[n])
      (some (liftCoreCfgSame c ambient input output)) =
    some (liftCoreCfgSame d ambient input output) := by
  have hlift := iterate_liftCoreProgram program
    (fun impossible : Empty => nomatch impossible) c d ambient input output hrun
  have hmap := iterate_mapLabelProgram
    (liftCoreProgram program (fun impossible : Empty => nomatch impossible))
    (liftCoreProgramSame program) collapseEmptyLabel (by
      intro label
      cases label with
      | inl label => rfl
      | inr impossible => nomatch impossible)
    n (liftCoreCfg (X := Empty) c ambient input output)
  rw [hlift] at hmap
  exact hmap

def physicalRawWrapperProgram {N : Nat} :=
  liftCoreProgramSame (physicalRawCoreProgram (N := N))

def paddingWrapperProgram {N : Nat} :=
  liftCoreProgramSame (paddingCoreProgram (N := N))

def finalizeInputWrapperProgram {N : Nat} :=
  liftCoreProgramSame (finalizeInputCoreProgram (N := N))

theorem physicalRaw_wrapper_correct {N : Nat} (w : Nat) (x : List Nat)
    (state : WrapperState N)
    (ambient : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step physicalRawWrapperProgram))^[
        bitSize x + 2 * w + 5])
      (some (liftCoreCfgSame
        (lensRenamedCfg physicalRawWrapperRenaming moveWrapperLens
        (physicalRawCfg .reverseSaved
          ((encode x).reverse.map sparseOfInputSymbol) []
          ((fixedBits w x.length).map SparseSymbol.bit) []) state.core
          (fun k => ambient (.core k))) state (ambient .input) (ambient .output))) =
    some (liftCoreCfgSame
      (lensReturnCfg physicalRawWrapperRenaming moveWrapperLens ()
        (physicalRawCfg .done [] (physicalPaddingRaw w x) [] []) state.core
        (fun k => ambient (.core k))) state (ambient .input) (ambient .output)) := by
  have hcore := transport_lensHaltingMacro_and_return physicalRawWrapperRenaming
    moveWrapperLens physicalRawProgram .done (by rfl) () (fun _ => .halt)
    (physicalRaw_input_correct w x) rfl state.core (fun k => ambient (.core k))
  exact iterate_liftCoreProgramSame physicalRawCoreProgram _ _ state
    (ambient .input) (ambient .output) hcore

theorem padding_wrapper_correct {N : Nat} (w : Nat) (x : List Nat)
    (hlen : x.length < 2 ^ w) (hfit : ∀ n ∈ x, n < 2 ^ w)
    (state : WrapperState N)
    (ambient : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step paddingWrapperProgram))^[
        1 + (x.length + 1) * (3 * w + 5) + 1])
      (some (liftCoreCfgSame
        (lensRenamedCfg paddingWrapperRenaming paddingWrapperLens
        (paddingCfg .start default (physicalPaddingRaw w x)
          (unaryMarkers w) [] [] []) state.core (fun k => ambient (.core k)))
          state (ambient .input) (ambient .output))) =
    some (liftCoreCfgSame
      (lensReturnCfg paddingWrapperRenaming paddingWrapperLens ()
      (paddingCfg .done default [] (unaryMarkers w) [] []
        (encodeWordList w (x.length :: x)).reverse) state.core
        (fun k => ambient (.core k))) state (ambient .input) (ambient .output)) := by
  have hcore := transport_lensHaltingMacro_and_return paddingWrapperRenaming
    paddingWrapperLens paddingProgram .done (by rfl) () (fun _ => .halt)
    (padding_physical_input w x hlen hfit) rfl state.core
    (fun k => ambient (.core k))
  exact iterate_liftCoreProgramSame paddingCoreProgram _ _ state
    (ambient .input) (ambient .output) hcore

theorem finalizeInput_wrapper_correct {N : Nat} (w : Nat) (xs : List Nat)
    (state : WrapperState N)
    (ambient : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step finalizeInputWrapperProgram))^[
        (encodeWordList w xs).length + 4])
      (some (liftCoreCfgSame
        (lensRenamedCfg finalizeInputWrapperRenaming moveWrapperLens
          (finalizeInputCfg .mark (encodeWordList w xs).reverse []) state.core
          (fun k => ambient (.core k))) state (ambient .input) (ambient .output))) =
    some (liftCoreCfgSame
      (lensReturnCfg finalizeInputWrapperRenaming moveWrapperLens ()
        (finalizeInputCfg .done [] (encodeInputStack w xs)) state.core
        (fun k => ambient (.core k))) state (ambient .input) (ambient .output)) := by
  have hcore := transport_lensHaltingMacro_and_return finalizeInputWrapperRenaming
    moveWrapperLens finalizeInputProgram .done (by rfl) () (fun _ => .halt)
    (finalizeInput_encoded w xs) rfl state.core (fun k => ambient (.core k))
  exact iterate_liftCoreProgramSame finalizeInputCoreProgram _ _ state
    (ambient .input) (ambient .output) hcore

end

end Lax51Proofs.RamToTM
end

-- Module 400/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCoreInitialization20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

inductive CoreInitLabel | zeroCopy | zeroRestore | clearMultiplier | clearWidth | finish | done
  deriving DecidableEq, Fintype, Inhabited

def coreInitProgram {N : Nat} : CoreInitLabel →
    TM2.Stmt WrapperAlphabet CoreInitLabel (WrapperState N)
  | .zeroCopy =>
      .pop (.core .work3) (fun s a => {s with heldSparse := a}) <|
      .branch (fun s => s.heldSparse.isNone)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .zeroRestore)
        (.push (.core .accumulator) (fun _ => .bit false) <|
          .push (.core .work7) (fun s => s.heldSparse.getD default) <|
          .load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .zeroCopy)
  | .zeroRestore =>
      .pop (.core .work7) (fun s a => {s with heldSparse := a}) <|
      .branch (fun s => s.heldSparse.isNone)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .clearMultiplier)
        (.push (.core .work3) (fun s => s.heldSparse.getD default) <|
          .load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .zeroRestore)
  | .clearMultiplier =>
      .pop (.core .work1) (fun s a => {s with heldSparse := a}) <|
      .branch (fun s => s.heldSparse.isNone)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .clearWidth)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .clearMultiplier)
  | .clearWidth =>
      .pop (.core .work3) (fun s a => {s with heldSparse := a}) <|
      .branch (fun s => s.heldSparse.isNone)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .finish)
        (.load (fun s => {s with heldSparse := none}) <|
          .goto fun _ => .clearWidth)
  | .finish =>
      .push (.core .memory) (fun _ => .memoryEnd) <|
      .push (.core .output) (fun _ => .outputEnd) <|
      .load (fun _ => default) <|
      .goto fun _ => .done
  | .done => .halt

def coreInitCfg {N : Nat} (label : CoreInitLabel) (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.Cfg WrapperAlphabet CoreInitLabel (WrapperState N) :=
  ⟨some label, state, tapes⟩

theorem coreInit_zero_copy_from {N : Nat} (markers acc backup : List SparseSymbol)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[markers.length + 1])
      (some (coreInitCfg .zeroCopy state
        (Function.update
          (Function.update
            (Function.update tapes (.core .work3) markers)
            (.core .accumulator) acc)
          (.core .work7) backup))) =
    some (coreInitCfg .zeroRestore {state with heldSparse := none}
      (Function.update
        (Function.update
          (Function.update tapes (.core .work3) [])
          (.core .accumulator)
            (List.replicate markers.length (.bit false) ++ acc))
        (.core .work7) (markers.reverse ++ backup))) := by
  induction markers generalizing state acc backup with
  | nil =>
      simp [coreInitProgram, coreInitCfg, TM2.step, List.head?, List.tail,
        Option.isNone, Function.update]
  | cons marker markers ih =>
      have hs : TM2.step coreInitProgram
          (coreInitCfg .zeroCopy state
            (Function.update
              (Function.update
                (Function.update tapes (.core .work3) (marker :: markers))
                (.core .accumulator) acc)
              (.core .work7) backup)) =
          some (coreInitCfg .zeroCopy {state with heldSparse := none}
            (Function.update
              (Function.update
                (Function.update tapes (.core .work3) markers)
                (.core .accumulator) (.bit false :: acc))
              (.core .work7) (marker :: backup))) := by
        simp [coreInitProgram, coreInitCfg, TM2.step, Option.isNone,
          Option.getD, Function.update]
        funext k
        cases k with
        | input | output => rfl
        | core k => cases k <;> simp [Function.update]
      have hs' : ((fun o => o.bind (TM2.step coreInitProgram))^[1])
          (some (coreInitCfg .zeroCopy state
            (Function.update
              (Function.update
                (Function.update tapes (.core .work3) (marker :: markers))
                (.core .accumulator) acc)
              (.core .work7) backup))) =
          some (coreInitCfg .zeroCopy {state with heldSparse := none}
            (Function.update
              (Function.update
                (Function.update tapes (.core .work3) markers)
                (.core .accumulator) (.bit false :: acc))
              (.core .work7) (marker :: backup))) := by simpa using hs
      have hi := ih (.bit false :: acc) (marker :: backup)
        {state with heldSparse := none}
      have h := chain_iterations _ hs' hi
      rw [show 1 + (markers.length + 1) = markers.length + 1 + 1 by omega] at h
      have hout :
          coreInitCfg .zeroRestore {state with heldSparse := none}
            (Function.update
              (Function.update
                (Function.update tapes (.core .work3) [])
                (.core .accumulator)
                  (List.replicate markers.length (.bit false) ++
                    .bit false :: acc))
              (.core .work7) (markers.reverse ++ marker :: backup)) =
          coreInitCfg .zeroRestore {state with heldSparse := none}
            (Function.update
              (Function.update
                (Function.update tapes (.core .work3) [])
              (.core .accumulator)
                  (List.replicate (marker :: markers).length (.bit false) ++ acc))
              (.core .work7) ((marker :: markers).reverse ++ backup)) := by
        have hrep :
            List.replicate markers.length (.bit false) ++ .bit false :: acc =
              List.replicate (marker :: markers).length (.bit false) ++ acc := by
          change List.replicate markers.length (.bit false) ++
              ([.bit false] ++ acc) =
            List.replicate (markers.length + 1) (.bit false) ++ acc
          calc
            _ = (List.replicate markers.length (.bit false) ++
                [.bit false]) ++ acc := (List.append_assoc _ _ _).symm
            _ = _ := by
              rw [show [SparseSymbol.bit false] =
                List.replicate 1 (SparseSymbol.bit false) by rfl,
                List.replicate_append_replicate]
        apply congrArg (fun updated =>
          coreInitCfg .zeroRestore {state with heldSparse := none} updated)
        funext k
        cases k with
        | input | output => rfl
        | core k =>
            cases k <;>
              simp [List.reverse_cons, List.append_assoc, Function.update]
            case accumulator => simpa only [List.length_cons] using hrep
      rw [hout] at h
      exact h

theorem coreInit_zero_copy {N w : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (hacc : tapes (.core .accumulator) = [])
    (hbackup : tapes (.core .work7) = []) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[w + 1])
      (some (coreInitCfg .zeroCopy state
        (Function.update tapes (.core .work3) (unaryMarkers w)))) =
    some (coreInitCfg .zeroRestore {state with heldSparse := none}
      (Function.update
        (Function.update
          (Function.update tapes (.core .work3) [])
          (.core .accumulator) ((fixedBits w 0).map SparseSymbol.bit).reverse)
        (.core .work7) (unaryMarkers w).reverse)) := by
  have h := coreInit_zero_copy_from (N := N) (unaryMarkers w) [] [] state tapes
  rw [show (unaryMarkers w).length = w by simp [unaryMarkers]] at h
  have hstart :
      coreInitCfg .zeroCopy state
          (Function.update
            (Function.update
              (Function.update tapes (.core .work3) (unaryMarkers w))
              (.core .accumulator) [])
            (.core .work7) []) =
        coreInitCfg .zeroCopy state
          (Function.update tapes (.core .work3) (unaryMarkers w)) := by
    apply congrArg (fun updated => coreInitCfg .zeroCopy state updated)
    funext k
    cases k with
    | input | output => rfl
    | core k => cases k <;> simp [hacc, hbackup, Function.update]
  have hfinal :
      coreInitCfg .zeroRestore {state with heldSparse := none}
          (Function.update
            (Function.update
              (Function.update tapes (.core .work3) [])
              (.core .accumulator)
                (List.replicate w (.bit false) ++ []))
            (.core .work7) ((unaryMarkers w).reverse ++ [])) =
        coreInitCfg .zeroRestore {state with heldSparse := none}
          (Function.update
            (Function.update
              (Function.update tapes (.core .work3) [])
              (.core .accumulator)
                ((fixedBits w 0).map SparseSymbol.bit).reverse)
            (.core .work7) (unaryMarkers w).reverse) := by
    apply congrArg (fun updated =>
      coreInitCfg .zeroRestore {state with heldSparse := none} updated)
    funext k
    cases k with
    | input | output => rfl
    | core k =>
        cases k <;>
          simp [fixedBits_zero, List.reverse_replicate, Function.update]

  have hin := congrArg
    (fun cfg => ((fun o => o.bind (TM2.step coreInitProgram))^[w + 1]) cfg)
    (congrArg some hstart).symm
  exact hin.trans (h.trans (congrArg some hfinal))

theorem coreInit_zero_restore_from {N : Nat}
    (saved width : List SparseSymbol) (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[saved.length + 1])
      (some (coreInitCfg .zeroRestore state
        (Function.update
          (Function.update tapes (.core .work3) width)
          (.core .work7) saved))) =
    some (coreInitCfg .clearMultiplier {state with heldSparse := none}
      (Function.update
        (Function.update tapes (.core .work3) (saved.reverse ++ width))
        (.core .work7) [])) := by
  induction saved generalizing state width with
  | nil =>
      simp [coreInitProgram, coreInitCfg, TM2.step, List.head?, List.tail,
        Option.isNone, Function.update]
  | cons marker saved ih =>
      have hs : TM2.step coreInitProgram
          (coreInitCfg .zeroRestore state
            (Function.update
              (Function.update tapes (.core .work3) width)
              (.core .work7) (marker :: saved))) =
          some (coreInitCfg .zeroRestore {state with heldSparse := none}
            (Function.update
              (Function.update tapes (.core .work3) (marker :: width))
              (.core .work7) saved)) := by
        simp [coreInitProgram, coreInitCfg, TM2.step, Option.isNone,
          Option.getD, Function.update]
        funext k
        cases k with
        | input | output => rfl
        | core k => cases k <;> simp [Function.update]
      have hs' : ((fun o => o.bind (TM2.step coreInitProgram))^[1])
          (some (coreInitCfg .zeroRestore state
            (Function.update
              (Function.update tapes (.core .work3) width)
              (.core .work7) (marker :: saved)))) =
          some (coreInitCfg .zeroRestore {state with heldSparse := none}
            (Function.update
              (Function.update tapes (.core .work3) (marker :: width))
              (.core .work7) saved)) := by simpa using hs
      have hi := ih (marker :: width) {state with heldSparse := none}
      have h := chain_iterations _ hs' hi
      rw [show 1 + (saved.length + 1) = saved.length + 1 + 1 by omega] at h
      simpa [List.reverse_cons, List.append_assoc] using h

theorem coreInit_zero_restore {N w : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[w + 1])
      (some (coreInitCfg .zeroRestore state
        (Function.update
          (Function.update tapes (.core .work3) [])
          (.core .work7) (unaryMarkers w).reverse))) =
    some (coreInitCfg .clearMultiplier {state with heldSparse := none}
      (Function.update
        (Function.update tapes (.core .work3) (unaryMarkers w))
        (.core .work7) [])) := by
  have h := coreInit_zero_restore_from (N := N)
    (unaryMarkers w).reverse [] state tapes
  rw [show (unaryMarkers w).reverse.length = w by simp [unaryMarkers]] at h
  simpa using h

theorem coreInit_clearMultiplier {N : Nat} (state : WrapperState N)
    (xs : List SparseSymbol)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[xs.length + 1])
      (some (coreInitCfg .clearMultiplier state
        (Function.update tapes (.core .work1) xs))) =
    some (coreInitCfg .clearWidth {state with heldSparse := none}
      (Function.update tapes (.core .work1) [])) := by
  induction xs generalizing state with
  | nil =>
      simp [coreInitProgram, coreInitCfg, TM2.step, List.head?, List.tail,
        Option.isNone, Function.update]
  | cons x xs ih =>
      have hs : TM2.step coreInitProgram
          (coreInitCfg .clearMultiplier state
            (Function.update tapes (.core .work1) (x :: xs))) =
          some (coreInitCfg .clearMultiplier {state with heldSparse := none}
            (Function.update tapes (.core .work1) xs)) := by
        simp [coreInitProgram, coreInitCfg, TM2.step, Option.isNone,
          Function.update]
      have hs' : ((fun o => o.bind (TM2.step coreInitProgram))^[1])
          (some (coreInitCfg .clearMultiplier state
            (Function.update tapes (.core .work1) (x :: xs)))) =
          some (coreInitCfg .clearMultiplier {state with heldSparse := none}
            (Function.update tapes (.core .work1) xs)) := by simpa using hs
      have h := chain_iterations _ hs' (ih {state with heldSparse := none})
      rw [show 1 + (xs.length + 1) = xs.length + 1 + 1 by omega] at h
      exact h

theorem coreInit_clearWidth {N w : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[w + 1])
      (some (coreInitCfg .clearWidth state
        (Function.update tapes (.core .work3) (unaryMarkers w)))) =
    some (coreInitCfg .finish {state with heldSparse := none}
      (Function.update tapes (.core .work3) [])) := by
  induction w generalizing state with
  | zero =>
      simp [unaryMarkers, coreInitProgram, coreInitCfg, TM2.step, List.head?,
        List.tail, Option.isNone, Function.update]
  | succ w ih =>
      have hs : TM2.step coreInitProgram
          (coreInitCfg .clearWidth state
            (Function.update tapes (.core .work3) (unaryMarkers (w + 1)))) =
          some (coreInitCfg .clearWidth {state with heldSparse := none}
            (Function.update tapes (.core .work3) (unaryMarkers w))) := by
        simp [unaryMarkers, List.replicate_succ, coreInitProgram, coreInitCfg,
          TM2.step, List.head?, List.tail, Option.isNone, Function.update]
      have hs' : ((fun o => o.bind (TM2.step coreInitProgram))^[1])
          (some (coreInitCfg .clearWidth state
            (Function.update tapes (.core .work3) (unaryMarkers (w + 1))))) =
          some (coreInitCfg .clearWidth {state with heldSparse := none}
            (Function.update tapes (.core .work3) (unaryMarkers w))) := by
        simpa using hs
      have h := chain_iterations _ hs' (ih {state with heldSparse := none})
      rw [show 1 + (w + 1) = w + 1 + 1 by omega] at h
      exact h

theorem coreInit_finish {N : Nat} (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.step coreInitProgram (coreInitCfg .finish state tapes) =
    some (coreInitCfg .done default
      (Function.update
        (Function.update tapes (.core .memory)
          (.memoryEnd :: tapes (.core .memory)))
        (.core .output) (.outputEnd :: tapes (.core .output)))) := by
  simp [coreInitProgram, coreInitCfg, TM2.step]

def coreInitFinalStacks (w : Nat)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (k : WrapperStack) → List (WrapperAlphabet k) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update tapes (.core .accumulator)
              ((fixedBits w 0).map SparseSymbol.bit))
            (.core .work1) [])
          (.core .work3) [])
        (.core .work7) [])
      (.core .memory) [.memoryEnd])
    (.core .output) [.outputEnd]

theorem coreInit_correct {N w : Nat} (state : WrapperState N)
    (multiplier : List SparseSymbol)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (hacc : tapes (.core .accumulator) = [])
    (hbackup : tapes (.core .work7) = [])
    (hmemory : tapes (.core .memory) = [])
    (houtput : tapes (.core .output) = []) :
    ((fun o => o.bind (TM2.step coreInitProgram))^[
        3 * w + multiplier.length + 5])
      (some (coreInitCfg .zeroCopy state
        (Function.update
          (Function.update tapes (.core .work1) multiplier)
          (.core .work3) (unaryMarkers w)))) =
    some (coreInitCfg .done default (coreInitFinalStacks w tapes)) := by
  let startStacks := Function.update tapes (.core .work1) multiplier
  have hcopy := coreInit_zero_copy (N := N) (w := w) state startStacks
    (by simp [startStacks, hacc]) (by simp [startStacks, hbackup])
  have hrestore := coreInit_zero_restore (N := N) (w := w)
    {state with heldSparse := none}
    (Function.update startStacks (.core .accumulator)
      ((fixedBits w 0).map SparseSymbol.bit).reverse)
  have hclear1 := coreInit_clearMultiplier (N := N)
    {state with heldSparse := none} multiplier
    (Function.update
      (Function.update startStacks (.core .accumulator)
        ((fixedBits w 0).map SparseSymbol.bit).reverse)
      (.core .work3) (unaryMarkers w))
  have hclear3 := coreInit_clearWidth (N := N) (w := w)
    {state with heldSparse := none}
    (Function.update
      (Function.update
        (Function.update startStacks (.core .accumulator)
          ((fixedBits w 0).map SparseSymbol.bit).reverse)
        (.core .work1) [])
      (.core .work7) [])
  have hfinish := coreInit_finish (N := N)
    {state with heldSparse := none}
    (Function.update
      (Function.update
        (Function.update
          (Function.update startStacks (.core .accumulator)
            ((fixedBits w 0).map SparseSymbol.bit).reverse)
          (.core .work1) [])
        (.core .work7) [])
      (.core .work3) [])
  have htapes₁ :
      Function.update
          (Function.update
            (Function.update startStacks (.core .work3) [])
            (.core .accumulator) ((fixedBits w 0).map SparseSymbol.bit).reverse)
          (.core .work7) (unaryMarkers w).reverse =
        Function.update
          (Function.update
            (Function.update startStacks (.core .accumulator)
              ((fixedBits w 0).map SparseSymbol.bit).reverse)
            (.core .work3) [])
          (.core .work7) (unaryMarkers w).reverse := by
    funext k
    cases k with
    | input | output => rfl
    | core k => cases k <;> simp [Function.update]
  rw [← htapes₁] at hrestore
  have htapes₂ :
      Function.update
          (Function.update
            (Function.update startStacks (.core .accumulator)
              ((fixedBits w 0).map SparseSymbol.bit).reverse)
            (.core .work3) (unaryMarkers w))
          (.core .work7) [] =
        Function.update
          (Function.update
            (Function.update startStacks (.core .accumulator)
              ((fixedBits w 0).map SparseSymbol.bit).reverse)
            (.core .work3) (unaryMarkers w))
          (.core .work1) multiplier := by
    funext k
    cases k with
    | input | output => rfl
    | core k => cases k <;> simp [startStacks, hbackup, Function.update]
  rw [← htapes₂] at hclear1
  have htapes₃ :
      Function.update
          (Function.update
            (Function.update startStacks (.core .accumulator)
              ((fixedBits w 0).map SparseSymbol.bit).reverse)
            (.core .work3) (unaryMarkers w))
          (.core .work1) [] =
        Function.update
          (Function.update
            (Function.update
              (Function.update startStacks (.core .accumulator)
                ((fixedBits w 0).map SparseSymbol.bit).reverse)
              (.core .work1) [])
            (.core .work7) [])
          (.core .work3) (unaryMarkers w) := by
    funext k
    cases k with
    | input | output => rfl
    | core k => cases k <;> simp [startStacks, hbackup, Function.update]
  rw [← htapes₃] at hclear3
  have hfinish' :
      ((fun o => o.bind (TM2.step coreInitProgram))^[1])
        (some (coreInitCfg .finish {state with heldSparse := none}
          (Function.update
            (Function.update
              (Function.update
                (Function.update startStacks (.core .accumulator)
                  ((fixedBits w 0).map SparseSymbol.bit).reverse)
                (.core .work1) [])
              (.core .work7) [])
            (.core .work3) []))) =
      some (coreInitCfg .done default
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update startStacks (.core .accumulator)
                    ((fixedBits w 0).map SparseSymbol.bit).reverse)
                  (.core .work1) [])
                (.core .work7) [])
              (.core .work3) [])
            (.core .memory) (.memoryEnd ::
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update startStacks (.core .accumulator)
                      ((fixedBits w 0).map SparseSymbol.bit).reverse)
                    (.core .work1) [])
                  (.core .work7) [])
                (.core .work3) []) (.core .memory)))
          (.core .output) (.outputEnd ::
            (Function.update
              (Function.update
                (Function.update
                  (Function.update startStacks (.core .accumulator)
                    ((fixedBits w 0).map SparseSymbol.bit).reverse)
                  (.core .work1) [])
                (.core .work7) [])
              (.core .work3) []) (.core .output)))) := by
    simpa using hfinish
  have h := chain_iterations _ (chain_iterations _ (chain_iterations _
    (chain_iterations _ hcopy hrestore) hclear1) hclear3) hfinish'
  simp [startStacks, coreInitFinalStacks, fixedBits_zero,
    List.reverse_replicate, hmemory, houtput, Nat.add_assoc] at h
  have hsteps :
      w + (1 + (w + (1 + (multiplier.length + (1 + (w + 2)))))) =
        3 * w + multiplier.length + 5 := by omega
  rw [hsteps] at h
  have htapesFinal :
      Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update tapes (.core .work1) multiplier)
                    (.core .accumulator)
                      (List.replicate w (.bit false)))
                  (.core .work1) [])
                (.core .work7) [])
              (.core .work3) [])
            (.core .memory) [.memoryEnd])
          (.core .output) [.outputEnd] =
        coreInitFinalStacks w tapes := by
    funext k
    cases k with
    | input | output => rfl
    | core k => cases k <;>
        simp [coreInitFinalStacks, fixedBits_zero, List.reverse_replicate,
          hacc, hbackup, hmemory, houtput, Function.update]
  exact h.trans (congrArg some
    (congrArg (fun updated => coreInitCfg .done default updated) htapesFinal))

end Lax51Proofs.RamToTM
end

-- Module 401/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMFullInputPreprocessor20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2
open Polynomial
open Lax51.BinaryWordEncoding Lax51.RamPolytime

noncomputable section

abbrev FullInputLabel (p : Polynomial Nat) :=
  Sum (InputWidthLabel p)
    (Sum LengthPrefixLabel
      (Sum PhysicalRawLabel
        (Sum PaddingLabel (Sum FinalizeInputLabel (Sum CoreInitLabel Unit)))))

def fullInputProgram {N : Nat} (p : Polynomial Nat) : FullInputLabel p →
    TM2.Stmt WrapperAlphabet (FullInputLabel p) (WrapperState N)
  | .inl (.inr (.inr .ready)) =>
      .load (fun s => {s with core := unaryZeroWrapperLens.put s.core default}) <|
      .goto fun _ => .inr (.inl (.inl .copy))
  | .inl label => mapLabelStmt Sum.inl (inputWidthProgram p label)
  | .inr (.inl (.inr (.inr ()))) =>
      .goto fun _ => .inr (.inr (.inl .reverseSaved))
  | .inr (.inl label) =>
      mapLabelStmt (fun next => .inr (.inl next)) (lengthPrefixProgram label)
  | .inr (.inr (.inl .done)) =>
      .goto fun _ => .inr (.inr (.inr (.inl .start)))
  | .inr (.inr (.inl label)) =>
      mapLabelStmt (fun next => match next with
        | .inl phaseLabel => .inr (.inr (.inl phaseLabel))
        | .inr () => .inr (.inr (.inr (.inl .start))))
        ((physicalRawWrapperProgram (N := N)) (.inl label))
  | .inr (.inr (.inr (.inl .done))) =>
      .goto fun _ => .inr (.inr (.inr (.inr (.inl .mark))))
  | .inr (.inr (.inr (.inl label))) =>
      mapLabelStmt (fun next => match next with
        | .inl phaseLabel => .inr (.inr (.inr (.inl phaseLabel)))
        | .inr () => .inr (.inr (.inr (.inr (.inl .mark)))))
        ((paddingWrapperProgram (N := N)) (.inl label))
  | .inr (.inr (.inr (.inr (.inl .done)))) =>
      .goto fun _ => .inr (.inr (.inr (.inr (.inr (.inl .zeroCopy)))))
  | .inr (.inr (.inr (.inr (.inl label)))) =>
      mapLabelStmt (fun next => match next with
        | .inl phaseLabel => .inr (.inr (.inr (.inr (.inl phaseLabel))))
        | .inr () => .inr (.inr (.inr (.inr (.inr (.inl .zeroCopy))))))
        ((finalizeInputWrapperProgram (N := N)) (.inl label))
  | .inr (.inr (.inr (.inr (.inr (.inl .done))))) =>
      .goto fun _ => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  | .inr (.inr (.inr (.inr (.inr (.inl label))))) =>
      mapLabelStmt
        (fun next => .inr (.inr (.inr (.inr (.inr (.inl next))))))
        (coreInitProgram label)
  | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .halt

def fullInputCfg {N : Nat} {p : Polynomial Nat} (label : FullInputLabel p)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  ⟨some label, state, tapes⟩

def embedWidthFull {p : Polynomial Nat} : InputWidthLabel p → FullInputLabel p :=
  Sum.inl

def embedLengthFull {p : Polynomial Nat} : LengthPrefixLabel → FullInputLabel p :=
  fun label => .inr (.inl label)

theorem fullInput_lift_width {N : Nat} (p : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet (InputWidthLabel p) (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step (inputWidthProgram p)))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[steps])
      (some (mapLabelCfg embedWidthFull c)) =
    some (mapLabelCfg embedWidthFull d) := by
  apply iterate_mapLabelProgram_until_exit (inputWidthProgram p)
    (fullInputProgram p) embedWidthFull ?_ hrun hd
  intro label hnonhalt
  rcases label with scan | power
  · cases scan <;>
      simp [embedWidthFull, fullInputProgram, inputWidthProgram, mapLabelStmt]
        at hnonhalt ⊢
  · rcases power with power | boundary
    · simp [embedWidthFull, fullInputProgram, inputWidthProgram, mapLabelStmt,
        mapLabelStmt_comp, Function.comp_def]
    · cases boundary <;>
        simp [embedWidthFull, fullInputProgram, inputWidthProgram, mapLabelStmt,
          mapLabelStmt_comp, Function.comp_def, widthPowerCoreSpliceProgram,
          widthBoundaryCoreProgram, lensSpliceProgram, liftCoreStmt,
          lensRenameStmt] at hnonhalt ⊢

theorem fullInput_lift_length {N : Nat} (p : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet LengthPrefixLabel (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step lengthPrefixProgram))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[steps])
      (some (mapLabelCfg embedLengthFull c)) =
    some (mapLabelCfg embedLengthFull d) := by
  apply iterate_mapLabelProgram_until_exit lengthPrefixProgram
    (fullInputProgram p) embedLengthFull ?_ hrun hd
  intro label hnonhalt
  rcases label with zero | tail
  · cases zero <;>
      simp [embedLengthFull, fullInputProgram, lengthPrefixProgram, mapLabelStmt,
        mapLabelStmt_comp, Function.comp_def, lensRenameStmt] at hnonhalt ⊢
  · rcases tail with count | unit
    · rcases count with inc | outer
      · cases inc <;>
          simp [embedLengthFull, fullInputProgram, lengthPrefixProgram,
            mapLabelStmt, mapLabelStmt_comp, Function.comp_def,
            lensRenameStmt] at hnonhalt ⊢
      · cases outer <;>
          simp [embedLengthFull, fullInputProgram, lengthPrefixProgram,
            mapLabelStmt, mapLabelStmt_comp, Function.comp_def,
            lensRenameStmt] at hnonhalt ⊢
    · cases unit
      simp [embedLengthFull, fullInputProgram, lengthPrefixProgram] at hnonhalt

def embedRawFull {p : Polynomial Nat} :
    Sum PhysicalRawLabel Unit → FullInputLabel p
  | .inl label => .inr (.inr (.inl label))
  | .inr () => .inr (.inr (.inr (.inl .start)))

def embedPaddingFull {p : Polynomial Nat} :
    Sum PaddingLabel Unit → FullInputLabel p
  | .inl label => .inr (.inr (.inr (.inl label)))
  | .inr () => .inr (.inr (.inr (.inr (.inl .mark))))

def embedFinalizeFull {p : Polynomial Nat} :
    Sum FinalizeInputLabel Unit → FullInputLabel p
  | .inl label => .inr (.inr (.inr (.inr (.inl label))))
  | .inr () => .inr (.inr (.inr (.inr (.inr (.inl .zeroCopy)))))

def embedCoreInitFull {p : Polynomial Nat} : CoreInitLabel → FullInputLabel p :=
  fun label => .inr (.inr (.inr (.inr (.inr (.inl label)))))

theorem fullInput_lift_raw {N : Nat} (p : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet (Sum PhysicalRawLabel Unit) (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step physicalRawWrapperProgram))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[steps])
      (some (mapLabelCfg embedRawFull c)) =
    some (mapLabelCfg embedRawFull d) := by
  apply iterate_mapLabelProgram_until_exit physicalRawWrapperProgram
    (fullInputProgram p) embedRawFull ?_ hrun hd
  intro label hnonhalt
  rcases label with phaseLabel | unit
  · cases phaseLabel <;>
      simp [physicalRawWrapperProgram, physicalRawCoreProgram,
        liftCoreProgramSame, liftCoreStmt, collapseEmptyLabel,
        lensSpliceProgram, embedRawFull, fullInputProgram, mapLabelStmt,
        mapLabelStmt_comp, Function.comp_def, lensRenameStmt] at hnonhalt ⊢
  · cases unit
    exact (hnonhalt (by simp [physicalRawWrapperProgram, physicalRawCoreProgram,
      liftCoreProgramSame, liftCoreStmt, collapseEmptyLabel,
      lensSpliceProgram, mapLabelStmt])).elim

theorem fullInput_lift_padding {N : Nat} (p : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet (Sum PaddingLabel Unit) (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step paddingWrapperProgram))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[steps])
      (some (mapLabelCfg embedPaddingFull c)) =
    some (mapLabelCfg embedPaddingFull d) := by
  apply iterate_mapLabelProgram_until_exit paddingWrapperProgram
    (fullInputProgram p) embedPaddingFull ?_ hrun hd
  intro label hnonhalt
  rcases label with phaseLabel | unit
  · cases phaseLabel <;>
      simp [paddingWrapperProgram, paddingCoreProgram, liftCoreProgramSame,
        liftCoreStmt, collapseEmptyLabel, lensSpliceProgram, embedPaddingFull,
        fullInputProgram, mapLabelStmt, mapLabelStmt_comp, Function.comp_def,
        lensRenameStmt] at hnonhalt ⊢
  · cases unit
    exact (hnonhalt (by simp [paddingWrapperProgram, paddingCoreProgram,
      liftCoreProgramSame, liftCoreStmt, collapseEmptyLabel,
      lensSpliceProgram, mapLabelStmt])).elim

theorem fullInput_lift_finalize {N : Nat} (p : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet (Sum FinalizeInputLabel Unit)
      (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step finalizeInputWrapperProgram))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[steps])
      (some (mapLabelCfg embedFinalizeFull c)) =
    some (mapLabelCfg embedFinalizeFull d) := by
  apply iterate_mapLabelProgram_until_exit finalizeInputWrapperProgram
    (fullInputProgram p) embedFinalizeFull ?_ hrun hd
  intro label hnonhalt
  rcases label with phaseLabel | unit
  · cases phaseLabel <;>
      simp [finalizeInputWrapperProgram, finalizeInputCoreProgram,
        liftCoreProgramSame, liftCoreStmt, collapseEmptyLabel,
        lensSpliceProgram, embedFinalizeFull, fullInputProgram, mapLabelStmt,
        mapLabelStmt_comp, Function.comp_def, lensRenameStmt] at hnonhalt ⊢
  · cases unit
    exact (hnonhalt (by simp [finalizeInputWrapperProgram,
      finalizeInputCoreProgram, liftCoreProgramSame, liftCoreStmt,
      collapseEmptyLabel, lensSpliceProgram, mapLabelStmt])).elim

theorem fullInput_lift_coreInit {N : Nat} (p : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet CoreInitLabel (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step coreInitProgram))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[steps])
      (some (mapLabelCfg embedCoreInitFull c)) =
    some (mapLabelCfg embedCoreInitFull d) := by
  apply iterate_mapLabelProgram_until_exit coreInitProgram
    (fullInputProgram p) embedCoreInitFull ?_ hrun hd
  intro label hnonhalt
  cases label <;>
    simp [embedCoreInitFull, fullInputProgram, coreInitProgram, mapLabelStmt]
      at hnonhalt ⊢

def fullInputWidthFinal {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  mapLabelCfg embedWidthFull
    (inputWidthReadyCfg p (bitSize x) {state with heldInput := none}
      (inputWidthScannedStacks (encode x)))

def resetLengthPrefixState {N : Nat} (state : WrapperState N) :
    WrapperState N :=
  {state with core := unaryZeroWrapperLens.put state.core default}

def fullInputLengthStart {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputWidthFinal p x state
  mapLabelCfg embedLengthFull
    (lengthPrefixCfg (.inl .copy) (resetLengthPrefixState c.var)
      (lengthPrefixInitialStacks (simulationWordWidth p x) x.length c.stk))

theorem fullInput_width_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
        4 * bitSize x + (simpleMajorantEvalCostPolynomial p).eval (bitSize x) + 5])
      (some (fullInputCfg (.inl (.inl .scan)) {state with heldInput := none}
        (inputWidthInitialStacks (encode x)))) =
    some (fullInputWidthFinal p x state) := by
  apply fullInput_lift_width p
    (inputWidth_complete_run (N := N) p x state) rfl

theorem fullInput_width_bridge {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    TM2.step (fullInputProgram p) (fullInputWidthFinal p x state) =
    some (fullInputCfg (.inr (.inl (.inl .copy)))
      (resetLengthPrefixState (fullInputWidthFinal p x state).var)
      (fullInputWidthFinal p x state).stk) := by
  rfl

theorem fullInput_width_bridge_start {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    TM2.step (fullInputProgram p) (fullInputWidthFinal p x state) =
    some (fullInputLengthStart p x state) := by
  rw [fullInput_width_bridge]
  apply congrArg some
  simp only [fullInputLengthStart, fullInputCfg, mapLabelCfg,
    lengthPrefixCfg, resetLengthPrefixState]
  congr 1
  funext k
  cases k with
  | input | output => rfl
  | core k =>
      cases k <;>
        simp [lengthPrefixInitialStacks, fullInputWidthFinal,
          inputWidthReadyCfg, inputWidthPowerFinalCfg, liftCoreCfg,
          wrapperCoreStacks, lensReturnCfg, lensRenamedCfg, renamedStacks,
          unaryPowerWrapperRenaming, unaryMulCoreRenaming, unaryMulStacks,
          unaryPowerCfg, inputWidthScannedStacks, inputSeparatorCount_encode,
          unaryMarkers, simulationWordWidth, List.replicate_succ,
          Function.update] <;> rfl

def fullInputLengthFinal {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputWidthFinal p x state
  mapLabelCfg embedLengthFull
    (lengthPrefixCfg (.inr (.inr ()))
      (lengthPrefixFinalState c.var)
      (lengthPrefixFinalStacks (simulationWordWidth p x) x.length c.stk))

theorem fullInput_length_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
        2 * simulationWordWidth p x + 3 +
          (x.length * (2 * simulationWordWidth p x + 4) + 2)])
      (some (fullInputLengthStart p x state)) =
    some (fullInputLengthFinal p x state) := by
  let c := fullInputWidthFinal p x state
  have hlocal := lengthPrefix_complete
    (N := N) (w := simulationWordWidth p x) (count := x.length)
    c.var c.stk
  have hlift := fullInput_lift_length p hlocal rfl
  exact hlift

theorem fullInput_length_bridge {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    TM2.step (fullInputProgram p) (fullInputLengthFinal p x state) =
    some (fullInputCfg (.inr (.inr (.inl .reverseSaved)))
      (fullInputLengthFinal p x state).var
      (fullInputLengthFinal p x state).stk) := by
  rfl

def fullInputRawStart {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputLengthFinal p x state
  mapLabelCfg embedRawFull
    (liftCoreCfgSame
      (lensRenamedCfg physicalRawWrapperRenaming moveWrapperLens
        (physicalRawCfg .reverseSaved
          ((encode x).reverse.map sparseOfInputSymbol) []
          ((fixedBits (simulationWordWidth p x) x.length).map
            SparseSymbol.bit) [])
        c.var.core (fun k => c.stk (.core k)))
      c.var (c.stk .input) (c.stk .output))

theorem fullInput_length_bridge_start {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    TM2.step (fullInputProgram p) (fullInputLengthFinal p x state) =
    some (fullInputRawStart p x state) := by
  rw [fullInput_length_bridge]
  apply congrArg some
  simp only [fullInputRawStart, fullInputCfg, mapLabelCfg, liftCoreCfgSame,
    liftCoreCfg, lensRenamedCfg, physicalRawCfg]
  congr 1
  funext k
  cases k with
  | input | output => rfl
  | core k =>
      cases k <;>
        simp [wrapperCoreStacks, renamedStacks, physicalRawWrapperRenaming,
          physicalRawStacks, fullInputLengthFinal, lengthPrefixCfg,
          lengthPrefixFinalStacks, fullInputWidthFinal, inputWidthReadyCfg,
          inputWidthPowerFinalCfg, liftCoreCfg, lensReturnCfg,
          lensRenamedCfg, unaryMulCoreRenaming, unaryPowerCfg,
          unaryMulStacks, inputWidthScannedStacks, simulationWordWidth,
          Function.update] <;> rfl

def fullInputRawFinal {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputLengthFinal p x state
  mapLabelCfg embedRawFull
    (liftCoreCfgSame
      (lensReturnCfg physicalRawWrapperRenaming moveWrapperLens ()
        (physicalRawCfg .done []
          (physicalPaddingRaw (simulationWordWidth p x) x) [] [])
        c.var.core (fun k => c.stk (.core k)))
      c.var (c.stk .input) (c.stk .output))

theorem fullInput_raw_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
        bitSize x + 2 * simulationWordWidth p x + 5])
      (some (fullInputRawStart p x state)) =
    some (fullInputRawFinal p x state) := by
  let c := fullInputLengthFinal p x state
  have hlocal := physicalRaw_wrapper_correct
    (N := N) (simulationWordWidth p x) x c.var c.stk
  have hlift := fullInput_lift_raw p hlocal rfl
  exact hlift

def fullInputPaddingFinal {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputRawFinal p x state
  let w := simulationWordWidth p x
  mapLabelCfg embedPaddingFull
    (liftCoreCfgSame
      (lensReturnCfg paddingWrapperRenaming paddingWrapperLens ()
        (paddingCfg .done default [] (unaryMarkers w) [] []
          (encodeWordList w (x.length :: x)).reverse)
        c.var.core (fun k => c.stk (.core k)))
      c.var (c.stk .input) (c.stk .output))

def fullInputPaddingStart {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputRawFinal p x state
  let w := simulationWordWidth p x
  mapLabelCfg embedPaddingFull
    (liftCoreCfgSame
      (lensRenamedCfg paddingWrapperRenaming paddingWrapperLens
        (paddingCfg .start default (physicalPaddingRaw w x)
          (unaryMarkers w) [] [] [])
        c.var.core (fun k => c.stk (.core k)))
      c.var (c.stk .input) (c.stk .output))

theorem fullInputRawFinal_eq_paddingStart {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    fullInputRawFinal p x state = fullInputPaddingStart p x state := by
  simp only [fullInputPaddingStart, fullInputRawFinal, mapLabelCfg,
    liftCoreCfgSame, liftCoreCfg, lensReturnCfg, lensRenamedCfg,
    physicalRawCfg, paddingCfg]
  congr 1
  funext k
  cases k with
  | input | output => rfl
  | core k => cases k <;>
      simp [wrapperCoreStacks, renamedStacks, physicalRawWrapperRenaming,
        paddingWrapperRenaming, physicalRawStacks, paddingStacks,
        Function.update] <;> rfl

theorem fullInput_padding_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N)
    (hlen : x.length < 2 ^ simulationWordWidth p x)
    (hfit : ∀ n ∈ x, n < 2 ^ simulationWordWidth p x) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
        1 + (x.length + 1) * (3 * simulationWordWidth p x + 5) + 1])
      (some (fullInputPaddingStart p x state)) =
    some (fullInputPaddingFinal p x state) := by
  let c := fullInputRawFinal p x state
  let w := simulationWordWidth p x
  have hlocal := padding_wrapper_correct
    (N := N) w x hlen hfit c.var c.stk
  have hlift := fullInput_lift_padding p hlocal rfl
  exact hlift

def fullInputFinalizeFinal {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputPaddingFinal p x state
  let w := simulationWordWidth p x
  mapLabelCfg embedFinalizeFull
    (liftCoreCfgSame
      (lensReturnCfg finalizeInputWrapperRenaming moveWrapperLens ()
        (finalizeInputCfg .done [] (encodeInputStack w (x.length :: x)))
        c.var.core (fun k => c.stk (.core k)))
      c.var (c.stk .input) (c.stk .output))

def fullInputFinalizeStart {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputPaddingFinal p x state
  let w := simulationWordWidth p x
  mapLabelCfg embedFinalizeFull
    (liftCoreCfgSame
      (lensRenamedCfg finalizeInputWrapperRenaming moveWrapperLens
        (finalizeInputCfg .mark (encodeWordList w (x.length :: x)).reverse [])
        c.var.core (fun k => c.stk (.core k)))
      c.var (c.stk .input) (c.stk .output))

theorem fullInputPaddingFinal_eq_finalizeStart {N : Nat}
    (p : Polynomial Nat) (x : List Nat) (state : WrapperState N) :
    fullInputPaddingFinal p x state = fullInputFinalizeStart p x state := by
  simp only [fullInputFinalizeStart, fullInputPaddingFinal, mapLabelCfg,
    liftCoreCfgSame, liftCoreCfg, lensReturnCfg, lensRenamedCfg,
    paddingCfg, finalizeInputCfg]
  congr 1
  funext k
  cases k with
  | input | output => rfl
  | core k => cases k <;>
      simp [wrapperCoreStacks, renamedStacks, paddingWrapperRenaming,
        finalizeInputWrapperRenaming, paddingStacks, finalizeInputStacks,
        encodeInputStack, Function.update] <;> rfl

theorem fullInput_finalize_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
        (encodeWordList (simulationWordWidth p x) (x.length :: x)).length + 4])
      (some (fullInputFinalizeStart p x state)) =
    some (fullInputFinalizeFinal p x state) := by
  let c := fullInputPaddingFinal p x state
  let w := simulationWordWidth p x
  have hlocal := finalizeInput_wrapper_correct
    (N := N) w (x.length :: x) c.var c.stk
  have hlift := fullInput_lift_finalize p hlocal rfl
  exact hlift

def fullInputCoreFinal {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputFinalizeFinal p x state
  mapLabelCfg embedCoreInitFull
    (coreInitCfg .done default
      (coreInitFinalStacks (simulationWordWidth p x) c.stk))

def fullInputCoreStart {N : Nat} (p : Polynomial Nat) (x : List Nat)
    (state : WrapperState N) :
    TM2.Cfg WrapperAlphabet (FullInputLabel p) (WrapperState N) :=
  let c := fullInputFinalizeFinal p x state
  mapLabelCfg embedCoreInitFull
    (coreInitCfg .zeroCopy c.var
      (Function.update
        (Function.update c.stk (.core .work1)
          (unaryMarkers (bitSize x + 1)))
        (.core .work3) (unaryMarkers (simulationWordWidth p x))))

theorem fullInputFinalizeFinal_eq_coreStart {N : Nat}
    (p : Polynomial Nat) (x : List Nat) (state : WrapperState N) :
    fullInputFinalizeFinal p x state = fullInputCoreStart p x state := by
  simp only [fullInputCoreStart, fullInputFinalizeFinal, mapLabelCfg,
    liftCoreCfgSame, liftCoreCfg, lensReturnCfg, finalizeInputCfg, coreInitCfg]
  congr 1
  funext k
  cases k with
  | input | output => rfl
  | core k => cases k <;>
      simp [wrapperCoreStacks, renamedStacks, finalizeInputWrapperRenaming,
        finalizeInputStacks, fullInputPaddingFinal, fullInputRawFinal,
        fullInputLengthFinal, fullInputWidthFinal, lensReturnCfg,
        lensRenamedCfg, liftCoreCfgSame, liftCoreCfg,
        paddingWrapperRenaming, physicalRawWrapperRenaming,
        paddingCfg, paddingStacks, physicalRawCfg, physicalRawStacks,
        lengthPrefixCfg, lengthPrefixFinalStacks, inputWidthReadyCfg,
        inputWidthPowerFinalCfg, unaryMulCoreRenaming, unaryPowerCfg,
        unaryMulStacks, inputWidthScannedStacks, unaryMarkers,
        bitSize, Function.update] <;> rfl

theorem fullInput_core_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
        3 * simulationWordWidth p x + (bitSize x + 1) + 5])
      (some (fullInputCoreStart p x state)) =
    some (fullInputCoreFinal p x state) := by
  let c := fullInputFinalizeFinal p x state
  let w := simulationWordWidth p x
  have hlocal := coreInit_correct (N := N) (w := w) c.var
    (unaryMarkers (bitSize x + 1)) c.stk
    (by simp [c, fullInputFinalizeFinal, fullInputPaddingFinal,
      fullInputRawFinal, fullInputLengthFinal, fullInputWidthFinal,
      mapLabelCfg, liftCoreCfgSame, liftCoreCfg, wrapperCoreStacks,
      collapseEmptyLabel, lensReturnCfg, lensRenamedCfg, renamedStacks,
      finalizeInputWrapperRenaming, paddingWrapperRenaming,
      physicalRawWrapperRenaming, unaryPowerWrapperRenaming,
      unaryMulCoreRenaming, finalizeInputCfg, finalizeInputStacks,
      paddingCfg, paddingStacks, physicalRawCfg, physicalRawStacks,
      inputWidthReadyCfg, inputWidthPowerFinalCfg, unaryMulStacks,
      lengthPrefixCfg, lengthPrefixFinalStacks, inputWidthScannedStacks,
      Function.update] <;> rfl)
    (by simp [c, fullInputFinalizeFinal, fullInputPaddingFinal,
      mapLabelCfg, liftCoreCfgSame, liftCoreCfg, wrapperCoreStacks,
      collapseEmptyLabel, lensReturnCfg, lensRenamedCfg, renamedStacks,
      finalizeInputWrapperRenaming, paddingWrapperRenaming,
      finalizeInputCfg, finalizeInputStacks, paddingCfg, paddingStacks,
      lengthPrefixCfg, lengthPrefixFinalStacks, Function.update] <;> rfl)
    (by simp [c, fullInputFinalizeFinal, fullInputPaddingFinal,
      fullInputRawFinal, fullInputLengthFinal, fullInputWidthFinal,
      mapLabelCfg, liftCoreCfgSame, liftCoreCfg, wrapperCoreStacks,
      collapseEmptyLabel, lensReturnCfg, lensRenamedCfg, renamedStacks,
      finalizeInputWrapperRenaming, paddingWrapperRenaming,
      physicalRawWrapperRenaming, unaryPowerWrapperRenaming,
      finalizeInputCfg, finalizeInputStacks, paddingCfg, paddingStacks,
      physicalRawCfg, physicalRawStacks, inputWidthReadyCfg,
      inputWidthPowerFinalCfg, lengthPrefixCfg, lengthPrefixFinalStacks,
      inputWidthScannedStacks, Function.update] <;> rfl)
    (by simp [c, fullInputFinalizeFinal, fullInputPaddingFinal,
      fullInputRawFinal, fullInputLengthFinal, fullInputWidthFinal,
      mapLabelCfg, liftCoreCfgSame, liftCoreCfg, wrapperCoreStacks,
      collapseEmptyLabel, lensReturnCfg, lensRenamedCfg, renamedStacks,
      finalizeInputWrapperRenaming, paddingWrapperRenaming,
      physicalRawWrapperRenaming, unaryPowerWrapperRenaming,
      finalizeInputCfg, finalizeInputStacks, paddingCfg, paddingStacks,
      physicalRawCfg, physicalRawStacks, inputWidthReadyCfg,
      inputWidthPowerFinalCfg, lengthPrefixCfg, lengthPrefixFinalStacks,
      inputWidthScannedStacks, Function.update] <;> rfl)
  have hlift := fullInput_lift_coreInit p hlocal rfl
  simpa [c, w, fullInputCoreStart, fullInputCoreFinal, unaryMarkers] using hlift

def fullInputCost (p : Polynomial Nat) (x : List Nat) : Nat :=
  (4 * bitSize x +
      (simpleMajorantEvalCostPolynomial p).eval (bitSize x) + 5) + 1 +
  (2 * simulationWordWidth p x + 3 +
      (x.length * (2 * simulationWordWidth p x + 4) + 2)) + 1 +
  (bitSize x + 2 * simulationWordWidth p x + 5) +
  (1 + (x.length + 1) * (3 * simulationWordWidth p x + 5) + 1) +
  ((encodeWordList (simulationWordWidth p x) (x.length :: x)).length + 4) +
  (3 * simulationWordWidth p x + (bitSize x + 1) + 5)

theorem fullInput_complete {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N)
    (hlen : x.length < 2 ^ simulationWordWidth p x)
    (hfit : ∀ n ∈ x, n < 2 ^ simulationWordWidth p x) :
    ((fun o => o.bind (TM2.step (fullInputProgram p)))^[fullInputCost p x])
      (some (fullInputCfg (.inl (.inl .scan)) {state with heldInput := none}
        (inputWidthInitialStacks (encode x)))) =
    some (fullInputCoreFinal p x state) := by
  have h₁ := fullInput_width_complete (N := N) p x state
  have h₂step := fullInput_width_bridge_start (N := N) p x state
  have h₂ :
      ((fun o => o.bind (TM2.step (fullInputProgram p)))^[1])
        (some (fullInputWidthFinal p x state)) =
      some (fullInputLengthStart p x state) := by simpa using h₂step
  have h₃ := fullInput_length_complete (N := N) p x state
  have h₄step := fullInput_length_bridge_start (N := N) p x state
  have h₄ :
      ((fun o => o.bind (TM2.step (fullInputProgram p)))^[1])
        (some (fullInputLengthFinal p x state)) =
      some (fullInputRawStart p x state) := by simpa using h₄step
  have h₅ := fullInput_raw_complete (N := N) p x state
  have h₆ := fullInput_padding_complete (N := N) p x state hlen hfit
  have h₇ := fullInput_finalize_complete (N := N) p x state
  have h₈ := fullInput_core_complete (N := N) p x state
  have h₆' := (congrArg
    (fun cfg => ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
      1 + (x.length + 1) * (3 * simulationWordWidth p x + 5) + 1]) cfg)
    (congrArg some (fullInputRawFinal_eq_paddingStart (N := N) p x state))).trans h₆
  have h₇' := (congrArg
    (fun cfg => ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
      (encodeWordList (simulationWordWidth p x) (x.length :: x)).length + 4]) cfg)
    (congrArg some
      (fullInputPaddingFinal_eq_finalizeStart (N := N) p x state))).trans h₇
  have h₈' := (congrArg
    (fun cfg => ((fun o => o.bind (TM2.step (fullInputProgram p)))^[
      3 * simulationWordWidth p x + (bitSize x + 1) + 5]) cfg)
    (congrArg some
      (fullInputFinalizeFinal_eq_coreStart (N := N) p x state))).trans h₈
  have h := chain_iterations _ (chain_iterations _ (chain_iterations _
    (chain_iterations _ (chain_iterations _ (chain_iterations _
      (chain_iterations _ h₁ h₂) h₃) h₄) h₅) h₆') h₇') h₈'
  simpa [fullInputCost, Nat.add_assoc] using h

theorem fullInputCoreFinal_eq_canonical {N : Nat} (p : Polynomial Nat)
    (x : List Nat) (state : WrapperState N) :
    fullInputCoreFinal p x state =
      fullInputCfg
        (.inr (.inr (.inr (.inr (.inr (.inl .done)))))) default
        (wrapperCoreStacks
          (coreStacks (simulationWordWidth p x) (sparseInitState (x.length :: x)))
          [] []) := by
  simp only [fullInputCoreFinal, mapLabelCfg, coreInitCfg, fullInputCfg]
  congr 1
  funext k
  cases k with
    | input =>
        simp [fullInputCoreFinal, coreInitFinalStacks, fullInputFinalizeFinal,
          fullInputPaddingFinal, fullInputRawFinal, fullInputLengthFinal,
          fullInputWidthFinal, wrapperCoreStacks, inputWidthInitialStacks,
          inputWidthScannedStacks, mapLabelCfg, liftCoreCfgSame, liftCoreCfg,
          collapseEmptyLabel, lensReturnCfg,
          lensRenamedCfg, renamedStacks, finalizeInputWrapperRenaming,
          paddingWrapperRenaming, physicalRawWrapperRenaming,
          unaryPowerWrapperRenaming, unaryMulCoreRenaming, coreStacks,
          sparseInitState, Function.update] <;> rfl
    | output =>
        simp [fullInputCoreFinal, coreInitFinalStacks, fullInputFinalizeFinal,
          fullInputPaddingFinal, fullInputRawFinal, fullInputLengthFinal,
          fullInputWidthFinal, wrapperCoreStacks, inputWidthInitialStacks,
          inputWidthScannedStacks, mapLabelCfg, liftCoreCfgSame, liftCoreCfg,
          collapseEmptyLabel, lensReturnCfg,
          lensRenamedCfg, renamedStacks, finalizeInputWrapperRenaming,
          paddingWrapperRenaming, physicalRawWrapperRenaming,
          unaryPowerWrapperRenaming, unaryMulCoreRenaming,
          Function.update] <;> rfl
    | core k =>
        cases k <;>
          simp [fullInputCoreFinal, coreInitFinalStacks,
            fullInputFinalizeFinal, fullInputPaddingFinal, fullInputRawFinal,
            fullInputLengthFinal, fullInputWidthFinal, wrapperCoreStacks,
            inputWidthInitialStacks, inputWidthScannedStacks, mapLabelCfg,
            liftCoreCfgSame, liftCoreCfg, collapseEmptyLabel,
            lensReturnCfg, lensRenamedCfg, renamedStacks,
            finalizeInputWrapperRenaming, paddingWrapperRenaming,
            physicalRawWrapperRenaming, unaryPowerWrapperRenaming,
            unaryMulCoreRenaming, unaryMulStacks, finalizeInputCfg,
            finalizeInputStacks, paddingCfg, paddingStacks, physicalRawCfg,
            physicalRawStacks, lengthPrefixCfg, lengthPrefixFinalStacks,
            inputWidthReadyCfg, inputWidthPowerFinalCfg, coreStacks,
            sparseInitState, encodeAccumulator, encodeMemoryStack,
            encodeOutputStack, encodeInputStack, Function.update] <;> rfl

noncomputable def simulationWidthPolynomial (p : Polynomial Nat) :
    Polynomial Nat := polynomialSimpleMajorant p + 1

noncomputable def fullInputCostPolynomial (p : Polynomial Nat) :
    Polynomial Nat :=
  let w := simulationWidthPolynomial p
  (4 * X + simpleMajorantEvalCostPolynomial p + 5) + 1 +
  (2 * w + 3 + (X * (2 * w + 4) + 2)) + 1 +
  (X + 2 * w + 5) +
  (1 + (X + 1) * (3 * w + 5) + 1) +
  ((X + 1) * (w + 1) + 4) +
  (3 * w + (X + 1) + 5)

@[simp] theorem fullInputCostPolynomial_eval (p : Polynomial Nat) (n : Nat) :
    (fullInputCostPolynomial p).eval n =
      let w := (polynomialSimpleMajorant p).eval n + 1
      (4 * n + (simpleMajorantEvalCostPolynomial p).eval n + 5) + 1 +
      (2 * w + 3 + (n * (2 * w + 4) + 2)) + 1 +
      (n + 2 * w + 5) +
      (1 + (n + 1) * (3 * w + 5) + 1) +
      ((n + 1) * (w + 1) + 4) +
      (3 * w + (n + 1) + 5) := by
  simp [fullInputCostPolynomial, simulationWidthPolynomial]

theorem fullInputCost_le_polynomial (p : Polynomial Nat) (x : List Nat) :
    fullInputCost p x ≤ (fullInputCostPolynomial p).eval (bitSize x) := by
  rw [fullInputCostPolynomial_eval]
  have hx := Lax51Proofs.Encoding.length_le_bitSize x
  simp only [fullInputCost, simulationWordWidth]
  simp only [encodeWordList_length, List.length_cons]
  gcongr

end

end Lax51Proofs.RamToTM
end

