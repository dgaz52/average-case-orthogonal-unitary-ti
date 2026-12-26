/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0499

@[expose] public section
set_option linter.all false
set_option synthInstance.maxHeartbeats 160000

-- Module 402/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMStackGrowthBounds20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2

def stmtPushCount {K Λ σ : Type} {Γ : K → Type} :
    TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ | .halt => 0

theorem stepAux_stack_length_le {K Λ σ : Type} {Γ : K → Type}
    [DecidableEq K] (q : TM2.Stmt Γ Λ σ) (state : σ)
    (tapes : ∀ k, List (Γ k)) (stack : K) :
    ((TM2.stepAux q state tapes).stk stack).length ≤
      (tapes stack).length + stmtPushCount q := by
  induction q generalizing state tapes with
  | push k f q ih =>
      simp only [TM2.stepAux, stmtPushCount]
      have h := ih state (Function.update tapes k (f state :: tapes k))
      by_cases hk : stack = k
      · subst k
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simp [hk] at h
        exact h.trans (by omega)
  | peek k f q ih =>
      simpa [stmtPushCount] using ih (f state (tapes k).head?) tapes
  | pop k f q ih =>
      simp only [TM2.stepAux, stmtPushCount]
      have h := ih (f state (tapes k).head?)
        (Function.update tapes k (tapes k).tail)
      by_cases hk : stack = k
      · subst k
        simp at h
        exact h.trans (by simp)
      · simpa [hk] using h
  | load f q ih => simpa [stmtPushCount] using ih (f state) tapes
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtPushCount]
      cases h : f state
      · exact (ih₂ state tapes).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
      · exact (ih₁ state tapes).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto f => simp [stmtPushCount]
  | halt => simp [stmtPushCount]

def programPushBound {K Λ σ : Type} {Γ : K → Type}
    [Fintype Λ] (program : Λ → TM2.Stmt Γ Λ σ) : Nat :=
  ∑ label : Λ, stmtPushCount (program label)

theorem stmtPushCount_le_programPushBound {K Λ σ : Type} {Γ : K → Type}
    [Fintype Λ] [DecidableEq Λ]
    (program : Λ → TM2.Stmt Γ Λ σ) (label : Λ) :
    stmtPushCount (program label) ≤ programPushBound program := by
  unfold programPushBound
  exact Finset.single_le_sum
    (f := fun label => stmtPushCount (program label))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ label)

theorem step_stack_length_le {K Λ σ : Type} {Γ : K → Type}
    [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
    (program : Λ → TM2.Stmt Γ Λ σ) (c d : TM2.Cfg Γ Λ σ)
    (hstep : TM2.step program c = some d) (stack : K) :
    (d.stk stack).length ≤
      (c.stk stack).length + programPushBound program := by
  rcases c with ⟨label, state, tapes⟩
  cases label with
  | none => simp [TM2.step] at hstep
  | some label =>
      simp only [TM2.step, Option.some.injEq] at hstep
      subst d
      exact (stepAux_stack_length_le (program label) state tapes stack).trans
        (Nat.add_le_add_left
          (stmtPushCount_le_programPushBound program label) _)

theorem iterate_stack_length_le {K Λ σ : Type} {Γ : K → Type}
    [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
    (program : Λ → TM2.Stmt Γ Λ σ) (n : Nat)
    (c d : TM2.Cfg Γ Λ σ)
    (hrun : ((fun o => o.bind (TM2.step program))^[n]) (some c) = some d)
    (stack : K) :
    (d.stk stack).length ≤
      (c.stk stack).length + n * programPushBound program := by
  induction n generalizing c with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun
      subst d
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hrun
      simp only [Option.bind_some] at hrun
      cases hs : TM2.step program c with
      | none =>
          simp only [hs, Option.bind_none] at hrun
          rw [iterate_optionBind_none] at hrun
          contradiction
      | some c' =>
          simp only [hs, Option.bind_some] at hrun
          have hfirst := step_stack_length_le program c c' hs stack
          have hrest := ih c' hrun
          calc
            (d.stk stack).length
                ≤ (c'.stk stack).length + n * programPushBound program := hrest
            _ ≤ ((c.stk stack).length + programPushBound program) +
                n * programPushBound program :=
              Nat.add_le_add_right hfirst _
            _ = (c.stk stack).length + Nat.succ n * programPushBound program := by
              simp [Nat.succ_eq_add_one, Nat.add_mul, Nat.add_assoc,
                Nat.add_comm, Nat.add_left_comm]

end Lax51Proofs.RamToTM
end

-- Module 403/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMCombinedInterpreter20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Lax51Proofs.Microcode
open Lax51.BinaryWordEncoding Lax51.RamPolytime

noncomputable section

abbrev MiddleLabel (p : Program) (N : Nat) :=
  Sum (FiniteInterpreterLabel p N) OutputAdapterLabel

def middleProgram (p : Program) (N : Nat)
    (hbound : programArgumentBound p <= N) : MiddleLabel p N →
    TM2.Stmt WrapperAlphabet (MiddleLabel p N) (WrapperState N)
  | .inl (.control .stopped) => .goto fun _ => .inr .initialize
  | .inl label => liftCoreStmt (finiteInterpreterProgram p N hbound label)
  | .inr label => outputAdapterProgram label

abbrev CombinedLabel (p : Program) (N : Nat)
    (wordBound : Polynomial Nat) :=
  Sum (FullInputLabel wordBound) (MiddleLabel p N)

def combinedProgram (p : Program) (N : Nat)
    (hbound : programArgumentBound p <= N) (wordBound : Polynomial Nat) :
    CombinedLabel p N wordBound →
      TM2.Stmt WrapperAlphabet (CombinedLabel p N wordBound) (WrapperState N)
  | .inl (.inr (.inr (.inr (.inr (.inr (.inr terminal)))))) =>
      .goto fun _ => .inr (.inl (.fetch (boundPC p 0)))
  | .inl label => mapLabelStmt Sum.inl (fullInputProgram wordBound label)
  | .inr label => mapLabelStmt Sum.inr (middleProgram p N hbound label)

def embedInputCombined {p : Program} {N : Nat} {wordBound : Polynomial Nat} :
    FullInputLabel wordBound → CombinedLabel p N wordBound := Sum.inl

def embedMiddleCombined {p : Program} {N : Nat} {wordBound : Polynomial Nat} :
    MiddleLabel p N → CombinedLabel p N wordBound := Sum.inr

def embedOutputMiddle {p : Program} {N : Nat} :
    Sum Empty OutputAdapterLabel → MiddleLabel p N
  | .inl impossible => nomatch impossible
  | .inr label => .inr label

abbrev fullInputTerminal {wordBound : Polynomial Nat} :
    FullInputLabel wordBound :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr PUnit.unit)))))

theorem combined_lift_input {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N) (wordBound : Polynomial Nat)
    {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet (FullInputLabel wordBound) (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step (fullInputProgram wordBound)))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (combinedProgram p N hbound wordBound)))^[steps])
      (some (mapLabelCfg embedInputCombined c)) =
    some (mapLabelCfg embedInputCombined d) := by
  apply iterate_mapLabelProgram_until_exit
    (fullInputProgram wordBound) (combinedProgram p N hbound wordBound)
    embedInputCombined ?_ hrun hd
  intro label hnonhalt
  rcases label with width | rest
  · simp [combinedProgram, embedInputCombined, fullInputProgram, mapLabelStmt]
  · rcases rest with length | rest
    · simp [combinedProgram, embedInputCombined, fullInputProgram, mapLabelStmt]
    · rcases rest with raw | rest
      · simp [combinedProgram, embedInputCombined, fullInputProgram, mapLabelStmt]
      · rcases rest with padding | rest
        · simp [combinedProgram, embedInputCombined, fullInputProgram, mapLabelStmt]
        · rcases rest with finalize | rest
          · simp [combinedProgram, embedInputCombined, fullInputProgram, mapLabelStmt]
          · rcases rest with core | unit
            · cases core <;>
                simp [combinedProgram, embedInputCombined, fullInputProgram,
                  mapLabelStmt] at hnonhalt ⊢
            · cases unit
              simp [fullInputProgram] at hnonhalt

theorem middle_lift_core {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N) {steps : Nat}
    {c d : TM2.Cfg (fun _ : CoreStack => SparseSymbol)
      (FiniteInterpreterLabel p N) (FullInterpreterState N)}
    (ambient : WrapperState N) (externalInput externalOutput : List Symbol)
    (hrun : ((fun o => o.bind
      (TM2.step (finiteInterpreterProgram p N hbound)))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (middleProgram p N hbound)))^[steps])
      (some (liftCoreCfg (X := OutputAdapterLabel) c ambient
        externalInput externalOutput)) =
    some (liftCoreCfg (X := OutputAdapterLabel) d ambient
      externalInput externalOutput) := by
  let lifted := liftCoreProgram (finiteInterpreterProgram p N hbound)
    (outputAdapterProgram (N := N) (L := FiniteInterpreterLabel p N))
  have hlift := iterate_liftCoreProgram
    (finiteInterpreterProgram p N hbound)
    (outputAdapterProgram (N := N) (L := FiniteInterpreterLabel p N))
    c d ambient externalInput externalOutput hrun
  have hmapped := iterate_mapLabelProgram_until_exit lifted
    (middleProgram p N hbound) id (by
      intro label hnonhalt
      cases label with
      | inl label =>
          cases label <;>
            simp [lifted, liftCoreProgram, middleProgram] at hnonhalt ⊢ <;>
            (rename_i control; cases control <;>
              simp [lifted, liftCoreProgram, middleProgram,
                finiteInterpreterProgram, finiteControlStmt,
                controlDispatchMachine, lensRenameStmt, liftCoreStmt,
                mapLabelStmt] at hnonhalt ⊢)
      | inr label => simp [lifted, liftCoreProgram, middleProgram]) hlift (by
        simpa [liftCoreCfg] using hd)
  simpa using hmapped

theorem middle_lift_output {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N) (steps : Nat)
    (c : TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
      (WrapperState N)) :
    ((fun o => o.bind (TM2.step (middleProgram p N hbound)))^[steps])
        (some (mapLabelCfg embedOutputMiddle c)) =
      (((fun o => o.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty)))))^[steps])
          (some c)).map (mapLabelCfg embedOutputMiddle) := by
  apply iterate_mapLabelProgram
  intro label
  rcases label with impossible | output
  · exact nomatch impossible
  · cases output <;> simp [middleProgram, embedOutputMiddle, liftCoreProgram,
      outputAdapterProgram, mapLabelStmt_comp, Function.comp_def,
      mapLabelStmt] <;> try (congr 1 <;> funext x <;> rfl)
    split <;> simp_all [mapLabelStmt] <;> congr 1 <;> funext x <;> rfl

theorem combined_lift_middle {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N) (wordBound : Polynomial Nat)
    (steps : Nat)
    (c : TM2.Cfg WrapperAlphabet (MiddleLabel p N) (WrapperState N)) :
    ((fun o => o.bind
      (TM2.step (combinedProgram p N hbound wordBound)))^[steps])
        (some (mapLabelCfg embedMiddleCombined c)) =
      (((fun o => o.bind (TM2.step (middleProgram p N hbound)))^[steps])
          (some c)).map (mapLabelCfg embedMiddleCombined) := by
  apply iterate_mapLabelProgram
  intro label
  simp [combinedProgram, embedMiddleCombined]

theorem combined_input_bridge {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N) (wordBound : Polynomial Nat)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.step (combinedProgram p N hbound wordBound)
      (mapLabelCfg embedInputCombined
        (fullInputCfg
          fullInputTerminal state tapes)) =
    some ⟨some (.inr (.inl (.fetch (boundPC p 0)))), state, tapes⟩ := by
  rfl

theorem combined_input_finish {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N) (wordBound : Polynomial Nat)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o : Option (TM2.Cfg WrapperAlphabet (CombinedLabel p N wordBound)
      (WrapperState N)) => o.bind (TM2.step
        (combinedProgram p N hbound wordBound)))^[1])
      (some (mapLabelCfg embedInputCombined
        (fullInputCfg
          (.inr (.inr (.inr (.inr (.inr (.inl .done)))))) state tapes))) =
    some (mapLabelCfg embedInputCombined
      (fullInputCfg fullInputTerminal state tapes)) := by
  rfl

theorem middle_stopped_bridge {p : Program} {N : Nat}
    (hbound : programArgumentBound p <= N)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.step (middleProgram p N hbound)
      ⟨some (.inl (.control .stopped)), state, tapes⟩ =
    some ⟨some (.inr .initialize), state, tapes⟩ := by
  simp [middleProgram, TM2.step]

set_option maxHeartbeats 2000000 in
theorem middle_ram_to_output {p : Program} {w t : Nat}
    (hw : 0 < w) {input output : List Nat}
    (hram : RunsTo w p input output t) :
    ∃ ss coreSteps stopSteps finalState finalTapes,
      ss.out = output ∧ sparseStep w p ss = none ∧
      ss.mem.Normalized w ∧ ss.mem.length ≤ t ∧ ss.out.length ≤ t ∧
      coreSteps ≤ t * finiteRunUnitBound w 0 t ∧
      stopSteps ≤ operandEvalBound w ss.mem + 4 ∧
      finalTapes .output = (coreStacks w ss) .output ∧
      ((fun o => o.bind (TM2.step
        (middleProgram p (programArgumentBound p) le_rfl)))^[
          coreSteps + stopSteps + 1])
        (some (liftCoreCfg (X := OutputAdapterLabel)
          (finiteInterpreterCfg (.fetch (boundPC p 0)) default
            (coreStacks w (sparseInitState input))) default [] [])) =
      some ⟨some (.inr .initialize),
        WrapperState.coreLens.put default finalState,
        wrapperCoreStacks finalTapes [] []⟩ := by
  rcases ramRunsTo_coreSimulation hw hram with
    ⟨ss, coreSteps, hout, hstop, hm, hmem, houtLength, hcoreBound,
      coreState, hdispatch, hcore⟩
  rcases finite_sparseHalt_to_stopped le_rfl ss hm hstop coreState with
    ⟨stopSteps, hstopBound, finalState, finalTapes, houtTapes, hterminal⟩
  have hcoreLift := middle_lift_core le_rfl default [] [] hcore rfl
  have hterminalLift := middle_lift_core le_rfl default [] [] hterminal rfl
  have hbeforeBridge := chain_iterations
    (fun o : Option (TM2.Cfg WrapperAlphabet
      (MiddleLabel p (programArgumentBound p))
      (WrapperState (programArgumentBound p))) =>
      o.bind (TM2.step (middleProgram p (programArgumentBound p) le_rfl)))
    hcoreLift hterminalLift
  have hbridgeStep := middle_stopped_bridge (p := p) le_rfl
    (WrapperState.coreLens.put default finalState)
    (wrapperCoreStacks finalTapes [] [])
  have hbridge : ((fun o : Option (TM2.Cfg WrapperAlphabet
      (MiddleLabel p (programArgumentBound p))
      (WrapperState (programArgumentBound p))) =>
      o.bind (TM2.step (middleProgram p (programArgumentBound p) le_rfl)))^[1])
      (some (liftCoreCfg (X := OutputAdapterLabel)
        (finiteInterpreterCfg (.control .stopped) finalState finalTapes)
        default [] [])) =
      some ⟨some (.inr .initialize),
        WrapperState.coreLens.put default finalState,
        wrapperCoreStacks finalTapes [] []⟩ := by
    simpa [liftCoreCfg, finiteInterpreterCfg, mapLabelCfg] using hbridgeStep
  have hall := chain_iterations _ hbeforeBridge hbridge
  refine ⟨ss, coreSteps, stopSteps, finalState, finalTapes,
    hout, hstop, hm, hmem, houtLength,
    hcoreBound, hstopBound, houtTapes, ?_⟩
  simpa [liftCoreCfg, finiteInterpreterCfg, mapLabelCfg,
    WrapperState.coreLens, Nat.add_assoc] using hall

theorem middle_output_complete {p : Program} {N w : Nat}
    (hbound : programArgumentBound p <= N) (state : WrapperState N)
    (tapes : CoreStack → List SparseSymbol) (output : List Nat)
    (hout : tapes .output = encodeOutputStack w output)
    (hfit : ∀ n ∈ output, n < 2 ^ w) :
    let base := wrapperCoreStacks tapes [] []
    let decoded := outputAdapterStacks [] (encode output) base
    let steps := 4 + output.length * (3 * w + 3) +
      (cleanupTotalCost decoded + 1)
    ((fun o => o.bind (TM2.step (middleProgram p N hbound)))^[steps])
      (some ⟨some (.inr .initialize), state, base⟩) =
    some ⟨none, default, cleanedStacks decoded⟩ := by
  dsimp only
  let base := wrapperCoreStacks tapes [] []
  have hbase : outputAdapterStacks (encodeOutputStack w output) [] base = base := by
    funext k
    cases k with
    | input => simp [outputAdapterStacks, base, wrapperCoreStacks]
    | output => simp [outputAdapterStacks, base, wrapperCoreStacks]
    | core k =>
        cases k <;> simp [outputAdapterStacks, base, wrapperCoreStacks, hout]
  rcases output_decode_run state output hfit base with
    ⟨decodedState, hdecode⟩
  rw [hbase] at hdecode
  let decoded := outputAdapterStacks [] (encode output) base
  have hcleanup := output_cleanup_run decodedState decoded
  have hdecodeLift := middle_lift_output (p := p) hbound
    (4 + output.length * (3 * w + 3))
    (outputAdapterCfg (L := Empty) .initialize state base)
  rw [hdecode] at hdecodeLift
  have hcleanupLift := middle_lift_output (p := p) hbound
    (cleanupTotalCost decoded + 1)
    (outputAdapterCfg (L := Empty) (.cleanupPeek .input) decodedState decoded)
  rw [hcleanup] at hcleanupLift
  have hall := chain_iterations
    (fun o : Option (TM2.Cfg WrapperAlphabet (MiddleLabel p N)
      (WrapperState N)) => o.bind (TM2.step (middleProgram p N hbound)))
    hdecodeLift hcleanupLift
  simpa [outputAdapterCfg, embedOutputMiddle, mapLabelCfg, decoded,
    Nat.add_assoc] using hall

set_option maxHeartbeats 2000000 in
theorem middle_cleanupCost_le {p : Program} {N w steps : Nat}
    (hbound : programArgumentBound p <= N) (input : List Nat)
    (finalState : FullInterpreterState N)
    (finalTapes : CoreStack → List SparseSymbol)
    (hrun : ((fun o => o.bind (TM2.step (middleProgram p N hbound)))^[steps])
      (some (liftCoreCfg (X := OutputAdapterLabel)
        (finiteInterpreterCfg (.fetch (boundPC p 0)) default
          (coreStacks w (sparseInitState input))) default [] [])) =
      some ⟨some (.inr .initialize),
        WrapperState.coreLens.put default finalState,
        wrapperCoreStacks finalTapes [] []⟩)
    (output : List Nat) :
    cleanupTotalCost
        (outputAdapterStacks [] (encode output)
          (wrapperCoreStacks finalTapes [] [])) ≤
      2 * (13 * (coreSize w (sparseInitState input) +
        steps * programPushBound (middleProgram p N hbound))) + 13 := by
  let startCfg : TM2.Cfg WrapperAlphabet (MiddleLabel p N) (WrapperState N) :=
    liftCoreCfg (X := OutputAdapterLabel)
    (finiteInterpreterCfg (.fetch (boundPC p 0)) default
      (coreStacks w (sparseInitState input))) default [] []
  let finalCfg : TM2.Cfg WrapperAlphabet (MiddleLabel p N) (WrapperState N) :=
    ⟨some (.inr .initialize), WrapperState.coreLens.put default finalState,
      wrapperCoreStacks finalTapes [] []⟩
  have hb (k : CoreStack) := iterate_stack_length_le
    (middleProgram p N hbound) steps startCfg finalCfg hrun (.core k)
  have hinitial (k : CoreStack) :
      (startCfg.stk (.core k)).length ≤ coreSize w (sparseInitState input) := by
    dsimp only [startCfg, liftCoreCfg, finiteInterpreterCfg,
      wrapperCoreStacks, coreSize]
    cases k with
    | accumulator =>
        exact Nat.le_add_right_of_le (Nat.le_add_right_of_le
          (Nat.le_add_right _ _))
    | memory =>
        exact Nat.le_add_right_of_le (Nat.le_add_right_of_le
          (Nat.le_add_left _ _))
    | input =>
        exact Nat.le_add_right_of_le (Nat.le_add_left _ _)
    | output => exact Nat.le_add_left _ _
    | work0 | work1 | work2 | work3 | work4 | work5 | work6 | work7 =>
        exact Nat.zero_le _
  have hfinal (k : CoreStack) : (finalTapes k).length ≤
      coreSize w (sparseInitState input) +
        steps * programPushBound (middleProgram p N hbound) := by
    have hk := hb k
    dsimp [startCfg, finalCfg, liftCoreCfg, finiteInterpreterCfg,
      wrapperCoreStacks] at hk
    apply hk.trans
    exact Nat.add_le_add_right (hinitial k) _
  have hacc := hfinal .accumulator
  have hmem := hfinal .memory
  have hinp := hfinal .input
  have hw0 := hfinal .work0
  have hw1 := hfinal .work1
  have hw2 := hfinal .work2
  have hw3 := hfinal .work3
  have hw4 := hfinal .work4
  have hw5 := hfinal .work5
  have hw6 := hfinal .work6
  have hw7 := hfinal .work7
  let actualCost := cleanupTotalCost
    (outputAdapterStacks [] (encode output)
      (wrapperCoreStacks finalTapes [] []))
  have hcost : cleanupTotalCost
      (outputAdapterStacks [] (encode output)
        (wrapperCoreStacks finalTapes [] [])) = actualCost := by
    rfl
  rw [hcost]
  let decodedTapes := outputAdapterStacks [] (encode output)
    (wrapperCoreStacks finalTapes [] [])
  let bound := coreSize w (sparseInitState input) +
    steps * programPushBound (middleProgram p N hbound)
  have hdecodedInput : (decodedTapes .input).length ≤ bound := by
    dsimp [decodedTapes, outputAdapterStacks, wrapperCoreStacks]
    exact Nat.zero_le _
  have hdecodedCore (k : CoreStack) : (decodedTapes (.core k)).length ≤ bound := by
    cases k with
    | accumulator => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hacc
    | memory => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hmem
    | input => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hinp
    | output =>
        dsimp [decodedTapes, outputAdapterStacks, wrapperCoreStacks]
        exact Nat.zero_le _
    | work0 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw0
    | work1 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw1
    | work2 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw2
    | work3 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw3
    | work4 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw4
    | work5 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw5
    | work6 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw6
    | work7 => simpa [decodedTapes, outputAdapterStacks, wrapperCoreStacks, bound] using hw7
  dsimp only [actualCost]
  change 2 * (decodedTapes .input).length + 1 +
    2 * (decodedTapes (.core .accumulator)).length + 1 +
    2 * (decodedTapes (.core .memory)).length + 1 +
    2 * (decodedTapes (.core .input)).length + 1 +
    2 * (decodedTapes (.core .output)).length + 1 +
    2 * (decodedTapes (.core .work0)).length + 1 +
    2 * (decodedTapes (.core .work1)).length + 1 +
    2 * (decodedTapes (.core .work2)).length + 1 +
    2 * (decodedTapes (.core .work3)).length + 1 +
    2 * (decodedTapes (.core .work4)).length + 1 +
    2 * (decodedTapes (.core .work5)).length + 1 +
    2 * (decodedTapes (.core .work6)).length + 1 +
    2 * (decodedTapes (.core .work7)).length + 1 ≤
      2 * (13 * bound) + 13
  have ha := hdecodedCore .accumulator
  have hm := hdecodedCore .memory
  have hi := hdecodedCore .input
  have ho := hdecodedCore .output
  have h0 := hdecodedCore .work0
  have h1 := hdecodedCore .work1
  have h2 := hdecodedCore .work2
  have h3 := hdecodedCore .work3
  have h4 := hdecodedCore .work4
  have h5 := hdecodedCore .work5
  have h6 := hdecodedCore .work6
  have h7 := hdecodedCore .work7
  omega

set_option maxHeartbeats 3000000 in
theorem combined_runsTo_complete (p : Program) (wordBound : Polynomial Nat)
    (x output : List Nat) (t : Nat)
    (hfits : Lax51.RamPolytime.FitsInWords
      (wordBound.eval (bitSize x)) ((x.length :: x) ++ output))
    (hram : RunsTo (simulationWordWidth wordBound x) p
      (x.length :: x) output t) :
    ∃ ss : SparseState, ∃ coreSteps stopSteps : Nat,
      ∃ finalState : FullInterpreterState (programArgumentBound p),
      ∃ finalTapes : CoreStack → List SparseSymbol,
      let w := simulationWordWidth wordBound x
      let base := wrapperCoreStacks finalTapes [] []
      let decoded := outputAdapterStacks [] (encode output) base
      let totalSteps := fullInputCost wordBound x + 2 +
        (coreSteps + stopSteps + 1) +
        (4 + output.length * (3 * w + 3) +
          (cleanupTotalCost decoded + 1))
      ss.mem.length ≤ t ∧ output.length ≤ t ∧
      coreSteps ≤ t * finiteRunUnitBound w 0 t ∧
      stopSteps ≤ operandEvalBound w ss.mem + 4 ∧
      cleanupTotalCost decoded ≤
        2 * (13 * (coreSize w (sparseInitState (x.length :: x)) +
          (coreSteps + stopSteps + 1) *
            programPushBound (middleProgram p (programArgumentBound p) le_rfl))) + 13 ∧
      ((fun o => o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[
          totalSteps])
        (some (mapLabelCfg embedInputCombined
          (fullInputCfg (.inl (.inl .scan))
            (default : WrapperState (programArgumentBound p))
            (inputWidthInitialStacks (encode x))))) =
      some ⟨none, default, cleanedStacks decoded⟩ := by
  let w := simulationWordWidth wordBound x
  have hw : 0 < w := by simp [w, simulationWordWidth]
  have hwidth : wordBound.eval (bitSize x) ≤ w :=
    (polynomial_eval_le_simpleMajorant wordBound (bitSize x)).trans
      (by simp [w, simulationWordWidth])
  have hpow : 2 ^ wordBound.eval (bitSize x) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by omega) hwidth
  have hlen : x.length < 2 ^ w :=
    (hfits x.length (by simp)).trans_le hpow
  have hxfit : ∀ n ∈ x, n < 2 ^ w := by
    intro n hn
    exact (hfits n (by simp [hn])).trans_le hpow
  have houtfit : ∀ n ∈ output, n < 2 ^ w := by
    intro n hn
    exact (hfits n (by simp [hn])).trans_le hpow
  have hinput := fullInput_complete
    (N := programArgumentBound p) wordBound x default hlen hxfit
  have hinputLift := combined_lift_input (p := p) le_rfl wordBound
    hinput (by rfl)
  rw [fullInputCoreFinal_eq_canonical] at hinputLift
  have hinputFinish := combined_input_finish (p := p) le_rfl wordBound
    (default : WrapperState (programArgumentBound p))
    (wrapperCoreStacks
      (coreStacks w (sparseInitState (x.length :: x))) [] [])
  have hpreFinish := chain_iterations
    (fun o : Option (TM2.Cfg WrapperAlphabet
      (CombinedLabel p (programArgumentBound p) wordBound)
      (WrapperState (programArgumentBound p))) =>
      o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))
    hinputLift hinputFinish
  have hinputBridgeStep := combined_input_bridge (p := p) le_rfl wordBound
    (default : WrapperState (programArgumentBound p))
    (wrapperCoreStacks
      (coreStacks w (sparseInitState (x.length :: x))) [] [])
  have hinputBridge : ((fun o : Option (TM2.Cfg WrapperAlphabet
      (CombinedLabel p (programArgumentBound p) wordBound)
      (WrapperState (programArgumentBound p))) =>
      o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[1])
      (some (mapLabelCfg embedInputCombined
        (fullInputCfg
          fullInputTerminal default
          (wrapperCoreStacks
            (coreStacks w (sparseInitState (x.length :: x))) [] [])))) =
      some ⟨some (.inr (.inl (.fetch (boundPC p 0)))), default,
        wrapperCoreStacks
          (coreStacks w (sparseInitState (x.length :: x))) [] []⟩ := by
    simpa using hinputBridgeStep
  have hpre := chain_iterations _ hpreFinish hinputBridge
  rcases middle_ram_to_output hw hram with
    ⟨ss, coreSteps, stopSteps, finalState, finalTapes,
      hout, hstop, hm, hmem, houtLength,
      hcoreBound, hstopBound, houtTapes, hmiddle⟩
  have houtEncoded : finalTapes .output = encodeOutputStack w output := by
    rw [houtTapes]
    simp [coreStacks, hout]
  have houtput := middle_output_complete le_rfl
    (WrapperState.coreLens.put default finalState) finalTapes output
    houtEncoded houtfit
  have hcleanupBound := middle_cleanupCost_le le_rfl
    (x.length :: x) finalState finalTapes hmiddle output
  have hmiddleAll := chain_iterations
    (fun o : Option (TM2.Cfg WrapperAlphabet
      (MiddleLabel p (programArgumentBound p))
      (WrapperState (programArgumentBound p))) =>
      o.bind (TM2.step (middleProgram p (programArgumentBound p) le_rfl)))
    hmiddle houtput
  let middleStart : TM2.Cfg WrapperAlphabet
      (MiddleLabel p (programArgumentBound p))
      (WrapperState (programArgumentBound p)) :=
    liftCoreCfg (X := OutputAdapterLabel)
      (finiteInterpreterCfg (.fetch (boundPC p 0)) default
        (coreStacks w (sparseInitState (x.length :: x)))) default [] []
  have hmiddleLift := combined_lift_middle (p := p) le_rfl wordBound
    ((coreSteps + stopSteps + 1) +
      (4 + output.length * (3 * w + 3) +
        (cleanupTotalCost
          (outputAdapterStacks [] (encode output)
            (wrapperCoreStacks finalTapes [] [])) + 1))) middleStart
  rw [hmiddleAll] at hmiddleLift
  have hall := chain_iterations _ hpre hmiddleLift
  refine ⟨ss, coreSteps, stopSteps, finalState, finalTapes, ?_⟩
  dsimp only
  refine ⟨hmem, by simpa [hout] using houtLength,
    hcoreBound, hstopBound, hcleanupBound, ?_⟩
  have hdefault : ({ (default : WrapperState (programArgumentBound p)) with
      heldInput := none }) = default := rfl
  simpa [w, middleStart, liftCoreCfg, finiteInterpreterCfg, mapLabelCfg,
    embedMiddleCombined, Nat.add_assoc, hdefault] using hall

end

end Lax51Proofs.RamToTM
end

-- Module 404/1686: Mathproof.Meta.Problem18RAMLax51TuringRamEquivalence20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
---
title: Equivalence of Turing machines and word RAMs
type: theorem
---
Turing machines and word random access machines compute exactly the same
total functions from finite lists of natural numbers to finite lists of
natural numbers.

A function is word-RAM computable when there are one program and a
computable word-length threshold, depending on the input, such that the
program returns the exact value from the length-prefixed physical input
`x.length :: x` at every word length at or above that threshold. The program
is chosen before both the input and the word length, so it is uniform.
Requiring the threshold to be computable is essential:
mere eventual stabilization with no effective modulus describes the larger
class of limit-computable functions.

On the Turing-machine side, `Computable` is mathlib's standard predicate for
total computability. Mathlib's Turing-machine development proves its
equivalence with execution by a concrete finitely described Turing machine,
so the right-hand side is the usual Turing-computability notion rather than
an additional machine model introduced here.

No running-time comparison is asserted. The theorem identifies the
functions computable by the two models; simulations may have arbitrary
overhead.
-/

set_option autoImplicit false

namespace Lax51.TuringRamEquivalence

open Lax13.Ram

/-- A total function on finite words is computable by a word RAM if one
uniform program computes it from the length-prefixed physical input
`x.length :: x` at every effectively sufficient word length. -/
def RamComputable (f : List ℕ → List ℕ) : Prop :=
  ∃ (p : Program) (threshold : List ℕ → ℕ),
    Computable threshold ∧
      ∀ (x : List ℕ) (w : ℕ), threshold x ≤ w →
        ∃ t : ℕ, RunsTo w p (x.length :: x) (f x) t

/- This activated interface contains only RamComputable. The polynomial
simulation is proved in the imported RamToTM compiler modules. -/

end Lax51.TuringRamEquivalence
end

-- Module 405/1686: Mathproof.Meta.Problem18RAMLax51ProofsCellToMicrocode20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
Translation from the current cell-to-cell RAM to the proof-internal
accumulator microcode. Each instruction occupies three slots. All addresses
and the word width are preserved: no scratch memory is reserved. Only the
microcode accumulator, represented by a Turing work tape, is additional.
-/

set_option autoImplicit false

namespace Lax51Proofs.CellToMicrocode

abbrev Block := Microcode.Instr × Microcode.Instr × Microcode.Instr

def lower : Lax13.Ram.Instr → Block
  | .set a n => (.load (.lit n), .store a, .load (.lit 0))
  | .load a b => (.load (.ind b), .store a, .load (.lit 0))
  | .store a b => (.load (.mem b), .storeInd a, .load (.lit 0))
  | .add a b c => (.load (.mem b), .add (.mem c), .store a)
  | .sub a b c => (.load (.mem b), .sub (.mem c), .store a)
  | .mul a b c => (.load (.mem b), .mul (.mem c), .store a)
  | .div a b c => (.load (.mem b), .div (.mem c), .store a)
  | .and a b c => (.load (.mem b), .and (.mem c), .store a)
  | .not a b => (.load (.mem b), .compl (.lit 0), .store a)
  | .shiftl a b c => (.load (.mem b), .shiftl (.mem c), .store a)
  | .jump target => (.load (.lit 0), .load (.lit 0), .jump (3 * target))
  | .jzero a target => (.load (.mem a), .load (.mem a), .jzero (3 * target))
  | .halt => (.halt, .halt, .halt)
  | .read a => (.read a, .load (.lit 0), .load (.lit 0))
  | .write a => (.write (.mem a), .load (.lit 0), .load (.lit 0))

def block (i : Lax13.Ram.Instr) : Microcode.Program :=
  [(lower i).1, (lower i).2.1, (lower i).2.2]

def compile (p : Lax13.Ram.Program) : Microcode.Program := p.flatMap block

@[simp] theorem block_length (i : Lax13.Ram.Instr) : (block i).length = 3 := rfl

@[simp] theorem compile_length (p : Lax13.Ram.Program) :
    (compile p).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons i p ih =>
      change (block i ++ compile p).length = _
      simp only [List.length_append, block_length, ih, List.length_cons, Nat.mul_succ]
      omega

theorem compile_get (p : Lax13.Ram.Program) (pc offset : Nat) (hoff : offset < 3) :
    (compile p)[3 * pc + offset]? = p[pc]?.bind (fun i => (block i)[offset]?) := by
  induction p generalizing pc with
  | nil => simp [compile]
  | cons i p ih =>
      cases pc with
      | zero => simp [compile, List.getElem?_append, hoff]
      | succ pc =>
          have hlarge : ¬3 * (pc + 1) + offset < 3 := by omega
          change (block i ++ compile p)[3 * (pc + 1) + offset]? = _
          simp only [List.getElem?_append, block_length, hlarge, if_false,
            List.getElem?_cons_succ]
          have heq : 3 * (pc + 1) + offset - 3 = 3 * pc + offset := by omega
          rw [heq]
          exact ih pc

def embed (s : Lax13.Ram.State) (accumulator : Nat) : Microcode.State :=
  { pc := 3 * s.pc, acc := accumulator, mem := s.mem, inp := s.inp, out := s.out }

def Normalized (w : Nat) (s : Lax13.Ram.State) : Prop :=
  ∀ a, s.mem a < 2 ^ w

theorem normalized_init (w : Nat) (input : List Nat) :
    Normalized w (Lax13.Ram.initState input) := by
  intro a
  exact Nat.two_pow_pos w

theorem normalized_effect {w : Nat} {s s' : Lax13.Ram.State}
    {i : Lax13.Ram.Instr} (hs : Normalized w s)
    (heffect : i.effect w s = some s') : Normalized w s' := by
  have hwrite (a v : Nat) : ∀ b, Lax13.Ram.setCell w s.mem a v b < 2 ^ w := by
    intro b
    simp only [Lax13.Ram.setCell]
    split
    · exact Nat.mod_lt _ (Nat.two_pow_pos w)
    · exact hs b
  cases i <;> simp [Lax13.Ram.Instr.effect] at heffect
  case read a =>
    cases hin : s.inp with
    | nil => simp [hin] at heffect
    | cons v vs =>
        simp [hin] at heffect
        subst s'
        exact hwrite a v
  all_goals
    subst s'
    first | exact hs | exact hwrite _ _

theorem effect_three {w : Nat} {p : Lax13.Ram.Program}
    {s s' : Lax13.Ram.State} {i : Lax13.Ram.Instr}
    (hfetch : p[s.pc]? = some i) (hs : Normalized w s)
    (heffect : i.effect w s = some s') (accumulator : Nat) :
    ∃ finalAccumulator,
      Microcode.run w (compile p) 3 (embed s accumulator) =
        some (embed s' finalAccumulator) := by
  have h0 : (compile p)[3 * s.pc]? = some (lower i).1 := by
    simpa [hfetch, block] using compile_get p s.pc 0 (by omega)
  have h1 : (compile p)[3 * s.pc + 1]? = some (lower i).2.1 := by
    simpa [hfetch, block] using compile_get p s.pc 1 (by omega)
  have h2 : (compile p)[3 * s.pc + 2]? = some (lower i).2.2 := by
    simpa [hfetch, block] using compile_get p s.pc 2 (by omega)
  have hmod (a : Nat) : s.mem a % 2 ^ w = s.mem a := Nat.mod_eq_of_lt (hs a)
  cases i <;> simp [Lax13.Ram.Instr.effect] at heffect
  case read a =>
    cases hin : s.inp with
    | nil => simp [hin] at heffect
    | cons v vs =>
        simp [hin] at heffect
        subst s'
        exact ⟨0, by
          simp [Microcode.run, Microcode.step, embed, h0, h1, h2,
            lower, Microcode.Instr.effect, Microcode.Op.value, hin,
            Nat.add_assoc, Nat.mul_add]
          rfl⟩
  all_goals
    subst s'
    simp [Microcode.run, Microcode.step, embed, h0, h1, h2,
      lower, Microcode.Instr.effect, Microcode.Op.value, hmod,
      Nat.add_assoc, Nat.mul_add,
      Microcode.State.mk.injEq] <;>
      (funext address; simp [Microcode.setCell, Lax13.Ram.setCell])

theorem microcode_run_add (w : Nat) (p : Microcode.Program) (m n : Nat)
    (s : Microcode.State) :
    Microcode.run w p (m + n) s =
      (Microcode.run w p m s).bind (Microcode.run w p n) := by
  induction m generalizing s with
  | zero => simp [Microcode.run]
  | succ m ih => simp [Nat.succ_add, Microcode.run, ih, Option.bind_assoc]

theorem run_translation {w t : Nat} {p : Lax13.Ram.Program}
    {s s' : Lax13.Ram.State} (hs : Normalized w s)
    (hrun : Lax13.Ram.run w p t s = some s') (accumulator : Nat) :
    ∃ finalAccumulator, Microcode.run w (compile p) (3 * t) (embed s accumulator) =
      some (embed s' finalAccumulator) := by
  induction t generalizing s accumulator with
  | zero =>
      simp [Lax13.Ram.run] at hrun
      subst s'
      exact ⟨accumulator, rfl⟩
  | succ t ih =>
      simp only [Lax13.Ram.run] at hrun
      cases hstep : Lax13.Ram.step w p s with
      | none => simp [hstep] at hrun
      | some middle =>
          simp only [hstep, Option.bind_some] at hrun
          cases hfetch : p[s.pc]? with
          | none => simp [Lax13.Ram.step, hfetch] at hstep
          | some i =>
              have heffect : i.effect w s = some middle := by
                simpa [Lax13.Ram.step, hfetch] using hstep
              obtain ⟨middleAccumulator, hthree⟩ := effect_three hfetch hs heffect accumulator
              obtain ⟨finalAccumulator, hrest⟩ := ih (normalized_effect hs heffect)
                hrun middleAccumulator
              refine ⟨finalAccumulator, ?_⟩
              rw [show 3 * (t + 1) = 3 + 3 * t by omega, microcode_run_add, hthree]
              exact hrest

theorem halt_translation {w : Nat} {p : Lax13.Ram.Program} {s : Lax13.Ram.State}
    (hhalt : Lax13.Ram.step w p s = none) (accumulator : Nat) :
    Microcode.step w (compile p) (embed s accumulator) = none := by
  have h0 := compile_get p s.pc 0 (by omega)
  cases hfetch : p[s.pc]? with
  | none =>
      have hfirst : (compile p)[3 * s.pc]? = none := by simpa [hfetch] using h0
      simp [Microcode.step, embed, hfirst]
  | some i =>
      have heffect : i.effect w s = none := by
        simpa [Lax13.Ram.step, hfetch] using hhalt
      have hfirst : (compile p)[3 * s.pc]? = some (lower i).1 := by
        simpa [hfetch, block] using h0
      cases i <;> simp [Lax13.Ram.Instr.effect] at heffect
      case halt => simp [Microcode.step, embed, hfirst, lower, Microcode.Instr.effect]
      case read a =>
        cases hin : s.inp with
        | nil => simp [Microcode.step, embed, hfirst, lower, Microcode.Instr.effect, hin]
        | cons v vs => simp [hin] at heffect

/-- Exact execution preservation, with the same width and exactly three
microcode steps per current RAM instruction. -/
theorem runsTo {w t : Nat} {p : Lax13.Ram.Program} {input output : List Nat}
    (hrun : Lax13.Ram.RunsTo w p input output t) :
    Microcode.RunsTo w (compile p) input output (3 * t) := by
  obtain ⟨s, hrun, hhalt, hout⟩ := hrun
  obtain ⟨accumulator, hmicro⟩ := run_translation (normalized_init w input) hrun 0
  exact ⟨embed s accumulator, hmicro, halt_translation hhalt accumulator, hout⟩

/-- Transfer the public polynomial-time hypothesis to the internal simulator.
Only the time polynomial changes, by a factor of three. -/
theorem polytime {f : List Nat → List Nat} (hf : Lax51.RamPolytime.RamPolytime f) :
    ∃ (p : Microcode.Program) (wordBound timeBound : Polynomial Nat),
      ∀ x, Lax51.RamPolytime.FitsInWords
          (wordBound.eval (Lax51.BinaryWordEncoding.bitSize x)) ((x.length :: x) ++ f x) ∧
        ∀ w, wordBound.eval (Lax51.BinaryWordEncoding.bitSize x) ≤ w →
          ∃ t ≤ timeBound.eval (Lax51.BinaryWordEncoding.bitSize x),
            Microcode.RunsTo w p (x.length :: x) (f x) t := by
  obtain ⟨p, wordBound, timeBound, hram⟩ := hf
  refine ⟨compile p, wordBound, 3 * timeBound, ?_⟩
  intro x
  obtain ⟨hfits, hall⟩ := hram x
  refine ⟨hfits, ?_⟩
  intro w hw
  obtain ⟨t, ht, hrun⟩ := hall w hw
  exact ⟨3 * t, by simpa using Nat.mul_le_mul_left 3 ht, runsTo hrun⟩

/-- The threshold function is retained, including its computability proof. -/
theorem computable {f : List Nat → List Nat}
    (hf : Lax51.TuringRamEquivalence.RamComputable f) :
    ∃ (p : Microcode.Program) (threshold : List Nat → Nat), Computable threshold ∧
      ∀ x w, threshold x ≤ w → ∃ t, Microcode.RunsTo w p (x.length :: x) (f x) t := by
  obtain ⟨p, threshold, hthreshold, hram⟩ := hf
  refine ⟨compile p, threshold, hthreshold, ?_⟩
  intro x w hw
  obtain ⟨t, ht⟩ := hram x w hw
  exact ⟨3 * t, runsTo ht⟩

end Lax51Proofs.CellToMicrocode
end

-- Module 406/1686: Mathproof.Meta.Problem18RAMLax51ProofsRamToTMPolytime20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Lax51Proofs.RamToTM

open Turing TM2 Polynomial Lax51Proofs.Microcode
open Lax51.BinaryWordEncoding Lax51.RamPolytime

noncomputable section

def ramSimulationTM (p : Program) (wordBound : Polynomial Nat) : FinTM2 where
  K := WrapperStack
  k₀ := .input
  k₁ := .output
  Γ := WrapperAlphabet
  Λ := CombinedLabel p (programArgumentBound p) wordBound
  main := .inl (.inl (.inl .scan))
  σ := WrapperState (programArgumentBound p)
  initialState := default
  m := combinedProgram p (programArgumentBound p) le_rfl wordBound

noncomputable def terminalCostPolynomial
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  let w := polynomialSimpleMajorant wordBound + 1
  2 * timeBound * (12 * w + 22) + 28 * w + 65

noncomputable def middleCostPolynomial
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  coreSimulationPolynomial (polynomialSimpleMajorant wordBound) timeBound +
    terminalCostPolynomial wordBound timeBound + 1

noncomputable def initialCoreSizePolynomial
    (wordBound : Polynomial Nat) : Polynomial Nat :=
  let w := polynomialSimpleMajorant wordBound + 1
  w + (X + 1) * (w + 1) + 3

noncomputable def cleanupCostPolynomial (p : Program)
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  let pushes := programPushBound
    (middleProgram p (programArgumentBound p) le_rfl)
  2 * (C 13 * (initialCoreSizePolynomial wordBound +
    C pushes * middleCostPolynomial wordBound timeBound)) + 13

noncomputable def outputCostPolynomial
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  let w := polynomialSimpleMajorant wordBound + 1
  4 + timeBound * (3 * w + 3)

noncomputable def ramToTMTimePolynomial (p : Program)
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  fullInputCostPolynomial wordBound + 2 +
    middleCostPolynomial wordBound timeBound +
    outputCostPolynomial wordBound timeBound +
    cleanupCostPolynomial p wordBound timeBound + 1

@[simp] theorem terminalCostPolynomial_eval
    (wordBound timeBound : Polynomial Nat) (n : Nat) :
    (terminalCostPolynomial wordBound timeBound).eval n =
      2 * timeBound.eval n *
          (12 * ((polynomialSimpleMajorant wordBound).eval n + 1) + 22) +
        28 * ((polynomialSimpleMajorant wordBound).eval n + 1) + 65 := by
  simp [terminalCostPolynomial]

@[simp] theorem middleCostPolynomial_eval
    (wordBound timeBound : Polynomial Nat) (n : Nat) :
    (middleCostPolynomial wordBound timeBound).eval n =
      (coreSimulationPolynomial (polynomialSimpleMajorant wordBound) timeBound).eval n +
        (terminalCostPolynomial wordBound timeBound).eval n + 1 := by
  simp [middleCostPolynomial]

@[simp] theorem initialCoreSizePolynomial_eval
    (wordBound : Polynomial Nat) (n : Nat) :
    (initialCoreSizePolynomial wordBound).eval n =
      ((polynomialSimpleMajorant wordBound).eval n + 1) +
        (n + 1) * ((polynomialSimpleMajorant wordBound).eval n + 2) + 3 := by
  simp [initialCoreSizePolynomial]

@[simp] theorem cleanupCostPolynomial_eval (p : Program)
    (wordBound timeBound : Polynomial Nat) (n : Nat) :
    (cleanupCostPolynomial p wordBound timeBound).eval n =
      let pushes := programPushBound
        (middleProgram p (programArgumentBound p) le_rfl)
      2 * (13 * ((initialCoreSizePolynomial wordBound).eval n +
        pushes * (middleCostPolynomial wordBound timeBound).eval n)) + 13 := by
  simp [cleanupCostPolynomial]

@[simp] theorem outputCostPolynomial_eval
    (wordBound timeBound : Polynomial Nat) (n : Nat) :
    (outputCostPolynomial wordBound timeBound).eval n =
      4 + timeBound.eval n *
        (3 * ((polynomialSimpleMajorant wordBound).eval n + 1) + 3) := by
  simp [outputCostPolynomial]

@[simp] theorem ramToTMTimePolynomial_eval (p : Program)
    (wordBound timeBound : Polynomial Nat) (n : Nat) :
    (ramToTMTimePolynomial p wordBound timeBound).eval n =
      (fullInputCostPolynomial wordBound).eval n + 2 +
      (middleCostPolynomial wordBound timeBound).eval n +
      (outputCostPolynomial wordBound timeBound).eval n +
      (cleanupCostPolynomial p wordBound timeBound).eval n + 1 := by
  simp [ramToTMTimePolynomial]

theorem cleaned_output_stacks (tapes : CoreStack → List SparseSymbol)
    (output : List Nat) :
    cleanedStacks
        (outputAdapterStacks [] (encode output)
          (wrapperCoreStacks tapes [] [])) =
      wrapperCoreStacks (fun _ => []) [] (encode output) := by
  funext k
  cases k with
  | input => simp [cleanedStacks, outputAdapterStacks, wrapperCoreStacks] <;> rfl
  | output => simp [cleanedStacks, outputAdapterStacks, wrapperCoreStacks]
  | core k =>
      cases k <;>
        simp [cleanedStacks, outputAdapterStacks, wrapperCoreStacks] <;> rfl

set_option maxHeartbeats 3000000 in
theorem combined_runsTo_bounded (p : Program)
    (wordBound timeBound : Polynomial Nat) (x output : List Nat) (t : Nat)
    (hfits : FitsInWords (wordBound.eval (bitSize x))
      ((x.length :: x) ++ output))
    (ht : t ≤ timeBound.eval (bitSize x))
    (hram : RunsTo (simulationWordWidth wordBound x) p
      (x.length :: x) output t) :
    ∃ steps ≤ (ramToTMTimePolynomial p wordBound timeBound).eval (bitSize x),
      ((fun o => o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
        (some (mapLabelCfg embedInputCombined
          (fullInputCfg (.inl (.inl .scan))
            (default : WrapperState (programArgumentBound p))
            (inputWidthInitialStacks (encode x))))) =
      some ⟨none, default,
        wrapperCoreStacks (fun _ => []) [] (encode output)⟩ := by
  rcases combined_runsTo_complete p wordBound x output t hfits hram with
    ⟨ss, coreSteps, stopSteps, finalState, finalTapes,
      hmem, houtLength, hcore, hstop, hcleanup, hrun⟩
  let n := bitSize x
  let w := simulationWordWidth wordBound x
  let pushes := programPushBound
    (middleProgram p (programArgumentBound p) le_rfl)
  let middleBound := (middleCostPolynomial wordBound timeBound).eval n
  have hcorePoly : coreSteps ≤
      (coreSimulationPolynomial (polynomialSimpleMajorant wordBound) timeBound).eval n := by
    apply finiteSparseRun_steps_le_corePolynomial
      (polynomialSimpleMajorant wordBound) timeBound n w t coreSteps
    · simp [w, n, simulationWordWidth]
    · exact ht
    · exact hcore
  have hstopPoly : stopSteps ≤
      (terminalCostPolynomial wordBound timeBound).eval n := by
    apply hstop.trans
    have hw : w = (polynomialSimpleMajorant wordBound).eval n + 1 := by
      simp [w, n, simulationWordWidth]
    let widthCost := 12 * w + 22
    have hmemTime := hmem.trans ht
    have hprod := Nat.mul_le_mul_right widthCost hmemTime
    simp only [operandEvalBound, terminalCostPolynomial_eval]
    rw [← hw]
    dsimp [widthCost] at hprod
    nlinarith
  have hmiddle : coreSteps + stopSteps + 1 ≤ middleBound := by
    dsimp [middleBound]
    rw [middleCostPolynomial_eval]
    exact Nat.add_le_add_right (Nat.add_le_add hcorePoly hstopPoly) 1
  have hx := Lax51Proofs.Encoding.length_le_bitSize x
  have hinitial : coreSize w (sparseInitState (x.length :: x)) ≤
      (initialCoreSizePolynomial wordBound).eval n := by
    simp [coreSize_eq, sparseInitState, initialCoreSizePolynomial_eval,
      w, n, simulationWordWidth]
    nlinarith
  have hcleanupPoly : cleanupTotalCost
        (outputAdapterStacks [] (encode output)
          (wrapperCoreStacks finalTapes [] [])) ≤
      (cleanupCostPolynomial p wordBound timeBound).eval n := by
    apply hcleanup.trans
    rw [cleanupCostPolynomial_eval]
    dsimp only [pushes]
    have hmul : (coreSteps + stopSteps + 1) * pushes ≤
        pushes * middleBound := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left pushes hmiddle
    have hins := Nat.add_le_add hinitial hmul
    have hscaled := Nat.mul_le_mul_left 13 hins
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hscaled) 13
  have houtputPoly :
      4 + output.length * (3 * w + 3) ≤
        (outputCostPolynomial wordBound timeBound).eval n := by
    rw [outputCostPolynomial_eval]
    have hw : w = (polynomialSimpleMajorant wordBound).eval n + 1 := by
      simp [w, n, simulationWordWidth]
    rw [hw]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right
        (3 * ((polynomialSimpleMajorant wordBound).eval n + 1) + 3)
        (houtLength.trans ht)) 4
  let decoded := outputAdapterStacks [] (encode output)
    (wrapperCoreStacks finalTapes [] [])
  let steps := fullInputCost wordBound x + 2 +
    (coreSteps + stopSteps + 1) +
    (4 + output.length * (3 * w + 3) +
      (cleanupTotalCost decoded + 1))
  refine ⟨steps, ?_, ?_⟩
  · rw [ramToTMTimePolynomial_eval]
    have hinput := fullInputCost_le_polynomial wordBound x
    dsimp only [steps, decoded]
    calc
      fullInputCost wordBound x + 2 + (coreSteps + stopSteps + 1) +
          (4 + output.length * (3 * w + 3) +
            (cleanupTotalCost
              (outputAdapterStacks [] (encode output)
                (wrapperCoreStacks finalTapes [] [])) + 1)) ≤
        (fullInputCostPolynomial wordBound).eval (bitSize x) + 2 +
          middleBound +
          ((outputCostPolynomial wordBound timeBound).eval n +
            ((cleanupCostPolynomial p wordBound timeBound).eval n + 1)) := by
              gcongr
      _ = (fullInputCostPolynomial wordBound).eval (bitSize x) + 2 +
          middleBound + (outputCostPolynomial wordBound timeBound).eval n +
          (cleanupCostPolynomial p wordBound timeBound).eval n + 1 := by omega
  · dsimp only [steps, decoded]
    rw [cleaned_output_stacks] at hrun
    simpa [w, Nat.add_assoc] using hrun

theorem ramSimulation_initList (p : Program) (wordBound : Polynomial Nat)
    (input : List Symbol) :
    Turing.initList (ramSimulationTM p wordBound) input =
      mapLabelCfg embedInputCombined
        (fullInputCfg (.inl (.inl .scan))
          (default : WrapperState (programArgumentBound p))
          (inputWidthInitialStacks input)) := by
  simp only [Turing.initList, ramSimulationTM, mapLabelCfg, fullInputCfg]
  congr 1
  funext k
  cases k with
  | input => simp [inputWidthInitialStacks]
  | output => simp [inputWidthInitialStacks]
  | core k => simp [inputWidthInitialStacks]

theorem ramSimulation_haltList (p : Program) (wordBound : Polynomial Nat)
    (output : List Symbol) :
    Turing.haltList (ramSimulationTM p wordBound) output =
      ⟨none, default,
        wrapperCoreStacks (fun _ => []) [] output⟩ := by
  simp only [Turing.haltList, ramSimulationTM]
  congr 1
  funext k
  cases k with
  | input => simp [wrapperCoreStacks] <;> rfl
  | output => simp [wrapperCoreStacks]
  | core k => simp [wrapperCoreStacks] <;> rfl

/-- The actual compiler witness also certifies every work alphabet is finite. -/
theorem ramPolytime_to_finiteTuringPolytime {f : List Nat → List Nat}
    (hf : RamPolytime f) :
    ∃ M : TM2ComputableInPolyTime encode encode f, ∀ k, Finite (M.tm.Γ k) := by
  rcases CellToMicrocode.polytime hf with ⟨p, wordBound, timeBound, hram⟩
  refine ⟨{
    tm := ramSimulationTM p wordBound
    inputAlphabet := Equiv.refl Symbol
    outputAlphabet := Equiv.refl Symbol
    time := ramToTMTimePolynomial p wordBound timeBound
    outputsFun := ?_ }, ?_⟩
  · intro x
    rcases hram x with ⟨hfits, hallWidths⟩
    have hw : wordBound.eval (bitSize x) ≤ simulationWordWidth wordBound x :=
      (polynomial_eval_le_simpleMajorant wordBound (bitSize x)).trans
        (by simp [simulationWordWidth])
    let witness := Classical.indefiniteDescription
      (fun t => t ≤ timeBound.eval (bitSize x) ∧
        RunsTo (simulationWordWidth wordBound x) p
          (x.length :: x) (f x) t)
      (hallWidths (simulationWordWidth wordBound x) hw)
    rcases witness with ⟨t, ht, hrun⟩
    let simulationWitness := Classical.indefiniteDescription
      (fun steps => steps ≤
          (ramToTMTimePolynomial p wordBound timeBound).eval (bitSize x) ∧
        ((fun o => o.bind (TM2.step
          (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
          (some (mapLabelCfg embedInputCombined
            (fullInputCfg (.inl (.inl .scan))
              (default : WrapperState (programArgumentBound p))
              (inputWidthInitialStacks (encode x))))) =
        some ⟨none, default,
          wrapperCoreStacks (fun _ => []) [] (encode (f x))⟩)
      (combined_runsTo_bounded p wordBound timeBound x (f x) t
        hfits ht hrun)
    rcases simulationWitness with ⟨steps, hsteps, htm⟩
    refine ⟨⟨steps, ?_⟩, hsteps⟩
    rw [ramSimulation_initList]
    simp only [Option.map_some]
    rw [ramSimulation_haltList]
    have mapSymmRefl (xs : List Symbol) :
        List.map (⇑(Equiv.refl Symbol).symm) xs = xs := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons]; rw [ih]; rfl
    have mapInvRefl (xs : List Symbol) :
        List.map (Equiv.refl Symbol).invFun xs = xs := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons]; rw [ih]; rfl
    have hstart : mapLabelCfg
        (embedInputCombined (p := p) (N := programArgumentBound p)
          (wordBound := wordBound))
        (fullInputCfg (.inl (.inl .scan))
          (default : WrapperState (programArgumentBound p))
          (inputWidthInitialStacks
            (List.map (Equiv.refl Symbol).invFun (encode x)))) =
        mapLabelCfg
          (embedInputCombined (p := p) (N := programArgumentBound p)
            (wordBound := wordBound))
          (fullInputCfg (.inl (.inl .scan)) default
            (inputWidthInitialStacks (encode x))) := by
      congr 6
      exact mapInvRefl _
    have hend : (⟨none, default,
        wrapperCoreStacks (fun _ => []) []
          (List.map (Equiv.refl Symbol).invFun (encode (f x)))⟩ :
        TM2.Cfg WrapperAlphabet
          (CombinedLabel p (programArgumentBound p) wordBound)
          (WrapperState (programArgumentBound p))) =
        ⟨none, default,
          wrapperCoreStacks (fun _ => []) [] (encode (f x))⟩ := by
      congr 6
      exact mapInvRefl _
    change ((fun o => o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
      (some (mapLabelCfg
        (embedInputCombined (p := p) (N := programArgumentBound p)
          (wordBound := wordBound))
        (fullInputCfg (.inl (.inl .scan)) default
          (inputWidthInitialStacks
            (List.map (Equiv.refl Symbol).invFun (encode x)))))) =
      some ⟨none, default,
        wrapperCoreStacks (fun _ => []) []
          (List.map (Equiv.refl Symbol).invFun (encode (f x)))⟩
    rw [hstart, hend]
    exact htm
  · intro k
    change Finite (WrapperAlphabet k)
    infer_instance

end

end Lax51Proofs.RamToTM
end

-- Module 407/1686: Mathproof.Meta.Problem18RootTotalParser20261001
-- End of third-party portion.
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootTotalParser20261001
open Turing Problem18RootParserSemantics20261001
open Problem18RootRetainedHeaderIMP20261001 Problem18RootGuardedWordParser20261001
open Problem18EncodedTMComposition20261001

/-- A single concrete finite-alphabet machine on every bit string, with a proved
polynomial time bound, preserving every valid header and coefficient. -/
theorem parser_machine :
    ∃ M : TM2ComputableInPolyTime id Lax51.BinaryWordEncoding.encode parsedWords,
      ∀ k,Finite (M.tm.Γ k) := by
  obtain ⟨V,hV⟩:=Lax51Proofs.RamToTM.ramPolytime_to_finiteTuringPolytime validate_ramPolytime
  let first:=TMComposition.computableInPolyTime decoderMachine V
  let firstBits : TM2ComputableInPolyTime id id
      (fun xs : List Bool=>Lax51.BinaryWordEncoding.encode (validate (decodedWords xs))) :=
    {toTM2ComputableAux:=first.toTM2ComputableAux,time:=first.time,outputsFun:=first.outputsFun}
  let raw:=TMComposition.computableInPolyTime firstBits Problem18RootParserFlagFilter20261001.filterMachine
  let M : TM2ComputableInPolyTime id Lax51.BinaryWordEncoding.encode parsedWords :=
    { toTM2ComputableAux:=raw.toTM2ComputableAux
      time:=raw.time
      outputsFun:=fun xs=>by
        simpa only [Function.comp_apply,filtered_validate,parsedWords,id_eq] using raw.outputsFun xs }
  refine ⟨M,?_⟩
  exact composition_finite firstBits Problem18RootParserFlagFilter20261001.filterMachine
    (composition_finite decoderMachine V decoder_finite hV)
    Problem18RootParserFlagFilter20261001.filter_finite

end Mathproof.Problem18RootTotalParser20261001
end

-- Module 408/1686: Mathproof.Meta.Problem18IMPSourceDispatchProgram20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPSourceDispatchProgram20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18IMPSourceDispatch20261001 Problem18RootRetainedValidatorIMP20261001
open Problem18RootRetainedHeaderIMP20261001 Problem18IMPPolynomialCompiler20261001
open Lax51.BinaryWordEncoding Lax51.RamPolytime

def body (B : Nat) : Com := .seq (readFields headerNames)
  (.seq (routeCom B) (.seq (.assign "left" (.sub (.var "len") (.lit 8))) scan))
def program (B : Nat) : Com := .seq (.read "len")
  (.ite (.lt (.var "len") (.lit 8)) (.write (.lit 0)) (body B))

def routed (B : Nat) : List Nat→List Nat
  | tag::u::q::p::e::a::b::c::data=>
      [tag,u,q,p,e,a,b,c]++routeWords B tag a b c++data
  | _=>[0]

theorem short_routed (B : Nat) (xs : List Nat) (h : xs.length<8) : routed B xs=[0] := by
  unfold routed
  split
  · simp only [List.length_cons] at h; omega
  · rfl

theorem program_ok (B : Nat) : Com.Ok validatorLayout (program B) := by
  simp [validatorLayout,program,body,routeCom,sortCom,leCom,leafCom,branchCom,
    orderCode,minimumName,middleName,headerNames,readFields,scan,scanBody,echoRead,
    Com.Ok,Cond.Ok,Expr.Ok,condExpr]

/-- Every numeric input, including malformed data, has a linear-step actual
execution. The fixed threshold appears only in a bounded comparison. -/
theorem program_run (B W M : Nat) (xs : List Nat) (hM : 9≤M) (hW : M<W)
    (hB : B<W) (hlen : xs.length<M) (hv : ∀v∈xs,v<M) :
    ∃τ,Run W (program B) (initEnv (fun _=>0) (xs.length::xs)) τ (30*xs.length+100) ∧
      τ.out=routed B xs := by
  let σ := initEnv (fun _=>0) (xs.length::xs)
  let σ₁ : Env:={σ.setVar "len" xs.length with inp:=xs}
  have hr : Run W (.read "len") σ σ₁ 1:=Run.read rfl
  have ht : (Cond.lt (.var "len") (.lit 8)).evalB W σ₁=some (decide (xs.length<8)) := by
    simp [evalB_condLt_iff,σ₁,hlen.trans hW]; omega
  by_cases hshort : xs.length<8
  · have hw:=Run.write (σ:=σ₁) (evalB_lit (by omega : 0<W))
    have hh:=hr.seq (Run.ite_true (b:=.lt (.var "len") (.lit 8)) (d:=body B)
      (by simpa only [hshort,decide_true] using ht) hw)
    refine ⟨_,hh.mono (by simp [Expr.size,Cond.size] <;> omega),?_⟩
    simp [σ₁,σ,initEnv,short_routed B xs hshort]
  · obtain ⟨tag,u,q,p,e,a,b,c,data,rfl⟩:=header_exists xs (by omega)
    let σ₂ : Env:= {readEnv headerNames (tag::u::q::p::e::a::b::c::data) σ₁ with out:=[tag,u,q,p,e,a,b,c]}
    let σ₃ : Env:= {σ₂ with out:=σ₂.out++routeWords B tag a b c}
    let σ₄ := σ₃.setVar "left" data.length
    have hrh:=readFields_run headerNames (tag::u::q::p::e::a::b::c::data) σ₁
      (by simp [headerNames]) rfl W (fun v h=>(hv v h).trans hW)
    have hσ₁ : ∀x,σ₁.vars x<M := by
      intro x
      simp only [σ₁,Env.setVar]
      split_ifs <;> first | exact hlen | exact (by dsimp [σ,initEnv]; omega)
    have hσ₂ : ∀x,σ₂.vars x<M:=readEnv_bounded headerNames _ _ _ hv hσ₁
    have hroute : Run W (routeCom B) σ₂ σ₃ 40 := by
      have hr0 := routeCom_run B W σ₂ (by omega) hB (fun x=>(hσ₂ x).trans hW)
      have htag : σ₂.vars "tag"=tag := by simp [σ₂,readEnv,headerNames]
      have ha' : σ₂.vars "a"=a := by simp [σ₂,readEnv,headerNames]
      have hb' : σ₂.vars "b"=b := by simp [σ₂,readEnv,headerNames]
      have hc' : σ₂.vars "c"=c := by simp [σ₂,readEnv,headerNames]
      rw [htag,ha',hb',hc'] at hr0
      exact hr0
    have hdata : data.length<M:=by simp only [List.length_cons] at hlen; omega
    have hlength : data.length+8<M:=by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen
    have hd : (Expr.sub (.var "len") (.lit 8)).evalB W σ₃=some data.length := by
      simp [evalB_bin_iff,σ₃,σ₂,readEnv,headerNames,σ₁,σ,initEnv,Bop.apply]
      constructor <;> omega
    have ha:=Run.assign (x:="left") hd
    have hp : σ₄.vars "p"=p := by simp [σ₄,σ₃,σ₂,readEnv,headerNames]
    have hpW : p<W := (hv p (by simp)).trans hW
    obtain ⟨τ,hscan,_,_,_,hout⟩:=scan_run W p data σ₄ (by omega) hpW rfl
      (by simp [σ₄]) hp (hdata.trans hW) (fun v h=>(hv v (by simp [h])).trans hW)
    have hbody:=hrh.seq (hroute.seq (ha.seq hscan))
    have hh:=hr.seq (Run.ite_false (b:=.lt (.var "len") (.lit 8)) (c:=.write (.lit 0))
      (by simpa only [hshort,decide_false] using ht) hbody)
    refine ⟨τ,hh.mono ?_,?_⟩
    · simp [headerNames,Expr.size,Cond.size]; omega
    · rw [hout]
      simp [σ₄,σ₃,σ₂,routed,List.append_assoc]

theorem routed_ramPolytime (B : Nat) : RamPolytime (routed B) := by
  apply ramPolytime_of_bounded_imp validatorLayout (program B) (routed B)
    (Polynomial.C (B+10)) (30*Polynomial.X+100) (program_ok B)
  intro xs
  let n:=bitSize xs
  let M:=2^(n+4)
  let W:=2^(B+10+n+1)
  have hM : 9≤M := by
    have hh : 2^4≤M:=Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at hh
    omega
  have hW : M<W := Nat.pow_lt_pow_right (by omega) (by omega)
  have hBW : B<W := by
    have hh : B<2^B:=Nat.lt_two_pow_self
    exact hh.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow : 2^(n+1)≤M:=Nat.pow_le_pow_right (by omega) (by omega)
  have hlen : xs.length<M:=
    (Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one xs).trans_le hpow
  have hv : ∀v∈xs,v<M:=fun v h=>
    (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one h).trans_le hpow
  obtain ⟨τ,hr,ho⟩:=program_run B W M xs hM hW hBW hlen hv
  have hcost : 30*xs.length+100≤30*n+100:=by
    have hh:=Lax51Proofs.Encoding.length_le_bitSize xs
    dsimp [n]
    omega
  refine ⟨(fun _=>0),τ,?_,ho⟩
  convert hr.mono hcost using 1 <;> simp [W,n]

end Mathproof.Problem18IMPSourceDispatchProgram20261001
end

-- Module 409/1686: Mathproof.Meta.Problem18EncodedSourceDispatchMachine20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18EncodedSourceDispatchMachine20261001
open Turing Problem18RootParserSemantics20261001 Problem18RootParser20261001
open Problem18IMPSourceDispatchProgram20261001 Problem18IMPSourceDispatch20261001
open Problem18EncodedTMComposition20261001 Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
open Problem18EncodedSourceCheck20261001 Problem18RootGuardedWordParser20261001

def dispatchedWords (B : Nat) (bits : List Bool) : List Nat := routed B (parsedWords bits)

/-- The actual total parser, header sort and routing run on one finite machine,
uniform in all fields and dimensions; B is fixed before the input is read. -/
theorem dispatch_machine (B : Nat) :
    ∃ M : TM2ComputableInPolyTime id Lax51.BinaryWordEncoding.encode (dispatchedWords B),
      ∀k,Finite (M.tm.Γ k) := by
  obtain ⟨P,hP⟩:=Problem18RootTotalParser20261001.parser_machine
  obtain ⟨R,hR⟩:=Lax51Proofs.RamToTM.ramPolytime_to_finiteTuringPolytime (routed_ramPolytime B)
  let M:=TMComposition.computableInPolyTime P R
  exact ⟨M,composition_finite P R hP hR⟩

theorem dispatch_malformed (B : Nat) (bits : List Bool) (h : parseBits bits=none) :
    dispatchedWords B bits=[0] := by
  rw [dispatchedWords,parsedWords_rejected bits h]
  rfl

theorem dispatch_source_words {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (B : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K) :
    dispatchedWords B (sourceBits F u q A)=
      [0,u.toNat,q,F.p,F.e,a,b,c]++routeWords B 0 a b c++
        (List.finRange F.e).map (fun i=>(F.modulus i).val)++tensorCoordinates F A := by
  rw [dispatchedWords,parsed_source F u q ha hb hc A]
  simp [header,routed,List.append_assoc]

/-! ### Refinement of the encoded `dispatch` -/

theorem parseNumbers_serialize :
    ∀ (xs : List Nat) (d : Problem18RootParser20261001.ParsedInput),
      parseNumbers xs=some d → xs=serialize d
  | tag::u::q::p::e::a::b::c::data, d, h => by
      simp only [parseNumbers] at h
      split_ifs at h with hv
      cases h
      rfl
  | [], _, h | [_], _, h | [_,_], _, h | [_,_,_], _, h | [_,_,_,_], _, h
  | [_,_,_,_,_], _, h | [_,_,_,_,_,_], _, h | [_,_,_,_,_,_,_], _, h => by
      simp [parseNumbers] at h

theorem dispatch_parse (B : Nat) (bits : List Bool) (d : Problem18RootParser20261001.ParsedInput)
    (o : Problem18TensorSorting20261001.Order) (r : Nat) (h : dispatch B bits=some (d,o,r)) :
    parseBits bits=some d := by
  unfold dispatch at h
  cases hp : parseBits bits with
  | none=>simp [hp] at h
  | some d'=>
    simp only [hp,Option.bind_some] at h
    split_ifs at h
    have he := Option.some.inj h
    simp only [Prod.mk.injEq] at he
    rw [he.1]

theorem parsedWords_accept (bits : List Bool) (d : Problem18RootParser20261001.ParsedInput)
    (hp : parseBits bits=some d) : parsedWords bits=serialize d := by
  have h1 : parseNumbers (decodedWords bits)=some d := by rw [decoded_parse]; exact hp
  unfold parsedWords checkedWords
  rw [h1]
  simp only [Option.isSome_some,if_true]
  exact parseNumbers_serialize _ _ h1

/-- Exact refinement: on every accepted input, the machine output is the parsed
header, then the order code and literal branch code returned by `dispatch`, then the
untouched payload. -/
theorem dispatchedWords_accept (B : Nat) (bits : List Bool)
    (d : Problem18RootParser20261001.ParsedInput) (o : Problem18TensorSorting20261001.Order)
    (r : Nat) (h : dispatch B bits=some (d,o,r)) :
    dispatchedWords B bits=
      [d.tag,d.unitary,d.q,d.p,d.e,d.a,d.b,d.c]++[orderCode o,r]++d.data := by
  rw [dispatchedWords,parsedWords_accept bits d (dispatch_parse B bits d o r h),serialize]
  rw [←routeWords_dispatch B bits d o r h]
  simp [routed,List.append_assoc]

/-- One finite polynomial-time machine, fixed by `B` alone, computing the routed
words on every Boolean input; malformed inputs produce `[0]`, accepted inputs the
exact `dispatch` refinement. -/
theorem dispatch_machine_spec (B : Nat) :
    ∃ M : TM2ComputableInPolyTime id Lax51.BinaryWordEncoding.encode (dispatchedWords B),
      (∀k,Finite (M.tm.Γ k)) ∧
      (∀bits,parseBits bits=none → dispatchedWords B bits=[0]) ∧
      (∀bits d o r,dispatch B bits=some (d,o,r) →
        dispatchedWords B bits=
          [d.tag,d.unitary,d.q,d.p,d.e,d.a,d.b,d.c]++[orderCode o,r]++d.data) := by
  obtain ⟨M,hM⟩ := dispatch_machine B
  exact ⟨M,hM,dispatch_malformed B,dispatchedWords_accept B⟩

end Mathproof.Problem18EncodedSourceDispatchMachine20261001
end

-- Module 410/1686: Mathproof.Meta.Problem18ConstraintEventFactor20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ConstraintEventFactor20261001
open scoped BigOperators
open Classical
open Mathproof.Problem18RandomConstraintMoment20260930
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Fintype V]
  [Module K V] [FiniteDimensional K V]
attribute [local instance] Fintype.ofFinite

/-- The exact codimension factor for the actual product of common kernels. -/
theorem constraint_rows_card_mul {d : ℕ}
    (g : (Fin d → K) →ₗ[K] Module.Dual K V) (hg : Function.Injective g) (m : ℕ) :
    Fintype.card (Fin m → constraintKernel g)*Fintype.card K^(d*m)=
      Fintype.card (Fin m → V) := by
  have hc := constraintKernel_codim g hg
  have hd := Submodule.finrank_le (constraintKernel g)
  have he : Module.finrank K (constraintKernel g)+d=Module.finrank K V := by omega
  simp only [Fintype.card_fun,Fintype.card_fin]
  rw [Module.card_eq_pow_finrank (K := K) (V := constraintKernel g),
    Module.card_eq_pow_finrank (K := K) (V := V),←pow_mul,←pow_mul,←pow_add,
    ←add_mul,he]

end Mathproof.Problem18ConstraintEventFactor20261001
end

-- Module 411/1686: Mathproof.Meta.Problem18RootConditionedRows20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedRows20261001
open scoped BigOperators
open Classical Problem18InvariantIntersectionAverage20260930 Problem18RandomConstraintMoment20260930
open Problem18ConstraintEventFactor20261001
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype W]

/-- An actual change of row coordinates bijects the full-rank anchor sample. -/
def frameEquiv (e : V≃ₗ[K]W) (d : Nat) : InjectiveSample K V d≃InjectiveSample K W d where
  toFun M:=⟨e.toLinearMap.comp M.val,e.injective.comp M.property⟩
  invFun M:=⟨e.symm.toLinearMap.comp M.val,e.symm.injective.comp M.property⟩
  left_inv M:=by apply Subtype.ext; ext x; simp
  right_inv M:=by apply Subtype.ext; ext x; simp

/-- Literal cross-orthogonality to the anchor, with all constraints exposed. -/
def Cross (e : V≃ₗ[K]Module.Dual K V) {d m : Nat}
    (M : InjectiveSample K V d) (N : Fin m → V) : Prop :=
  ∀j x,e (M.val x) (N j)=0

end Mathproof.Problem18RootConditionedRows20261001
end

-- Module 412/1686: Mathproof.Meta.Problem18RootConditionedMetric20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedMetric20261001
open scoped BigOperators Matrix
open Classical
variable {K : Type*} [Field K] [StarRing K] {a b m : Nat}

/-- Change only the leftover-row coordinates, preserving every common linear constraint. -/
def mixRows {V : Type*} [AddCommGroup V] [Module K V]
    (R : Matrix (Fin m) (Fin m) K) (N : Fin m → V) : Fin m → V :=
  fun j => ∑ r, R j r • N r

theorem mixRows_mul {V : Type*} [AddCommGroup V] [Module K V]
    (R T : Matrix (Fin m) (Fin m) K) (N : Fin m → V) :
    mixRows R (mixRows T N)=mixRows (R*T) N := by
  funext j
  simp only [mixRows,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem mixRows_one {V : Type*} [AddCommGroup V] [Module K V] (N : Fin m → V) :
    mixRows (1 : Matrix (Fin m) (Fin m) K) N=N := by
  funext j
  simp [mixRows,Matrix.one_apply]

/-- This is an actual sample bijection, not a distributional premise. -/
def mixRowsEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (R : (Matrix (Fin m) (Fin m) K)ˣ) : (Fin m → V)≃(Fin m → V) where
  toFun:=mixRows R.val
  invFun:=mixRows (R⁻¹).val
  left_inv N:=by rw [mixRows_mul,Units.inv_mul,mixRows_one]
  right_inv N:=by rw [mixRows_mul,Units.mul_inv,mixRows_one]

def rowBlock (N : Fin m → Fin a → Fin b → K) (i : Fin a) : Matrix (Fin m) (Fin b) K :=
  fun r j => N r i j

def metricGram (J : Matrix (Fin m) (Fin m) K) (N : Fin m → Fin a → Fin b → K) :
    Matrix (Fin b) (Fin b) K := ∑ i,(rowBlock N i)ᴴ*J*rowBlock N i

theorem rowBlock_mix (R : Matrix (Fin m) (Fin m) K) (N : Fin m → Fin a → Fin b → K)
    (i : Fin a) : rowBlock (mixRows R N) i=R*rowBlock N i := by
  ext r j
  simp [rowBlock,mixRows,Matrix.mul_apply,Finset.sum_apply]

/-- The exact Gram transformation under an arbitrary invertible normal-form basis. -/
theorem metricGram_mix (J R : Matrix (Fin m) (Fin m) K)
    (N : Fin m → Fin a → Fin b → K) :
    metricGram J (mixRows R N)=metricGram (Rᴴ*J*R) N := by
  simp only [metricGram,rowBlock_mix,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Uniform constrained-row probabilities are unchanged by this actual basis change. -/
theorem metricGram_event_card [Fintype K] (E : Submodule K (Fin a → Fin b → K))
    (J : Matrix (Fin m) (Fin m) K) (R : (Matrix (Fin m) (Fin m) K)ˣ)
    (P : Matrix (Fin b) (Fin b) K → Prop) :
    Nat.card {N : Fin m → E // P (metricGram J (fun j => (N j).val))}=
      Nat.card {N : Fin m → E // P (metricGram (R.valᴴ*J*R.val) (fun j => (N j).val))} := by
  let e : (Fin m → E)≃(Fin m → E):=mixRowsEquiv R
  have he (N : Fin m → E) :
      (fun j => (e N j).val)=mixRows R.val (fun j => (N j).val) := by
    funext j
    simp [e,mixRowsEquiv,mixRows]
  let ee : {N : Fin m → E // P (metricGram (R.valᴴ*J*R.val) (fun j => (N j).val))}≃
      {N : Fin m → E // P (metricGram J (fun j => (N j).val))} :=
    { toFun:=fun N=>⟨e N.val,by rw [he,metricGram_mix]; exact N.property⟩
      invFun:=fun N=>⟨e.symm N.val,by
        have hh:=he (e.symm N.val)
        rw [e.apply_symm_apply] at hh
        rw [←metricGram_mix,←hh]
        exact N.property⟩
      left_inv:=by intro N; apply Subtype.ext; exact e.symm_apply_apply _
      right_inv:=by intro N; apply Subtype.ext; exact e.apply_symm_apply _ }
  exact (Nat.card_congr ee).symm

end Mathproof.Problem18RootConditionedMetric20261001
end

-- Module 413/1686: Mathproof.Meta.Problem18HermitianFourierCore20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Existing Hermitian Gauss proofs reused with narrow imports. -/
namespace Mathproof.Problem18HermitianFourierCore20260930
open scoped BigOperators Matrix
open Matrix Finset Classical
open Mathproof.Problem18FourierCore20260930
variable {K : Type*} [Field K]

theorem fixed_scalar_descends {F : Type*} [Field F] [Fintype F] [Finite K]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (x : K) (hx : star x = x) :
    ∃ d : F, algebraMap F K d = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).2 σ
  have hf : FiniteField.frobeniusAlgEquivOfAlgebraic F K x = x := by
    change x ^ Fintype.card F = x
    rw [Fintype.card_eq_nat_card, ← hstar x]
    exact hx
  have hp : ∀ m : ℕ, (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ m) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hf, ih]
  exact hp j.val

theorem quadratic_trace
    {F : Type*} [Field F] [Fintype F] [Finite K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + star x := by
  have hd : Module.finrank F K = 2 := by
    apply Nat.pow_right_injective (show 2 ≤ Nat.card F from Finite.one_lt_card)
    change Nat.card F ^ Module.finrank F K = Nat.card F ^ 2
    rw [← Module.natCard_eq_pow_finrank, hcard]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hd]
  simp [Finset.sum_range_succ, hstar]

theorem hermitian_pairing_star
    {i : Type*} [Fintype i] [StarRing K]
    (A : Matrix i i K) (hA : Aᴴ = A) (x y : i → K) :
    star (star x ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ x) := by
  rw [← star_dotProduct_star, star_star, star_mulVec, hA, ← dotProduct_mulVec]

/-- The ground-field value of the Hermitian quadratic form, obtained by fixed-field descent. -/
noncomputable def hermitianQuadratic
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A : Matrix i i K) (hA : Aᴴ = A) (x : i → K) : F :=
  (fixed_scalar_descends hstar (star x ⬝ᵥ (A *ᵥ x))
    (hermitian_pairing_star A hA x x)).choose

theorem hermitian_quadratic_spec
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A : Matrix i i K) (hA : Aᴴ = A) (x : i → K) :
    algebraMap F K (hermitianQuadratic hstar A hA x) = star x ⬝ᵥ (A *ᵥ x) :=
  (fixed_scalar_descends hstar (star x ⬝ᵥ (A *ᵥ x))
    (hermitian_pairing_star A hA x x)).choose_spec

/-- The exact Hermitian Gauss magnitude for every matrix, including singular matrices
and characteristic two. The quadratic form and its polarization are proved explicitly. -/
theorem hermitian_quadratic_fourier
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (hp : 0 < ringChar F) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (A : Matrix i i K) (hA : Aᴴ = A) :
    ‖(∑ x, ψ (hermitianQuadratic hstar A hA x)) / (Fintype.card (i → K) : ℂ)‖ ^ 2 =
      ((Fintype.card K : ℝ) ^ A.rank)⁻¹ := by
  refine trace_matrix_quadratic_fourier hp ψ hψ A (hermitianQuadratic hstar A hA) ?_ ?_
  · intro x h
    apply FaithfulSMul.algebraMap_injective F K
    simp only [map_add, hermitian_quadratic_spec, quadratic_trace hcard hstar]
    change star (x + h) ⬝ᵥ (A *ᵥ (x + h)) =
      star x ⬝ᵥ (A *ᵥ x) + star h ⬝ᵥ (A *ᵥ h) +
        (star x ⬝ᵥ (A *ᵥ h) + star (star x ⬝ᵥ (A *ᵥ h)))
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add]
    rw [hermitian_pairing_star A hA x h]
    ring
  · intro h hh
    apply FaithfulSMul.algebraMap_injective F K
    rw [hermitian_quadratic_spec, map_zero, hh, dotProduct_zero]

end Mathproof.Problem18HermitianFourierCore20260930
end

-- Module 414/1686: Mathproof.Meta.Problem18UnitaryRestrictionRank20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18UnitaryRestrictionRank20260930
open scoped Matrix
open Module Matrix
open Mathproof.Problem18RestrictionRank20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Entrywise field automorphisms preserve rank over finite fields. -/
theorem finite_rank_map_ringEquiv {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) K) (e : K ≃+* K) :
    (A.map e).rank = A.rank := by
  classical
  have hm (f : K ≃+* K) (B : Matrix (Fin n) (Fin m) K) (x : Fin m → K) :
      (B.map f) *ᵥ (f ∘ x) = f ∘ (B *ᵥ x) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_def]
  let E : LinearMap.ker A.mulVecLin ≃ LinearMap.ker (A.map e).mulVecLin :=
    { toFun := fun x => ⟨e ∘ x.val, by
        change (A.map e) *ᵥ (e ∘ x.val) = 0
        rw [hm]
        have hx : A *ᵥ x.val = 0 := x.property
        rw [hx]
        ext i
        simp⟩
      invFun := fun y => ⟨e.symm ∘ y.val, by
        have hy : (A.map e) *ᵥ y.val = 0 := y.property
        have hh := hm e.symm (A.map e) y.val
        rw [hy] at hh
        simpa [Matrix.map_map, Function.comp_def, Pi.zero_def] using hh⟩
      left_inv := by intro x; ext i; simp
      right_inv := by intro x; ext i; simp }
  have hk : finrank K (LinearMap.ker A.mulVecLin) =
      finrank K (LinearMap.ker (A.map e).mulVecLin) := by
    apply Nat.pow_right_injective (show 2 ≤ Nat.card K from Finite.one_lt_card)
    change Nat.card K ^ finrank K (LinearMap.ker A.mulVecLin) =
      Nat.card K ^ finrank K (LinearMap.ker (A.map e).mulVecLin)
    rw [← Module.natCard_eq_pow_finrank, ← Module.natCard_eq_pow_finrank]
    exact Nat.card_congr E
  have h₁ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h₂ := LinearMap.finrank_range_add_finrank_ker (A.map e).mulVecLin
  change A.rank + _ = _ at h₁
  change (A.map e).rank + _ = _ at h₂
  omega

theorem finite_rank_conjTranspose [StarRing K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) K) : Aᴴ.rank = A.rank := by
  calc
    Aᴴ.rank = Aᵀ.rank := finite_rank_map_ringEquiv Aᵀ (starRingAut : K ≃+* K)
    _ = A.rank := Matrix.rank_transpose A

/-- Unitary restriction has the same sharp image-intersection loss, over
finite fields in every characteristic. -/
theorem hermitian_restriction_rank_loss [StarRing K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsHermitian)
    (X : Matrix (Fin n) (Fin m) K) :
    A.rank ≤ (Xᴴ * A * X).rank +
      2 * finrank K ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.ker Xᴴ.mulVecLin) := by
  have h₁ := finrank_comp_add_intersection Xᴴ.mulVecLin A.mulVecLin
  have h₂ := finrank_comp_add_intersection Xᴴ.mulVecLin (A * X).mulVecLin
  have hle : LinearMap.range (A * X).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hi := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker Xᴴ.mulVecLin) hle)
  have ht : (A * X).rank = (Xᴴ * A).rank := by
    rw [← finite_rank_conjTranspose (A * X), Matrix.conjTranspose_mul, hA.eq]
  rw [← Matrix.mulVecLin_mul] at h₁ h₂
  change (Xᴴ * A).rank + _ = A.rank at h₁
  change (Xᴴ * (A * X)).rank + _ = (A * X).rank at h₂
  rw [← Matrix.mul_assoc, ht] at h₂
  omega

theorem kernel_parameterization_unitary_annihilator [StarRing K] {n m d : ℕ}
    (M : Matrix (Fin d) (Fin n) K) (X : Matrix (Fin n) (Fin m) K)
    (hX : LinearMap.range X.mulVecLin = LinearMap.ker M.mulVecLin) :
    LinearMap.ker Xᴴ.mulVecLin = LinearMap.range Mᴴ.mulVecLin := by
  have hMX : M * X = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.zero_mulVec]
    change (M * X) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec]
    exact hX.le ⟨v, rfl⟩
  have ht : Xᴴ * Mᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hMX
  have hle : LinearMap.range Mᴴ.mulVecLin ≤ LinearMap.ker Xᴴ.mulVecLin := by
    rintro v ⟨w, rfl⟩
    change Xᴴ *ᵥ (Mᴴ *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, ht, Matrix.zero_mulVec]
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h₁ := LinearMap.finrank_range_add_finrank_ker Xᴴ.mulVecLin
  have h₂ := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change Xᴴ.rank + _ = _ at h₁
  change M.rank + _ = _ at h₂
  rw [finite_rank_conjTranspose] at h₁
  have hx : X.rank = finrank K (LinearMap.ker M.mulVecLin) := by
    unfold Matrix.rank
    rw [hX]
  change Mᴴ.rank = _
  rw [finite_rank_conjTranspose]
  omega

end Mathproof.Problem18UnitaryRestrictionRank20260930
end

-- Module 415/1686: Mathproof.Meta.Problem18RestrictedHermitianFourier20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RestrictedHermitianFourier20260930
open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18HermitianFourierCore20260930
open Mathproof.Problem18UnitaryRestrictionRank20260930

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]

/-- The restricted Hermitian character decays according to the actual
annihilator intersection, including in characteristic two. -/
theorem restricted_hermitian_fourier_bound {n m : ℕ}
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsHermitian)
    (X : Matrix (Fin n) (Fin m) K) :
    ‖(∑ x : Fin m → K, ψ (hermitianQuadratic hstar A hA.eq (X *ᵥ x))) /
        (Fintype.card (Fin m → K) : ℂ)‖ ^ 2 ≤
      ((Fintype.card K : ℝ) ^
        (A.rank - 2 * Module.finrank K
          ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.ker Xᴴ.mulVecLin)))⁻¹ := by
  have hB : (Xᴴ * A * X)ᴴ = Xᴴ * A * X := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  have hquad (x : Fin m → K) :
      hermitianQuadratic hstar A hA.eq (X *ᵥ x) =
      hermitianQuadratic hstar (Xᴴ * A * X) hB x := by
    apply FaithfulSMul.algebraMap_injective F K
    simp only [hermitian_quadratic_spec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec (star x) Xᴴ, Matrix.vecMul_conjTranspose, star_star]
  simp_rw [hquad]
  have hp : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  have he : ‖(∑ x : Fin m → K,
      ψ (hermitianQuadratic hstar (Xᴴ * A * X) hB x)) /
      (Fintype.card (Fin m → K) : ℂ)‖^2 =
        ((Fintype.card K : ℝ)^(Xᴴ * A * X).rank)⁻¹ := by
    convert! hermitian_quadratic_fourier hcard hstar hp ψ hψ (Xᴴ * A * X) hB using 1
    all_goals (congr 5 <;> exact Subsingleton.elim _ _)
  rw [he]
  have hr := hermitian_restriction_rank_loss A hA X
  have hd : A.rank - 2 * Module.finrank K
      ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.ker Xᴴ.mulVecLin) ≤
        (Xᴴ * A * X).rank := by omega
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Fintype.card_pos (α := K)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq hd)

end Mathproof.Problem18RestrictedHermitianFourier20260930
end

-- Module 416/1686: Mathproof.Meta.Problem18AveragedHermitianConstraint20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18AveragedHermitianConstraint20260930
open scoped BigOperators Matrix
open Matrix Classical
open Mathproof.Problem18RestrictedHermitianFourier20260930
open Mathproof.Problem18HermitianFourierCore20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]

noncomputable def constraintSpace {n d : ℕ} (g : (Fin d → K) →ₗ[K] (Fin n → K)) :
    Submodule K (Fin n → K) := LinearMap.ker (LinearMap.toMatrix' g)ᴴ.mulVecLin

/-- The actual Hermitian phase on the orthogonal complement of a sampled column space. -/
theorem constrained_moment_le {n d : ℕ}
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x : K,star x=x^Nat.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (A : Matrix (Fin n) (Fin n) K) (hA : A.IsHermitian)
    (g : (Fin d → K) →ₗ[K] (Fin n → K)) (s : ℕ) :
    (‖(∑x : constraintSpace g,ψ (hermitianQuadratic hstar A hA.eq x.val)) /
      (Fintype.card (constraintSpace g) : ℂ)‖^2)^s  ≤
      (((Fintype.card K : ℝ)^(A.rank-2*Module.finrank K
        ↥(LinearMap.range g ⊓ LinearMap.range A.mulVecLin)))⁻¹)^s := by
  let E := constraintSpace g
  let m := Module.finrank K E
  let e : E ≃ₗ[K] (Fin m → K) := (Module.finBasis K E).equivFun
  let X := LinearMap.toMatrix' (E.subtype.comp e.symm.toLinearMap)
  have hXlin : X.mulVecLin=E.subtype.comp e.symm.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  have hX : LinearMap.range X.mulVecLin=LinearMap.ker (LinearMap.toMatrix' g)ᴴ.mulVecLin := by
    rw [hXlin,LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    exact Submodule.range_subtype E
  have hg : (LinearMap.toMatrix' g).mulVecLin=g := Matrix.toLin'_toMatrix' g
  have heval (x : Fin m → K) : X*ᵥx=(e.symm x).val :=
    LinearMap.congr_fun hXlin x
  have hcardE : Fintype.card E=Fintype.card (Fin m → K) := Fintype.card_congr e.toEquiv
  have hs : (∑x : E,ψ (hermitianQuadratic hstar A hA.eq x.val)) =
      ∑x : Fin m → K,ψ (hermitianQuadratic hstar A hA.eq (X*ᵥx)) := by
    rw [←Equiv.sum_comp e.symm.toEquiv]
    simp_rw [heval]
    rfl
  have hb1 := restricted_hermitian_fourier_bound hcard hstar ψ hψ A hA X
  rw [Mathproof.Problem18UnitaryRestrictionRank20260930.kernel_parameterization_unitary_annihilator
    (LinearMap.toMatrix' g)ᴴ X hX,Matrix.conjTranspose_conjTranspose,hg,inf_comm] at hb1
  rw [hs,hcardE]
  exact pow_le_pow_left₀ (by positivity) hb1 s

attribute [local irreducible] Finset.univ

/-- Actual uniform independent constraints, with the image-intersection law proved. -/
theorem averaged_moment_le {n : ℕ}
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x : K,star x=x^Nat.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (A : Matrix (Fin n) (Fin n) K) (hA : A.IsHermitian)
    (d : ℕ) (hd : d ≤ n) (s : ℕ) :
    (∑g : InjectiveSample K (Fin n → K) d,
      (‖(∑x : constraintSpace g.val,ψ (hermitianQuadratic hstar A hA.eq x.val)) /
        (Fintype.card (constraintSpace g.val) : ℂ)‖^2)^s) /
      Nat.card (InjectiveSample K (Fin n → K) d)  ≤
    ∑u : Fin (d+1),
      (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
        ((Fintype.card K : ℝ)^(u.val*(n-A.rank)))⁻¹) *
      (((Fintype.card K : ℝ)^(A.rank-2*u.val))⁻¹)^s := by
  let f : ℕ → ℝ := fun u => (((Fintype.card K : ℝ)^(A.rank-2*u))⁻¹)^s
  have hb := invariant_intersection_weight_average_le (K := K) (V := Fin n → K) (LinearMap.range A.mulVecLin) d
    (by simpa using hd) f (fun _ => by dsimp [f]; positivity)
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb
  dsimp only [f] at hb
  change _ ≤ ∑u : Fin (d+1),
    (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
      ((Fintype.card K : ℝ)^(u.val*(n-A.rank)))⁻¹) *
      (((Fintype.card K : ℝ)^(A.rank-2*u.val))⁻¹)^s at hb
  have hb' :
      (∑g : InjectiveSample K (Fin n → K) d,
        (((Fintype.card K : ℝ)^(A.rank-2*Module.finrank K
          ↥(LinearMap.range g.val ⊓ LinearMap.range A.mulVecLin)))⁻¹)^s) /
        Nat.card (InjectiveSample K (Fin n → K) d) ≤
      ∑u : Fin (d+1),
        (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
          ((Fintype.card K : ℝ)^(u.val*(n-A.rank)))⁻¹) *
          (((Fintype.card K : ℝ)^(A.rank-2*u.val))⁻¹)^s := by
    convert! hb using 1 <;> congr! (postTransparency := .reducible)
  apply le_trans ?_ hb'
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun g _ => constrained_moment_le hcard hstar ψ hψ A hA g.val s)

end Mathproof.Problem18AveragedHermitianConstraint20260930
end

-- Module 417/1686: Mathproof.Meta.Problem18HermitianRepeatedCoordinates20260930
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianRepeatedCoordinates20260930
open scoped BigOperators Matrix
open Matrix Classical
open Mathproof.Problem18AveragedHermitianConstraint20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [Algebra F K] [StarRing K]

noncomputable def repeatedMatrix {b : ℕ} (a : ℕ)
    (A : selfAdjoint (Matrix (Fin b) (Fin b) K)) : Matrix (Fin (b*a)) (Fin (b*a)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal (fun _ : Fin a => A.val))

theorem repeatedMatrix_hermitian {b : ℕ} (a : ℕ)
    (A : selfAdjoint (Matrix (Fin b) (Fin b) K)) : (repeatedMatrix a A).IsHermitian :=
  (show (Matrix.blockDiagonal (fun _ : Fin a => A.val)).IsHermitian from
    FiniteFieldOrthogonalUnitaryTI.block_diagonal_hermitian A.val A.property).reindex _

theorem repeatedMatrix_rank {b : ℕ} (a : ℕ)
    (A : selfAdjoint (Matrix (Fin b) (Fin b) K)) : (repeatedMatrix a A).rank=a*A.val.rank := by
  rw [repeatedMatrix,Matrix.rank_reindex,FiniteFieldOrthogonalUnitaryTI.block_diagonal_rank]
  simp only [Fintype.card_fin]

noncomputable def repeatedGram {a b : ℕ} (x : Fin (b*a) → K) :
    selfAdjoint (Matrix (Fin b) (Fin b) K) :=
  FiniteFieldOrthogonalUnitaryTI.gramHermitian (fun i j => x (finProdFinEquiv (i,j)))

/-- The actual Gram output phase is exactly the repeated Hermitian quadratic phase. -/
theorem character_repeatedGram {a b : ℕ}
    (hstar : ∀x : K,star x=x^Nat.card F) (ψ : AddChar F ℂ)
    (A : selfAdjoint (Matrix (Fin b) (Fin b) K)) (x : Fin (b*a) → K) :
    FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter hstar ψ A (repeatedGram x) =
      ψ (Mathproof.Problem18HermitianFourierCore20260930.hermitianQuadratic hstar
        (repeatedMatrix a A) (repeatedMatrix_hermitian a A).eq x) := by
  rw [repeatedGram,FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter_gram]
  congr 1
  apply FaithfulSMul.algebraMap_injective F K
  rw [FiniteFieldOrthogonalUnitaryTI.hermitian_quadratic_spec,
    Mathproof.Problem18HermitianFourierCore20260930.hermitian_quadratic_spec]
  simp only [repeatedMatrix,Matrix.reindex_apply,Matrix.mulVec,Matrix.submatrix_apply,dotProduct]
  rw [←Equiv.sum_comp (finProdFinEquiv : Fin b × Fin a ≃ Fin (b*a))]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Equiv.symm_apply_apply]
  congr 1
  rw [←Equiv.sum_comp (finProdFinEquiv : Fin b × Fin a ≃ Fin (b*a))]
  simp only [Equiv.symm_apply_apply]

end Mathproof.Problem18HermitianRepeatedCoordinates20260930
end

-- Module 418/1686: Mathproof.Meta.Problem18RootTensorGramCoordinates20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootTensorGramCoordinates20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedMetric20261001
variable {K : Type*} [Field K] [StarRing K] {a b m : Nat}

/-- Tensor right-Grams conjugate the second coordinate. Transposition makes
this convention explicit, rather than identifying it with the dual convention. -/
def tensorGram (J : Matrix (Fin m) (Fin m) K) (N : Fin m → Fin a → Fin b → K) :
    Matrix (Fin b) (Fin b) K := (metricGram Jᵀ N)ᵀ

/-- Entries of the actual ordinary/Hermitian right Gram. -/
theorem tensorGram_one_apply (N : Fin m → Fin a → Fin b → K) (i j : Fin b) :
    tensorGram 1 N i j=∑r,∑k,N r k i*star (N r k j) := by
  simp only [tensorGram,Matrix.transpose_one,metricGram,Matrix.mul_one,
    Matrix.transpose_apply,Matrix.sum_apply,Matrix.mul_apply,rowBlock,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- In the bilinear cases this is literally the matrix right-Gram. -/
theorem tensorGram_bilinear [TrivialStar K] (J : Matrix (Fin m) (Fin m) K)
    (N : Fin m → Fin a → Fin b → K) :
    tensorGram J N=∑i,(rowBlock N i)ᵀ*J*rowBlock N i := by
  simp only [tensorGram,metricGram,Matrix.transpose_sum,Matrix.transpose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,Matrix.mul_assoc]

/-- Exact connection to the existing Hermitian Fourier sampler. -/
theorem tensorGram_one_repeated (N : Fin m → Fin a → Fin b → K) :
    tensorGram 1 N=↑(∑r,Problem18HermitianRepeatedCoordinates20260930.repeatedGram
      (a:=a) (b:=b) (fun p=>N r (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1)) := by
  ext i j
  rw [tensorGram_one_apply]
  simp [Problem18HermitianRepeatedCoordinates20260930.repeatedGram,
    FiniteFieldOrthogonalUnitaryTI.gramHermitian,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.sum_apply]

/-- Normal-form changes preserve every constrained-sample event, including
anchor-dependent affine translations of the output. -/
theorem tensorGram_event_card [Fintype K] (E : Submodule K (Fin a → Fin b → K))
    (J H : Matrix (Fin m) (Fin m) K) (R : (Matrix (Fin m) (Fin m) K)ˣ)
    (hR : R.valᴴ*Jᵀ*R.val=Hᵀ) (P : Matrix (Fin b) (Fin b) K → Prop) :
    Nat.card {N : Fin m → E // P (tensorGram J (fun j=>(N j).val))}=
      Nat.card {N : Fin m → E // P (tensorGram H (fun j=>(N j).val))} := by
  simpa only [tensorGram,hR] using metricGram_event_card E Jᵀ R (fun M=>P Mᵀ)

end Mathproof.Problem18RootTensorGramCoordinates20261001
end

-- Module 419/1686: Mathproof.Meta.Problem18AnchorContractionCoordinates20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorContractionCoordinates20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Matrix
open scoped Matrix BigOperators
open FiniteFieldOrthogonalUnitaryTI
open Mathproof.Problem18RootTensorGramCoordinates20261001
open Mathproof.Problem18RootConditionedMetric20261001
open Mathproof.Problem18PolynomialCovariantSpan20261001
variable {K r d m k : Type*} [Field K] [StarRing K]
  [Fintype r] [Fintype d] [Fintype m] [Fintype k]
  [DecidableEq d] [DecidableEq m]

/-- The actual primary projection in an arbitrary ambient basis has exactly the
source Gram contribution; the inverse is used only through its checked equation. -/
theorem pulled_projector_gram
    (E : Matrix r (d ⊕ m) K) (U : Matrix (d ⊕ m) r K) (hUE : U*E=1)
    (B : Matrix d d K) (C : Matrix m m K) (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix d k K) (N : Matrix m k K) :
    (E*fromRows M N)ᴴ*(E*(fromBlocks 1 0 0 0 : Matrix (d ⊕ m) (d ⊕ m) K)*U)*(E*fromRows M N)=Mᴴ*B*M := by
  calc
    _ = (fromRows M N)ᴴ*(Eᴴ*E)*(fromBlocks 1 0 0 0 : Matrix (d ⊕ m) (d ⊕ m) K)*(U*E)*fromRows M N := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = Mᴴ*B*M := by
      rw [hE,hUE,Matrix.mul_one,conjTranspose_fromRows_eq_fromCols_conjTranspose]
      simp only [fromCols_mul_fromBlocks,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,
        add_zero,zero_add,Matrix.mul_one]

/-- The full tensor Gram is the sum of the two actual orthogonal-block contributions. -/
theorem pulled_total_gram
    (E : Matrix r (d ⊕ m) K) (B : Matrix d d K) (C : Matrix m m K)
    (hE : Eᴴ*E=fromBlocks B 0 0 C) (M : Matrix d k K) (N : Matrix m k K) :
    (E*fromRows M N)ᴴ*(E*fromRows M N)=Mᴴ*B*M+Nᴴ*C*N := by
  calc
    _ = (fromRows M N)ᴴ*(Eᴴ*E)*fromRows M N := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hE,conjTranspose_fromRows_eq_fromCols_conjTranspose]
      simp only [fromCols_mul_fromBlocks,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

/-- The transpose on the metric is essential for the frozen unitary covariant. -/
theorem partialTrace_metric {a b n : ℕ}
    (J : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin a × Fin b) K) :
    partialTraceRight ((Mᴴ*J*M)ᵀ)=tensorGram Jᵀ (fun r i j=>M r (i,j)) := by
  ext i j
  simp only [partialTraceRight,LinearMap.coe_mk,AddMonoidHom.coe_mk,AddHom.coe_mk,tensorGram,
    Matrix.transpose_transpose,metricGram,Matrix.transpose_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,rowBlock]

/-- Literal source and complement coordinates give the frozen R₀, including its
second-coordinate conjugation, without changing the tensor predicate. -/
theorem rightMoment_zero_coordinates {a b c n l : ℕ}
    (E : Matrix (Fin c) (Fin n ⊕ Fin l) K)
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin l) (Fin l) K)
    (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix (Fin n) (Fin a × Fin b) K) (N : Matrix (Fin l) (Fin a × Fin b) K) :
    rightMoment (E*fromRows M N) 0=
      tensorGram Bᵀ (fun r i j=>M r (i,j))+tensorGram Cᵀ (fun r i j=>N r (i,j)) := by
  simp only [rightMoment,pow_zero,weightedContraction,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_one]
  rw [pulled_total_gram E B C hE M N,Matrix.transpose_add,map_add,
    partialTrace_metric,partialTrace_metric]

/-- The polynomial projector used by the actual contraction family exposes
exactly the primary-coordinate Gram, not a freshly sampled replacement. -/
theorem polynomial_projector_contraction {a b c n l : ℕ}
    (E : Matrix (Fin c) (Fin n ⊕ Fin l) K)
    (U : Matrix (Fin n ⊕ Fin l) (Fin c) K) (hUE : U*E=1)
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin l) (Fin l) K)
    (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix (Fin n) (Fin a × Fin b) K) (N : Matrix (Fin l) (Fin a × Fin b) K)
    (p : Polynomial K)
    (hp : Polynomial.aeval ((E*fromRows M N)*(E*fromRows M N)ᴴ) p=
      E*(fromBlocks 1 0 0 0 : Matrix (Fin n ⊕ Fin l) (Fin n ⊕ Fin l) K)*U) :
    weightedContraction (E*fromRows M N)
      (Polynomial.aeval ((E*fromRows M N)*(E*fromRows M N)ᴴ) p)=
        tensorGram Bᵀ (fun r i j=>M r (i,j)) := by
  change partialTraceRight (((E*fromRows M N)ᴴ*
    Polynomial.aeval ((E*fromRows M N)*(E*fromRows M N)ᴴ) p*(E*fromRows M N))ᵀ)=_
  rw [hp,pulled_projector_gram E U hUE B C hE M N,partialTrace_metric]
/-- Actual generation by the source and complementary Gram contributions
forces generation by the frozen finite first-family contractions. -/
theorem adapted_pair_generation_suffices {a b c n l : ℕ} (hc : 0<c)
    (E : Matrix (Fin c) (Fin n ⊕ Fin l) K)
    (U : Matrix (Fin n ⊕ Fin l) (Fin c) K) (hUE : U*E=1)
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin l) (Fin l) K)
    (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix (Fin n) (Fin a × Fin b) K) (N : Matrix (Fin l) (Fin a × Fin b) K)
    (p : Polynomial K)
    (hp : Polynomial.aeval ((E*fromRows M N)*(E*fromRows M N)ᴴ) p=
      E*(fromBlocks 1 0 0 0 : Matrix (Fin n ⊕ Fin l) (Fin n ⊕ Fin l) K)*U)
    (hgen : Algebra.adjoin K
      ({tensorGram Bᵀ (fun r i j=>M r (i,j)),tensorGram Cᵀ (fun r i j=>N r (i,j))} :
        Set (Matrix (Fin b) (Fin b) K))=⊤) :
    Algebra.adjoin K (Set.range (fun t : Fin c=>rightMoment (E*fromRows M N) t.val))=⊤ := by
  apply projector_pair_generation_suffices hc (E*fromRows M N) p
  rw [polynomial_projector_contraction E U hUE B C hE M N p hp,
    rightMoment_zero_coordinates E B C hE M N]
  let H := tensorGram Bᵀ (fun r i j=>M r (i,j))
  let T := tensorGram Cᵀ (fun r i j=>N r (i,j))
  let A := Algebra.adjoin K ({H,H+T} : Set (Matrix (Fin b) (Fin b) K))
  have hH : H∈A := Algebra.subset_adjoin (by simp)
  have hHT : H+T∈A := Algebra.subset_adjoin (by simp)
  have hT : T∈A := by simpa only [add_sub_cancel_left] using A.sub_mem hHT hH
  apply top_unique
  rw [←hgen]
  apply Algebra.adjoin_le
  intro X hX
  rcases hX with rfl | hX
  · exact hH
  · have hx : X=T := Set.mem_singleton_iff.mp hX
    rw [hx]
    exact hT
end
end Mathproof.Problem18AnchorContractionCoordinates20261001
end

-- Module 420/1686: Mathproof.Meta.Problem18AnchorInvariantCoordinates20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorInvariantCoordinates20261001
noncomputable section
open Classical Matrix
open scoped Matrix BigOperators
variable {K r d m k : Type*} [Field K] [StarRing K]
  [Fintype r] [Fintype d] [Fintype m] [Fintype k]
  [DecidableEq d] [DecidableEq m]
set_option backward.isDefEq.respectTransparency false

/-- The literal conjugated Gram operator in an adapted orthogonal basis. -/
theorem conjugated_gram_blocks
    (E : Matrix r (d⊕m) K) (U : Matrix (d⊕m) r K) (hUE : U*E=1)
    (B : Matrix d d K) (C : Matrix m m K) (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix d k K) (N : Matrix m k K) :
    U*((E*fromRows M N)*(E*fromRows M N)ᴴ)*E=
      fromBlocks (M*Mᴴ*B) (M*Nᴴ*C) (N*Mᴴ*B) (N*Nᴴ*C) := by
  calc
    _ = (U*E)*fromRows M N*(fromRows M N)ᴴ*(Eᴴ*E) := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hUE,Matrix.one_mul,hE,conjTranspose_fromRows_eq_fromCols_conjTranspose,
        fromRows_mul_fromCols,fromBlocks_multiply]
      simp only [Matrix.mul_zero,add_zero,zero_add]

/-- Invariance of the actual source summand forces exactly the raw cross
constraint consumed by the conditioned complement law. -/
theorem invariant_forces_cross_zero
    (E : Matrix r (d⊕m) K) (U : Matrix (d⊕m) r K) (hUE : U*E=1)
    (B : Matrix d d K) (C : Matrix m m K) (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix d k K) (N : Matrix m k K) (hB : IsUnit B)
    (hinv : (U*((E*fromRows M N)*(E*fromRows M N)ᴴ)*E).toBlocks₂₁=0) :
    N*Mᴴ=0 := by
  rw [conjugated_gram_blocks E U hUE B C hE M N,Matrix.toBlocks_fromBlocks₂₁] at hinv
  obtain ⟨b,rfl⟩ := hB
  have hh := congrArg (fun X : Matrix m d K=>X*(↑(b⁻¹) : Matrix d d K)) hinv
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] using hh

/-- Nonsingularity of the actual primary restriction makes the exposed rows
linearly independent. This is derived before conditioning, not presumed uniform. -/
theorem primary_nonsingular_rows
    (B : Matrix d d K) (M : Matrix d k K) (hR : IsUnit (M*Mᴴ*B)) :
    Function.Injective (fun x : d→K=>x ᵥ* M) := by
  obtain ⟨R,hR⟩ := hR
  have hright : M*(Mᴴ*B*(↑(R⁻¹) : Matrix d d K))=1 := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←hR,Units.mul_inv]
  intro x y h
  have hh := congrArg (fun z : k→K=>z ᵥ* (Mᴴ*B*(↑(R⁻¹) : Matrix d d K))) h
  simpa only [Matrix.vecMul_vecMul,hright,Matrix.vecMul_one] using hh

/-- The actual primary block is the source Gram endomorphism in the same
coordinates used by the raw-cross identity and projector contraction. -/
theorem primary_block_nonsingular_rows
    (E : Matrix r (d⊕m) K) (U : Matrix (d⊕m) r K) (hUE : U*E=1)
    (B : Matrix d d K) (C : Matrix m m K) (hE : Eᴴ*E=fromBlocks B 0 0 C)
    (M : Matrix d k K) (N : Matrix m k K)
    (hR : IsUnit ((U*((E*fromRows M N)*(E*fromRows M N)ᴴ)*E).toBlocks₁₁)) :
    Function.Injective (fun x : d→K=>x ᵥ* M) := by
  apply primary_nonsingular_rows B M
  simpa only [conjugated_gram_blocks E U hUE B C hE M N,Matrix.toBlocks_fromBlocks₁₁] using hR
end
end Mathproof.Problem18AnchorInvariantCoordinates20261001
end

-- Module 421/1686: Mathproof.Meta.Problem18RootComplementNormalForms20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootComplementNormalForms20261001
open scoped Matrix
open Classical
open Problem18OddFormCoordinates20260930 Problem18DiagonalFormOrder20260930
open Problem18FinalFactor20260930
variable {K : Type*} [Field K] [Fintype K] {m : Nat}

/-- A basis is an actual invertible matrix in the raw leftover-row coordinates. -/
noncomputable def matrixUnit (e : (Fin m → K)≃ₗ[K](Fin m → K)) : (Matrix (Fin m) (Fin m) K)ˣ where
  val:=LinearMap.toMatrix' e.toLinearMap
  inv:=LinearMap.toMatrix' e.symm.toLinearMap
  val_inv:=by rw [←LinearMap.toMatrix'_comp]; simp
  inv_val:=by rw [←LinearMap.toMatrix'_comp]; simp

/-- Exact matrix congruence derived from the actual form isometry. -/
theorem matrixUnit_congruence (e : (Fin m → K)≃ₗ[K](Fin m → K))
    (J H : Matrix (Fin m) (Fin m) K) (he : ∀x y,J.toBilin' (e x) (e y)=H.toBilin' x y) :
    (matrixUnit e).valᵀ*J*(matrixUnit e).val=H := by
  have h : J.toBilin'.comp e.toLinearMap e.toLinearMap=H.toBilin' := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact he x y
  have hh:=congrArg LinearMap.BilinForm.toMatrix' h
  simpa only [LinearMap.BilinForm.toMatrix'_comp,LinearMap.BilinForm.toMatrix'_toBilin',matrixUnit] using hh

/-- Every actual odd-characteristic nonsingular complement has the weighted model.
The change of coordinates is produced from the form, before any anchor is exposed. -/
theorem odd_normal_form (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm)
    (hn : J.det≠0) (h2 : (2:K)≠0) :
    ∃ (w : Fin m → K) (R : (Matrix (Fin m) (Fin m) K)ˣ),
      (∀i,w i≠0) ∧ R.valᵀ*J*R.val=Matrix.diagonal w := by
  have hh:=exists_diagonal_coordinates J.toBilin' (Matrix.isSymm_toBilin'_iff_isSymm.mpr hJ)
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hn) h2
  change ∃ (w : Fin (Module.finrank K (Fin m → K)) → K)
    (e : (Fin (Module.finrank K (Fin m → K)) → K) ≃ₗ[K] (Fin m → K)),
    (∀ i,w i ≠ 0) ∧ ∀ x y,J.toBilin' (e x) (e y)=diagonalForm w x y at hh
  rw [Module.finrank_fin_fun] at hh
  obtain ⟨w,e,hw,he⟩:=hh
  exact ⟨w,matrixUnit e,hw,matrixUnit_congruence e J (Matrix.diagonal w) he⟩

/-- The nonalternating characteristic-two complement has the ordinary Gram model.
No coordinate-normalization oracle is an input. -/
theorem charTwo_nonalternating_normal_form [CharP K 2]
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det≠0)
    (ha : ¬J.toBilin'.IsAlt) (hm : 0< m) :
    ∃ R : (Matrix (Fin m) (Fin m) K)ˣ,R.valᵀ*J*R.val=1 := by
  have hI : ¬(standardForm (K:=K) m).IsAlt := by
    intro h
    have hh:=h (Pi.single ⟨0,hm⟩ (1:K))
    simpa [standardForm,Matrix.toBilin'_apply',dotProduct,Matrix.one_apply,Pi.single_apply] using hh
  obtain ⟨e,he⟩:=Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
    (standardForm (K:=K) m) J.toBilin' (standardForm_symm m)
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hJ) (standardForm_nondegenerate m)
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hn) hI ha rfl
  exact ⟨matrixUnit e,matrixUnit_congruence e J 1 he⟩

end Mathproof.Problem18RootComplementNormalForms20261001
end

-- Module 422/1686: Mathproof.Meta.Problem18AnchorFourier20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Fourier concentration for the Problem 18 hyperbolic anchor

This file proves the shift step with the actual uniform finite sample measure.
The second part proves nonnegativity of every Fourier coefficient for a sum of
independent hyperbolic pairs. No probability or counting estimate is assumed.
-/

namespace Mathproof.Problem18AnchorFourier20260930

open Mathproof.Problem18FourierCore20260930
open scoped BigOperators ComplexConjugate

/-- A character sum over one hyperbolic pair is a nonnegative real number.
For fixed `x`, orthogonality makes the inner sum either `|X|` or zero. -/
theorem hyperbolicPair_character_sum_nonnegative
    {X G : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup G] (h : X → X →+ G) (χ : AddChar G ℂ) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∑ p : X × X, χ (h p.1 p.2)) = (a : ℂ) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [show (fun y => χ (h _ y)) = χ.compAddMonoidHom (h _) by rfl,
    AddChar.sum_eq_ite]
  let S : Finset X := Finset.univ.filter
    (fun x => χ.compAddMonoidHom (h x) = 0)
  refine ⟨S.card * Fintype.card X, by positivity, ?_⟩
  simp only [S, Finset.sum_ite, Finset.mem_univ, true_and, Nat.cast_mul,
    Nat.cast_ofNat, Finset.sum_const_zero, add_zero]
  norm_num [Finset.filter_filter]

/-- Independent hyperbolic pairs retain nonnegative Fourier transform. -/
theorem hyperbolicSum_character_sum_nonnegative
    {X G : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup G] (h : X → X →+ G) (m : ℕ) (χ : AddChar G ℂ) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∑ u : Fin m → X × X, χ (∑ j, h (u j).1 (u j).2)) = (a : ℂ) := by
  obtain ⟨a, ha, hsum⟩ := hyperbolicPair_character_sum_nonnegative h χ
  refine ⟨a ^ m, pow_nonneg ha _, ?_⟩
  calc
    (∑ u : Fin m → X × X, χ (∑ j, h (u j).1 (u j).2)) =
        (∑ p : X × X, χ (h p.1 p.2)) ^ m :=
      independent_quadratic_character_sum χ
        (fun p : X × X => h p.1 p.2) m
    _ = (a : ℂ) ^ m := by rw [hsum]
    _ = (a ^ m : ℝ) := by norm_cast

/-- Fourier inversion: if every normalized Fourier coefficient of a uniform
finite sample is a nonnegative real, translating the target point cannot
increase its probability mass. -/
theorem uniform_fiber_shift_le
    {Ω G : Type*} [Fintype Ω] [Nonempty Ω]
    [AddCommGroup G] [Fintype G]
    (P : Ω → G) (a : AddChar G ℂ → ℝ)
    (ha : ∀ χ, 0 ≤ a χ)
    (hFourier : ∀ χ,
      (∑ x, χ (P x)) / (Fintype.card Ω : ℂ) = (a χ : ℂ))
    (y : G) :
    ‖uniformImageWeight P y‖ ≤ ‖uniformImageWeight P 0‖ := by
  classical
  have hinv (z : G) :
      (∑ χ : AddChar G ℂ,
          (∑ x, uniformImageWeight P x * χ x) * χ (-z)) =
        (Fintype.card G : ℂ) * uniformImageWeight P z := by
    simpa [mul_ite, ite_mul] using
      finite_fourier_pairing (uniformImageWeight P)
        (fun w => if w = z then 1 else 0)
  have hcoeff (χ : AddChar G ℂ) :
      (∑ x, uniformImageWeight P x * χ x) = (a χ : ℂ) := by
    rw [uniform_image_average]
    exact hFourier χ
  have hsum_nonneg : 0 ≤ ∑ χ : AddChar G ℂ, a χ :=
    Finset.sum_nonneg fun χ _ => ha χ
  have hbound :
      ‖(Fintype.card G : ℂ) * uniformImageWeight P y‖ ≤
        ‖(Fintype.card G : ℂ) * uniformImageWeight P 0‖ := by
    rw [← hinv y, ← hinv 0]
    calc
      ‖∑ χ : AddChar G ℂ,
          (∑ x, uniformImageWeight P x * χ x) * χ (-y)‖
          ≤ ∑ χ : AddChar G ℂ,
              ‖(∑ x, uniformImageWeight P x * χ x) * χ (-y)‖ :=
        norm_sum_le _ _
      _ = ∑ χ : AddChar G ℂ, a χ := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [hcoeff, norm_mul, AddChar.norm_apply, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (ha χ)]
      _ = ‖∑ χ : AddChar G ℂ, (a χ : ℂ)‖ := by
        have hcast :
            (∑ χ : AddChar G ℂ, (a χ : ℂ)) =
              ((∑ χ : AddChar G ℂ, a χ : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
      _ = ‖∑ χ : AddChar G ℂ,
          (∑ x, uniformImageWeight P x * χ x) * χ (-0)‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro χ _
        rw [hcoeff]
        simp
  have hc : (0 : ℝ) < Fintype.card G := by positivity
  have hb' :
      (Fintype.card G : ℝ) * ‖uniformImageWeight P y‖ ≤
        (Fintype.card G : ℝ) * ‖uniformImageWeight P 0‖ := by
    simpa only [norm_mul, norm_natCast] using hbound
  exact (mul_le_mul_iff_of_pos_left hc).mp hb'

/-- The complete shift-concentration lemma for an actual uniform sum of
hyperbolic pairs, followed by any additive quotient map. -/
theorem hyperbolic_uniform_coset_shift_le
    {X G Q : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup G] [AddCommGroup Q] [Fintype Q]
    (h : X → X →+ G) (m : ℕ) (π : G →+ Q) (z : G) :
    ‖uniformImageWeight
        (fun u : Fin m → X × X =>
          π (∑ j, h (u j).1 (u j).2)) (π z)‖ ≤
      ‖uniformImageWeight
        (fun u : Fin m → X × X =>
          π (∑ j, h (u j).1 (u j).2)) 0‖ := by
  classical
  let hQ : X → X →+ Q := fun x => π.comp (h x)
  choose a ha hsum using fun χ : AddChar Q ℂ =>
    hyperbolicSum_character_sum_nonnegative hQ m χ
  let b : AddChar Q ℂ → ℝ := fun χ =>
    a χ / Fintype.card (Fin m → X × X)
  apply uniform_fiber_shift_le
    (fun u : Fin m → X × X =>
      π (∑ j, h (u j).1 (u j).2)) b
  · intro χ
    exact div_nonneg (ha χ) (by positivity)
  · intro χ
    have hs :
        (∑ u : Fin m → X × X,
          χ (π (∑ j, h (u j).1 (u j).2))) = (a χ : ℂ) := by
      calc
        _ = ∑ u : Fin m → X × X,
            χ (∑ j, hQ (u j).1 (u j).2) := by
          apply Finset.sum_congr rfl
          intro u _
          congr 1
          simp [hQ, map_sum]
        _ = (a χ : ℂ) := hsum χ
    rw [hs]
    simp only [b]
    norm_cast
end Mathproof.Problem18AnchorFourier20260930
end

-- Module 423/1686: Mathproof.Meta.Problem18AnchorBilinear20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Concrete bilinear hyperbolic anchors

This module realizes the abstract hyperbolic-pair Fourier calculation as the
rank-two endomorphism attached to a symmetric or alternating bilinear form.
-/

namespace Mathproof.Problem18AnchorBilinear20260930

open scoped BigOperators
open Mathproof.Problem18AnchorFourier20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Self-adjointness relative to a bilinear form. -/
def IsSelfAdjointFor (B : LinearMap.BilinForm K V)
    (T : Module.End K V) : Prop :=
  ∀ x y, B (T x) y = B x (T y)

/-- eps = 1 is the symmetric case and eps = -1 the alternating/skew case. -/
def IsEpsilonSymmetric (eps : K) (B : LinearMap.BilinForm K V) : Prop :=
  eps ^ 2 = 1 ∧ ∀ x y, B x y = eps * B y x

/-- The endomorphism contributed by one hyperbolic pair of anchor columns. -/
def anchorPair (B : LinearMap.BilinForm K V) (eps : K)
    (x y : V) : Module.End K V where
  toFun v := B y v • x + (eps * B x v) • y
  map_add' v w := by
    simp only [map_add, add_smul]
    module
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_smul]
    module

/-- For fixed first column, anchorPair is additive in the second column. -/
def anchorPairAddHom (B : LinearMap.BilinForm K V) (eps : K) (x : V) :
    V →+ Module.End K V where
  toFun y := anchorPair B eps x y
  map_zero' := by
    ext v
    simp [anchorPair]
  map_add' y z := by
    ext v
    simp only [anchorPair, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_add, add_smul]
    rw [smul_add]
    abel

/-- Every concrete hyperbolic-pair contribution is self-adjoint. -/
theorem anchorPair_isSelfAdjoint
    {B : LinearMap.BilinForm K V} {eps : K}
    (hB : IsEpsilonSymmetric eps B) (x y : V) :
    IsSelfAdjointFor B (anchorPair B eps x y) := by
  intro v w
  rcases hB with ⟨heps, hsym⟩
  simp only [anchorPair, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym v x, hsym v y]
  have heps' : eps * eps = 1 := by simpa only [pow_two] using heps
  ring_nf at heps' ⊢
  rw [heps']
  simp

/-- A sum of concrete hyperbolic-pair contributions is self-adjoint. -/
theorem anchorSum_isSelfAdjoint
    {B : LinearMap.BilinForm K V} {eps : K}
    (hB : IsEpsilonSymmetric eps B) (m : ℕ)
    (u : Fin m → V × V) :
    IsSelfAdjointFor B
      (∑ j, anchorPair B eps (u j).1 (u j).2) := by
  intro v w
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact anchorPair_isSelfAdjoint hB (u j).1 (u j).2 v w

end Mathproof.Problem18AnchorBilinear20260930
end

-- Module 424/1686: Mathproof.Meta.Problem18AnchorTarget20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Frozen exact low-rank-anchor target

The three propositions below use the actual uniform finite sample spaces.
The displayed integer inequality is the division-free 128th-power form of
Pr[bad] <= C q^(-r/128).  Here r = 2*m is the hyperbolic anchor dimension.
A universally quantified fixed shift represents all remaining coordinates of J
after conditioning, so no independence or uniformity is hidden.
-/

namespace Mathproof.Problem18AnchorTarget20260930

open scoped BigOperators
open Mathproof.Problem18AnchorBilinear20260930

universe u v

variable {K : Type u} {V : Type v}
variable [Field K] [AddCommGroup V] [Module K V]

abbrev BilinearSelfAdjoint (B : LinearMap.BilinForm K V) :=
  {T : Module.End K V // IsSelfAdjointFor B T}

abbrev BilinearAlternatingOperator (B : LinearMap.BilinForm K V) :=
  {T : Module.End K V //
    IsSelfAdjointFor B T ∧ ∀ x, B x (T x) = 0}

def bilinearAnchor (B : LinearMap.BilinForm K V) (eps : K)
    (shift : Module.End K V) {m : ℕ} (u : Fin m → V × V) :
    Module.End K V :=
  shift + ∑ j, anchorPair B eps (u j).1 (u j).2

abbrev BilinearFullSample (B : LinearMap.BilinForm K V) (m : ℕ) :=
  (Fin m → V × V) × BilinearSelfAdjoint B

def bilinearFullBad (B : LinearMap.BilinForm K V) (eps : K)
    (shift : Module.End K V) (m : ℕ) :=
  {p : BilinearFullSample B m //
    Algebra.adjoin K
      ({bilinearAnchor B eps shift p.1, p.2.1} :
        Set (Module.End K V)) ≠ ⊤}

variable [StarRing K]

abbrev HermitianForm :=
  V →ₛₗ[starRingEnd K] V →ₗ[K] K

def HermitianSelfAdjoint (B : HermitianForm (K := K) (V := V))
    (T : Module.End K V) : Prop :=
  ∀ x y, B (T x) y = B x (T y)

abbrev HermitianSelfAdjointSpace (B : HermitianForm (K := K) (V := V)) :=
  {T : Module.End K V // HermitianSelfAdjoint B T}

def hermitianAnchorPair (B : HermitianForm (K := K) (V := V))
    (x y : V) : Module.End K V :=
  LinearMap.smulRight (B y) x + LinearMap.smulRight (B x) y

def hermitianAnchor (B : HermitianForm (K := K) (V := V))
    (shift : Module.End K V) {m : ℕ} (u : Fin m → V × V) :
    Module.End K V :=
  shift + ∑ j, hermitianAnchorPair B (u j).1 (u j).2

end Mathproof.Problem18AnchorTarget20260930
end

-- Module 425/1686: Mathproof.Meta.Problem18AnchorHermitian20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Concrete Hermitian hyperbolic anchors
-/

namespace Mathproof.Problem18AnchorHermitian20260930

open scoped BigOperators
open Mathproof.Problem18AnchorFourier20260930
open Mathproof.Problem18AnchorTarget20260930

variable {K V : Type*} [Field K] [StarRing K]
  [AddCommGroup V] [Module K V]

/-- For fixed first column, the Hermitian anchor pair is additive in its
second column; semilinearity still preserves addition. -/
def hermitianAnchorPairAddHom
    (B : HermitianForm (K := K) (V := V)) (x : V) :
    V →+ Module.End K V where
  toFun y := hermitianAnchorPair B x y
  map_zero' := by
    ext v
    simp [hermitianAnchorPair]
  map_add' y z := by
    ext v
    simp only [hermitianAnchorPair, LinearMap.add_apply, map_add,
      LinearMap.smulRight_apply, add_smul]
    rw [smul_add]
    abel

/-- A Hermitian hyperbolic-pair contribution is self-adjoint. -/
theorem hermitianAnchorPair_isSelfAdjoint
    {B : HermitianForm (K := K) (V := V)}
    (hB : B.IsSymm) (x y : V) :
    HermitianSelfAdjoint B (hermitianAnchorPair B x y) := by
  intro v w
  simp only [hermitianAnchorPair, LinearMap.add_apply,
    LinearMap.smulRight_apply, map_add, map_smulₛₗ, smul_eq_mul]
  rw [hB.eq y v, hB.eq x v]
  simp only [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring

/-- A sum of Hermitian hyperbolic-pair contributions is self-adjoint. -/
theorem hermitianAnchorSum_isSelfAdjoint
    {B : HermitianForm (K := K) (V := V)}
    (hB : B.IsSymm) (m : ℕ) (u : Fin m → V × V) :
    HermitianSelfAdjoint B
      (∑ j, hermitianAnchorPair B (u j).1 (u j).2) := by
  intro v w
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact hermitianAnchorPair_isSelfAdjoint hB (u j).1 (u j).2 v w

end Mathproof.Problem18AnchorHermitian20260930
end

-- Module 426/1686: Mathproof.Meta.Problem18FullCommutantAdjoint20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The adjoint acts on the actual full commutant of the two self-adjoint
operators. This is the stability step in Section 8 of the anchor handoff;
no stability of an arbitrarily selected simple extension is assumed. -/
namespace Mathproof.Problem18FullCommutantAdjoint20260930

open Mathproof.Problem18AnchorBilinear20260930
open Problem18MatrixAlgebraClassification20260929

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The actual adjoint reverses products. -/
theorem actual_adjoint_mul (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (f g : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (f * g) =
      B.leftAdjointOfNondegenerate hB g * B.leftAdjointOfNondegenerate hB f := by
  apply B.isAdjointPair_unique_of_nondegenerate hB (f * g)
  · exact B.isAdjointPairLeftAdjointOfNondegenerate hB (f * g)
  · intro x y
    change B (B.leftAdjointOfNondegenerate hB g
      (B.leftAdjointOfNondegenerate hB f x)) y = B x (f (g y))
    rw [B.isAdjointPairLeftAdjointOfNondegenerate hB g,
      B.isAdjointPairLeftAdjointOfNondegenerate hB f]

/-- Epsilon symmetry makes the actual adjoint involutive, including in
characteristic two and for alternating forms. -/
theorem actual_adjoint_involutive (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (eps : K) (hsym : IsEpsilonSymmetric eps B) :
    Function.Involutive (B.leftAdjointOfNondegenerate hB) := by
  intro f
  apply B.isAdjointPair_unique_of_nondegenerate hB
    (B.leftAdjointOfNondegenerate hB f)
  · exact B.isAdjointPairLeftAdjointOfNondegenerate hB _
  · intro x y
    calc
      B (f x) y = eps * B y (f x) := hsym.2 _ _
      _ = eps * B (B.leftAdjointOfNondegenerate hB f y) x := by
        rw [B.isAdjointPairLeftAdjointOfNondegenerate hB f]
      _ = B x (B.leftAdjointOfNondegenerate hB f y) := (hsym.2 _ _).symm

/-- A self-adjoint generator commutes with the adjoint of every commuting
operator. No irreducibility assumption is needed for this identity. -/
theorem actual_adjoint_commutes (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (S f : Module.End K V)
    (hS : IsSelfAdjointFor B S) (hf : Commute f S) :
    Commute (B.leftAdjointOfNondegenerate hB f) S := by
  change B.leftAdjointOfNondegenerate hB f * S =
    S * B.leftAdjointOfNondegenerate hB f
  ext x
  apply eq_of_sub_eq_zero
  apply hB.1
  intro y
  change B ((B.leftAdjointOfNondegenerate hB f) (S x) -
    S ((B.leftAdjointOfNondegenerate hB f) x)) y = 0
  rw [map_sub, LinearMap.sub_apply]
  have hc : S (f y) = f (S y) :=
    (congrArg (fun u : Module.End K V => u y) hf.eq).symm
  have he : B ((B.leftAdjointOfNondegenerate hB f) (S x)) y =
      B (S ((B.leftAdjointOfNondegenerate hB f) x)) y := by
    calc
      B ((B.leftAdjointOfNondegenerate hB f) (S x)) y = B (S x) (f y) :=
        B.isAdjointPairLeftAdjointOfNondegenerate hB f _ _
      _ = B x (S (f y)) := hS _ _
      _ = B x (f (S y)) := by rw [hc]
      _ = B ((B.leftAdjointOfNondegenerate hB f) x) (S y) :=
        (B.isAdjointPairLeftAdjointOfNondegenerate hB f _ _).symm
      _ = B (S ((B.leftAdjointOfNondegenerate hB f) x)) y := (hS _ _).symm
  exact sub_eq_zero.mpr he

/-- The whole commutant is adjoint-stable. This is the specific field to use
in the irreducible branch, rather than the field of an arbitrary witness. -/
theorem full_commutant_adjoint_stable (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (H T : Module.End K V)
    (hH : IsSelfAdjointFor B H) (hT : IsSelfAdjointFor B T)
    (f : Module.End K V)
    (hf : f ∈ Subalgebra.centralizer K
      (Algebra.adjoin K ({H, T} : Set (Module.End K V)) : Set (Module.End K V))) :
    B.leftAdjointOfNondegenerate hB f ∈ Subalgebra.centralizer K
      (Algebra.adjoin K ({H, T} : Set (Module.End K V)) : Set (Module.End K V)) := by
  obtain ⟨hfH, hfT⟩ := (centralizer_adjoin_pair H T f).mp hf
  exact (centralizer_adjoin_pair H T _).mpr
    ⟨actual_adjoint_commutes B hB H f hH hfH,
      actual_adjoint_commutes B hB T f hT hfT⟩

end Mathproof.Problem18FullCommutantAdjoint20260930
end

-- Module 427/1686: Mathproof.Meta.Problem18ExtensionFieldConjugacy20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Conjugacy of extension-field actions
The linear-algebra part of the conjugacy argument in
Kravchenko--Mazur--Petrenko, Section 7: two vector spaces over the same finite
extension with equal base-field dimensions have compatible bases.
-/
namespace Problem18ExtensionFieldConjugacy20260929

variable {K E V W : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] [Module E V] [Module E W]
  [IsScalarTower K E V] [IsScalarTower K E W]
  [FiniteDimensional E V] [FiniteDimensional E W]

theorem exists_compatible_equiv
    (h : Module.finrank K V = Module.finrank K W) :
    ∃ e : V ≃ₗ[K] W, ∀ (a : E) (x : V), e (a • x) = a • e x := by
  have hd : Module.finrank E V = Module.finrank E W := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := E))
    rw [Module.finrank_mul_finrank K E V, Module.finrank_mul_finrank K E W, h]
  let e : V ≃ₗ[E] W := LinearEquiv.ofFinrankEq V W hd
  exact ⟨e.restrictScalars K, fun a x => e.map_smul a x⟩

/-- The compatible basis equivalence conjugates every extension scalar action
simultaneously, not merely an abstractly isomorphic pair of algebras. -/
theorem exists_conjugating_equiv
    (h : Module.finrank K V = Module.finrank K W) :
    ∃ e : V ≃ₗ[K] W, ∀ a : E,
      e.conj (Module.toModuleEnd K V a) = Module.toModuleEnd K W a := by
  obtain ⟨e, he⟩ := exists_compatible_equiv (E := E) h
  refine ⟨e, fun a => ?_⟩
  ext w
  change e (a • e.symm w) = a • w
  rw [he, e.apply_symm_apply]

end Problem18ExtensionFieldConjugacy20260929
end

-- Module 428/1686: Mathproof.Meta.Problem18FieldEmbeddingConjugacy20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual algebra maps, rather than assumed conjugate module structures.
The field-module conjugacy theorem already in the project supplies the proof. -/
namespace Mathproof.Problem18FieldEmbeddingConjugacy20260930
variable {K E V : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V]

/-- A distinct module type for each actual extension-field action. -/
def ActionSpace (ρ : E →ₐ[K] Module.End K V) := V

instance actionAdd (ρ : E →ₐ[K] Module.End K V) : AddCommGroup (ActionSpace ρ) :=
  inferInstanceAs (AddCommGroup V)

instance actionBase (ρ : E →ₐ[K] Module.End K V) : Module K (ActionSpace ρ) :=
  inferInstanceAs (Module K V)

instance actionExtension (ρ : E →ₐ[K] Module.End K V) : Module E (ActionSpace ρ) :=
  Module.compHom V ρ.toRingHom

instance actionTower (ρ : E →ₐ[K] Module.End K V) : IsScalarTower K E (ActionSpace ρ) where
  smul_assoc k a x := by
    change ρ (k • a) x = k • ρ a x
    rw [map_smul]
    rfl

def forgetAction (ρ : E →ₐ[K] Module.End K V) : ActionSpace ρ ≃ₗ[K] V where
  toFun x := x
  invFun x := x
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' a x := rfl

instance actionFiniteBase [FiniteDimensional K V] (ρ : E →ₐ[K] Module.End K V) :
    FiniteDimensional K (ActionSpace ρ) :=
  Module.Finite.equiv (forgetAction ρ).symm

instance actionFiniteExtension [FiniteDimensional K V] (ρ : E →ₐ[K] Module.End K V) :
    FiniteDimensional E (ActionSpace ρ) :=
  Module.Finite.of_restrictScalars_finite K E (ActionSpace ρ)

theorem exists_intertwining_equiv [FiniteDimensional K E] [FiniteDimensional K V]
    (ρ τ : E →ₐ[K] Module.End K V) :
    ∃ e : V ≃ₗ[K] V, ∀ a x, e (ρ a x) = τ a (e x) := by
  obtain ⟨e, he⟩ := Problem18ExtensionFieldConjugacy20260929.exists_compatible_equiv
    (K := K) (E := E) (V := ActionSpace ρ) (W := ActionSpace τ)
    ((forgetAction ρ).finrank_eq.trans (forgetAction τ).finrank_eq.symm)
  refine ⟨(forgetAction ρ).symm.trans (e.trans (forgetAction τ)), ?_⟩
  intro a x
  exact he a x

theorem exists_conjugating_equiv [FiniteDimensional K E] [FiniteDimensional K V]
    (ρ τ : E →ₐ[K] Module.End K V) :
    ∃ e : V ≃ₗ[K] V, ∀ a, e.conj (ρ a) = τ a := by
  obtain ⟨e, he⟩ := exists_intertwining_equiv ρ τ
  refine ⟨e, fun a => ?_⟩
  ext x
  change e (ρ a (e.symm x)) = τ a x
  rw [he, e.apply_symm_apply]

end Mathproof.Problem18FieldEmbeddingConjugacy20260930
end

-- Module 429/1686: Mathproof.Meta.Problem18FieldEmbeddingCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact labeled field-embedding count from actual conjugacy and E-linear stabilizers. -/
namespace Mathproof.Problem18FieldEmbeddingCount20260930
open Mathproof.Problem18FieldEmbeddingConjugacy20260930
variable {K E V : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V]

def conjugateEmbedding (ρ : E →ₐ[K] Module.End K V) (e : V ≃ₗ[K] V) :
    E →ₐ[K] Module.End K V := (e.conjAlgEquiv K).toAlgHom.comp ρ

@[simp] theorem conjugateEmbedding_apply (ρ : E →ₐ[K] Module.End K V)
    (e : V ≃ₗ[K] V) (a : E) (x : V) :
    conjugateEmbedding ρ e a x = e (ρ a (e.symm x)) := rfl

instance embeddingAction : MulAction (V ≃ₗ[K] V) (E →ₐ[K] Module.End K V) where
  smul e ρ := conjugateEmbedding ρ e
  one_smul ρ := by ext a x; rfl
  mul_smul e f ρ := by ext a x; rfl

theorem orbit_eq_univ [FiniteDimensional K E] [FiniteDimensional K V]
    (ρ : E →ₐ[K] Module.End K V) :
    MulAction.orbit (V ≃ₗ[K] V) ρ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro τ
  obtain ⟨e, he⟩ := exists_conjugating_equiv ρ τ
  exact ⟨e, AlgHom.ext (fun a => he a)⟩

theorem stabilizer_commutes (ρ : E →ₐ[K] Module.End K V)
    (e : MulAction.stabilizer (V ≃ₗ[K] V) ρ) (a : E) (x : V) :
    e.1 (ρ a x) = ρ a (e.1 x) := by
  have h := congrArg (fun τ : E →ₐ[K] Module.End K V => τ a (e.1 x)) e.2
  change e.1 (ρ a (e.1.symm (e.1 x))) = ρ a (e.1 x) at h
  simpa only [LinearEquiv.symm_apply_apply] using h

noncomputable def extensionAutEquivStabilizer (ρ : E →ₐ[K] Module.End K V) :
    (ActionSpace ρ ≃ₗ[E] ActionSpace ρ) ≃ MulAction.stabilizer (V ≃ₗ[K] V) ρ where
  toFun f := ⟨(forgetAction ρ).symm.trans ((f.restrictScalars K).trans (forgetAction ρ)), by
    apply AlgHom.ext
    intro a
    apply LinearMap.ext
    intro x
    change f (ρ a (f.symm x)) = ρ a x
    have h := f.map_smul a (f.symm x)
    change f (ρ a (f.symm x)) = ρ a (f (f.symm x)) at h
    exact h.trans (congrArg (fun y : V => ρ a y) (f.apply_symm_apply x))⟩
  invFun e := {
    toFun x := e.1 x
    invFun x := e.1.symm x
    left_inv x := e.1.symm_apply_apply x
    right_inv x := e.1.apply_symm_apply x
    map_add' x y := e.1.map_add x y
    map_smul' a x := stabilizer_commutes ρ e a x }
  left_inv f := by ext x; rfl
  right_inv e := by apply Subtype.ext; ext x; rfl

/-- No automorphism-degree multiplier: embeddings are labeled K-algebra maps. -/
theorem embedding_card_mul_extensionAut [FiniteDimensional K E] [FiniteDimensional K V]
    [Finite E] [Finite V] (ρ : E →ₐ[K] Module.End K V) :
    Nat.card (E →ₐ[K] Module.End K V) * Nat.card (ActionSpace ρ ≃ₗ[E] ActionSpace ρ) =
      Nat.card (V ≃ₗ[K] V) := by
  classical
  letI : Finite (V ≃ₗ[K] V) :=
    Finite.of_injective (fun f : V ≃ₗ[K] V => (f : V → V)) DFunLike.coe_injective
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (V ≃ₗ[K] V) ρ)
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_congr (Equiv.Set.univ _),
    ← Nat.card_congr (extensionAutEquivStabilizer ρ)] at h
  exact h

end Mathproof.Problem18FieldEmbeddingCount20260930
end

-- Module 430/1686: Mathproof.Meta.Problem18AnchorInvariant20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Invariant-subspace equations forced by a hyperbolic anchor

These are the coordinate-free forms of the cross equation [X;Y] J Z* = 0
and the radical equation X J X* = 0.
-/

namespace Mathproof.Problem18AnchorInvariant20260930

open scoped BigOperators
open Mathproof.Problem18AnchorBilinear20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Preserves (W : Submodule K V) (T : Module.End K V) : Prop :=
  ∀ x, x ∈ W → T x ∈ W

def RightOrthogonalTo (B : LinearMap.BilinForm K V)
    (W : Submodule K V) (z : V) : Prop :=
  ∀ w, w ∈ W → B w z = 0

/-- Invariance gives the cross-orthogonality equation. -/
theorem invariant_cross_zero
    {B : LinearMap.BilinForm K V} {W : Submodule K V}
    {T : Module.End K V} (hT : Preserves W T)
    {w z : V} (hw : w ∈ W) (hz : RightOrthogonalTo B W z) :
    B (T w) z = 0 :=
  hz (T w) (hT w hw)

/-- Expanded cross equation for the concrete hyperbolic anchor columns. -/
theorem anchor_invariant_cross_equation
    {B : LinearMap.BilinForm K V} {eps : K}
    {W : Submodule K V} (m : ℕ) (u : Fin m → V × V)
    (hpres : Preserves W (∑ j, anchorPair B eps (u j).1 (u j).2))
    {w z : V} (hw : w ∈ W) (hz : RightOrthogonalTo B W z) :
    (∑ j : Fin m, ((B (u j).2 w) * B (u j).1 z +
      eps * (B (u j).1 w) * B (u j).2 z)) = 0 := by
  have hzero := invariant_cross_zero hpres hw hz
  simpa only [LinearMap.coe_sum, Finset.sum_apply, map_sum, anchorPair,
    LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    using hzero

end Mathproof.Problem18AnchorInvariant20260930
end

-- Module 431/1686: Mathproof.Meta.Problem18AnchorCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Uniform pairing coordinates for the low-rank anchor

Nondegeneracy of the form and linear independence of the selected test vectors
make all pairing coordinates uniform.  This is the adapted-coordinate bridge
used in both fixed-invariant-subspace branches.
-/

namespace Mathproof.Problem18AnchorCoordinates20260930

open Module LinearMap

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The coordinates of the functional `B x (-)` on an injectively selected
family of test vectors. -/
noncomputable def pairingCoordinates {d : ℕ}
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (E : (Fin d → K) →ₗ[K] V) :
    V →ₗ[K] (Fin d → K) :=
  (Pi.basisFun K (Fin d)).dualBasis.equivFun.toLinearMap.comp
    (E.dualMap.comp (B.toDual hB).toLinearMap)

/-- Pairing coordinates really are evaluation on the selected standard-basis
vectors. -/
theorem pairingCoordinates_apply {d : ℕ}
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (E : (Fin d → K) →ₗ[K] V) (x : V) (i : Fin d) :
    pairingCoordinates B hB E x i = B x (E (Pi.single i 1)) := by
  change (Pi.basisFun K (Fin d)).dualBasis.equivFun
    (E.dualMap (B.toDual hB x)) i = _
  rw [Basis.dualBasis_equivFun, LinearMap.dualMap_apply,
    Pi.basisFun_apply, LinearMap.BilinForm.toDual_def]

/-- Pairings with any linearly independent family are jointly surjective. -/
theorem pairingCoordinates_surjective {d : ℕ}
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (E : (Fin d → K) →ₗ[K] V) (hE : Function.Injective E) :
    Function.Surjective (pairingCoordinates B hB E) := by
  intro a
  obtain ⟨f, hf⟩ :=
    (Pi.basisFun K (Fin d)).dualBasis.equivFun.surjective a
  obtain ⟨g, hg⟩ :=
    LinearMap.dualMap_surjective_of_injective hE f
  obtain ⟨x, hx⟩ := (B.toDual hB).surjective g
  refine ⟨x, ?_⟩
  change (Pi.basisFun K (Fin d)).dualBasis.equivFun
    (E.dualMap (B.toDual hB x)) = a
  rw [hx, hg, hf]

/-- Every fiber of a surjective linear map between finite vector spaces has the
uniform cardinality forced by rank-nullity. -/
theorem surjective_fiber_card_mul
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype K] [Fintype V] [Fintype W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (y : W) :
    Nat.card {x : V // f x = y} * Nat.card W = Nat.card V := by
  have hfiber : Nat.card {x : V // f x = y} = Nat.card (LinearMap.ker f) := by
    obtain ⟨x₀, hx₀⟩ := hf y
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by
          simp only [LinearMap.mem_ker, map_sub, x.2, hx₀, sub_self]⟩
        invFun := fun z => ⟨z.1 + x₀, by
          have hz : f z.1 = 0 := by
            simpa only [LinearMap.mem_ker] using z.2
          simp only [map_add, hz, zero_add, hx₀]⟩
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun z => by apply Subtype.ext; simp }
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr hf
  have hdim := f.finrank_range_add_finrank_ker
  rw [hrange, finrank_top] at hdim
  rw [hfiber, Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker f),
    Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_add]
  rw [add_comm, hdim]

/-- A surjective linear map preserves uniform probabilities of arbitrary
subtype events, in division-free cardinal form. -/
theorem surjective_preimage_card_mul
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype K] [Fintype V] [Fintype W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (p : W → Prop) :
    Nat.card {x : V // p (f x)} * Nat.card W =
      Nat.card {y : W // p y} * Nat.card V := by
  classical
  let e : (Σ y : {y : W // p y}, {x : V // f x = y.1}) ≃
      {x : V // p (f x)} :=
    Equiv.sigmaSubtypeFiberEquivSubtype (fun x : V => f x) (fun _ => Iff.rfl)
  have he := Nat.card_congr e
  rw [Nat.card_sigma] at he
  rw [← he, Finset.sum_mul]
  calc
    _ = ∑ y : {y : W // p y}, Nat.card V := by
      apply Finset.sum_congr rfl
      intro y _
      exact surjective_fiber_card_mul f hf y.1
    _ = _ := by simp

end Mathproof.Problem18AnchorCoordinates20260930
end

-- Module 432/1686: Mathproof.Meta.Problem18EmbeddingIsometryCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Successive pairing fibers for finite-field isometry counts

The decisive counting input is that, after prescribing an independent partial
frame, the pairings of the next vector with that frame are uniformly
distributed. This statement is valid for every nondegenerate bilinear form;
it does not use a diagonal classification and therefore includes alternating
forms and nonalternating forms in characteristic two.
-/

namespace Mathproof.Problem18EmbeddingIsometryCount20260930

open Module LinearMap

variable {K : Type*} [Field K] [Fintype K]

/-- The coefficient map of a finite family. -/
noncomputable def frameMap {n k : ℕ} (u : Fin k → (Fin n → K)) :
    (Fin k → K) →ₗ[K] (Fin n → K) :=
  Fintype.linearCombination K u

@[simp]
theorem frameMap_single {n k : ℕ} (u : Fin k → (Fin n → K))
    (i : Fin k) :
    frameMap u (Pi.single i 1) = u i := by
  simp [frameMap]

/-- The actual affine fiber of vectors with prescribed left pairings. -/
def LeftPairingFiber {n k : ℕ} (B : LinearMap.BilinForm K (Fin n → K))
    (u : Fin k → (Fin n → K)) (a : Fin k → K) :=
  {w : Fin n → K // ∀ i, B (u i) w = a i}

/-- Prescribing pairings with an independent partial frame leaves exactly
`|K|^(n-k)` choices. -/
theorem leftPairingFiber_card {n k : ℕ} (hk : k ≤ n)
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (u : Fin k → (Fin n → K)) (hu : LinearIndependent K u)
    (a : Fin k → K) :
    Nat.card (LeftPairingFiber B u a) = Fintype.card K ^ (n - k) := by
  classical
  let E : (Fin k → K) →ₗ[K] (Fin n → K) := frameMap u
  let f : (Fin n → K) →ₗ[K] (Fin k → K) :=
    Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates
      B.flip hB.flip E
  have hE : Function.Injective E := by
    simpa only [E, frameMap] using hu.fintypeLinearCombination_injective
  have hf : Function.Surjective f :=
    Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_surjective
      B.flip hB.flip E hE
  have hmul :
      Nat.card {w : Fin n → K // f w = a} * Nat.card (Fin k → K) =
        Nat.card (Fin n → K) :=
    Mathproof.Problem18AnchorCoordinates20260930.surjective_fiber_card_mul f hf a
  have heq :
      Nat.card (LeftPairingFiber B u a) =
        Nat.card {w : Fin n → K // f w = a} := by
    apply Nat.card_congr
    refine
      { toFun := fun w => ⟨w.1, ?_⟩
        invFun := fun w => ⟨w.1, ?_⟩
        left_inv := fun w => by apply Subtype.ext; rfl
        right_inv := fun w => by apply Subtype.ext; rfl }
    · funext i
      have hi := Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_apply
        B.flip hB.flip E w.1 i
      have hi' : f w.1 i = B (u i) w.1 := by
        simpa only [f, E, LinearMap.BilinForm.flip_apply, frameMap_single] using hi
      exact hi'.trans (w.2 i)
    · intro i
      have hi := congrFun w.2 i
      rw [Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_apply] at hi
      simpa only [f, E, LinearMap.BilinForm.flip_apply, frameMap_single] using hi
  rw [← heq, Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin] at hmul
  have hpow : Nat.card K ^ n =
      Nat.card K ^ (n - k) * Nat.card K ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hpos : 0 < Nat.card K ^ k := by
    simpa only [Nat.card_eq_fintype_card] using
      (pow_pos (Fintype.card_pos) k)
  have hcard := Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hpow)
  simpa only [Nat.card_eq_fintype_card] using hcard

end Mathproof.Problem18EmbeddingIsometryCount20260930
end

-- Module 433/1686: Mathproof.Meta.Problem18IsometryFrameCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Successive independent frames give the actual bilinear isometry count
needed for the form-orbit denominator, without classical-group classification. -/
namespace Mathproof.Problem18IsometryFrameCount20260930

open scoped BigOperators
open Mathproof.Problem18EmbeddingIsometryCount20260930

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

abbrev PairingFrame (B : LinearMap.BilinForm K (Fin n → K)) (C : ℕ → ℕ → K) (k : ℕ) :=
  {u : Fin k → (Fin n → K) // LinearIndependent K u ∧
    ∀ i j, B (u i) (u j) = C i.val j.val}

noncomputable def dropFrame (B : LinearMap.BilinForm K (Fin n → K))
    (C : ℕ → ℕ → K) {k : ℕ} (u : PairingFrame B C (k + 1)) : PairingFrame B C k :=
  ⟨fun i => u.1 i.castSucc,
    u.2.1.comp (fun i : Fin k => i.castSucc) (Fin.castSucc_injective k),
    fun i j => u.2.2 i.castSucc j.castSucc⟩

noncomputable def splitFrame (B : LinearMap.BilinForm K (Fin n → K))
    (C : ℕ → ℕ → K) {k : ℕ} (u : PairingFrame B C (k + 1)) :
    Σ v : PairingFrame B C k, LeftPairingFiber B v.1 (fun i => C i.val k) :=
  ⟨dropFrame B C u, u.1 (Fin.last k), fun i => u.2.2 i.castSucc (Fin.last k)⟩

theorem splitFrame_injective (B : LinearMap.BilinForm K (Fin n → K))
    (C : ℕ → ℕ → K) (k : ℕ) : Function.Injective (splitFrame B C (k := k)) := by
  intro u v h
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact congrArg (fun z => z.2.1) h
  · exact congrFun (congrArg (fun z => z.1.1) h) j

theorem frame_succ_card_le (B : LinearMap.BilinForm K (Fin n → K))
    (hB : B.Nondegenerate) (C : ℕ → ℕ → K) {k : ℕ} (hk : k ≤ n) :
    Nat.card (PairingFrame B C (k + 1)) ≤
      Nat.card (PairingFrame B C k) * Fintype.card K ^ (n - k) := by
  classical
  letI : Fintype (PairingFrame B C k) := Fintype.ofFinite _
  letI (v : PairingFrame B C k) :
      Finite (LeftPairingFiber B v.1 (fun i => C i.val k)) := by
    unfold LeftPairingFiber
    infer_instance
  calc
    Nat.card (PairingFrame B C (k + 1)) ≤
        Nat.card (Σ v : PairingFrame B C k,
          LeftPairingFiber B v.1 (fun i => C i.val k)) :=
      Nat.card_le_card_of_injective (splitFrame B C) (splitFrame_injective B C k)
    _ = ∑ v : PairingFrame B C k,
        Nat.card (LeftPairingFiber B v.1 (fun i => C i.val k)) := Nat.card_sigma
    _ = ∑ _v : PairingFrame B C k, Fintype.card K ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro v _
      exact leftPairingFiber_card hk B hB v.1 v.2.1 _
    _ = Nat.card (PairingFrame B C k) * Fintype.card K ^ (n - k) := by
      simp [Nat.card_eq_fintype_card]

theorem pairingFrame_card_le (B : LinearMap.BilinForm K (Fin n → K))
    (hB : B.Nondegenerate) (C : ℕ → ℕ → K) (k : ℕ) (hk : k ≤ n) :
    Nat.card (PairingFrame B C k) ≤ Fintype.card K ^ (Finset.sum (Finset.range k) (fun i => n - i)) := by
  induction k with
  | zero =>
      have h : Nat.card (PairingFrame B C 0) ≤ Nat.card (Fin 0 → (Fin n → K)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      simpa [Nat.card_fun] using h
  | succ k ih =>
      calc
        Nat.card (PairingFrame B C (k + 1)) ≤
            Nat.card (PairingFrame B C k) * Fintype.card K ^ (n - k) :=
          frame_succ_card_le B hB C (Nat.le_of_succ_le hk)
        _ ≤ Fintype.card K ^ (Finset.sum (Finset.range k) (fun i => n - i)) *
            Fintype.card K ^ (n - k) :=
          Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hk))
        _ = Fintype.card K ^ (Finset.sum (Finset.range (k + 1)) (fun i => n - i)) := by
          rw [← pow_add, Finset.sum_range_succ]

theorem sum_descending_eq_choose (n : ℕ) :
    (Finset.sum (Finset.range n) (fun i => n - i)) = (n + 1).choose 2 := by
  have he : (Finset.sum (Finset.range n) (fun i => n - i)) =
      Finset.sum (Finset.range n) (fun i => (n - 1 - i) + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  rw [he, Finset.sum_range_reflect (fun i : ℕ => i + 1), Finset.sum_add_distrib,
    Finset.sum_range_id, Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_two_right]
  simp [Nat.add_comm]

end Mathproof.Problem18IsometryFrameCount20260930
end

-- Module 434/1686: Mathproof.Meta.Problem18SesquilinearFrameCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual sesquilinear isometry counts by scalar twisting of pairing fibers. -/
namespace Mathproof.Problem18SesquilinearFrameCount20260930
open scoped BigOperators
open Mathproof.Problem18EmbeddingIsometryCount20260930
open Mathproof.Problem18IsometryFrameCount20260930 (sum_descending_eq_choose)
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

def twist (σ : K ≃+* K) : (Fin n → K) ≃+ (Fin n → K) where
  toFun x i := σ (x i)
  invFun x i := σ.symm (x i)
  left_inv x := by funext i; exact σ.symm_apply_apply (x i)
  right_inv x := by funext i; exact σ.apply_symm_apply (x i)
  map_add' x y := by funext i; exact map_add σ (x i) (y i)

theorem twist_smul (σ : K ≃+* K) (a : K) (x : Fin n → K) :
    twist σ (a • x) = σ a • twist σ x := by
  funext i
  exact map_mul σ a (x i)

theorem twist_linearIndependent (σ : K ≃+* K) {k : ℕ}
    (u : Fin k → (Fin n → K)) (hu : LinearIndependent K u) :
    LinearIndependent K (fun i => twist σ (u i)) := by
  exact hu.map_of_surjective_injective σ (twist σ).toAddMonoidHom
    σ.surjective (fun x hx => (twist σ).injective (hx.trans (map_zero _).symm))
    (twist_smul σ)

def untwistForm (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K) :
    LinearMap.BilinForm K (Fin n → K) where
  toFun x := B (twist σ.symm x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    rw [twist_smul, B.map_smulₛₗ]
    simp

theorem untwistForm_apply_twist (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (x y : Fin n → K) : untwistForm σ B (twist σ x) y = B x y := by
  change B (fun i => σ.symm (σ (x i))) y = B x y
  simp only [σ.symm_apply_apply]

theorem untwistForm_nondegenerate (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) : (untwistForm σ B).Nondegenerate := by
  constructor
  · intro x hx
    have hz : twist σ.symm x = 0 := hB.1 _ hx
    exact (twist σ.symm).injective (hz.trans (map_zero _).symm)
  · intro y hy
    apply hB.2 y
    intro x
    simpa only [untwistForm_apply_twist] using hy (twist σ x)

abbrev SesquiPairingFiber (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    {k : ℕ} (u : Fin k → (Fin n → K)) (a : Fin k → K) :=
  {w : Fin n → K // ∀ i, B (u i) w = a i}

theorem sesquiPairingFiber_card (σ : K ≃+* K) {k : ℕ} (hk : k ≤ n)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (u : Fin k → (Fin n → K))
    (hu : LinearIndependent K u) (a : Fin k → K) :
    Nat.card (SesquiPairingFiber σ B u a) = Fintype.card K ^ (n - k) := by
  have h := leftPairingFiber_card hk (untwistForm σ B)
    (untwistForm_nondegenerate σ B hB) (fun i => twist σ (u i))
    (twist_linearIndependent σ u hu) a
  simpa only [LeftPairingFiber, SesquiPairingFiber, untwistForm_apply_twist] using h

variable (σ : K ≃+* K)
abbrev PairingFrame (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K) (C : ℕ → ℕ → K) (k : ℕ) :=
  {u : Fin k → (Fin n → K) // LinearIndependent K u ∧
    ∀ i j, B (u i) (u j) = C i.val j.val}

noncomputable def dropFrame (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (C : ℕ → ℕ → K) {k : ℕ} (u : PairingFrame σ B C (k + 1)) : PairingFrame σ B C k :=
  ⟨fun i => u.1 i.castSucc,
    u.2.1.comp (fun i : Fin k => i.castSucc) (Fin.castSucc_injective k),
    fun i j => u.2.2 i.castSucc j.castSucc⟩

noncomputable def splitFrame (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (C : ℕ → ℕ → K) {k : ℕ} (u : PairingFrame σ B C (k + 1)) :
    Σ v : PairingFrame σ B C k, SesquiPairingFiber σ B v.1 (fun i => C i.val k) :=
  ⟨dropFrame σ B C u, u.1 (Fin.last k), fun i => u.2.2 i.castSucc (Fin.last k)⟩

theorem splitFrame_injective (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (C : ℕ → ℕ → K) (k : ℕ) : Function.Injective (splitFrame σ B C (k := k)) := by
  intro u v h
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact congrArg (fun z => z.2.1) h
  · exact congrFun (congrArg (fun z => z.1.1) h) j

theorem frame_succ_card_le (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (C : ℕ → ℕ → K) {k : ℕ} (hk : k ≤ n) :
    Nat.card (PairingFrame σ B C (k + 1)) ≤
      Nat.card (PairingFrame σ B C k) * Fintype.card K ^ (n - k) := by
  classical
  letI : Fintype (PairingFrame σ B C k) := Fintype.ofFinite _
  letI (v : PairingFrame σ B C k) :
      Finite (SesquiPairingFiber σ B v.1 (fun i => C i.val k)) := by
    unfold SesquiPairingFiber
    infer_instance
  calc
    Nat.card (PairingFrame σ B C (k + 1)) ≤
        Nat.card (Σ v : PairingFrame σ B C k,
          SesquiPairingFiber σ B v.1 (fun i => C i.val k)) :=
      Nat.card_le_card_of_injective (splitFrame σ B C) (splitFrame_injective σ B C k)
    _ = ∑ v : PairingFrame σ B C k,
        Nat.card (SesquiPairingFiber σ B v.1 (fun i => C i.val k)) := Nat.card_sigma
    _ = ∑ _v : PairingFrame σ B C k, Fintype.card K ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro v _
      exact sesquiPairingFiber_card σ hk B hB v.1 v.2.1 _
    _ = Nat.card (PairingFrame σ B C k) * Fintype.card K ^ (n - k) := by
      simp [Nat.card_eq_fintype_card]

theorem pairingFrame_card_le (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (C : ℕ → ℕ → K) (k : ℕ) (hk : k ≤ n) :
    Nat.card (PairingFrame σ B C k) ≤ Fintype.card K ^ (Finset.sum (Finset.range k) (fun i => n - i)) := by
  induction k with
  | zero =>
      have h : Nat.card (PairingFrame σ B C 0) ≤ Nat.card (Fin 0 → (Fin n → K)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      simpa [Nat.card_fun] using h
  | succ k ih =>
      calc
        Nat.card (PairingFrame σ B C (k + 1)) ≤
            Nat.card (PairingFrame σ B C k) * Fintype.card K ^ (n - k) :=
          frame_succ_card_le σ B hB C (Nat.le_of_succ_le hk)
        _ ≤ Fintype.card K ^ (Finset.sum (Finset.range k) (fun i => n - i)) *
            Fintype.card K ^ (n - k) :=
          Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hk))
        _ = Fintype.card K ^ (Finset.sum (Finset.range (k + 1)) (fun i => n - i)) := by
          rw [← pow_add, Finset.sum_range_succ]

/-- The actual K-linear isometries of the sesquilinear form. -/
abbrev SesquiIsometry
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K) :=
  {f : (Fin n → K) ≃ₗ[K] (Fin n → K) // ∀ x y, B (f x) (f y) = B x y}

theorem sesquilinear_isometry_card_le
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) :
    Nat.card (SesquiIsometry σ B) ≤ Fintype.card K ^ ((n + 1).choose 2) := by
  classical
  let b := Pi.basisFun K (Fin n)
  let v : ℕ → (Fin n → K) := fun i => if hi : i < n then b ⟨i, hi⟩ else 0
  have hv (i : Fin n) : v i.val = b i := by simp only [v, dif_pos i.isLt]
  let C : ℕ → ℕ → K := fun i j => B (v i) (v j)
  let encode : SesquiIsometry σ B → PairingFrame σ B C n := fun f =>
    ⟨fun i => f.1 (b i), by
      constructor
      · exact (b.map f.1).linearIndependent
      · intro i j
        change B (f.1 (b i)) (f.1 (b j)) = B (v i.val) (v j.val)
        rw [hv i, hv j]
        exact f.2 (b i) (b j)⟩
  have hinj : Function.Injective encode := by
    intro f g h
    have hb : f.1.toLinearMap = g.1.toLinearMap := by
      apply b.ext
      intro i
      exact congrFun (congrArg Subtype.val h) i
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    exact LinearMap.congr_fun hb x
  calc
    Nat.card (SesquiIsometry σ B) ≤ Nat.card (PairingFrame σ B C n) :=
      Nat.card_le_card_of_injective encode hinj
    _ ≤ Fintype.card K ^ (Finset.sum (Finset.range n) (fun i => n - i)) :=
      pairingFrame_card_le σ B hB C n le_rfl
    _ = Fintype.card K ^ ((n + 1).choose 2) := by rw [sum_descending_eq_choose]

end Mathproof.Problem18SesquilinearFrameCount20260930
end

-- Module 435/1686: Mathproof.Meta.Problem18FormOrbitCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Division-free orbit lower bound for actual sesquilinear forms. -/
namespace Mathproof.Problem18FormOrbitCount20260930
open Mathproof.Problem18SesquilinearFrameCount20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (σ : K ≃+* K)

abbrev FormOrbit (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K) :=
  Set.range (fun f : (Fin n → K) ≃ₗ[K] (Fin n → K) =>
    fun x y => B (f x) (f y))

noncomputable def orbitRepresentative
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (C : FormOrbit σ B) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  Classical.choose C.2

theorem orbitRepresentative_spec
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (C : FormOrbit σ B) (x y : Fin n → K) :
    B (orbitRepresentative σ B C x) (orbitRepresentative σ B C y) = C.1 x y :=
  congrFun (congrFun (Classical.choose_spec C.2) x) y

noncomputable def orbitEncode
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (f : (Fin n → K) ≃ₗ[K] (Fin n → K)) : FormOrbit σ B × SesquiIsometry σ B := by
  let C : FormOrbit σ B := ⟨fun x y => B (f x) (f y), ⟨f, rfl⟩⟩
  let r := orbitRepresentative σ B C
  refine ⟨C, r.symm.trans f, ?_⟩
  intro x y
  change B (f (r.symm x)) (f (r.symm y)) = B x y
  have h := orbitRepresentative_spec σ B C (r.symm x) (r.symm y)
  change B (r (r.symm x)) (r (r.symm y)) = B (f (r.symm x)) (f (r.symm y)) at h
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

theorem orbitEncode_recover
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (f : (Fin n → K) ≃ₗ[K] (Fin n → K)) (x : Fin n → K) :
    (orbitEncode σ B f).2.1 (orbitRepresentative σ B (orbitEncode σ B f).1 x) = f x := by
  simp only [orbitEncode, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem orbitEncode_injective
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K) :
    Function.Injective (orbitEncode σ B) := by
  intro f g h
  apply DFunLike.ext
  intro x
  rw [← orbitEncode_recover σ B f x, h, orbitEncode_recover]

/-- Multiplication avoids division and covers dimension zero uniformly. -/
theorem linearEquiv_card_le_orbit_mul
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) :
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) ≤
      Nat.card (FormOrbit σ B) * Fintype.card K ^ ((n + 1).choose 2) := by
  letI : Finite ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    Finite.of_injective (fun f : (Fin n → K) ≃ₗ[K] (Fin n → K) =>
      (f : (Fin n → K) → (Fin n → K))) DFunLike.coe_injective
  letI : Finite (FormOrbit σ B) := (Set.finite_range _).to_subtype
  calc
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) ≤
        Nat.card (FormOrbit σ B × SesquiIsometry σ B) :=
      Nat.card_le_card_of_injective _ (orbitEncode_injective σ B)
    _ = Nat.card (FormOrbit σ B) * Nat.card (SesquiIsometry σ B) := Nat.card_prod _ _
    _ ≤ Nat.card (FormOrbit σ B) * Fintype.card K ^ ((n + 1).choose 2) :=
      Nat.mul_le_mul_left _ (sesquilinear_isometry_card_le σ B hB)

end Mathproof.Problem18FormOrbitCount20260930
end

-- Module 436/1686: Mathproof.Meta.Problem18TwistedTraceLift20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The compatible-form trace lift in Section 9.3 of the anchor handoff.
The functional uses the second argument, so the same construction handles
bilinear forms and Hermitian forms without dividing by the extension degree. -/
namespace Mathproof.Problem18TwistedTraceLift20260930

universe u v w
variable {F : Type u} {E : Type v} {U : Type w}
  [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [AddCommGroup U] [Module F U] [Module E U] [IsScalarTower F E U]
  {τ : F →+* F}

def rightTraceFunctional (B : U →ₛₗ[τ] U →ₗ[F] F) (u v : U) : Module.Dual F E where
  toFun a := B u (a • v)
  map_add' a b := by simp [add_smul]
  map_smul' c a := by simp [smul_assoc]

noncomputable def twistedTraceValue (B : U →ₛₗ[τ] U →ₗ[F] F) (u v : U) : E :=
  ((Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)).symm
    (rightTraceFunctional B u v)

theorem traceForm_twistedTraceValue (B : U →ₛₗ[τ] U →ₗ[F] F) (u v : U) (a : E) :
    Algebra.traceForm F E (twistedTraceValue (E := E) B u v) a = B u (a • v) := by
  exact LinearMap.BilinForm.apply_toDual_symm_apply (rightTraceFunctional B u v) a

theorem trace_value_ext {x y : E}
    (h : ∀ a : E, Algebra.traceForm F E x a = Algebra.traceForm F E y a) : x = y := by
  apply ((Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)).injective
  exact LinearMap.ext h

theorem twistedTraceValue_add_left (B : U →ₛₗ[τ] U →ₗ[F] F) (u₁ u₂ v : U) :
    twistedTraceValue (E := E) B (u₁ + u₂) v =
      twistedTraceValue (E := E) B u₁ v + twistedTraceValue (E := E) B u₂ v := by
  apply trace_value_ext (F := F)
  intro a
  simp only [map_add, LinearMap.add_apply, traceForm_twistedTraceValue]

theorem twistedTraceValue_add_right (B : U →ₛₗ[τ] U →ₗ[F] F) (u v₁ v₂ : U) :
    twistedTraceValue (E := E) B u (v₁ + v₂) =
      twistedTraceValue (E := E) B u v₁ + twistedTraceValue (E := E) B u v₂ := by
  apply trace_value_ext (F := F)
  intro a
  simp only [map_add, LinearMap.add_apply, traceForm_twistedTraceValue, smul_add]

theorem twistedTraceValue_smul_right (B : U →ₛₗ[τ] U →ₗ[F] F)
    (c : E) (u v : U) :
    twistedTraceValue (E := E) B u (c • v) = c * twistedTraceValue (E := E) B u v := by
  apply trace_value_ext (F := F)
  intro a
  calc
    Algebra.traceForm F E (twistedTraceValue (E := E) B u (c • v)) a =
        B u ((a * c) • v) := by rw [traceForm_twistedTraceValue, smul_smul]
    _ = Algebra.traceForm F E (twistedTraceValue (E := E) B u v) (a * c) :=
      (traceForm_twistedTraceValue B u v (a * c)).symm
    _ = Algebra.traceForm F E (c * twistedTraceValue (E := E) B u v) a := by
      simp only [Algebra.traceForm_apply]
      congr 1
      ring

theorem twistedTraceValue_smul_left (σ : E →+* E)
    (B : U →ₛₗ[τ] U →ₗ[F] F)
    (hbalance : ∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v))
    (c : E) (u v : U) :
    twistedTraceValue (E := E) B (c • u) v = σ c * twistedTraceValue (E := E) B u v := by
  apply trace_value_ext (F := F)
  intro a
  calc
    Algebra.traceForm F E (twistedTraceValue (E := E) B (c • u) v) a =
        B (c • u) (a • v) := traceForm_twistedTraceValue B (c • u) v a
    _ = B u (σ c • (a • v)) := hbalance c u (a • v)
    _ = B u ((σ c * a) • v) := by rw [smul_smul]
    _ = Algebra.traceForm F E (twistedTraceValue (E := E) B u v) (σ c * a) :=
      (traceForm_twistedTraceValue B u v (σ c * a)).symm
    _ = Algebra.traceForm F E (σ c * twistedTraceValue (E := E) B u v) a := by
      simp only [Algebra.traceForm_apply]
      congr 1
      ring

/-- The actual extension-valued sesquilinear form, for any compatible twist. -/
noncomputable def twistedTraceForm (σ : E →+* E) (B : U →ₛₗ[τ] U →ₗ[F] F)
    (hbalance : ∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v)) :
    U →ₛₗ[σ] U →ₗ[E] E :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id E) (twistedTraceValue (E := E) B)
    (twistedTraceValue_add_left B)
    (by intro c u v; simpa only [smul_eq_mul] using twistedTraceValue_smul_left σ B hbalance c u v)
    (twistedTraceValue_add_right B)
    (by intro c u v; simpa only [RingHom.id_apply, smul_eq_mul] using twistedTraceValue_smul_right B c u v)

theorem traceForm_twistedTraceForm (σ : E →+* E) (B : U →ₛₗ[τ] U →ₗ[F] F)
    (hbalance : ∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v))
    (u v : U) (a : E) :
    Algebra.traceForm F E (twistedTraceForm σ B hbalance u v) a = B u (a • v) :=
  traceForm_twistedTraceValue B u v a

theorem trace_twistedTraceForm (σ : E →+* E) (B : U →ₛₗ[τ] U →ₗ[F] F)
    (hbalance : ∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v)) (u v : U) :
    Algebra.trace F E (twistedTraceForm σ B hbalance u v) = B u v := by
  simpa [Algebra.traceForm_apply] using traceForm_twistedTraceForm σ B hbalance u v 1

/-- No information is lost by the lift, including when char F divides [E:F]. -/
theorem twistedTraceForm_injective (σ : E →+* E)
    {B C : U →ₛₗ[τ] U →ₗ[F] F}
    (hB : ∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v))
    (hC : ∀ (a : E) (u v : U), C (a • u) v = C u (σ a • v))
    (heq : twistedTraceForm σ B hB = twistedTraceForm σ C hC) : B = C := by
  ext u v
  rw [← trace_twistedTraceForm σ B hB, ← trace_twistedTraceForm σ C hC, heq]

end Mathproof.Problem18TwistedTraceLift20260930
end

-- Module 437/1686: Mathproof.Meta.Problem18TwistedTraceSymmetry20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Trace equivariance and the exact symmetry of the extension-valued form.
These supply the symmetry restrictions in the compatible-form counts,
including the nontrivial extension involution and Hermitian base involution. -/
namespace Mathproof.Problem18TwistedTraceSymmetry20260930

open Mathproof.Problem18TwistedTraceLift20260930

universe u v w
variable {F : Type u} {E : Type v} {U : Type w}
  [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [AddCommGroup U] [Module F U] [Module E U] [IsScalarTower F E U]

/-- Trace commutes with compatible base and extension automorphisms. -/
theorem trace_intertwines (τ : F ≃+* F) (σ : E ≃+* E)
    (hcompat : (algebraMap F E).comp (τ : F →+* F) =
      (σ : E →+* E).comp (algebraMap F E)) (z : E) :
    Algebra.trace F E (σ z) = τ (Algebra.trace F E z) := by
  have h := Algebra.trace_eq_of_equiv_equiv τ σ hcompat z
  have h' := congrArg τ h
  simpa using h'.symm

/-- The lifted form has exactly the epsilon-twisted symmetry needed for the
finite entry count. The extension involution need not act trivially on F. -/
theorem twistedTraceForm_symmetry (τ : F ≃+* F) (σ : E ≃+* E)
    (hcompat : (algebraMap F E).comp (τ : F →+* F) =
      (σ : E →+* E).comp (algebraMap F E))
    (hσ : Function.Involutive σ)
    (B : U →ₛₗ[(τ : F →+* F)] U →ₗ[F] F)
    (hbalance : ∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v))
    (eps : F) (hsym : ∀ u v : U, B v u = eps * τ (B u v)) (u v : U) :
    twistedTraceForm (σ : E →+* E) B hbalance v u =
      algebraMap F E eps * σ (twistedTraceForm (σ : E →+* E) B hbalance u v) := by
  apply trace_value_ext (F := F)
  intro a
  calc
    Algebra.traceForm F E (twistedTraceForm (σ : E →+* E) B hbalance v u) a =
        B v (a • u) := traceForm_twistedTraceForm _ B hbalance v u a
    _ = eps * τ (B (a • u) v) := hsym (a • u) v
    _ = eps * τ (B u (σ a • v)) := by rw [hbalance]
    _ = eps * τ (Algebra.traceForm F E
        (twistedTraceForm (σ : E →+* E) B hbalance u v) (σ a)) := by
      exact congrArg (fun z : F => eps * τ z)
        (traceForm_twistedTraceForm (σ : E →+* E) B hbalance u v (σ a)).symm
    _ = eps * Algebra.trace F E
        (σ (twistedTraceForm (σ : E →+* E) B hbalance u v * σ a)) := by
      rw [Algebra.traceForm_apply, trace_intertwines τ σ hcompat]
    _ = Algebra.trace F E
        (eps • σ (twistedTraceForm (σ : E →+* E) B hbalance u v * σ a)) := by
      simp only [map_smul, smul_eq_mul]
    _ = Algebra.traceForm F E
        (algebraMap F E eps * σ (twistedTraceForm (σ : E →+* E) B hbalance u v)) a := by
      simp only [Algebra.smul_def, map_mul, Algebra.traceForm_apply, mul_assoc]
      rw [hσ a]

end Mathproof.Problem18TwistedTraceSymmetry20260930
end

-- Module 438/1686: Mathproof.Meta.Problem18CompatibleFormCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A coarse uniform count for compatible forms. All diagonal constraints
may be discarded: the upper triangle already gives the needed bound.
This works for symmetric, alternating, and twisted Hermitian forms. -/
namespace Mathproof.Problem18CompatibleFormCard20260930

open Mathproof.Problem18TwistedTraceLift20260930
open Mathproof.Problem18TwistedTraceSymmetry20260930

universe u v w
variable {E : Type v} {U : Type w} [Field E] [AddCommGroup U] [Module E U]

abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

abbrev TwistedSymmetricForms (σ : E →+* E) (eps : E) (U : Type w)
    [AddCommGroup U] [Module E U] :=
  {B : U →ₛₗ[σ] U →ₗ[E] E // ∀ u v : U, B v u = eps * σ (B u v)}

noncomputable def upperRestriction {n : ℕ} (b : Module.Basis (Fin n) E U)
    {σ : E →+* E} {eps : E} (B : TwistedSymmetricForms σ eps U) : UpperPair n → E :=
  fun p => B.1 (b p.1.1) (b p.1.2)

theorem upperRestriction_injective {n : ℕ} (b : Module.Basis (Fin n) E U)
    (σ : E →+* E) (eps : E) :
    Function.Injective (upperRestriction b (σ := σ) (eps := eps)) := by
  intro B C h
  apply Subtype.ext
  apply b.ext
  intro i
  apply b.ext
  intro j
  rcases le_total i j with hij | hji
  · exact congrFun h ⟨(i, j), hij⟩
  · have hji' : B.1 (b j) (b i) = C.1 (b j) (b i) := congrFun h ⟨(j, i), hji⟩
    rw [B.2 (b j) (b i), C.2 (b j) (b i), hji']

theorem card_upperPair (n : ℕ) : Nat.card (UpperPair n) = (n + 1).choose 2 := by
  calc
    Nat.card (UpperPair n) = Nat.card (Sym2 (Fin n)) :=
      Nat.card_congr (Sym2.sortEquiv (α := Fin n)).symm
    _ = (n + 1).choose 2 := by
      rw [Nat.card_eq_fintype_card, Sym2.card, Fintype.card_fin]

/-- No classification of diagonal entries or of classical groups is needed. -/
theorem twisted_symmetric_forms_card_le [Fintype E] {n : ℕ}
    (b : Module.Basis (Fin n) E U) (σ : E →+* E) (eps : E) :
    Nat.card (TwistedSymmetricForms σ eps U) ≤ Nat.card E ^ ((n + 1).choose 2) := by
  calc
    Nat.card (TwistedSymmetricForms σ eps U) ≤ Nat.card (UpperPair n → E) :=
      Nat.card_le_card_of_injective (upperRestriction b) (upperRestriction_injective b σ eps)
    _ = Nat.card E ^ ((n + 1).choose 2) := by rw [Nat.card_fun, card_upperPair]

section Compatible
variable {F : Type u} [Field F] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Module F U] [IsScalarTower F E U]

abbrev CompatibleForms (τ : F ≃+* F) (σ : E ≃+* E) (eps : F) :=
  {B : U →ₛₗ[(τ : F →+* F)] U →ₗ[F] F //
    (∀ (a : E) (u v : U), B (a • u) v = B u (σ a • v)) ∧
    (∀ u v : U, B v u = eps * τ (B u v))}

/-- The concrete compatible-form count used by the embedding/form incidence
argument, uniformly including Hermitian base involutions. -/
theorem compatible_forms_card_le [Fintype E] {n : ℕ}
    (b : Module.Basis (Fin n) E U) (τ : F ≃+* F) (σ : E ≃+* E)
    (hcompat : (algebraMap F E).comp (τ : F →+* F) =
      (σ : E →+* E).comp (algebraMap F E))
    (hσ : Function.Involutive σ) (eps : F) :
    Nat.card (CompatibleForms (U := U) τ σ eps) ≤ Nat.card E ^ ((n + 1).choose 2) := by
  let lift : CompatibleForms (U := U) τ σ eps →
      TwistedSymmetricForms (σ : E →+* E) (algebraMap F E eps) U := fun B =>
    ⟨twistedTraceForm (σ : E →+* E) B.1 B.2.1,
      twistedTraceForm_symmetry τ σ hcompat hσ B.1 B.2.1 eps B.2.2⟩
  have hinj : Function.Injective lift := by
    intro B C h
    apply Subtype.ext
    exact twistedTraceForm_injective (σ : E →+* E) B.2.1 C.2.1 (congrArg Subtype.val h)
  letI : Finite (TwistedSymmetricForms (σ : E →+* E) (algebraMap F E eps) U) :=
    Finite.of_injective (upperRestriction b)
      (upperRestriction_injective b (σ : E →+* E) (algebraMap F E eps))
  exact (Nat.card_le_card_of_injective lift hinj).trans
    (twisted_symmetric_forms_card_le b (σ : E →+* E) (algebraMap F E eps))

end Compatible
end Mathproof.Problem18CompatibleFormCard20260930
end

-- Module 439/1686: Mathproof.Meta.Problem18CompatibleEmbeddingIncidence20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Concrete embedding/form incidence map. Its inputs are actual algebra maps
and actual forms; no conjugacy or incidence oracle is assumed. -/
namespace Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18FieldEmbeddingCount20260930
open Mathproof.Problem18FormOrbitCount20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] {n : ℕ}

local notation "V" => (Fin n → K)
abbrev CompatibleEmbedding (σ : E ≃+* E) (B : V → V → K) :=
  {ρ : E →ₐ[K] Module.End K V // ∀ a x y, B (ρ a x) y = B x (ρ (σ a) y)}

abbrev Incidence (τ : K ≃+* K) (σ : E ≃+* E) (eps : K) :=
  (ρ : E →ₐ[K] Module.End K V) ×
    {C : V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K //
      (∀ a x y, C (ρ a x) y = C x (ρ (σ a) y)) ∧
      (∀ x y, C y x = eps * τ (C x y))}

instance embeddingFinite : Finite (E →ₐ[K] Module.End K V) :=
  Finite.of_injective (fun ρ : E →ₐ[K] Module.End K V => fun a x => ρ a x) (by
    intro ρ η h
    apply AlgHom.ext
    intro a
    apply LinearMap.ext
    intro x
    exact congrFun (congrFun h a) x)

instance incidenceFinite (τ : K ≃+* K) (σ : E ≃+* E) (eps : K) :
    Finite (Incidence (n := n) τ σ eps) := by
  letI : Finite (V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K) :=
    Finite.of_injective (fun C : V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K =>
      fun x y => C x y) (by
        intro B C h
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        exact congrFun (congrFun h x) y)
  unfold Incidence
  infer_instance

noncomputable def pullback (τ : K ≃+* K)
    (B : V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K) (f : V ≃ₗ[K] V) :
    V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K :=
  (B.comp f.toLinearMap).compl₂ f.toLinearMap

theorem conjugateEmbedding_injective (f : V ≃ₗ[K] V) :
    Function.Injective (fun ρ : E →ₐ[K] Module.End K V => conjugateEmbedding ρ f) := by
  intro ρ η h
  apply AlgHom.ext
  intro a
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun g : E →ₐ[K] Module.End K V => f.symm (g a (f x))) h
  simpa only [conjugateEmbedding_apply, LinearEquiv.symm_apply_apply] using hx

noncomputable def incidenceEncode (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (B : V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K)
    (hsym : ∀ x y, B y x = eps * τ (B x y))
    (z : CompatibleEmbedding σ (fun x y => B x y) × FormOrbit τ B) :
    Incidence (n := n) τ σ eps := by
  let f := orbitRepresentative τ B z.2
  refine ⟨conjugateEmbedding z.1.1 f.symm, pullback τ B f, ?_, ?_⟩
  · intro a x y
    change B (f (f.symm (z.1.1 a (f x)))) (f y) =
      B (f x) (f (f.symm (z.1.1 (σ a) (f y))))
    simpa only [LinearEquiv.apply_symm_apply] using z.1.2 a (f x) (f y)
  · intro x y
    exact hsym (f x) (f y)

theorem incidenceEncode_injective (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (B : V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K)
    (hsym : ∀ x y, B y x = eps * τ (B x y)) :
    Function.Injective (incidenceEncode τ σ eps B hsym) := by
  rintro ⟨ρ, C⟩ ⟨η, D⟩ h
  have hc : C = D := by
    apply Subtype.ext
    funext x y
    have hf := congrArg (fun z : Incidence (n := n) τ σ eps => z.2.1 x y) h
    change B (orbitRepresentative τ B C x) (orbitRepresentative τ B C y) =
      B (orbitRepresentative τ B D x) (orbitRepresentative τ B D y) at hf
    simpa only [orbitRepresentative_spec] using hf
  subst D
  have hr := congrArg Sigma.fst h
  change conjugateEmbedding ρ.1 (orbitRepresentative τ B C).symm =
    conjugateEmbedding η.1 (orbitRepresentative τ B C).symm at hr
  have he : ρ = η := Subtype.ext (conjugateEmbedding_injective _ hr)
  subst η
  rfl

/-- The actual double-counting injection, prior to numerical estimates. -/
theorem compatible_embedding_card_mul_orbit_le (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (B : V →ₛₗ[(τ : K →+* K)] V →ₗ[K] K)
    (hsym : ∀ x y, B y x = eps * τ (B x y)) :
    Nat.card (CompatibleEmbedding σ (fun x y => B x y)) * Nat.card (FormOrbit τ B) ≤
      Nat.card (Incidence (n := n) τ σ eps) := by
  classical
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (incidenceEncode_injective τ σ eps B hsym)

end Mathproof.Problem18CompatibleEmbeddingIncidence20260930
end

-- Module 440/1686: Mathproof.Meta.Problem18CompatibleCommutantCoverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CompatibleCommutantCoverage20260930
open Mathproof.Problem18FullCommutantAdjoint20260930
open Mathproof.Problem18AnchorBilinear20260930
open Problem18MatrixAlgebraClassification20260929
open Problem18FiniteIrreducibleAlgebra20260929
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem adjoint_add (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (f g : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (f+g) =
      B.leftAdjointOfNondegenerate hB f + B.leftAdjointOfNondegenerate hB g := by
  symm
  apply (B.isAdjointPair_iff_eq_of_nondegenerate hB _ _).mp
  intro x y
  change B (B.leftAdjointOfNondegenerate hB f x + B.leftAdjointOfNondegenerate hB g x) y =
    B x (f y + g y)
  simp only [map_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (B.isAdjointPairLeftAdjointOfNondegenerate hB f x y)
    (B.isAdjointPairLeftAdjointOfNondegenerate hB g x y)

theorem adjoint_scalar (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (a : K) :
    B.leftAdjointOfNondegenerate hB (algebraMap K (Module.End K V) a) =
      algebraMap K (Module.End K V) a := by
  symm
  apply (B.isAdjointPair_iff_eq_of_nondegenerate hB _ _).mp
  intro x y
  change B (a • x) y = B x (a • y)
  simp

abbrev pairAlgebra (H T : Module.End K V) :=
  Algebra.adjoin K ({H,T} : Set (Module.End K V))
abbrev pairCommutant (H T : Module.End K V) := Module.End (pairAlgebra H T) V

variable (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
  (H T : Module.End K V) (hH : IsSelfAdjointFor B H) (hT : IsSelfAdjointFor B T)

noncomputable def commutantAdjoint (f : pairCommutant H T) : pairCommutant H T :=
  (commutantEquiv (pairAlgebra H T)).symm
    ⟨B.leftAdjointOfNondegenerate hB (commutantAlgHom (pairAlgebra H T) f),
      full_commutant_adjoint_stable B hB H T hH hT _
        (commutantEquiv (pairAlgebra H T) f).property⟩

theorem embed_commutantAdjoint (f : pairCommutant H T) :
    commutantAlgHom (pairAlgebra H T) (commutantAdjoint B hB H T hH hT f) =
      B.leftAdjointOfNondegenerate hB (commutantAlgHom (pairAlgebra H T) f) := by
  ext x
  rfl

theorem commutantAdjoint_involutive (eps : K) (hsym : IsEpsilonSymmetric eps B) :
    Function.Involutive (commutantAdjoint B hB H T hH hT) := by
  intro f
  apply commutantAlgHom_injective (pairAlgebra H T)
  rw [embed_commutantAdjoint, embed_commutantAdjoint,
    actual_adjoint_involutive B hB eps hsym]

noncomputable def commutantInvolution [Finite V] [IsSimpleModule (pairAlgebra H T) V]
    (eps : K) (hsym : IsEpsilonSymmetric eps B) :
    pairCommutant H T ≃+* pairCommutant H T where
  toFun := commutantAdjoint B hB H T hH hT
  invFun := commutantAdjoint B hB H T hH hT
  left_inv := commutantAdjoint_involutive B hB H T hH hT eps hsym
  right_inv := commutantAdjoint_involutive B hB H T hH hT eps hsym
  map_add' f g := by
    apply commutantAlgHom_injective (pairAlgebra H T)
    rw [embed_commutantAdjoint, map_add, adjoint_add, map_add,
      embed_commutantAdjoint, embed_commutantAdjoint]
  map_mul' f g := by
    apply commutantAlgHom_injective (pairAlgebra H T)
    rw [embed_commutantAdjoint, map_mul, actual_adjoint_mul, map_mul,
      ← embed_commutantAdjoint, ← embed_commutantAdjoint]
    rw [← map_mul, ← map_mul, commutant_mul_comm]

theorem commutantInvolution_fixes_scalars [Finite V]
    [IsSimpleModule (pairAlgebra H T) V] (eps : K) (hsym : IsEpsilonSymmetric eps B)
    (a : K) : commutantInvolution B hB H T hH hT eps hsym
      (algebraMap K (pairCommutant H T) a) = algebraMap K (pairCommutant H T) a := by
  apply commutantAlgHom_injective (pairAlgebra H T)
  change commutantAlgHom (pairAlgebra H T)
    (commutantAdjoint B hB H T hH hT _) = _
  rw [embed_commutantAdjoint, AlgHom.commutes, adjoint_scalar]

theorem actual_compatible_embedding [Finite V]
    [IsSimpleModule (pairAlgebra H T) V] (eps : K) (hsym : IsEpsilonSymmetric eps B) :
    ∀ a x y, B (commutantAlgHom (pairAlgebra H T) a x) y =
      B x (commutantAlgHom (pairAlgebra H T)
        (commutantInvolution B hB H T hH hT eps hsym a) y) := by
  intro a x y
  have h := B.isAdjointPairLeftAdjointOfNondegenerate hB
    (commutantAlgHom (pairAlgebra H T) (commutantAdjoint B hB H T hH hT a)) x y
  rw [← embed_commutantAdjoint B hB H T hH hT,
    commutantAdjoint_involutive B hB H T hH hT eps hsym] at h
  exact h

end Mathproof.Problem18CompatibleCommutantCoverage20260930
end

-- Module 441/1686: Mathproof.Meta.Problem18HermitianAdjoint20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18HermitianAdjoint20260930
open Mathproof.Problem18AnchorTarget20260930
open Problem18MatrixAlgebraClassification20260929
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V]

noncomputable def formEquiv (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) : V ≃ₛₗ[starRingEnd K] Module.Dual K V := by
  classical
  have hi : Function.Injective B := LinearMap.ker_eq_bot.mp
    ((LinearMap.separatingLeft_iff_ker_eq_bot (B := B)).mp hB)
  have hs : Function.Surjective B :=
    (Finite.injective_iff_surjective_of_equiv
      (Module.Basis.ofVectorSpace K V).toDualEquiv.toEquiv).mp hi
  exact LinearEquiv.ofBijective B ⟨hi, hs⟩

noncomputable def adjoint (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (f : Module.End K V) : Module.End K V where
  toFun x := (formEquiv B hB).symm ((B x).comp f)
  map_add' x y := by
    apply (formEquiv B hB).injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    rfl
  map_smul' a x := by
    apply (formEquiv B hB).injective
    simp only [LinearEquiv.apply_symm_apply, map_smulₛₗ, RingHom.id_apply]
    rfl

theorem adjoint_spec (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (f : Module.End K V) (x y : V) :
    B (adjoint B hB f x) y = B x (f y) := by
  exact congrArg (fun g : Module.Dual K V => g y)
    ((formEquiv B hB).apply_symm_apply ((B x).comp f))

theorem adjoint_unique (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (f g : Module.End K V)
    (h : ∀ x y, B (g x) y = B x (f y)) : g = adjoint B hB f := by
  ext x
  apply (formEquiv B hB).injective
  ext y
  exact (h x y).trans (adjoint_spec B hB f x y).symm

theorem adjoint_add (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (f g : Module.End K V) :
    adjoint B hB (f+g) = adjoint B hB f + adjoint B hB g := by
  symm
  apply adjoint_unique
  intro x y
  simp only [LinearMap.add_apply, map_add]
  exact congrArg₂ (· + ·) (adjoint_spec B hB f x y) (adjoint_spec B hB g x y)

theorem adjoint_mul (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (f g : Module.End K V) :
    adjoint B hB (f*g) = adjoint B hB g * adjoint B hB f := by
  symm
  apply adjoint_unique
  intro x y
  change B (adjoint B hB g (adjoint B hB f x)) y = B x (f (g y))
  rw [adjoint_spec, adjoint_spec]

theorem adjoint_scalar (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (a : K) :
    adjoint B hB (algebraMap K (Module.End K V) a) =
      algebraMap K (Module.End K V) (star a) := by
  symm
  apply adjoint_unique
  intro x y
  change B (star a • x) y = B x (a • y)
  simp [starRingEnd_apply]

theorem adjoint_involutive (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (hsym : B.IsSymm) :
    Function.Involutive (adjoint B hB) := by
  intro f
  symm
  apply adjoint_unique
  intro x y
  calc
    B (f x) y = star (B y (f x)) := by simpa only [starRingEnd_apply] using (hsym.eq y (f x)).symm
    _ = star (B (adjoint B hB f y) x) := by rw [adjoint_spec]
    _ = B x (adjoint B hB f y) := hsym.eq _ _

theorem adjoint_commutes (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (S f : Module.End K V)
    (hS : HermitianSelfAdjoint B S) (hf : Commute f S) :
    Commute (adjoint B hB f) S := by
  change adjoint B hB f * S = S * adjoint B hB f
  ext x
  apply (formEquiv B hB).injective
  ext y
  change B (adjoint B hB f (S x)) y = B (S (adjoint B hB f x)) y
  have hc : S (f y) = f (S y) := (congrArg (fun u : Module.End K V => u y) hf.eq).symm
  rw [adjoint_spec, hS, hc, hS, adjoint_spec]

theorem full_commutant_adjoint_stable (B : HermitianForm (K := K) (V := V))
    (hB : B.SeparatingLeft) (H T : Module.End K V)
    (hH : HermitianSelfAdjoint B H) (hT : HermitianSelfAdjoint B T)
    (f : Module.End K V)
    (hf : f ∈ Subalgebra.centralizer K
      (Algebra.adjoin K ({H,T} : Set (Module.End K V)) : Set (Module.End K V))) :
    adjoint B hB f ∈ Subalgebra.centralizer K
      (Algebra.adjoin K ({H,T} : Set (Module.End K V)) : Set (Module.End K V)) := by
  obtain ⟨hfH,hfT⟩ := (centralizer_adjoin_pair H T f).mp hf
  exact (centralizer_adjoin_pair H T _).mpr
    ⟨adjoint_commutes B hB H f hH hfH, adjoint_commutes B hB T f hT hfT⟩

end Mathproof.Problem18HermitianAdjoint20260930
end

-- Module 442/1686: Mathproof.Meta.Problem18SesquiOperatorForm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18SesquiOperatorForm20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V] (τ : K ≃+* K)
abbrev Form := V →ₛₗ[(τ : K →+* K)] Module.Dual K V

noncomputable def formEquiv (B : Form (V := V) τ) (hB : B.SeparatingLeft) :
    V ≃ Module.Dual K V := by
  classical
  have hi : Function.Injective B := LinearMap.ker_eq_bot.mp
    ((LinearMap.separatingLeft_iff_ker_eq_bot (B := B)).mp hB)
  exact Equiv.ofBijective B ⟨hi,
    (Finite.injective_iff_surjective_of_equiv
      (Module.Basis.ofVectorSpace K V).toDualEquiv.toEquiv).mp hi⟩

noncomputable def formOperator (B : Form (V := V) τ) (hB : B.SeparatingLeft)
    (C : Form (V := V) τ) : Module.End K V where
  toFun x := (formEquiv τ B hB).symm (C x)
  map_add' x y := by
    apply (formEquiv τ B hB).injective
    change (formEquiv τ B hB) ((formEquiv τ B hB).symm (C (x+y))) =
      B ((formEquiv τ B hB).symm (C x) + (formEquiv τ B hB).symm (C y))
    rw [Equiv.apply_symm_apply, B.map_add]
    change C (x+y) = (formEquiv τ B hB) ((formEquiv τ B hB).symm (C x)) +
      (formEquiv τ B hB) ((formEquiv τ B hB).symm (C y))
    simp only [Equiv.apply_symm_apply,map_add]
  map_smul' a x := by
    apply (formEquiv τ B hB).injective
    change (formEquiv τ B hB) ((formEquiv τ B hB).symm (C (a • x))) =
      B (a • (formEquiv τ B hB).symm (C x))
    rw [Equiv.apply_symm_apply, B.map_smulₛₗ]
    change C (a • x) = τ a • (formEquiv τ B hB) ((formEquiv τ B hB).symm (C x))
    simp only [Equiv.apply_symm_apply,map_smulₛₗ]
    rfl

theorem formOperator_spec (B : Form (V := V) τ) (hB : B.SeparatingLeft)
    (C : Form (V := V) τ) (x y : V) : B (formOperator τ B hB C x) y = C x y :=
  congrArg (fun g : Module.Dual K V => g y) ((formEquiv τ B hB).apply_symm_apply (C x))

theorem formOperator_injective (B : Form (V := V) τ) (hB : B.SeparatingLeft) :
    Function.Injective (formOperator τ B hB) := by
  intro C D h
  ext x y
  rw [← formOperator_spec τ B hB C,← formOperator_spec τ B hB D,h]

theorem formOperator_selfAdjoint (B : Form (V := V) τ) (hB : B.SeparatingLeft)
    (eps : K) (heps : eps ≠ 0) (hsym : ∀ x y, B y x = eps*τ (B x y))
    (C : Form (V := V) τ) (hC : ∀ x y, C y x = eps*τ (C x y)) :
    ∀ x y, B (formOperator τ B hB C x) y = B x (formOperator τ B hB C y) := by
  intro x y
  rw [formOperator_spec]
  apply τ.injective
  apply mul_left_cancel₀ heps
  rw [← hC,← hsym,formOperator_spec]

theorem formOperator_alternating (B : Form (V := V) τ) (hB : B.SeparatingLeft)
    (eps : K) (heps : eps ≠ 0) (hsym : ∀ x y, B y x = eps*τ (B x y))
    (C : Form (V := V) τ) (hC : ∀ x y, C y x = eps*τ (C x y))
    (halt : ∀ x, C x x = 0) : ∀ x, B x (formOperator τ B hB C x) = 0 := by
  intro x
  rw [← formOperator_selfAdjoint τ B hB eps heps hsym C hC,formOperator_spec,halt]

end Mathproof.Problem18SesquiOperatorForm20260930
end

-- Module 443/1686: Mathproof.Meta.Problem18SelfAdjointSampleCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18SelfAdjointSampleCard20260930
open scoped BigOperators
open Mathproof.Problem18SesquiOperatorForm20260930
variable {K : Type*} [Field K] (τ : K ≃+* K) (eps : K) {n : ℕ}
abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def upperMatrix (u : Upper n → K) : Matrix (Fin n) (Fin n) K := fun i j =>
  if h : i < j then u ⟨(i,j),h⟩
  else if hrev : j < i then eps * τ (u ⟨(j,i),hrev⟩)
  else 0

theorem upperMatrix_symm (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (u : Upper n → K) (i j : Fin n) :
    upperMatrix τ eps u j i = eps*τ (upperMatrix τ eps u i j) := by
  rcases lt_trichotomy i j with h | h | h
  · simp [upperMatrix,h,not_lt_of_gt h]
  · subst j
    simp [upperMatrix]
  · simp only [upperMatrix,dif_pos h,dif_neg (not_lt_of_gt h),map_mul]
    change u ⟨(j,i),h⟩=eps*(τ eps*τ (τ (u ⟨(j,i),h⟩)))
    rw [← mul_assoc,heps,one_mul]
    exact (hτ _).symm

def upperForm (u : Upper n → K) : Form (V := Fin n → K) τ :=
  Matrix.toLinearMapₛₗ₂' K (τ : K →+* K) (RingHom.id K) (upperMatrix τ eps u)

theorem upperForm_symm (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (u : Upper n → K) (x y : Fin n → K) :
    upperForm τ eps u y x = eps*τ (upperForm τ eps u x y) := by
  simp only [upperForm,Matrix.toLinearMapₛₗ₂'_apply,RingHom.id_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [map_sum,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [upperMatrix_symm τ eps hτ heps]
  change τ (y j)*(x i*(eps*τ (upperMatrix τ eps u i j)))=
    eps*(τ (τ (x i))*(τ (y j)*τ (upperMatrix τ eps u i j)))
  rw [hτ]
  ring

theorem upperForm_injective : Function.Injective (upperForm τ eps (n := n)) := by
  intro u v h
  funext p
  have hp := congrArg (fun C : Form (V := Fin n → K) τ =>
    C (Pi.single p.val.1 1) (Pi.single p.val.2 1)) h
  simpa only [upperForm,Matrix.toLinearMapₛₗ₂'_single,upperMatrix,dif_pos p.property] using hp

variable [Fintype K]

/-- Every nonsingular epsilon-Hermitian form has at least q^(n choose 2)
self-adjoint operators, by explicit free off-diagonal form coordinates. -/
theorem selfAdjoint_card_lower (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ)
    (hB : B.SeparatingLeft) (hsym : ∀ x y, B y x=eps*τ (B x y)) :
    Fintype.card K ^ n.choose 2 ≤
      Nat.card {T : Module.End K (Fin n → K) // ∀ x y, B (T x) y=B x (T y)} := by
  classical
  have he : eps≠0 := by intro hz; simp [hz] at heps
  letI : Finite (Module.End K (Fin n → K)) := Finite.of_injective
    (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
  let f : (Upper n → K) → {T : Module.End K (Fin n → K) // ∀ x y, B (T x) y=B x (T y)} :=
    fun u => ⟨formOperator τ B hB (upperForm τ eps u),
      formOperator_selfAdjoint τ B hB eps he hsym _ (upperForm_symm τ eps hτ heps u)⟩
  have hf : Function.Injective f := by
    intro u v h
    apply upperForm_injective τ eps
    apply formOperator_injective τ B hB
    exact congrArg Subtype.val h
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Upper,
    Mathproof.Problem18AlternatingCounts20260930.card_strictPairs] using hc

end Mathproof.Problem18SelfAdjointSampleCard20260930
end

-- Module 444/1686: Mathproof.Meta.Problem18AlternatingCoordinateModel20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact narrow proof lift of the alternating-coordinate block from
Mathproof.LibraryBridges.Claude.TIQuadTransporterFibers (lines43–161).
Its historical full-module object is absent; this activates only the needed
existing proof under a fresh namespace, retaining the original source. -/
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18AlternatingCoordinateModel20260930
open scoped Matrix BigOperators
open Matrix
universe u
variable {K : Type u} [Field K] {n : ℕ}

/-! ## Alternating matrices, and their characteristic-free count -/

/-- Alternating: zero diagonal and skew.  Equivalent to `∀ y, (U *ᵥ y) ⬝ᵥ y = 0`
(`isAlt_iff_quadForm_eq_zero`), in every characteristic. -/
def IsAlt (U : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, U i i = 0) ∧ ∀ i j, U i j + U j i = 0

theorem IsAlt.skew {U : Matrix (Fin n) (Fin n) K} (h : IsAlt U) : Uᵀ = -U := by
  ext i j
  have := h.2 j i
  simp only [transpose_apply, Matrix.neg_apply]
  linear_combination this

theorem quadForm_expand (U : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    (U *ᵥ y) ⬝ᵥ y = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), U p.1 p.2 * y p.2 * y p.1 := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul]

theorem quadForm_eq_zero_of_isAlt {U : Matrix (Fin n) (Fin n) K} (h : IsAlt U) (y : Fin n → K) :
    (U *ᵥ y) ⬝ᵥ y = 0 := by
  rw [quadForm_expand]
  refine Finset.sum_ninvolution (fun p => (p.2, p.1)) (fun p => ?_) (fun p hp => ?_)
    (fun _ => Finset.mem_univ _) (fun _ => rfl)
  · have hring : U p.1 p.2 * y p.2 * y p.1 + U p.2 p.1 * y p.1 * y p.2
        = (U p.1 p.2 + U p.2 p.1) * (y p.1 * y p.2) := by ring
    rw [hring, h.2 p.1 p.2, zero_mul]
  · obtain ⟨i, j⟩ := p
    intro heq
    have hji : j = i := congrArg Prod.fst heq
    subst hji
    exact hp (by simp [h.1])

theorem quadForm_single (U : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (U *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i 1 = U i j := by
  rw [dotProduct_single, mul_one]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem isAlt_of_quadForm_eq_zero {U : Matrix (Fin n) (Fin n) K}
    (h : ∀ y : Fin n → K, (U *ᵥ y) ⬝ᵥ y = 0) : IsAlt U := by
  have hpolar : ∀ x y : Fin n → K, (U *ᵥ y) ⬝ᵥ x + (U *ᵥ x) ⬝ᵥ y = 0 := by
    intro x y
    have h3 := h (x + y)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at h3
    linear_combination h3 - h x - h y
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have hy := h (Pi.single i 1)
    rwa [quadForm_single] at hy
  · have hij := hpolar (Pi.single i 1) (Pi.single j 1)
    rwa [quadForm_single, quadForm_single] at hij

theorem isAlt_zero : IsAlt (0 : Matrix (Fin n) (Fin n) K) :=
  ⟨fun _ => rfl, fun _ _ => by simp only [Matrix.zero_apply, add_zero]⟩

/-- Alternating matrices, the unipotent radical of the quadratic orthogonal group. -/
def AltMat (n : ℕ) (K : Type u) [Field K] := {U : Matrix (Fin n) (Fin n) K // IsAlt U}

/-- The alternating matrix with prescribed strict-upper-triangle entries. -/
def altOfFun (f : {p : Fin n × Fin n // p.1 < p.2} → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0

theorem altOfFun_apply (f : {p : Fin n × Fin n // p.1 < p.2} → K) (i j : Fin n) :
    altOfFun f i j =
      if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0 := rfl

theorem altOfFun_apply_lt {f : {p : Fin n × Fin n // p.1 < p.2} → K} {i j : Fin n} (h : i < j) :
    altOfFun f i j = f ⟨(i, j), h⟩ := by
  rw [altOfFun_apply, dif_pos h]

theorem altOfFun_isAlt (f : {p : Fin n × Fin n // p.1 < p.2} → K) : IsAlt (altOfFun f) := by
  constructor
  · intro i
    rw [altOfFun_apply]
    simp only [dif_neg (lt_irrefl i)]
  · intro i j
    rw [altOfFun_apply, altOfFun_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp only [dif_pos h, dif_neg (asymm h)]
      ring
    · subst h
      simp only [dif_neg (lt_irrefl i)]
      ring
    · simp only [dif_pos h, dif_neg (asymm h)]
      ring

/-- The strict-upper-triangle entries. -/
def altToFun (U : AltMat n K) : {p : Fin n × Fin n // p.1 < p.2} → K := fun p => U.1 p.1.1 p.1.2

/-- **Alternating matrices are free on the strict upper triangle**, in every characteristic. -/
def altEquivStrict : AltMat n K ≃ ({p : Fin n × Fin n // p.1 < p.2} → K) where
  toFun := altToFun
  invFun f := ⟨altOfFun f, altOfFun_isAlt f⟩
  left_inv U := by
    obtain ⟨U, hU⟩ := U
    refine Subtype.ext ?_
    ext i j
    show altOfFun (altToFun ⟨U, hU⟩) i j = U i j
    rw [altOfFun_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [dif_pos h]
      rfl
    · subst h
      simp only [dif_neg (lt_irrefl i)]
      exact (hU.1 i).symm
    · rw [dif_neg (asymm h), dif_pos h]
      show -U j i = U i j
      have hji := hU.2 j i
      linear_combination -hji
  right_inv f := by
    funext p
    obtain ⟨⟨i, j⟩, h⟩ := p
    exact altOfFun_apply_lt h

theorem card_strictPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem natCard_alt [Finite K] : Nat.card (AltMat n K) = Nat.card K ^ (n.choose 2) := by
  rw [Nat.card_congr (altEquivStrict (n := n) (K := K)), Nat.card_fun,
    Nat.card_eq_fintype_card (α := {p : Fin n × Fin n // p.1 < p.2}), card_strictPairs]

theorem toBilin_isAlt (A : AltMat n K) : A.val.toBilin'.IsAlt := by
  intro x
  rw [Matrix.toBilin'_apply']
  rw [dotProduct_comm]
  exact quadForm_eq_zero_of_isAlt A.property x

open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AnchorTarget20260930

/-- Actual alternating-operator samples contain a full independent upper
triangle, with the characteristic-free existing alternating model. -/
theorem alternating_sample_card_lower [Fintype K]
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (hskew : ∀x y,B y x= -B x y) :
    Fintype.card K^n.choose 2≤Nat.card (BilinearAlternatingOperator B) := by
  classical
  letI : Finite (Module.End K (Fin n → K)) :=
    Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
  have hs : ∀x y,B y x=(-1 : K)*(RingEquiv.refl K) (B x y) := by
    intro x y
    simpa only [RingEquiv.refl_apply,neg_one_mul] using hskew x y
  have hC (A : AltMat n K) : ∀x y,A.val.toBilin' y x=
      (-1 : K)*(RingEquiv.refl K) (A.val.toBilin' x y) := by
    intro x y
    simpa only [RingEquiv.refl_apply,neg_one_mul] using ((toBilin_isAlt A).neg_eq x y).symm
  let f : AltMat n K → BilinearAlternatingOperator B := fun A =>
    ⟨formOperator (RingEquiv.refl K) B hB.1 A.val.toBilin',
      formOperator_selfAdjoint (RingEquiv.refl K) B hB.1 (-1 : K) (neg_ne_zero.mpr one_ne_zero) hs _ (hC A),
      formOperator_alternating (RingEquiv.refl K) B hB.1 (-1 : K) (neg_ne_zero.mpr one_ne_zero) hs _ (hC A)
        (toBilin_isAlt A)⟩
  have hf : Function.Injective f := by
    intro A C h
    have he := formOperator_injective (RingEquiv.refl K) B hB.1 (congrArg (fun T : BilinearAlternatingOperator B => T.val) h)
    apply Subtype.ext
    exact (Matrix.toBilin').injective he
  have hc := Nat.card_le_card_of_injective f hf
  rw [natCard_alt,Nat.card_eq_fintype_card (α := K)] at hc
  exact hc

end Mathproof.Problem18AlternatingCoordinateModel20260930
end

-- Module 445/1686: Mathproof.Meta.Problem18AnchorRankStrata20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Rectangular rank strata for the low-rank anchor cross equation

This is the rank-stratification edge between the exact fixed-rank cross
constraint count and the fixed-subspace anchor estimate.
-/

namespace Mathproof.Problem18AnchorRankStrata20260930

open scoped BigOperators Matrix
open Matrix

variable {K : Type*} [Field K]

/-- A rank-`s` rectangular matrix is determined, after fixing its range, by
its `r` columns in that range. -/
theorem rectangular_rank_card_le_subspaces [Fintype K] (k r s : ℕ) :
    Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} ≤
      Nat.card {W : Submodule K (Fin k → K) // Module.finrank K W = s} *
        Nat.card K ^ (s * r) := by
  classical
  let S := {A : Matrix (Fin k) (Fin r) K // A.rank = s}
  let G := {W : Submodule K (Fin k → K) // Module.finrank K W = s}
  let f : S → G := fun A =>
    ⟨LinearMap.range A.val.mulVecLin, by simpa only [Matrix.rank] using A.property⟩
  have hf (W : G) : Nat.card {A : S // f A = W} ≤ Nat.card K ^ (s * r) := by
    let g : {A : S // f A = W} → (Fin r → W.val) := fun A j =>
      ⟨A.val.val.mulVec (Pi.single j 1), by
        have hj : A.val.val.mulVec (Pi.single j 1) ∈
            LinearMap.range A.val.val.mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        exact (congrArg Subtype.val A.property) ▸ hj⟩
    have hg : Function.Injective g := by
      intro A B h
      apply Subtype.ext
      apply Subtype.ext
      ext i j
      have hj := congrArg (fun u : Fin r → W.val => (u j).val i) h
      simpa only [g, Matrix.mulVec_single_one, Matrix.col_apply] using hj
    calc
      Nat.card {A : S // f A = W} ≤ Nat.card (Fin r → W.val) :=
        Nat.card_le_card_of_injective g hg
      _ = Nat.card W.val ^ r := by rw [Nat.card_fun, Nat.card_fin]
      _ = (Nat.card K ^ s) ^ r := by
        rw [Module.natCard_eq_pow_finrank (K := K), W.property]
      _ = Nat.card K ^ (s * r) := by rw [pow_mul]
  letI : Fintype G := Fintype.ofFinite G
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at he
  simp only [Nat.card_eq_fintype_card] at hf ⊢
  rw [← he]
  calc
    _ ≤ ∑ _W : G, Fintype.card K ^ (s * r) :=
      Finset.sum_le_sum (fun W _ => hf W)
    _ = _ := by simp [G]

/-- Uniform rank-`s` upper bound, including the binary field. -/
theorem rectangular_rank_count_bound [Fintype K] (k r s : ℕ) (hs : s ≤ k) :
    (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^ (s * (k - s) + s * r) := by
  have hsub := Mathproof.Problem18Grassmann20260929.subspace_card_bound
    (K := K) k s hs
  have hcard := rectangular_rank_card_le_subspaces (K := K) k r s
  have hcard' :
      Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} ≤
        Nat.card {W : Submodule K (Fin k → K) // Module.finrank K W = s} *
          Fintype.card K ^ (s * r) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hcardR :
      (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} : ℝ) ≤
        (Nat.card {W : Submodule K (Fin k → K) // Module.finrank K W = s} : ℝ) *
          (Fintype.card K : ℝ) ^ (s * r) := by
    exact_mod_cast hcard'
  calc
    _ ≤ (Nat.card {W : Submodule K (Fin k → K) // Module.finrank K W = s} : ℝ) *
          (Fintype.card K : ℝ) ^ (s * r) := hcardR
    _ ≤ (4 * (Fintype.card K : ℝ) ^ (s * (k - s))) *
          (Fintype.card K : ℝ) ^ (s * r) :=
      mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]

/-- The rank-`s` contribution to the cross-zero probability has the exponent
from the written anchor proof.  The exact conditional factor is `q^(-s*z)`. -/
theorem rank_stratum_cross_weight_bound [Fintype K]
    (k r z s : ℕ) (hsk : s ≤ k) (hsr : s ≤ r) :
    (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} : ℝ) /
          Fintype.card (Matrix (Fin k) (Fin r) K) *
        ((Fintype.card K : ℝ) ^ (s * z))⁻¹ ≤
      4 * ((Fintype.card K : ℝ) ^
        ((k - s) * (r - s) + s * z))⁻¹ := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by positivity
  have hcount := rectangular_rank_count_bound (K := K) k r s hsk
  have hcardNat : Fintype.card (Matrix (Fin k) (Fin r) K) =
      Fintype.card K ^ (k * r) := by
    change Fintype.card (Fin k → Fin r → K) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, Nat.mul_comm r k]
  have hcard : (Fintype.card (Matrix (Fin k) (Fin r) K) : ℝ) = q ^ (k * r) := by
    dsimp only [q]
    exact_mod_cast hcardNat
  rw [hcard]
  have hnonneg : 0 ≤ (q ^ (s * z))⁻¹ := by positivity
  have hdiv :
      (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} : ℝ) /
          q ^ (k * r) ≤
        (4 * q ^ (s * (k - s) + s * r)) / q ^ (k * r) :=
    div_le_div_of_nonneg_right hcount (by positivity)
  calc
    _ ≤ ((4 * q ^ (s * (k - s) + s * r)) / q ^ (k * r)) *
          (q ^ (s * z))⁻¹ := mul_le_mul_of_nonneg_right hdiv hnonneg
    _ = 4 * (q ^ ((k - s) * (r - s) + s * z))⁻¹ := by
      have hexp :
          (s * (k - s) + s * r) + ((k - s) * (r - s) + s * z) =
            k * r + s * z := by
        apply Nat.cast_injective (R := ℤ)
        push_cast [hsk, hsr]
        ring
      rw [div_eq_mul_inv]
      field_simp [ne_of_gt hq]
      rw [← pow_add, hexp, pow_add]

/-- In the large-complement branch, each rank stratum is bounded by the
uniform `q^(-(k*r)/8)` scale. -/
theorem rank_stratum_cross_weight_largeComplement [Fintype K]
    (k r z s n : ℕ) (hsk : s ≤ k) (hsr : s ≤ r)
    (hkn : 2 * k ≤ n) (hrn : 2 * r ≤ n) (hzn : n ≤ 4 * z) :
    (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s} : ℝ) /
          Fintype.card (Matrix (Fin k) (Fin r) K) *
        ((Fintype.card K : ℝ) ^ (s * z))⁻¹ ≤
      4 * ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹ := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by positivity
  have hterm := rank_stratum_cross_weight_bound (K := K) k r z s hsk hsr
  have hcross := Mathproof.Problem18Bounds20260929.crossRank_largeComplement
    (k : ℝ) (r : ℝ) (z : ℝ) (s : ℝ) (n : ℝ)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hsk) (by exact_mod_cast hsr)
    (by exact_mod_cast hkn) (by exact_mod_cast hrn) (by exact_mod_cast hzn)
  let E := (k - s) * (r - s) + s * z
  have hE : (E : ℝ) =
      ((k : ℝ) - s) * ((r : ℝ) - s) + s * z := by
    dsimp only [E]
    push_cast [hsk, hsr]
    rfl
  have hmulR : (k * r : ℝ) ≤ 8 * (E : ℝ) := by
    rw [hE]
    nlinarith
  have hmul : k * r ≤ 8 * E := by exact_mod_cast hmulR
  have hdiv : (k * r) / 8 ≤ E := Nat.div_le_of_le_mul hmul
  have hq1 : (1 : ℝ) ≤ q := by
    have hq2 : (2 : ℝ) ≤ q := by
      dsimp only [q]
      exact_mod_cast Fintype.one_lt_card (α := K)
    linarith
  have hpow : q ^ ((k * r) / 8) ≤ q ^ E :=
    pow_le_pow_right₀ hq1 hdiv
  have hinv : (q ^ E)⁻¹ ≤ (q ^ ((k * r) / 8))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hq _) hpow
  calc
    _ ≤ 4 * (q ^ E)⁻¹ := by simpa only [q, E] using hterm
    _ ≤ 4 * (q ^ ((k * r) / 8))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)

/-- Summing every possible rank gives the complete large-complement
cross-zero contribution. -/
theorem cross_rank_sum_largeComplement [Fintype K]
    (k r z n : ℕ) (hkn : 2 * k ≤ n) (hrn : 2 * r ≤ n)
    (hzn : n ≤ 4 * z) :
    (∑ s : Fin (min k r + 1),
      (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s.val} : ℝ) /
          Fintype.card (Matrix (Fin k) (Fin r) K) *
        ((Fintype.card K : ℝ) ^ (s.val * z))⁻¹) ≤
      4 * (k + 1) * ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹ := by
  have hterm (s : Fin (min k r + 1)) :
      (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s.val} : ℝ) /
            Fintype.card (Matrix (Fin k) (Fin r) K) *
          ((Fintype.card K : ℝ) ^ (s.val * z))⁻¹ ≤
        4 * ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹ := by
    have hsmin : s.val ≤ min k r := by omega
    exact rank_stratum_cross_weight_largeComplement (K := K)
      k r z s.val n (hsmin.trans (min_le_left _ _))
      (hsmin.trans (min_le_right _ _)) hkn hrn hzn
  calc
    _ ≤ ∑ _s : Fin (min k r + 1),
          4 * ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹ :=
      Finset.sum_le_sum fun s _ => hterm s
    _ = (min k r + 1) *
          (4 * ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹) := by simp
    _ ≤ (k + 1) *
          (4 * ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹) := by
      gcongr
      exact_mod_cast min_le_left k r
    _ = _ := by ring

end Mathproof.Problem18AnchorRankStrata20260930
end

-- Module 446/1686: Mathproof.Meta.Problem18AnchorGramRankTail20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual low-rank probability for every nonsingular-column Gram anchor.
This is the low-image-rank contribution in the fixed-field commutation bound. -/
namespace Mathproof.Problem18AnchorGramRankTail20260930
open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18RestrictionRank20260930
open Mathproof.Problem18UnitaryRestrictionRank20260930
open Mathproof.Problem18AnchorRankStrata20260930
open Mathproof.Problem18ProbabilityAssembly20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Sylvester's lower bound, with no positivity assumption on the field. -/
theorem rank_sylvester {n r m : ℕ}
    (A : Matrix (Fin n) (Fin r) K) (B : Matrix (Fin r) (Fin m) K) :
    A.rank + B.rank ≤ (A*B).rank + r := by
  have hi := finrank_comp_add_intersection A.mulVecLin B.mulVecLin
  have hker := A.mulVecLin.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono
    (inf_le_right : LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin ≤
      LinearMap.ker A.mulVecLin)
  rw [← Matrix.mulVecLin_mul] at hi
  change (A*B).rank + _ = B.rank at hi
  change A.rank + _ = _ at hker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
  omega

theorem gram_rank_lower {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) K) (J : Matrix (Fin r) (Fin r) K)
    (hJ : J.det ≠ 0) : 2*X.rank ≤ (X*J*X.transpose).rank+r := by
  have h := rank_sylvester (X*J) X.transpose
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero J X hJ, Matrix.rank_transpose] at h
  omega

theorem hermitian_gram_rank_lower [StarRing K] {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) K) (J : Matrix (Fin r) (Fin r) K)
    (hJ : J.det ≠ 0) : 2*X.rank ≤ (X*J*Xᴴ).rank+r := by
  have h := rank_sylvester (X*J) Xᴴ
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero J X hJ, finite_rank_conjTranspose] at h
  omega

/-- A concrete low-rank stratum has the uniform anchor-tail exponent. -/
theorem low_rank_stratum_probability_le (n r s : ℕ) (hrn : 2*r ≤ n)
    (hs : 4*s < 3*r) :
    (Nat.card {X : Matrix (Fin n) (Fin r) K // X.rank = s} : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4 * ((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  have hsr : s ≤ r := by omega
  have hsn : s ≤ n := by omega
  have hb := rank_stratum_cross_weight_bound (K := K) n r 0 s hsn hsr
  simp only [Nat.mul_zero, pow_zero, inv_one, mul_one, Nat.add_zero] at hb
  have hexp : n*r/8 ≤ (n-s)*(r-s) := by
    have ha : n ≤ 2*(n-s) := by omega
    have hc : r ≤ 4*(r-s) := by omega
    have hm := Nat.mul_le_mul ha hc
    apply Nat.div_le_of_le_mul
    nlinarith
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (Nat.one_le_of_lt Fintype.one_lt_card)
  have hp : (0 : ℝ) < (Fintype.card K : ℝ)^(n*r/8) := by positivity
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact inv_anti₀ hp (pow_le_pow_right₀ hq hexp)

open Classical in
/-- Sum over the actual rectangular rank strata; no rank-law premise. -/
theorem low_rank_probability_le (n r : ℕ) (hrn : 2*r ≤ n) :
    ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      4*X.rank < 3*r)).card : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+1) * ((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  let E : Fin (r+1) → Finset (Matrix (Fin n) (Fin r) K) := fun s =>
    if 4*s.val < 3*r then Finset.univ.filter (fun X => X.rank = s.val) else ∅
  have hsub : (Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      4*X.rank < 3*r)) ⊆ Finset.univ.biUnion E := by
    intro X hX
    have hx := (Finset.mem_filter.mp hX).2
    have hxr : X.rank ≤ r := by simpa using X.rank_le_card_width
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨X.rank, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [E, hx]
  have hcard : ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      4*X.rank < 3*r)).card : ℝ) ≤ (Finset.univ.biUnion E).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hterm (s : Fin (r+1)) : ((E s).card : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
    by_cases hs : 4*s.val < 3*r
    · simpa only [E, if_pos hs, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        low_rank_stratum_probability_le (K := K) n r s.val hrn hs
    · simp only [E, if_neg hs, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  calc
    _ ≤ ((Finset.univ.biUnion E).card : ℝ) /
        Fintype.card (Matrix (Fin n) (Fin r) K) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ ≤ ∑ s : Fin (r+1), ((E s).card : ℝ) /
        Fintype.card (Matrix (Fin n) (Fin r) K) := family_union_probability_le E
    _ ≤ ∑ _s : Fin (r+1), 4*((Fintype.card K : ℝ)^(n*r/8))⁻¹ :=
      Finset.sum_le_sum (fun s _ => hterm s)
    _ = _ := by simp; ring

open Classical in
/-- Uniform low-image-rank tail for every nonsingular bilinear anchor metric. -/
theorem gram_low_rank_probability_le (n r : ℕ) (hrn : 2*r ≤ n)
    (J : Matrix (Fin r) (Fin r) K) (hJ : J.det ≠ 0) :
    ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      2*(X*J*X.transpose).rank < r)).card : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+1) * ((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  apply le_trans _ (low_rank_probability_le (K := K) n r hrn)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show
    Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      2*(X*J*X.transpose).rank < r) ⊆
      Finset.univ.filter (fun X => 4*X.rank < 3*r) from by
    intro X hX
    have h := gram_rank_lower X J hJ
    have hx := (Finset.mem_filter.mp hX).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

open Classical in
/-- The same actual low-image-rank tail for Hermitian anchors. -/
theorem hermitian_gram_low_rank_probability_le [StarRing K]
    (n r : ℕ) (hrn : 2*r ≤ n)
    (J : Matrix (Fin r) (Fin r) K) (hJ : J.det ≠ 0) :
    ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      2*(X*J*Xᴴ).rank < r)).card : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+1) * ((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  apply le_trans _ (low_rank_probability_le (K := K) n r hrn)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show
    Finset.univ.filter (fun X : Matrix (Fin n) (Fin r) K =>
      2*(X*J*Xᴴ).rank < r) ⊆
      Finset.univ.filter (fun X => 4*X.rank < 3*r) from by
    intro X hX
    have h := hermitian_gram_rank_lower X J hJ
    have hx := (Finset.mem_filter.mp hX).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

end Mathproof.Problem18AnchorGramRankTail20260930
end

-- Module 447/1686: Mathproof.Meta.Problem18GramImageUniformity20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual congruence-invariant Gram image laws. Equal-dimensional image fibers
have equal cardinality, even when the anchor metric is degenerate. -/
namespace Mathproof.Problem18GramImageUniformity20260930
open Matrix
variable {K : Type*} [Field K] [Fintype K]

/-- Every pair of subspaces of equal dimension is carried by an ambient automorphism. -/
theorem exists_equiv_map_eq {n : ℕ} (W W' : Submodule K (Fin n → K))
    (h : Module.finrank K W = Module.finrank K W') :
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), W.map g.toLinearMap = W' := by
  classical
  let f : W ≃ₗ[K] W' := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h).some
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change g x ∈ W'
    rw [← hg ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).property
  · intro hy
    obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
    refine ⟨x, x.property, ?_⟩
    change g x = y
    rw [← hg x]
    exact congrArg Subtype.val hx

/-- Right multiplication by a matrix with a right inverse preserves the column space. -/
theorem range_mul_right_inverse {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) K) (R S : Matrix (Fin m) (Fin m) K)
    (hRS : R*S=1) : LinearMap.range (M*R).mulVecLin = LinearMap.range M.mulVecLin := by
  have htop : LinearMap.range R.mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨S *ᵥ x, ?_⟩
    change R *ᵥ (S *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ htop]

noncomputable def leftMulEquiv {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hAB : A*B=1) (hBA : B*A=1) :
    Matrix (Fin n) (Fin r) K ≃ Matrix (Fin n) (Fin r) K where
  toFun X := A*X
  invFun X := B*X
  left_inv X := by dsimp; rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  right_inv X := by dsimp; rw [← Matrix.mul_assoc, hAB, Matrix.one_mul]

theorem gram_image_congruence {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hBA : B*A=1)
    (X : Matrix (Fin n) (Fin r) K) (J : Matrix (Fin r) (Fin r) K) :
    LinearMap.range ((A*X)*J*(A*X).transpose).mulVecLin =
      (LinearMap.range (X*J*X.transpose).mulVecLin).map A.mulVecLin := by
  have hAT : A.transpose*B.transpose=1 := by
    rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  have heq : (A*X)*J*(A*X).transpose =
      (A*(X*J*X.transpose))*A.transpose := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq, range_mul_right_inverse _ _ _ hAT,
    Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem hermitian_gram_image_congruence [StarRing K] {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hBA : B*A=1)
    (X : Matrix (Fin n) (Fin r) K) (J : Matrix (Fin r) (Fin r) K) :
    LinearMap.range ((A*X)*J*(A*X)ᴴ).mulVecLin =
      (LinearMap.range (X*J*Xᴴ).mulVecLin).map A.mulVecLin := by
  have hAT : Aᴴ*Bᴴ=1 := by
    rw [← Matrix.conjTranspose_mul, hBA, Matrix.conjTranspose_one]
  have heq : (A*X)*J*(A*X)ᴴ = (A*(X*J*Xᴴ))*Aᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq, range_mul_right_inverse _ _ _ hAT,
    Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- Equivariance under all ambient automorphisms makes actual image fibers equicardinal. -/
theorem equivariant_fiber_card_eq {n : ℕ} {Ω : Type*}
    (f : Ω → Submodule K (Fin n → K))
    (hact : ∀ g : (Fin n → K) ≃ₗ[K] (Fin n → K),
      ∃ e : Ω ≃ Ω, ∀ x, f (e x) = (f x).map g.toLinearMap)
    (W W' : Submodule K (Fin n → K))
    (h : Module.finrank K W = Module.finrank K W') :
    Nat.card {x : Ω // f x = W} = Nat.card {x : Ω // f x = W'} := by
  obtain ⟨g, hg⟩ := exists_equiv_map_eq W W' h
  obtain ⟨e, he⟩ := hact g
  apply Nat.card_congr (Equiv.subtypeEquiv e _)
  intro x
  rw [he, ← hg]
  exact (Submodule.map_injective_of_injective g.injective).eq_iff.symm

private theorem equiv_matrices {n : ℕ} (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    LinearMap.toMatrix' g.toLinearMap * LinearMap.toMatrix' g.symm.toLinearMap = 1 ∧
    LinearMap.toMatrix' g.symm.toLinearMap * LinearMap.toMatrix' g.toLinearMap = 1 := by
  constructor <;> rw [← LinearMap.toMatrix'_comp]
  · simp
  · simp

/-- Ordinary bilinear Gram matrices have uniform image conditional on image dimension. -/
theorem gram_image_fiber_card_eq {n r : ℕ}
    (J : Matrix (Fin r) (Fin r) K)
    (W W' : Submodule K (Fin n → K))
    (h : Module.finrank K W = Module.finrank K W') :
    Nat.card {X : Matrix (Fin n) (Fin r) K //
      LinearMap.range (X*J*X.transpose).mulVecLin = W} =
    Nat.card {X : Matrix (Fin n) (Fin r) K //
      LinearMap.range (X*J*X.transpose).mulVecLin = W'} := by
  apply equivariant_fiber_card_eq _ _ W W' h
  intro g
  obtain ⟨hAB, hBA⟩ := equiv_matrices g
  refine ⟨leftMulEquiv _ _ hAB hBA, ?_⟩
  intro X
  have he := gram_image_congruence _ _ hBA X J
  have hlin : (LinearMap.toMatrix' g.toLinearMap).mulVecLin = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec _ x
  rw [hlin] at he
  exact he

/-- The same exact image uniformity for Hermitian Gram matrices. -/
theorem hermitian_gram_image_fiber_card_eq [StarRing K] {n r : ℕ}
    (J : Matrix (Fin r) (Fin r) K)
    (W W' : Submodule K (Fin n → K))
    (h : Module.finrank K W = Module.finrank K W') :
    Nat.card {X : Matrix (Fin n) (Fin r) K //
      LinearMap.range (X*J*Xᴴ).mulVecLin = W} =
    Nat.card {X : Matrix (Fin n) (Fin r) K //
      LinearMap.range (X*J*Xᴴ).mulVecLin = W'} := by
  apply equivariant_fiber_card_eq _ _ W W' h
  intro g
  obtain ⟨hAB, hBA⟩ := equiv_matrices g
  refine ⟨leftMulEquiv _ _ hAB hBA, ?_⟩
  intro X
  have he := hermitian_gram_image_congruence _ _ hBA X J
  have hlin : (LinearMap.toMatrix' g.toLinearMap).mulVecLin = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec _ x
  rw [hlin] at he
  exact he

end Mathproof.Problem18GramImageUniformity20260930
end

-- Module 448/1686: Mathproof.Meta.Problem18UniformFiberProbability20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact finite-law conditioning on a stratum with equal image fibers. -/
namespace Mathproof.Problem18UniformFiberProbability20260930
open scoped BigOperators Matrix
set_option maxHeartbeats 800000
open Mathproof.Problem18GramImageUniformity20260930

noncomputable def preimageFibersEquiv {Ω S : Type*} (f : Ω → S) (p : S → Prop) :
    {x : Ω // p (f x)} ≃ ((y : {y : S // p y}) × {x : Ω // f x = y.val}) where
  toFun x := ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun z := ⟨z.2.val, by rw [z.2.property]; exact z.1.property⟩
  left_inv x := rfl
  right_inv z := by rcases z with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; dsimp at hx; subst y; rfl

open Classical in
theorem preimage_card_eq_sum {Ω S : Type*} [Finite Ω] [Fintype S]
    (f : Ω → S) (p : S → Prop) :
    Nat.card {x : Ω // p (f x)} = ∑ y : {y : S // p y}, Nat.card {x : Ω // f x = y.val} := by
  rw [Nat.card_congr (preimageFibersEquiv f p), Nat.card_sigma]

open Classical in
theorem preimage_card_of_constant_fibers {Ω S : Type*} [Finite Ω] [Fintype S]
    (f : Ω → S) (p : S → Prop) (c : ℕ)
    (hc : ∀ y, p y → Nat.card {x : Ω // f x=y} = c) :
    Nat.card {x : Ω // p (f x)} = c*Nat.card {y : S // p y} := by
  rw [preimage_card_eq_sum]
  simp_rw [hc _ (Subtype.property _)]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Exact stratum-event factorization, including empty strata. -/
theorem stratum_event_card_factor {Ω S : Type*} [Finite Ω] [Fintype S]
    (f : Ω → S) (p q : S → Prop)
    (hf : ∀ y z, p y → p z →
      Nat.card {x : Ω // f x=y} = Nat.card {x : Ω // f x=z}) :
    (Nat.card {x : Ω // p (f x) ∧ q (f x)} : ℝ) =
      (Nat.card {x : Ω // p (f x)} : ℝ) *
        ((Nat.card {y : S // p y ∧ q y} : ℝ) / Nat.card {y : S // p y}) := by
  classical
  by_cases hp : Nonempty {y : S // p y}
  · let y₀ := hp.some
    let c := Nat.card {x : Ω // f x=y₀.val}
    have hc (y : S) (hy : p y) : Nat.card {x : Ω // f x=y}=c :=
      hf y y₀.val hy y₀.property
    have h1 := preimage_card_of_constant_fibers f p c hc
    have h2 := preimage_card_of_constant_fibers f (fun y => p y ∧ q y) c
      (fun y hy => hc y hy.1)
    have hpos : (0 : ℝ)<Nat.card {y : S // p y} := by
      letI := hp
      exact_mod_cast Nat.card_pos
    rw [h1,h2]
    push_cast
    field_simp
  · have hempty (y : S) : ¬p y := fun hy => hp ⟨⟨y,hy⟩⟩
    simp only [hempty, false_and]
    simp

variable {K : Type*} [Field K] [Fintype K]

end Mathproof.Problem18UniformFiberProbability20260930
end

-- Module 449/1686: Mathproof.Meta.Problem18ExtensionSubspaceFraction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Counts of actual extension-stable subspaces, with a field-uniform ratio. -/
namespace Mathproof.Problem18ExtensionSubspaceFraction20260930
open scoped BigOperators
open Mathproof.Problem18Grassmann20260929
open Mathproof.Problem18SubspaceCountNarrow20260929
open Mathproof.Problem18RankDensity20260929
variable {K : Type*} [Field K] [Fintype K]

noncomputable def grassmannEquiv {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (s : ℕ) :
    {U : Submodule K V // Module.finrank K U = s} ≃
      {U : Submodule K W // Module.finrank K U = s} :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap e).toEquiv
    (fun U => by change _ ↔ Module.finrank K (U.map e.toLinearMap) = s
                 rw [e.finrank_map_eq])

/-- Matching lower bound for every finite Grassmannian. -/
theorem subspace_card_lower (n s : ℕ) (hs : s ≤ n) :
    (1/4 : ℝ)*(Fintype.card K : ℝ)^(s*(n-s)) ≤
      Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = s} := by
  classical
  let S := {W : Submodule K (Fin n → K) // Module.finrank K W = s}
  let B := {M : Matrix (Fin s) (Fin s) K // M.rank = s}
  let R := {M : Matrix (Fin s) (Fin n) K // M.rank = s}
  have he : Nat.card S * Nat.card B = Nat.card R := by
    dsimp only [S, B, R]
    rw [fullRowRank_card (Nat.le_refl s), fullRowRank_card hs]
    exact subspace_card_mul_bases hs
  have htotal (a b : ℕ) : Nat.card (Matrix (Fin a) (Fin b) K) =
      Fintype.card K^(a*b) := by
    simp [Matrix, Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm]
  have hb : Nat.card B ≤ Fintype.card K^(s*s) := by
    rw [← htotal s s]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hr : (1/4 : ℝ)*(Fintype.card K : ℝ)^(s*n) ≤ Nat.card R := by
    have h := fullRowRank_density_ge_quarter (K := K) (d := s) (n := n) hs
    rw [htotal s n, Nat.cast_pow] at h
    exact (le_div_iff₀ (by positivity)).mp h
  have her : (Nat.card S : ℝ)*Nat.card B = (Nat.card R : ℝ) := by exact_mod_cast he
  have hbr : (Nat.card B : ℝ) ≤ (Fintype.card K : ℝ)^(s*s) := by exact_mod_cast hb
  have hh : (1/4 : ℝ)*(Fintype.card K : ℝ)^(s*n) ≤
      (Nat.card S : ℝ)*(Fintype.card K : ℝ)^(s*s) :=
    hr.trans (her.symm.le.trans (mul_le_mul_of_nonneg_left hbr (by positivity)))
  have heq : s*n=s*(n-s)+s*s := by rw [← Nat.mul_add, Nat.sub_add_cancel hs]
  rw [heq, pow_add, ← mul_assoc] at hh
  exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ)<(Fintype.card K : ℝ)^(s*s))).mp hh

theorem subspace_card_bounds {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : ℕ) (hs : s ≤ Module.finrank K V) :
    (1/4 : ℝ)*(Fintype.card K : ℝ)^(s*(Module.finrank K V-s)) ≤
      Nat.card {W : Submodule K V // Module.finrank K W = s} ∧
    (Nat.card {W : Submodule K V // Module.finrank K W = s} : ℝ) ≤
      4*(Fintype.card K : ℝ)^(s*(Module.finrank K V-s)) := by
  have he := Nat.card_congr (grassmannEquiv (Module.finBasis K V).equivFun s)
  rw [he]
  exact ⟨subspace_card_lower _ s hs, subspace_card_bound _ s hs⟩

variable {E V : Type*} [Field E] [Algebra K E] [Fintype E]
  [FiniteDimensional K E] [AddCommGroup V] [Module K V] [Module E V]
  [IsScalarTower K E V] [FiniteDimensional E V] [FiniteDimensional K V]

/-- Extension stability of an actual base-field subspace. -/
def ExtensionStable (W : Submodule K V) : Prop := ∀ a : E, ∀ x ∈ W, a • x ∈ W

noncomputable def extendStable (W : Submodule K V) (h : ExtensionStable (E := E) W) :
    Submodule E V where
  carrier := W
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem
  smul_mem' := h

/-- Stable dimensions are extension degrees times extension dimensions. -/
theorem stable_finrank (W : Submodule K V) (h : ExtensionStable (E := E) W) :
    Module.finrank K W = Module.finrank K E * Module.finrank E (extendStable W h) := by
  have ht := Module.finrank_mul_finrank K E (extendStable W h)
  exact ht.symm

noncomputable def stableGrassmannEquiv (t : ℕ) :
    {W : Submodule K V // ExtensionStable (E := E) W ∧
      Module.finrank K W = Module.finrank K E*t} ≃
    {U : Submodule E V // Module.finrank E U = t} where
  toFun W := ⟨extendStable W.val W.property.1, by
    have h := stable_finrank W.val W.property.1
    exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := E))
      (h.symm.trans W.property.2)⟩
  invFun U := ⟨U.val.restrictScalars K, ⟨fun a x hx => U.val.smul_mem a hx, by
    have ht := Module.finrank_mul_finrank K E U.val
    rw [U.property] at ht
    exact ht.symm⟩⟩
  left_inv W := by apply Subtype.ext; ext x; rfl
  right_inv U := by apply Subtype.ext; ext x; rfl

/-- Actual stable-subspace fraction, before any probabilistic application. -/
theorem stable_subspace_fraction_le (t : ℕ) (ht : t ≤ Module.finrank E V) :
    (Nat.card {W : Submodule K V // ExtensionStable (E := E) W ∧
      Module.finrank K W = Module.finrank K E*t} : ℝ) /
      Nat.card {W : Submodule K V // Module.finrank K W = Module.finrank K E*t} ≤
    16 * ((Fintype.card K : ℝ)^
      (Module.finrank K E*(Module.finrank K E-1)*t*(Module.finrank E V-t)))⁻¹ := by
  let e := Module.finrank K E
  let d := Module.finrank E V
  let q : ℝ := Fintype.card K
  have he : 1 ≤ e := Module.finrank_pos (R := K) (M := E)
  have hn : Module.finrank K V = e*d := (Module.finrank_mul_finrank K E V).symm
  have hs : e*t ≤ Module.finrank K V := by rw [hn]; exact Nat.mul_le_mul_left e ht
  have hlow := (subspace_card_bounds (K := K) (V := V) (e*t) hs).1
  have hup := (subspace_card_bounds (K := E) (V := V) t ht).2
  rw [← Nat.card_congr (stableGrassmannEquiv (K := K) (E := E) (V := V) t)] at hup
  have hQ : (Fintype.card E : ℝ)=q^e := by
    dsimp [q, e]
    exact_mod_cast Module.card_eq_pow_finrank (K := K) (V := E)
  rw [hQ, ← pow_mul] at hup
  rw [hn, ← Nat.mul_sub_left_distrib] at hlow
  have hq : 0 < q := by dsimp [q]; positivity
  have hden : (0 : ℝ) < Nat.card {W : Submodule K V // Module.finrank K W = e*t} :=
    lt_of_lt_of_le (by positivity) hlow
  calc
    _ ≤ (4*q^(e*(t*(d-t)))) / ((1/4 : ℝ)*q^((e*t)*(e*(d-t)))) :=
      div_le_div₀ (by positivity) hup (by positivity) hlow
    _ = _ := by
      have hexp : (e*t)*(e*(d-t)) = e*(t*(d-t)) + e*(e-1)*t*(d-t) := by
        have hsub : e-1+1=e := Nat.sub_add_cancel he
        calc
          _ = e*e*t*(d-t) := by ring
          _ = e*((e-1)+1)*t*(d-t) := by rw [hsub]
          _ = _ := by ring
      rw [hexp, pow_add]
      field_simp
      ring

end Mathproof.Problem18ExtensionSubspaceFraction20260930
end

