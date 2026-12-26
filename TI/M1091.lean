/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1001
public import TI.M1032

@[expose] public section
set_option linter.all false

-- Module 1050/1686: Mathproof.Meta.Problem18P36LargeSecondLane20261004
section
/-!
# P36 large route: the raw-second covariant lane

Execution of the literal `secondCovariantLane` from the post-gather state:
adjoint exponent, buffer registers, powered copy, direct generator-major
family loop, P33 ABI and dense generation.  The final register holds the
coordinate rank check of the raw-second family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeSecondLane20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36PosEval20261004

/-! ## Stage 1: adjoint exponent -/

def adjointExp (u : Bool) (q : Nat) : Nat := if u then q else 1

theorem adjoint_run {W : Nat} (σ : Env) (u : Bool) (q : Nat)
    (hu : σ.vars "u" = u.toNat) (hqr : σ.vars "q" = q) (hq : q < W) (h1 : 1 < W) :
    Run W installAdjointExponent σ (σ.setVar canonical.exp (adjointExp u q)) 20 := by
  have hub : σ.vars "u" < W := by rw [hu]; cases u <;> simp <;> omega
  have e := evalB_condEq (evalB_var (σ:=σ) (x:="u") hub) (evalB_lit h1)
  cases u with
  | false =>
      have hc : (Cond.eq (.var "u") (.lit 1)).evalB W σ = some false := by
        rw [e, hu]; rfl
      have hr := Run.ite_false (c:=.assign canonical.exp (.var "q")) hc
        (Run.assign (x:=canonical.exp) (σ:=σ) (evalB_lit h1))
      exact hr.mono (by simp [Cond.size, Expr.size])
  | true =>
      have hc : (Cond.eq (.var "u") (.lit 1)).evalB W σ = some true := by
        rw [e, hu]; rfl
      have eq : (Expr.var "q").evalB W σ = some q := by
        rw [← hqr]; exact evalB_var (by rw [hqr]; exact hq)
      have hr := Run.ite_true (d:=.assign canonical.exp (.lit 1)) hc
        (Run.assign (x:=canonical.exp) (σ:=σ) eq)
      exact hr.mono (by simp [Cond.size, Expr.size])

/-! ## Stage 2: buffer registers -/

def bufferBindings : List (String × Expr) :=
  [(Problem18P36LargeCovariantController20261003.sourceBase, sortedBase),
   (Problem18P36LargeCovariantController20261003.poweredBase,
     Mathproof.Problem18P36RoutedAssembly20261003.poweredBase),
   (Problem18P36LargeCovariantController20261003.transposedBase,
     Mathproof.Problem18P36RoutedAssembly20261003.transposedBase),
   (Problem18P36LargeCovariantController20261003.familyBase,
     physicalSlot secondFamilySlot),
   (Problem18P36LargeCovariantController20261003.scratchBase,
     physicalSlot secondRightSlot)]

theorem configureSecondBuffers_eq :
    configureSecondBuffers =
      Mathproof.Problem18IMPAssignments20261002.program bufferBindings := rfl

/-- Header facts that pin every layout expression to its numeric mirror. -/
structure Header (σ : Env) (e a b c : Nat) : Prop where
  e_reg : σ.vars canonical.e = e
  e_pos : 0 < e
  pos : 0 < σ.vars "a" ∧ 0 < σ.vars "b" ∧ 0 < σ.vars "c"
  sum : σ.vars "a" + σ.vars "b" + σ.vars "c" = a+b+c
  prod : σ.vars "a" * σ.vars "b" * σ.vars "c" = a*b*c

theorem Header.setVar {σ : Env} {e a b c : Nat} (h : Header σ e a b c) (x : String) (v : Nat)
    (hx : x ∉ ["a","b","c",canonical.e]) : Header (σ.setVar x v) e a b c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨ha,hb,hc,he⟩ := hx
  have hne : ∀ y, y ∈ ["a","b","c",canonical.e] → (σ.setVar x v).vars y = σ.vars y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [Env.setVar, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm he]
  have e1 := hne "a" (by simp); have e2 := hne "b" (by simp)
  have e3 := hne "c" (by simp); have e4 := hne canonical.e (by simp)
  exact ⟨by rw [e4]; exact h.e_reg, h.e_pos, by rw [e1,e2,e3]; exact h.pos,
    by rw [e1,e2,e3]; exact h.sum, by rw [e1,e2,e3]; exact h.prod⟩

theorem nom_dimSum {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ dimSum = dimSumN a b c := by
  simp only [nom, dimSum, dimSumN]; exact h.sum

theorem nom_tensorSlots {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ tensorSlots = tensorN a b c := by
  simp only [nom, tensorSlots, tensorN]; exact h.prod

theorem nom_physicalSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) (s : Expr) :
    nom σ (physicalSlot s) = physN e (nom σ s) := by
  simp only [nom, physicalSlot, physN, h.e_reg]

theorem nom_sortedSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ sortedSlot = sortedN a b c := by
  simp only [nom, sortedSlot, algebraPrefix, candidateEnd, capFlat, capGen, sortedN,
    prefixN, candEndN, capFlatN, capGenN]
  rw [nom_dimSum h]

theorem nom_poweredSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ poweredSlot = poweredN a b c := by
  simp only [poweredSlot]; simp only [nom]; rw [nom_sortedSlot h, nom_tensorSlots h]; rfl

theorem nom_transposedSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ transposedSlot = transposedN a b c := by
  simp only [transposedSlot]; simp only [nom]; rw [nom_poweredSlot h, nom_tensorSlots h]; rfl

theorem nom_secondFamilySlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ secondFamilySlot = secondFamilyN a b c := by
  simp only [secondFamilySlot]; simp only [nom]
  rw [nom_transposedSlot h, nom_tensorSlots h]; rfl

theorem nom_secondRightSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ secondRightSlot = secondRightN a b c := by
  simp only [secondRightSlot]; simp only [nom]
  rw [nom_secondFamilySlot h]
  simp only [capGen, capFlat, nom]; rw [nom_dimSum h]; rfl

theorem pos_dimSum {σ : Env} {e a b c : Nat} (h : Header σ e a b c) : Pos σ dimSum := by
  simp only [Pos, dimSum]; exact ⟨⟨h.pos.1, h.pos.2.1⟩, h.pos.2.2⟩

theorem pos_tensorSlots {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ tensorSlots := by
  simp only [Pos, tensorSlots]; exact ⟨⟨h.pos.1, h.pos.2.1⟩, h.pos.2.2⟩

theorem pos_sortedSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ sortedSlot := by
  have hd := pos_dimSum h
  simp only [Pos, sortedSlot, algebraPrefix, candidateEnd, capFlat, capGen]
  exact ⟨⟨⟨⟨by omega, ⟨hd,hd⟩⟩, ⟨⟨hd,hd⟩,⟨hd,hd⟩⟩⟩, ⟨⟨⟨hd,hd⟩, ⟨⟨hd,hd⟩, by omega⟩⟩, ⟨hd,hd⟩⟩⟩,
    ⟨⟨⟨by omega, ⟨hd,hd⟩⟩, ⟨⟨hd,hd⟩,⟨hd,hd⟩⟩⟩, ⟨⟨⟨hd,hd⟩, ⟨⟨hd,hd⟩, by omega⟩⟩, ⟨hd,hd⟩⟩⟩⟩

theorem pos_physicalSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) {s : Expr}
    (hs : Pos σ s) : Pos σ (physicalSlot s) := by
  have he : 1 ≤ σ.vars canonical.e := by rw [h.e_reg]; exact h.e_pos
  simp only [Pos, physicalSlot]; exact ⟨⟨he, le_refl 1⟩, hs, he⟩

theorem pos_poweredSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ poweredSlot := ⟨pos_sortedSlot h, pos_tensorSlots h⟩
theorem pos_transposedSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ transposedSlot := ⟨pos_poweredSlot h, pos_tensorSlots h⟩
theorem pos_secondFamilySlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ secondFamilySlot := ⟨pos_transposedSlot h, pos_tensorSlots h⟩
theorem pos_secondRightSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ secondRightSlot := by
  have hd := pos_dimSum h
  exact ⟨pos_secondFamilySlot h, ⟨⟨hd,hd⟩,⟨hd,hd⟩⟩⟩

theorem physN_mono {e x y : Nat} (h : x ≤ y) : physN e x ≤ physN e y := by
  unfold physN
  have := Nat.mul_le_mul_right e h
  omega

theorem slots_chain (a b c : Nat) :
    sortedN a b c ≤ poweredN a b c ∧ poweredN a b c ≤ transposedN a b c ∧
    transposedN a b c ≤ secondFamilyN a b c ∧ secondFamilyN a b c ≤ secondRightN a b c := by
  simp only [poweredN, transposedN, secondFamilyN, secondRightN]
  omega

theorem bufferBindings_independent :
    Mathproof.Problem18IMPAssignments20261002.Independent bufferBindings := by
  simp [Mathproof.Problem18IMPAssignments20261002.Independent, bufferBindings,
    Problem18ClaudeIMPSlots20261001.NoVar, sortedBase, physicalSlot, sortedSlot,
    Mathproof.Problem18P36RoutedAssembly20261003.poweredBase,
    Mathproof.Problem18P36RoutedAssembly20261003.transposedBase,
    poweredSlot, transposedSlot, secondFamilySlot, secondRightSlot, tensorSlots,
    algebraPrefix, candidateEnd, capFlat, capGen, dimSum, canonical,
    Problem18P36LargeCovariantController20261003.sourceBase,
    Problem18P36LargeCovariantController20261003.poweredBase,
    Problem18P36LargeCovariantController20261003.transposedBase,
    Problem18P36LargeCovariantController20261003.familyBase,
    Problem18P36LargeCovariantController20261003.scratchBase]

/-- State after the buffer installer. -/
noncomputable def buffered (σ : Env) : Env :=
  Mathproof.Problem18IMPAssignments20261002.applyValues bufferBindings (nom σ) σ

theorem buffered_vars (σ : Env) :
    (buffered σ).vars Problem18P36LargeCovariantController20261003.sourceBase =
        nom σ sortedBase ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.poweredBase =
        nom σ Mathproof.Problem18P36RoutedAssembly20261003.poweredBase ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.transposedBase =
        nom σ Mathproof.Problem18P36RoutedAssembly20261003.transposedBase ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.familyBase =
        nom σ (physicalSlot secondFamilySlot) ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.scratchBase =
        nom σ (physicalSlot secondRightSlot) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [buffered, bufferBindings, Env.setVar,
      Problem18P36LargeCovariantController20261003.sourceBase,
      Problem18P36LargeCovariantController20261003.poweredBase,
      Problem18P36LargeCovariantController20261003.transposedBase,
      Problem18P36LargeCovariantController20261003.familyBase,
      Problem18P36LargeCovariantController20261003.scratchBase]

theorem buffers_run {W e a b c : Nat} (σ : Env) (h : Header σ e a b c)
    (hW : physN e (secondRightN a b c) < W) :
    Run W configureSecondBuffers σ (buffered σ)
        (Mathproof.Problem18IMPAssignments20261002.cost bufferBindings) ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.sourceBase =
        physN e (sortedN a b c) ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.poweredBase =
        physN e (poweredN a b c) ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.transposedBase =
        physN e (transposedN a b c) ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.familyBase =
        physN e (secondFamilyN a b c) ∧
      (buffered σ).vars Problem18P36LargeCovariantController20261003.scratchBase =
        physN e (secondRightN a b c) ∧
      (∀ x, x ∉ bufferBindings.map Prod.fst → (buffered σ).vars x = σ.vars x) ∧
      (buffered σ).arrs = σ.arrs ∧ (buffered σ).inp = σ.inp ∧ (buffered σ).out = σ.out := by
  obtain ⟨c1,c2,c3,c4⟩ := slots_chain a b c
  have vS : nom σ sortedBase = physN e (sortedN a b c) := by
    rw [sortedBase, nom_physicalSlot h, nom_sortedSlot h]
  have vP : nom σ Mathproof.Problem18P36RoutedAssembly20261003.poweredBase =
      physN e (poweredN a b c) := by
    rw [Mathproof.Problem18P36RoutedAssembly20261003.poweredBase, nom_physicalSlot h,
      nom_poweredSlot h]
  have vT : nom σ Mathproof.Problem18P36RoutedAssembly20261003.transposedBase =
      physN e (transposedN a b c) := by
    rw [Mathproof.Problem18P36RoutedAssembly20261003.transposedBase, nom_physicalSlot h,
      nom_transposedSlot h]
  have vF : nom σ (physicalSlot secondFamilySlot) = physN e (secondFamilyN a b c) := by
    rw [nom_physicalSlot h, nom_secondFamilySlot h]
  have vR : nom σ (physicalSlot secondRightSlot) = physN e (secondRightN a b c) := by
    rw [nom_physicalSlot h, nom_secondRightSlot h]
  have hrun : Run W configureSecondBuffers σ (buffered σ)
      (Mathproof.Problem18IMPAssignments20261002.cost bufferBindings) := by
    rw [configureSecondBuffers_eq]
    apply Mathproof.Problem18IMPAssignments20261002.run_assignments _ _ σ _
      bufferBindings_independent
    intro p hp
    simp only [bufferBindings, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact evalB_pos σ _ (pos_physicalSlot h (pos_sortedSlot h))
        (by rw [vS]; exact lt_of_le_of_lt (physN_mono (by omega)) hW)
    · exact evalB_pos σ _ (pos_physicalSlot h (pos_poweredSlot h))
        (by rw [vP]; exact lt_of_le_of_lt (physN_mono (by omega)) hW)
    · exact evalB_pos σ _ (pos_physicalSlot h (pos_transposedSlot h))
        (by rw [vT]; exact lt_of_le_of_lt (physN_mono (by omega)) hW)
    · exact evalB_pos σ _ (pos_physicalSlot h (pos_secondFamilySlot h))
        (by rw [vF]; exact lt_of_le_of_lt (physN_mono (by omega)) hW)
    · exact evalB_pos σ _ (pos_physicalSlot h (pos_secondRightSlot h))
        (by rw [vR]; exact hW)
  obtain ⟨b1,b2,b3,b4,b5⟩ := buffered_vars σ
  refine ⟨hrun, b1.trans vS, b2.trans vP, b3.trans vT, b4.trans vF, b5.trans vR, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx
  · exact Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  · exact Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _
  · exact Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _

/-! ## Stage 3: powered copy -/

/-- `ValidMemory` depends only on the three field registers and the arrays. -/
theorem validMemory_congr {K : Type} [Field K] (F : FieldPresentation K) {B : Nat}
    {σ τ : Env} (h : ValidMemory F B σ)
    (he : τ.vars canonical.e = σ.vars canonical.e)
    (hp : τ.vars canonical.p = σ.vars canonical.p)
    (hm : τ.vars canonical.modBase = σ.vars canonical.modBase)
    (ha : τ.arrs = σ.arrs) : ValidMemory F B τ := by
  refine ⟨?_,?_,h.arithmetic_word,h.inverse_word,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; exact h.degree
  · rw [hp]; exact h.prime
  · rw [ha]; exact h.memory_word
  · rw [ha]; exact h.scratch_word
  · rw [ha]; exact h.scratch_fit
  · rw [ha, hm]; exact h.modulus_fit
  · intro i
    have := h.modulus_value i
    simpa [Problem18IMPFieldMultiplication20261001.sourceCoeff, ha, hm] using this
  · rw [ha]; exact h.coefficients

theorem physN_add (e s t : Nat) : physN e s + e*t = physN e (s+t) := by
  unfold physN; ring

/-- Header facts of the post-gather state. -/
theorem PostGather.header {K : Type} [Field K] [Fintype K] {F : FieldPresentation K}
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}
    (h : PostGather F W Sn a b c u q A σ) : Header σ F.e a b c :=
  ⟨h.valid.degree, F.degree_pos, h.hdr_pos, h.hdr_sum, h.hdr_prod⟩

/-- Every layout slot lies inside the native bank. -/
theorem PostGather.phys_le {K : Type} [Field K] [Fintype K] {F : FieldPresentation K}
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}
    (h : PostGather F W Sn a b c u q A σ) {s : Nat} (hs : s ≤ Sn) :
    physN F.e s ≤ (σ.arrs canonical.mem).length := by
  rw [h.length]; exact physN_mono hs

theorem secondRight_le_layoutEnd (a b c : Nat) :
    secondRightN a b c + capFlatN a b c + capFlatN a b c + 3 ≤ layoutEndN a b c := by
  simp only [layoutEndN, firstAlgScratchN, firstOutputN, firstRightN, firstFamilyN,
    firstScratchN, firstOneN, firstProductWorkN, firstPowerN, firstGramN, secondRightN,
    secondFamilyN]
  omega

/-- The state entering the power map. -/
noncomputable def poweredStart (σ : Env) (u : Bool) (q : Nat) : Env :=
  buffered (σ.setVar canonical.exp (adjointExp u q))

/-- Facts about the state entering the power map. -/
theorem poweredStart_facts {K : Type} [Field K] [Fintype K] {F : FieldPresentation K}
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}
    (h : PostGather F W Sn a b c u q A σ) :
    let ps := poweredStart σ u q
    Run W installAdjointExponent σ (σ.setVar canonical.exp (adjointExp u q)) 20 ∧
      Run W configureSecondBuffers (σ.setVar canonical.exp (adjointExp u q)) ps
        (Mathproof.Problem18IMPAssignments20261002.cost bufferBindings) ∧
      Header ps F.e a b c ∧
      ValidMemory F W ps ∧ ps.arrs = σ.arrs ∧ ps.inp = σ.inp ∧ ps.out = σ.out ∧
      ps.vars Problem18P36LargeCovariantController20261003.sourceBase =
        physN F.e (sortedN a b c) ∧
      ps.vars Problem18P36LargeCovariantController20261003.poweredBase =
        physN F.e (poweredN a b c) ∧
      ps.vars Problem18P36LargeCovariantController20261003.transposedBase =
        physN F.e (transposedN a b c) ∧
      ps.vars Problem18P36LargeCovariantController20261003.familyBase =
        physN F.e (secondFamilyN a b c) ∧
      ps.vars Problem18P36LargeCovariantController20261003.scratchBase =
        physN F.e (secondRightN a b c) ∧
      ps.vars canonical.exp = adjointExp u q ∧
      ps.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
      ps.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
      ps.vars Problem18P36LargeCovariantController20261003.dimC = c ∧
      ps.vars canonical.modBase = 0 := by
  intro ps
  have hH := PostGather.header h
  have h1W : 1 < W := by
    have := h.valid.arithmetic_word
    have hp := F.prime.two_le
    nlinarith
  let σ1 := σ.setVar canonical.exp (adjointExp u q)
  have hH1 : Header σ1 F.e a b c := hH.setVar _ _ (by simp [canonical])
  have hlen : physN F.e (secondRightN a b c) < W := by
    have hle := PostGather.phys_le h (s := secondRightN a b c)
      (by have := secondRight_le_layoutEnd a b c; have := h.fit; omega)
    exact lt_of_le_of_lt hle h.valid.memory_word
  obtain ⟨hbuf,vS,vP,vT,vF,vR,hfr,harr,hin,hout⟩ := buffers_run (W:=W) σ1 hH1 hlen
  have hadj := adjoint_run (W:=W) σ u q h.u_reg h.q_reg h.q_word h1W
  have nb : ∀ x, x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp,
      "a", "b", "c", Problem18P36LargeCovariantController20261003.dimA,
      Problem18P36LargeCovariantController20261003.dimB,
      Problem18P36LargeCovariantController20261003.dimC] →
      x ∉ bufferBindings.map Prod.fst := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [bufferBindings, canonical,
        Problem18P36LargeCovariantController20261003.sourceBase,
        Problem18P36LargeCovariantController20261003.poweredBase,
        Problem18P36LargeCovariantController20261003.transposedBase,
        Problem18P36LargeCovariantController20261003.familyBase,
        Problem18P36LargeCovariantController20261003.scratchBase,
        Problem18P36LargeCovariantController20261003.dimA,
        Problem18P36LargeCovariantController20261003.dimB,
        Problem18P36LargeCovariantController20261003.dimC]
  have fr (x : String) (hx : x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp,
      "a", "b", "c", Problem18P36LargeCovariantController20261003.dimA,
      Problem18P36LargeCovariantController20261003.dimB,
      Problem18P36LargeCovariantController20261003.dimC]) :
      ps.vars x = σ1.vars x := hfr x (nb x hx)
  have s1 (x : String) (hx : x ≠ canonical.exp) : σ1.vars x = σ.vars x := by
    simp [σ1, Env.setVar, hx]
  have hHps : Header ps F.e a b c := by
    refine ⟨?_, F.degree_pos, ?_, ?_, ?_⟩
    · rw [fr canonical.e (by simp)]; exact hH1.e_reg
    · rw [fr "a" (by simp), fr "b" (by simp), fr "c" (by simp)]; exact hH1.pos
    · rw [fr "a" (by simp), fr "b" (by simp), fr "c" (by simp)]; exact hH1.sum
    · rw [fr "a" (by simp), fr "b" (by simp), fr "c" (by simp)]; exact hH1.prod
  have harr' : ps.arrs = σ.arrs := by
    show (buffered σ1).arrs = σ.arrs
    rw [harr]; rfl
  refine ⟨hadj, hbuf, hHps, ?_, harr', hin, hout, vS, vP, vT, vF, vR,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply validMemory_congr F h.valid
    · rw [fr canonical.e (by simp), s1 _ (by simp [canonical])]
    · rw [fr canonical.p (by simp), s1 _ (by simp [canonical])]
    · rw [fr canonical.modBase (by simp), s1 _ (by simp [canonical])]
    · exact harr'
  · rw [fr canonical.exp (by simp)]; simp [σ1, Env.setVar]
  · rw [fr _ (by simp), s1 _ (by simp [canonical,
      Problem18P36LargeCovariantController20261003.dimA])]; exact h.dims.1
  · rw [fr _ (by simp), s1 _ (by simp [canonical,
      Problem18P36LargeCovariantController20261003.dimB])]; exact h.dims.2.1
  · rw [fr _ (by simp), s1 _ (by simp [canonical,
      Problem18P36LargeCovariantController20261003.dimC])]; exact h.dims.2.2
  · rw [fr canonical.modBase (by simp), s1 _ (by simp [canonical])]; exact h.modBase

/-- Exact cost of the powered copy. -/
def powerCost {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q n : Nat) : Nat :=
  10 + (Problem18IMPMatrixPowerMap20261001.stepCost F.e (adjointExp u q) + 4) * n + 6

theorem power_run {K : Type} [Field K] [Fintype K] {F : FieldPresentation K}
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}
    (h : PostGather F W Sn a b c u q A σ) :
    let ps := poweredStart σ u q
    let src := physN F.e (sortedN a b c)
    let dst := physN F.e (poweredN a b c)
    ∃ τ, Run W Problem18P36LargeCovariantController20261003.preparePowered ps τ
        (powerCost F u q (a*b*c)) ∧
      Problem18IMPMatrixPowerMap20261001.Invariant F W
        (Problem18P36LargeCovariantController20261003.powerInstalled ps src dst (a*b*c)) τ ∧
      τ.vars Problem18IMPMatrixPowerMap20261001.index = a*b*c := by
  intro ps src dst
  obtain ⟨_,_,hH,hV,harr,_,_,vS,vP,_,_,_,vexp,dA,dB,dC,vmod⟩ := poweredStart_facts h
  have hlen : (ps.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by rw [harr]; exact h.length
  have hW : (ps.arrs canonical.mem).length < W := hV.memory_word
  have hfit := h.fit
  have hend := secondRight_le_layoutEnd a b c
  obtain ⟨c1,c2,c3,c4⟩ := slots_chain a b c
  have hpos : ∀ s, s ≤ Sn → physN F.e s ≤ (ps.arrs canonical.mem).length := by
    intro s hs; rw [hlen]; exact physN_mono hs
  have hpw : poweredN a b c = sortedN a b c + tensorN a b c := rfl
  have hT : tensorN a b c ≤ Sn := by omega
  have hSnLen : Sn ≤ (ps.arrs canonical.mem).length := by
    rw [hlen]; have := Nat.le_mul_of_pos_right Sn F.degree_pos; omega
  have hN : a*b*c < W := by
    have : a*b*c ≤ Sn := hT
    omega
  have hsrcW : src < W := lt_of_le_of_lt (hpos _ (by omega)) hW
  have hdstW : dst < W := lt_of_le_of_lt (hpos _ (by omega)) hW
  have hsrc : (Expr.var Problem18P36LargeCovariantController20261003.sourceBase).evalB W ps =
      some src := by
    have hv : ps.vars Problem18P36LargeCovariantController20261003.sourceBase = src := vS
    rw [← hv]; exact evalB_var (by rw [hv]; exact hsrcW)
  have hdst : (Expr.var Problem18P36LargeCovariantController20261003.poweredBase).evalB W
      (Problem18P36LargeCovariantController20261003.powerS1 ps src) = some dst := by
    have hv : (Problem18P36LargeCovariantController20261003.powerS1 ps src).vars
        Problem18P36LargeCovariantController20261003.poweredBase = dst := by
      simp [Problem18P36LargeCovariantController20261003.powerS1, Env.setVar, dst,
        Problem18IMPMatrixPowerMap20261001.inputBase,
        Problem18P36LargeCovariantController20261003.poweredBase]
      exact vP
    rw [← hv]; exact evalB_var (by rw [hv]; exact hdstW)
  have hab : a*b ≤ a*b*c := Nat.le_mul_of_pos_right _ h.c_pos
  have ha1 : a ≤ a*b := Nat.le_mul_of_pos_right _ h.b_pos
  have hb1 : b ≤ a*b := Nat.le_mul_of_pos_left _ h.a_pos
  have hc1 : c ≤ a*b*c := Nat.le_mul_of_pos_left _ (Nat.mul_pos h.a_pos h.b_pos)
  have hn : (Expr.mul Problem18P36LargeCovariantController20261003.exC
      (.mul Problem18P36LargeCovariantController20261003.exA
        Problem18P36LargeCovariantController20261003.exB)).evalB W
      (Problem18P36LargeCovariantController20261003.powerS2 ps src dst) = some (a*b*c) := by
    let s2 := Problem18P36LargeCovariantController20261003.powerS2 ps src dst
    have hd (x : String) (hx : x ∈ [Problem18P36LargeCovariantController20261003.dimA,
        Problem18P36LargeCovariantController20261003.dimB,
        Problem18P36LargeCovariantController20261003.dimC]) : s2.vars x = ps.vars x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;>
        simp [s2, Problem18P36LargeCovariantController20261003.powerS2,
          Problem18P36LargeCovariantController20261003.powerS1, Env.setVar,
          Problem18IMPMatrixPowerMap20261001.inputBase,
          Problem18IMPMatrixPowerMap20261001.outputBase,
          Problem18P36LargeCovariantController20261003.dimA,
          Problem18P36LargeCovariantController20261003.dimB,
          Problem18P36LargeCovariantController20261003.dimC]
    have ea : Problem18P36LargeCovariantController20261003.exA.evalB W s2 = some a := by
      have hv : s2.vars Problem18P36LargeCovariantController20261003.dimA = a := by
        rw [hd _ (by simp)]; exact dA
      rw [Problem18P36LargeCovariantController20261003.exA, ← hv]
      exact evalB_var (by rw [hv]; omega)
    have eb : Problem18P36LargeCovariantController20261003.exB.evalB W s2 = some b := by
      have hv : s2.vars Problem18P36LargeCovariantController20261003.dimB = b := by
        rw [hd _ (by simp)]; exact dB
      rw [Problem18P36LargeCovariantController20261003.exB, ← hv]
      exact evalB_var (by rw [hv]; omega)
    have ec : Problem18P36LargeCovariantController20261003.exC.evalB W s2 = some c := by
      have hv : s2.vars Problem18P36LargeCovariantController20261003.dimC = c := by
        rw [hd _ (by simp)]; exact dC
      rw [Problem18P36LargeCovariantController20261003.exC, ← hv]
      exact evalB_var (by rw [hv]; omega)
    have hcab : c*(a*b) = a*b*c := by ring
    have e1 := evalB_bin (op:=Bop.mul) ea eb (by show a*b < W; omega)
    have e2 := evalB_bin (op:=Bop.mul) ec e1 (by show c*(a*b) < W; rw [hcab]; exact hN)
    rw [show Bop.apply Bop.mul c (Bop.apply Bop.mul a b) = a*b*c from hcab] at e2
    exact e2
  let s3 := Problem18P36LargeCovariantController20261003.powerInstalled ps src dst (a*b*c)
  have s3v (x : String) (hx : x ∉ [Problem18IMPMatrixPowerMap20261001.inputBase,
      Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count]) :
      s3.vars x = ps.vars x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1, Env.setVar, hx.1, hx.2.1, hx.2.2]
  have s3arr : s3.arrs = ps.arrs := rfl
  have s3in : s3.vars Problem18IMPMatrixPowerMap20261001.inputBase = src := by
    simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1, Env.setVar,
      Problem18IMPMatrixPowerMap20261001.inputBase, Problem18IMPMatrixPowerMap20261001.outputBase,
      Problem18IMPMatrixPowerMap20261001.count]
  have s3out : s3.vars Problem18IMPMatrixPowerMap20261001.outputBase = dst := by
    simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2, Env.setVar,
      Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count]
  have s3cnt : s3.vars Problem18IMPMatrixPowerMap20261001.count = a*b*c := by
    simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled, Env.setVar]
  have s3exp : s3.vars canonical.exp = adjointExp u q := by
    rw [s3v _ (by simp [canonical, Problem18IMPMatrixPowerMap20261001.inputBase,
      Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count])]
    exact vexp
  have s3mod : s3.vars canonical.modBase = 0 := by
    rw [s3v _ (by simp [canonical, Problem18IMPMatrixPowerMap20261001.inputBase,
      Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count])]
    exact vmod
  have hinput : Problem18IMPMatrixPowerMap20261001.Input F W s3 := by
    have he1 : F.e*(a*b*c) = F.e*(tensorN a b c) := rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · apply validMemory_congr F hV
      · exact s3v _ (by simp [canonical, Problem18IMPMatrixPowerMap20261001.inputBase,
          Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count])
      · exact s3v _ (by simp [canonical, Problem18IMPMatrixPowerMap20261001.inputBase,
          Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count])
      · exact s3v _ (by simp [canonical, Problem18IMPMatrixPowerMap20261001.inputBase,
          Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count])
      · exact s3arr
    · rw [s3cnt]; exact hN
    · rw [s3exp]; unfold adjointExp
      have := h.q_word
      have h1W : 1 < W := by
        have := hV.arithmetic_word; have hp := F.prime.two_le; nlinarith
      split <;> omega
    · rw [s3in, s3cnt, s3arr, physN_add]
      exact hpos _ (by simp only [poweredN, tensorN] at c2 c3 c4 ⊢; omega)
    · rw [s3out, s3cnt, s3arr, physN_add]
      exact hpos _ (by simp only [poweredN, transposedN, tensorN] at c2 c3 c4 ⊢; omega)
    · right; rw [s3in, s3out, s3cnt, physN_add]; simp [dst, poweredN, tensorN]
    · right; rw [s3mod, s3out]; simp only [dst, physN]; omega
  obtain ⟨τ,hr,hinv,hidx⟩ :=
    Problem18P36LargeCovariantController20261003.preparePowered_run F hsrc hdst hn hinput
  refine ⟨τ,?_,hinv,hidx⟩
  have : s3.vars canonical.exp = adjointExp u q := s3exp
  simpa [powerCost, s3, this] using hr

/-! ## Stage 4: direct-loop address facts -/

theorem left_idx_lt {a b t : Nat} (ha : 0 < a) (hb : 0 < b) (ht : t < b*b*a*a) :
    ((t/a)%a)*b + t/(b*(a*a)) < a*b := by
  have hx : (t/a)%a < a := Nat.mod_lt _ ha
  have hy : t/(b*(a*a)) < b := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    calc t < b*b*a*a := ht
      _ = b*(b*(a*a)) := by ring
  have hm : ((t/a)%a + 1)*b ≤ a*b := Nat.mul_le_mul_right b hx
  have : ((t/a)%a + 1)*b = (t/a)%a*b + b := by ring
  omega

theorem right_idx_lt {a b t : Nat} (ha : 0 < a) (hb : 0 < b) :
    (t%a)*b + (t/(a*a))%b < a*b := by
  have hx : t%a < a := Nat.mod_lt _ ha
  have hy : (t/(a*a))%b < b := Nat.mod_lt _ hb
  have hm : (t%a + 1)*b ≤ a*b := Nat.mul_le_mul_right b hx
  have : (t%a + 1)*b = t%a*b + b := by ring
  omega

theorem slot_k_bound {a b c i k : Nat} (hi : i < a*b) (hk : k < c) :
    i + k*(a*b) + 1 ≤ a*b*c := by
  have h1 : (k+1)*(a*b) ≤ c*(a*b) := Nat.mul_le_mul_right _ hk
  have h2 : (k+1)*(a*b) = k*(a*b) + a*b := by ring
  have h3 : c*(a*b) = a*b*c := by ring
  omega

theorem family_size_le (a b c : Nat) :
    b*b*a*a ≤ capGenN a b c * capFlatN a b c := by
  simp only [capGenN, capFlatN, dimSumN]
  have h1 : b*b ≤ (a+b+c)*(a+b+c) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : a*a ≤ (a+b+c)*(a+b+c) := Nat.mul_le_mul (by omega) (by omega)
  calc b*b*a*a = (b*b)*(a*a) := by ring
    _ ≤ ((a+b+c)*(a+b+c))*((a+b+c)*(a+b+c)) := Nat.mul_le_mul h1 h2

theorem physN_succ (e s : Nat) : physN e s + e = physN e (s+1) := by
  unfold physN; ring

/-- Pure layout arithmetic for the direct raw-second loop. -/
theorem address_facts {K : Type} [Field K] (F : FieldPresentation K) {W Sn a b c : Nat}
    (ρ : Env) (hv : ValidMemory F W ρ)
    (hlen : (ρ.arrs canonical.mem).length = F.e + 1 + Sn*F.e)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hfit : layoutEndN a b c ≤ Sn)
    (hdims : ρ.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
      ρ.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
      ρ.vars Problem18P36LargeCovariantController20261003.dimC = c)
    (hcur : ρ.vars Problem18P36LargeCovariantController20261003.cursor = 0)
    (hlim : ρ.vars Problem18P36LargeCovariantController20261003.limit = b*b*a*a)
    (hexp : ρ.vars canonical.exp < W)
    (hmod : ρ.vars canonical.modBase = 0)
    (vS : ρ.vars Problem18P36LargeCovariantController20261003.sourceBase =
      physN F.e (sortedN a b c))
    (vP : ρ.vars Problem18P36LargeCovariantController20261003.poweredBase =
      physN F.e (poweredN a b c))
    (vF : ρ.vars Problem18P36LargeCovariantController20261003.familyBase =
      physN F.e (secondFamilyN a b c))
    (vR : ρ.vars Problem18P36LargeCovariantController20261003.scratchBase =
      physN F.e (secondRightN a b c)) :
    SecondAddressFacts F W a b c ρ := by
  have hW : (ρ.arrs canonical.mem).length < W := hv.memory_word
  have hend := secondRight_le_layoutEnd a b c
  obtain ⟨c1,c2,c3,c4⟩ := slots_chain a b c
  have hpw : poweredN a b c = sortedN a b c + a*b*c := rfl
  have htr : transposedN a b c = poweredN a b c + a*b*c := rfl
  have hfam := family_size_le a b c
  have hrt : secondRightN a b c = secondFamilyN a b c + capGenN a b c * capFlatN a b c := rfl
  have hphys : ∀ s, s ≤ Sn → physN F.e s ≤ (ρ.arrs canonical.mem).length := by
    intro s hs; rw [hlen]; exact physN_mono hs
  have hSn : Sn ≤ (ρ.arrs canonical.mem).length := by
    rw [hlen]; have := Nat.le_mul_of_pos_right Sn F.degree_pos; omega
  have he := F.degree_pos
  have habc : a*b ≤ a*b*c := Nat.le_mul_of_pos_right _ hc
  have hN : b*b*a*a < W := by omega
  have hab1 : a*b ≤ Sn := by simp only [poweredN] at c2; omega
  -- left/right addresses as physical slots
  have hleft : ∀ t k, Problem18P36LargeSecondRuntime20261004.leftAt F ρ a b t +
      F.e*(k*Problem18P36LargeSecondRuntime20261004.strideAt a b) =
      physN F.e (sortedN a b c + ((t/a)%a*b + t/(b*(a*a))) + k*(a*b)) := by
    intro t k
    unfold Problem18P36LargeSecondRuntime20261004.leftAt
      Problem18P36LargeSecondRuntime20261004.strideAt
    rw [vS, physN_add, physN_add]
  have hright : ∀ t k, Problem18P36LargeSecondRuntime20261004.rightAt F ρ a b t +
      F.e*(k*Problem18P36LargeSecondRuntime20261004.strideAt a b) =
      physN F.e (poweredN a b c + ((t%a)*b + (t/(a*a))%b) + k*(a*b)) := by
    intro t k
    unfold Problem18P36LargeSecondRuntime20261004.rightAt
      Problem18P36LargeSecondRuntime20261004.strideAt
    rw [vP, physN_add, physN_add]
  have hleft0 : ∀ t, Problem18P36LargeSecondRuntime20261004.leftAt F ρ a b t =
      physN F.e (sortedN a b c + ((t/a)%a*b + t/(b*(a*a)))) := by
    intro t; have := hleft t 0; simpa using this
  have hright0 : ∀ t, Problem18P36LargeSecondRuntime20261004.rightAt F ρ a b t =
      physN F.e (poweredN a b c + ((t%a)*b + (t/(a*a))%b)) := by
    intro t; have := hright t 0; simpa using this
  -- slot ranges
  have lslot : ∀ t < b*b*a*a, ∀ k < c,
      sortedN a b c + ((t/a)%a*b + t/(b*(a*a))) + k*(a*b) + 1 ≤ poweredN a b c := by
    intro t ht k hk
    have := slot_k_bound (left_idx_lt ha hb ht) hk
    omega
  have rslot : ∀ t < b*b*a*a, ∀ k < c,
      poweredN a b c + ((t%a)*b + (t/(a*a))%b) + k*(a*b) + 1 ≤ transposedN a b c := by
    intro t _ k hk
    have := slot_k_bound (right_idx_lt (t:=t) ha hb) hk
    omega
  have hscr : physN F.e (secondRightN a b c) + 3*F.e = physN F.e (secondRightN a b c + 3) := by
    unfold physN; ring
  refine ⟨hv, ha, hb, hdims, hcur, hlim, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- count_word
    have : c ≤ a*b*c := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
    simp only [poweredN] at c2; omega
  · -- stride_word
    simp only [poweredN] at c2; omega
  · exact hexp
  · -- family_fit
    rw [vF, physN_add]; exact hphys _ (by omega)
  · -- family_before_work
    rw [vF, vR, physN_add]; exact physN_mono (by omega)
  · -- scratch_fit
    rw [vR, hscr]; exact hphys _ (by omega)
  · rw [vS]; exact lt_of_le_of_lt (hphys _ (by omega)) hW
  · rw [vP]; exact lt_of_le_of_lt (hphys _ (by omega)) hW
  · rw [vF]; exact lt_of_le_of_lt (hphys _ (by omega)) hW
  · rw [vR]; exact lt_of_le_of_lt (hphys _ (by omega)) hW
  · intro t ht
    rw [hleft0]
    have := left_idx_lt ha hb ht
    exact lt_of_le_of_lt (hphys _ (by omega)) hW
  · intro t _
    rw [hright0]
    have := right_idx_lt (t:=t) ha hb
    exact lt_of_le_of_lt (hphys _ (by omega)) hW
  · intro t ht k hk
    show _ + F.e ≤ _
    rw [hleft, physN_succ]
    exact hphys _ (by have := lslot t ht k hk; omega)
  · intro t ht k hk
    show _ + F.e ≤ _
    rw [hright, physN_succ]
    exact hphys _ (by have := rslot t ht k hk; omega)
  · intro t ht k hk z hz
    right
    rw [hleft, vR, physN_succ]
    exact le_trans (physN_mono (by have := lslot t ht k hk; omega)) (Nat.le_add_right _ _)
  · intro t ht k hk z hz
    right
    rw [hright, vR, physN_succ]
    exact le_trans (physN_mono (by have := rslot t ht k hk; omega)) (Nat.le_add_right _ _)
  · intro z hz
    right
    rw [hmod, vR]
    simp only [physN]; omega
  · intro t ht
    right
    unfold Problem18P36LargeSecondRuntime20261004.outputAt
    rw [hmod, vF, physN_add]
    simp only [physN]; omega

/-! ## Stage 4b: direct-loop value facts -/

theorem flat_decomp {a b : Nat} (l m : Fin b) (i j : Fin a) :
    let t := Problem18P36LargeSecondRuntime20261004.flatIndex l m i j
    (t/a)%a = i.val ∧ t/(b*(a*a)) = l.val ∧ t%a = j.val ∧ (t/(a*a))%b = m.val := by
  intro t
  have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have hi := i.isLt; have hj := j.isLt; have hl := l.isLt; have hm := m.isLt
  have ht1 : t = ((l.val*b+m.val)*a+i.val)*a+j.val := rfl
  have hdiv1 : t/a = (l.val*b+m.val)*a+i.val := by
    rw [ht1, Nat.add_comm _ j.val, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hj]; ring
  have hmod1 : t%a = j.val := by
    rw [ht1, Nat.add_comm _ j.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hr2 : m.val*(a*a) + i.val*a + j.val < b*(a*a) := by
    have h1 : i.val*a + j.val < a*a := by
      have : (i.val+1)*a ≤ a*a := Nat.mul_le_mul_right a hi
      have : (i.val+1)*a = i.val*a + a := by ring
      omega
    have : (m.val+1)*(a*a) ≤ b*(a*a) := Nat.mul_le_mul_right _ hm
    have : (m.val+1)*(a*a) = m.val*(a*a) + a*a := by ring
    omega
  have ht2 : t = (m.val*(a*a) + i.val*a + j.val) + l.val*(b*(a*a)) := by rw [ht1]; ring
  have hdiv2 : t/(b*(a*a)) = l.val := by
    rw [ht2, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr2]; simp
  have hr3 : i.val*a + j.val < a*a := by
    have : (i.val+1)*a ≤ a*a := Nat.mul_le_mul_right a hi
    have : (i.val+1)*a = i.val*a + a := by ring
    omega
  have ht3 : t = (i.val*a + j.val) + (l.val*b+m.val)*(a*a) := by rw [ht1]; ring
  have hdiv3 : t/(a*a) = l.val*b+m.val := by
    rw [ht3, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr3]; simp
  refine ⟨?_, hdiv2, hmod1, ?_⟩
  · rw [hdiv1, Nat.add_comm _ i.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · rw [hdiv3, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- A stored tensor entry decodes to the tensor entry. -/
theorem stored_decode {K : Type} [Field K] (F : FieldPresentation K) {a b c base : Nat}
    (ρ : Env) (A : RectTensor a b c K)
    (hmem : ∀ j < a*b*c*F.e,
      (ρ.arrs canonical.mem).getD (base + j) 0 = (tensorCoordinates F A).getD j 0)
    (k : Fin c) (i : Fin a) (j : Fin b) :
    decode F (slice F ρ canonical (base + F.e*(k.val*(a*b) + i.val*b + j.val))) = A k (i,j) := by
  have hs : slice F ρ canonical (base + F.e*(k.val*(a*b) + i.val*b + j.val)) =
      fun z => (F.coordinate (A k (i,j)) z).val := by
    funext z
    have hoff := Problem18EncodedTensorSort20261001.offset_lt k i j z
    have heq : F.e*(k.val*(a*b) + i.val*b + j.val) + z.val =
        Problem18EncodedTensorSort20261001.offset a b F.e k.val i.val j.val z.val := by
      unfold Problem18EncodedTensorSort20261001.offset; ring
    have hlt : Problem18EncodedTensorSort20261001.offset a b F.e k.val i.val j.val z.val <
        a*b*c*F.e := by
      have : c*(a*(b*F.e)) = a*b*c*F.e := by ring
      omega
    show (ρ.arrs canonical.mem).getD (base + F.e*(k.val*(a*b) + i.val*b + j.val) + z.val) 0 = _
    rw [Nat.add_assoc, heq, hmem _ hlt,
      Problem18EncodedTensorSort20261001.tensorCoordinates_getD]
  rw [hs, decode_coordinates]

/-- Pure value facts of the direct raw-second loop from stored buffers. -/
theorem value_facts {K : Type} [Field K] (F : FieldPresentation K) {W Sn a b c : Nat}
    {u : Bool} {q : Nat} (ρ : Env) (A : RectTensor a b c K)
    (hlen : (ρ.arrs canonical.mem).length = F.e + 1 + Sn*F.e)
    (ha : 0 < a) (hb : 0 < b) (hfit : layoutEndN a b c ≤ Sn)
    (vS : ρ.vars Problem18P36LargeCovariantController20261003.sourceBase =
      physN F.e (sortedN a b c))
    (vP : ρ.vars Problem18P36LargeCovariantController20261003.poweredBase =
      physN F.e (poweredN a b c))
    (vF : ρ.vars Problem18P36LargeCovariantController20261003.familyBase =
      physN F.e (secondFamilyN a b c))
    (vR : ρ.vars Problem18P36LargeCovariantController20261003.scratchBase =
      physN F.e (secondRightN a b c))
    (hsorted : ∀ j < a*b*c*F.e, (ρ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 =
      (tensorCoordinates F A).getD j 0)
    (hpow : ∀ x < a*b*c, decode F (slice F ρ canonical (physN F.e (poweredN a b c) + F.e*x)) =
      decode F (slice F ρ canonical (physN F.e (sortedN a b c) + F.e*x)) ^ adjointExp u q) :
    SecondValueFacts F a b c u q A ρ := by
  have hend := secondRight_le_layoutEnd a b c
  obtain ⟨c1,c2,c3,c4⟩ := slots_chain a b c
  have hpw : poweredN a b c = sortedN a b c + a*b*c := rfl
  have htr : transposedN a b c = poweredN a b c + a*b*c := rfl
  have hfam := family_size_le a b c
  have hphys : ∀ s, s ≤ Sn → physN F.e s ≤ (ρ.arrs canonical.mem).length := by
    intro s hs; rw [hlen]; exact physN_mono hs
  have laddr : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
      Problem18P36LargeSecondRuntime20261004.leftAt F ρ a b
        (Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Problem18P36LargeSecondRuntime20261004.strideAt a b) =
      physN F.e (sortedN a b c) + F.e*(k.val*(a*b) + i.val*b + l.val) := by
    intro l m i j k
    obtain ⟨d1,d2,_,_⟩ := flat_decomp l m i j
    unfold Problem18P36LargeSecondRuntime20261004.leftAt
      Problem18P36LargeSecondRuntime20261004.strideAt
    rw [vS, d1, d2]; ring
  have raddr : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
      Problem18P36LargeSecondRuntime20261004.rightAt F ρ a b
        (Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Problem18P36LargeSecondRuntime20261004.strideAt a b) =
      physN F.e (poweredN a b c) + F.e*(k.val*(a*b) + j.val*b + m.val) := by
    intro l m i j k
    obtain ⟨_,_,d3,d4⟩ := flat_decomp l m i j
    unfold Problem18P36LargeSecondRuntime20261004.rightAt
      Problem18P36LargeSecondRuntime20261004.strideAt
    rw [vP, d3, d4]; ring
  have idx : ∀ (k : Fin c) (i : Fin a) (j : Fin b), k.val*(a*b) + i.val*b + j.val < a*b*c := by
    intro k i j
    have h1 : i.val*b + j.val < a*b := by
      have : (i.val+1)*b ≤ a*b := Nat.mul_le_mul_right b i.isLt
      have : (i.val+1)*b = i.val*b + b := by ring
      have := j.isLt; omega
    have := slot_k_bound h1 k.isLt
    omega
  have lslot : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
      Problem18P36LargeSecondRuntime20261004.leftAt F ρ a b
        (Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Problem18P36LargeSecondRuntime20261004.strideAt a b) + F.e ≤
      physN F.e (poweredN a b c) := by
    intro l m i j k
    rw [laddr, physN_add, physN_succ]
    exact physN_mono (by have := idx k i l; omega)
  have rslot : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
      Problem18P36LargeSecondRuntime20261004.rightAt F ρ a b
        (Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Problem18P36LargeSecondRuntime20261004.strideAt a b) + F.e ≤
      physN F.e (transposedN a b c) := by
    intro l m i j k
    rw [raddr, physN_add, physN_succ]
    exact physN_mono (by have := idx k j m; omega)
  have hpf : physN F.e (transposedN a b c) ≤ physN F.e (secondFamilyN a b c) := physN_mono c3
  have hfr : physN F.e (secondFamilyN a b c) ≤ physN F.e (secondRightN a b c) := physN_mono c4
  have hpt : physN F.e (poweredN a b c) ≤ physN F.e (transposedN a b c) := physN_mono c2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l m i j k
    show _ + F.e ≤ _
    exact le_trans (lslot l m i j k) (le_trans hpt (le_trans hpf (le_trans hfr (hphys _ (by omega)))))
  · intro l m i j k
    show _ + F.e ≤ _
    exact le_trans (rslot l m i j k) (le_trans hpf (le_trans hfr (hphys _ (by omega))))
  · intro l m i j k z
    have := lslot l m i j k
    have hz := z.isLt
    constructor
    · left; rw [vF]; omega
    · left; rw [vR]; omega
  · intro l m i j k z
    have := rslot l m i j k
    have hz := z.isLt
    constructor
    · left; rw [vF]; omega
    · left; rw [vR]; omega
  · intro l m i j k
    rw [laddr]
    exact stored_decode F ρ A hsorted k i l
  · intro l m i j k
    rw [raddr, hpow _ (idx k j m), stored_decode F ρ A hsorted k j m]
    cases u <;> simp [adjointExp]

/-! ## Stage 5: direct generator-major family loop -/

/-- Everything the second lane knows after the powered copy. -/
structure AfterPower {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (W Sn a b c : Nat) (u : Bool) (q : Nat) (A : RectTensor a b c K) (τ : Env) : Prop where
  valid : ValidMemory F W τ
  length : (τ.arrs canonical.mem).length = F.e + 1 + Sn*F.e
  scratch_len : 16*(F.e+1) ≤ (τ.arrs canonical.scratch).length
  sn_word : Sn < W
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  fit : layoutEndN a b c ≤ Sn
  header : Header τ F.e a b c
  dims : τ.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
    τ.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
    τ.vars Problem18P36LargeCovariantController20261003.dimC = c
  exp_eq : τ.vars canonical.exp = adjointExp u q
  exp_word : adjointExp u q < W
  modBase : τ.vars canonical.modBase = 0
  vS : τ.vars Problem18P36LargeCovariantController20261003.sourceBase = physN F.e (sortedN a b c)
  vP : τ.vars Problem18P36LargeCovariantController20261003.poweredBase = physN F.e (poweredN a b c)
  vF : τ.vars Problem18P36LargeCovariantController20261003.familyBase =
    physN F.e (secondFamilyN a b c)
  vR : τ.vars Problem18P36LargeCovariantController20261003.scratchBase =
    physN F.e (secondRightN a b c)
  sorted : ∀ j < a*b*c*F.e,
    (τ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 = (tensorCoordinates F A).getD j 0
  powered : ∀ x < a*b*c,
    decode F (slice F τ canonical (physN F.e (poweredN a b c) + F.e*x)) =
      decode F (slice F τ canonical (physN F.e (sortedN a b c) + F.e*x)) ^ adjointExp u q

theorem after_power {K : Type} [Field K] [Fintype K] {F : FieldPresentation K}
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}
    (h : PostGather F W Sn a b c u q A σ) :
    ∃ τ, (∀ (d : Com) (τ' : Env) (t : Nat), Run W d τ τ' t →
        Run W (.seq installAdjointExponent (.seq configureSecondBuffers
          (.seq Problem18P36LargeCovariantController20261003.preparePowered d))) σ τ'
          (20 + Mathproof.Problem18IMPAssignments20261002.cost bufferBindings +
            powerCost F u q (a*b*c) + t)) ∧
      AfterPower F W Sn a b c u q A τ ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨hadj,hbuf,hH,hV,harr,hin,hout,vS,vP,_,vF,vR,vexp,dA,dB,dC,vmod⟩ := poweredStart_facts h
  obtain ⟨τ,hr,hinv,hidx⟩ := power_run h
  let ps := poweredStart σ u q
  let src := physN F.e (sortedN a b c)
  let dst := physN F.e (poweredN a b c)
  let s3 := Problem18P36LargeCovariantController20261003.powerInstalled ps src dst (a*b*c)
  have s3v (x : String) (hx : x ∉ [Problem18IMPMatrixPowerMap20261001.inputBase,
      Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count]) :
      s3.vars x = ps.vars x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1, Env.setVar, hx.1, hx.2.1, hx.2.2]
  have tv (x : String) (hx : x ≠ Problem18IMPMatrixPowerMap20261001.index)
      (hc : x ∉ Problem18IMPFieldCircuit20261001.callRegisters)
      (hp : x ∉ [Problem18IMPMatrixPowerMap20261001.inputBase,
        Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count]) :
      τ.vars x = ps.vars x := (hinv.frame.1 x hx hc).trans (s3v x hp)
  have hs3arr : s3.arrs = σ.arrs := harr
  have hlenτ : (τ.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [hinv.frame.2.1, hs3arr]; exact h.length
  have hscrτ : 16*(F.e+1) ≤ (τ.arrs canonical.scratch).length := by
    rw [hinv.frame.2.1, hs3arr]; exact h.scratch_len
  have hpw : poweredN a b c = sortedN a b c + a*b*c := rfl
  have hsortedτ : ∀ j < a*b*c*F.e,
      (τ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 =
        (tensorCoordinates F A).getD j 0 := by
    intro j hj
    have hfit := h.fit
    have hend := secondRight_le_layoutEnd a b c
    obtain ⟨c1,c2,c3,c4⟩ := slots_chain a b c
    have hlt : physN F.e (sortedN a b c) + j < (s3.arrs canonical.mem).length := by
      rw [hs3arr, h.length]
      have : physN F.e (sortedN a b c) + j < physN F.e (poweredN a b c) := by
        rw [hpw, ← physN_add]
        have : j < F.e*(a*b*c) := by
          have : a*b*c*F.e = F.e*(a*b*c) := by ring
          omega
        omega
      exact lt_of_lt_of_le this (physN_mono (by omega))
    have hout' : physN F.e (sortedN a b c) + j <
        s3.vars Problem18IMPMatrixPowerMap20261001.outputBase := by
      have hov : s3.vars Problem18IMPMatrixPowerMap20261001.outputBase = dst := by
        simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
          Problem18P36LargeCovariantController20261003.powerS2, Env.setVar,
          Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count]
      rw [hov]
      show physN F.e (sortedN a b c) + j < physN F.e (poweredN a b c)
      rw [hpw, ← physN_add]
      have : a*b*c*F.e = F.e*(a*b*c) := by ring
      omega
    rw [hinv.memory _ hlt (Or.inl hout'), hs3arr]
    exact h.sorted j hj
  have hslice_eq : ∀ x < a*b*c,
      slice F s3 canonical (src + F.e*x) = slice F τ canonical (src + F.e*x) := by
    intro x hx
    funext z
    show (s3.arrs canonical.mem).getD (src + F.e*x + z.val) 0 =
      (τ.arrs canonical.mem).getD (src + F.e*x + z.val) 0
    have hz := z.isLt
    have hx' : F.e*x + z.val < a*b*c*F.e := by
      have : (x+1)*F.e ≤ a*b*c*F.e := Nat.mul_le_mul_right _ hx
      have : (x+1)*F.e = F.e*x + F.e := by ring
      omega
    rw [Nat.add_assoc, hsortedτ _ hx', hs3arr]
    exact (h.sorted _ hx').symm.symm
  refine ⟨τ, fun d τ' t hd => (hadj.seq (hbuf.seq (hr.seq hd))).mono (by omega), ⟨hinv.valid, hlenτ, hscrτ, h.sn_word, h.a_pos,
    h.b_pos, h.c_pos, h.fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsortedτ, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, F.degree_pos, ?_, ?_, ?_⟩
    · rw [tv _ (by decide) (by decide) (by decide)]; exact hH.e_reg
    · rw [tv "a" (by decide) (by decide) (by decide), tv "b" (by decide) (by decide) (by decide),
        tv "c" (by decide) (by decide) (by decide)]; exact hH.pos
    · rw [tv "a" (by decide) (by decide) (by decide), tv "b" (by decide) (by decide) (by decide),
        tv "c" (by decide) (by decide) (by decide)]; exact hH.sum
    · rw [tv "a" (by decide) (by decide) (by decide), tv "b" (by decide) (by decide) (by decide),
        tv "c" (by decide) (by decide) (by decide)]; exact hH.prod
  · exact ⟨(tv _ (by decide) (by decide) (by decide)).trans dA,
      (tv _ (by decide) (by decide) (by decide)).trans dB,
      (tv _ (by decide) (by decide) (by decide)).trans dC⟩
  · exact (tv _ (by decide) (by decide) (by decide)).trans vexp
  · unfold adjointExp
    have := h.q_word
    have h1W : 1 < W := by
      have := h.valid.arithmetic_word; have hp := F.prime.two_le; nlinarith
    split <;> omega
  · exact (tv _ (by decide) (by decide) (by decide)).trans vmod
  · exact (tv _ (by decide) (by decide) (by decide)).trans vS
  · exact (tv _ (by decide) (by decide) (by decide)).trans vP
  · exact (tv _ (by decide) (by decide) (by decide)).trans vF
  · exact (tv _ (by decide) (by decide) (by decide)).trans vR
  · intro x hx
    have hidx' : x < τ.vars Problem18IMPMatrixPowerMap20261001.index := by rw [hidx]; exact hx
    have hval := hinv.values x hidx'
    have hin3 : s3.vars Problem18IMPMatrixPowerMap20261001.inputBase = src := by
      simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
        Problem18P36LargeCovariantController20261003.powerS2,
        Problem18P36LargeCovariantController20261003.powerS1, Env.setVar,
        Problem18IMPMatrixPowerMap20261001.inputBase, Problem18IMPMatrixPowerMap20261001.outputBase,
        Problem18IMPMatrixPowerMap20261001.count]
    have hout3 : s3.vars Problem18IMPMatrixPowerMap20261001.outputBase = dst := by
      simp [s3, Problem18P36LargeCovariantController20261003.powerInstalled,
        Problem18P36LargeCovariantController20261003.powerS2, Env.setVar,
        Problem18IMPMatrixPowerMap20261001.outputBase, Problem18IMPMatrixPowerMap20261001.count]
    have hexp3 : s3.vars canonical.exp = adjointExp u q :=
      (s3v _ (by decide)).trans vexp
    rw [hin3, hout3, hexp3, hslice_eq x hx] at hval
    exact hval
  · rw [hinv.frame.2.2.1]; exact hin
  · rw [hinv.frame.2.2.2]; exact hout

/-! ## Stage 6a: the direct family program -/

/-- State facts after the direct raw-second family program. -/
structure AfterDirect {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (W Sn a b c : Nat) (u : Bool) (q : Nat) (A : RectTensor a b c K) (τ : Env) : Prop where
  valid : ValidMemory F W τ
  length : (τ.arrs canonical.mem).length = F.e + 1 + Sn*F.e
  scratch_len : 16*(F.e+1) ≤ (τ.arrs canonical.scratch).length
  sn_word : Sn < W
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  fit : layoutEndN a b c ≤ Sn
  header : Header τ F.e a b c
  dims : τ.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
    τ.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
    τ.vars Problem18P36LargeCovariantController20261003.dimC = c
  exp_word : τ.vars canonical.exp < W
  modBase : τ.vars canonical.modBase = 0
  family : ∀ (l m : Fin b) (i j : Fin a),
    decode F (slice F τ canonical (physN F.e (secondFamilyN a b c) +
      F.e * Problem18P36LargeSecondRuntime20261004.flatIndex l m i j)) =
      Problem18LargeRootPredicate20261001.rawSecond u q A (l,m) i j

theorem direct_run {K : Type} [Field K] [Fintype K] {F : FieldPresentation K}
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {τ3 : Env}
    (hA : AfterPower F W Sn a b c u q A τ3) :
    ∃ τ4, Run W Problem18P36LargeCovariantController20261003.program τ3 τ4
        (Problem18P36LargeSecondRuntime20261004.programCost F a b c) ∧
      AfterDirect F W Sn a b c u q A τ4 ∧ τ4.inp = τ3.inp ∧ τ4.out = τ3.out := by
  let N := b*b*a*a
  let ρ := Problem18P36LargeSecondRuntime20261004.loopStart τ3 N
  have rv (x : String) (h1 : x ≠ Problem18P36LargeCovariantController20261003.cursor)
      (h2 : x ≠ Problem18P36LargeCovariantController20261003.limit) : ρ.vars x = τ3.vars x := by
    simp [ρ, Problem18P36LargeSecondRuntime20261004.loopStart,
      Problem18P36LargeSecondRuntime20261004.start1, Env.setVar, h1, h2]
  have rarr : ρ.arrs = τ3.arrs := rfl
  have hV : ValidMemory F W ρ :=
    validMemory_congr F hA.valid (rv _ (by decide) (by decide)) (rv _ (by decide) (by decide))
      (rv _ (by decide) (by decide)) rarr
  have haddr : SecondAddressFacts F W a b c ρ := by
    apply address_facts F ρ hV (by rw [rarr]; exact hA.length) hA.a_pos hA.b_pos hA.c_pos hA.fit
    · exact ⟨(rv _ (by decide) (by decide)).trans hA.dims.1,
        (rv _ (by decide) (by decide)).trans hA.dims.2.1,
        (rv _ (by decide) (by decide)).trans hA.dims.2.2⟩
    · simp [ρ, Problem18P36LargeSecondRuntime20261004.loopStart,
        Problem18P36LargeSecondRuntime20261004.start1, Env.setVar,
        Problem18P36LargeCovariantController20261003.cursor,
        Problem18P36LargeCovariantController20261003.limit]
    · simp [ρ, Problem18P36LargeSecondRuntime20261004.loopStart, Env.setVar, N]
    · rw [rv _ (by decide) (by decide), hA.exp_eq]; exact hA.exp_word
    · rw [rv _ (by decide) (by decide)]; exact hA.modBase
    · rw [rv _ (by decide) (by decide)]; exact hA.vS
    · rw [rv _ (by decide) (by decide)]; exact hA.vP
    · rw [rv _ (by decide) (by decide)]; exact hA.vF
    · rw [rv _ (by decide) (by decide)]; exact hA.vR
  have hval : SecondValueFacts F a b c u q A ρ := by
    apply value_facts (W:=W) F ρ A (by rw [rarr]; exact hA.length) hA.a_pos hA.b_pos hA.fit
      (by rw [rv _ (by decide) (by decide)]; exact hA.vS)
      (by rw [rv _ (by decide) (by decide)]; exact hA.vP)
      (by rw [rv _ (by decide) (by decide)]; exact hA.vF)
      (by rw [rv _ (by decide) (by decide)]; exact hA.vR)
    · intro j hj; rw [rarr]; exact hA.sorted j hj
    · intro x hx
      exact hA.powered x hx
  have hlimit : Problem18P36LargeSecondRuntime20261004.limitExpr.evalB W
      (Problem18P36LargeSecondRuntime20261004.start1 τ3) = some (b*b*a*a) := by
    let s1 := Problem18P36LargeSecondRuntime20261004.start1 τ3
    have hd (x : String) (hx : x ≠ Problem18P36LargeCovariantController20261003.cursor) :
        s1.vars x = τ3.vars x := by
      simp [s1, Problem18P36LargeSecondRuntime20261004.start1, Env.setVar, hx]
    have hNW := haddr.limit_word
    have hsplit : b*b*a*a = (b*b)*(a*a) := by ring
    have haa : a*a ≤ b*b*a*a := by
      rw [hsplit]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hA.b_pos hA.b_pos)
    have hb1 : b*b ≤ b*b*a*a := by
      rw [hsplit]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hA.a_pos hA.a_pos)
    have ha' : a ≤ a*a := Nat.le_mul_of_pos_left a hA.a_pos
    have ha1 : a ≤ b*b*a*a := le_trans ha' haa
    have hb' : b ≤ b*b := Nat.le_mul_of_pos_left b hA.b_pos
    have ea : Problem18P36LargeCovariantController20261003.exA.evalB W s1 = some a := by
      have hv : s1.vars Problem18P36LargeCovariantController20261003.dimA = a := by
        rw [hd _ (by decide)]; exact hA.dims.1
      rw [Problem18P36LargeCovariantController20261003.exA, ← hv]
      exact evalB_var (by rw [hv]; omega)
    have eb : Problem18P36LargeCovariantController20261003.exB.evalB W s1 = some b := by
      have hv : s1.vars Problem18P36LargeCovariantController20261003.dimB = b := by
        rw [hd _ (by decide)]; exact hA.dims.2.1
      rw [Problem18P36LargeCovariantController20261003.exB, ← hv]
      exact evalB_var (by rw [hv]; omega)
    have e1 := evalB_bin (op:=Bop.mul) eb eb (by show b*b < W; omega)
    have e2 := evalB_bin (op:=Bop.mul) ea ea (by show a*a < W; omega)
    have e3 := evalB_bin (op:=Bop.mul) e1 e2 (by show b*b*(a*a) < W; rw [← Nat.mul_assoc]; exact hNW)
    unfold Problem18P36LargeSecondRuntime20261004.limitExpr
    rw [e3]; simp [Bop.apply, Nat.mul_assoc]
  have hPI := secondProgramInput F hlimit haddr hval
  obtain ⟨τ4,hr,hV4,hfam,hfr,_⟩ :=
    Problem18P36LargeSecondRuntime20261004.program_run F hPI
  have hrf := run_frame hr
  have keep (x : String)
      (hx : x ∉ scalarWrites Problem18P36LargeCovariantController20261003.program) :
      τ4.vars x = τ3.vars x := hrf.1 x hx
  have prot (x : String) (hx : x ∈ Problem18P36LargeSecondRuntime20261004.protectedRegs)
      (h1 : x ≠ Problem18P36LargeCovariantController20261003.cursor)
      (h2 : x ≠ Problem18P36LargeCovariantController20261003.limit) :
      τ4.vars x = τ3.vars x := (hfr.1 x hx).trans (rv x h1 h2)
  have hlen4 : (τ4.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [hfr.2.2.1, rarr]; exact hA.length
  have hscr4 : 16*(F.e+1) ≤ (τ4.arrs canonical.scratch).length := by
    rw [hfr.2.2.1, rarr]; exact hA.scratch_len
  have ha := keep "a" (by decide)
  have hb := keep "b" (by decide)
  have hc := keep "c" (by decide)
  refine ⟨τ4, hr, ⟨hV4, hlen4, hscr4, hA.sn_word, hA.a_pos, hA.b_pos, hA.c_pos, hA.fit,
    ⟨?_, F.degree_pos, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hV4.degree
  · rw [ha, hb, hc]; exact hA.header.pos
  · rw [ha, hb, hc]; exact hA.header.sum
  · rw [ha, hb, hc]; exact hA.header.prod
  · exact ⟨(prot _ (by decide) (by decide) (by decide)).trans hA.dims.1,
      (prot _ (by decide) (by decide) (by decide)).trans hA.dims.2.1,
      (prot _ (by decide) (by decide) (by decide)).trans hA.dims.2.2⟩
  · rw [prot _ (by decide) (by decide) (by decide), hA.exp_eq]; exact hA.exp_word
  · rw [prot _ (by decide) (by decide) (by decide)]; exact hA.modBase
  · intro l m i j
    have := hfam l m i j
    rw [rv _ (by decide) (by decide), hA.vF] at this
    exact this
  · rw [hfr.2.2.2.1]; rfl
  · rw [hfr.2.2.2.2]; rfl

/-! ## Stage 6b: P33 ABI, dense generation and the complete lane -/

theorem nom_secondOutputSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ secondOutputSlot = secondOutputN a b c := by
  simp only [secondOutputSlot]; simp only [nom]
  rw [nom_secondRightSlot h]; simp only [capFlat, nom]; rw [nom_dimSum h]; rfl

theorem nom_secondScratchSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    nom σ secondScratchSlot = secondScratchN a b c := by
  simp only [secondScratchSlot]; simp only [nom]
  rw [nom_secondOutputSlot h]; simp only [capFlat, nom]; rw [nom_dimSum h]; rfl

theorem pos_secondOutputSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ secondOutputSlot := by
  have hd := pos_dimSum h
  exact ⟨pos_secondRightSlot h, ⟨hd,hd⟩⟩

theorem pos_secondScratchSlot {σ : Env} {e a b c : Nat} (h : Header σ e a b c) :
    Pos σ secondScratchSlot := by
  have hd := pos_dimSum h
  exact ⟨pos_secondOutputSlot h, ⟨hd,hd⟩⟩

abbrev secondABI : List (String × Expr) :=
  algebraBindings secondSize secondGenerators secondFamilySlot
    secondRightSlot secondOutputSlot secondScratchSlot

theorem secondABI_independent :
    Mathproof.Problem18IMPAssignments20261002.Independent secondABI := by
  simp [Mathproof.Problem18IMPAssignments20261002.Independent, algebraBindings,
    Problem18ClaudeIMPSlots20261001.NoVar, secondSize, secondGenerators, dA, dB,
    secondFamilySlot, secondRightSlot, secondOutputSlot, secondScratchSlot,
    transposedSlot, poweredSlot, sortedSlot, algebraPrefix, candidateEnd, capFlat, capGen,
    dimSum, tensorSlots, canonical,
    Problem18P36LargeCovariantController20261003.dimA,
    Problem18P36LargeCovariantController20261003.dimB,
    Problem18IMPAlgebraProductAppend20261002.q,
    Problem18IMPAlgebraProductCall20261002.sizeReg,
    Problem18IMPAlgebraProductCall20261002.rightReg,
    Problem18IMPAlgebraProductCall20261002.outputReg,
    Problem18IMPAlgebraProductCall20261002.scratchReg,
    Problem18IMPAlgebraCandidateStep20261002.basisCount,
    Problem18IMPAlgebraCandidateStep20261002.generatorCount,
    Problem18IMPAlgebraCandidateStep20261002.generatorBase]

theorem secondABI_vars (τ : Env) (v : Expr → Nat) :
    let g := Mathproof.Problem18IMPAssignments20261002.applyValues secondABI v τ
    g.vars Problem18IMPAlgebraProductAppend20261002.q.WS = v (.add (.var canonical.e) (.lit 1)) ∧
    g.vars Problem18IMPAlgebraProductAppend20261002.q.N = v (.mul secondSize secondSize) ∧
    g.vars Problem18IMPAlgebraProductCall20261002.sizeReg = v secondSize ∧
    g.vars Problem18IMPAlgebraCandidateStep20261002.basisCount = v (.lit 0) ∧
    g.vars Problem18IMPAlgebraCandidateStep20261002.generatorCount = v secondGenerators ∧
    g.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase = v secondFamilySlot ∧
    g.vars Problem18IMPAlgebraProductCall20261002.rightReg = v secondRightSlot ∧
    g.vars Problem18IMPAlgebraProductCall20261002.outputReg = v secondOutputSlot ∧
    g.vars Problem18IMPAlgebraProductCall20261002.scratchReg = v secondScratchSlot := by
  intro g
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [g, algebraBindings, Env.setVar, Problem18IMPAlgebraProductAppend20261002.q,
      Problem18IMPAlgebraProductCall20261002.sizeReg,
      Problem18IMPAlgebraProductCall20261002.rightReg,
      Problem18IMPAlgebraProductCall20261002.outputReg,
      Problem18IMPAlgebraProductCall20261002.scratchReg,
      Problem18IMPAlgebraCandidateStep20261002.basisCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorBase]

theorem candidates_le (a b c : Nat) :
    Problem18ClaudeIMPLoad20261001.inStart (a*a) ((a*a)*(b*b+1)) ≤ secondFamilyN a b c := by
  have hF : a*a ≤ capFlatN a b c := by
    simp only [capFlatN, dimSumN]; exact Nat.mul_le_mul (by omega) (by omega)
  have hG : b*b ≤ capGenN a b c := by
    simp only [capGenN, dimSumN]; exact Nat.mul_le_mul (by omega) (by omega)
  have h1 : (a*a)*(a*a) ≤ capFlatN a b c * capFlatN a b c := Nat.mul_le_mul hF hF
  have h2 : (a*a)*(b*b+1)*(a*a) ≤ capFlatN a b c * (capGenN a b c + 1) * capFlatN a b c :=
    Nat.mul_le_mul (Nat.mul_le_mul hF (by omega)) hF
  have hchain : prefixN a b c ≤ secondFamilyN a b c := by
    simp only [secondFamilyN, transposedN, poweredN, sortedN]; omega
  have hin : Problem18ClaudeIMPLoad20261001.inStart (a*a) ((a*a)*(b*b+1)) =
      5 + a*a + (a*a)*(a*a) + (a*a)*(a*a) + (a*a)*(b*b+1)*(a*a) := by
    unfold Problem18ClaudeIMPLoad20261001.inStart Problem18ClaudeIMPPivot20261001.rowStart; ring
  have hpre : prefixN a b c = (5 + capFlatN a b c + capFlatN a b c * capFlatN a b c +
      capFlatN a b c * (capGenN a b c + 1) * capFlatN a b c) +
      (5 + capFlatN a b c + capFlatN a b c * capFlatN a b c +
      capFlatN a b c * (capGenN a b c + 1) * capFlatN a b c) := rfl
  rw [hin]
  omega

/-- The decoded coordinate family of the raw-second lane. -/
noncomputable def secondFamily {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (a b c : Nat) (u : Bool) (q : Nat) (A : RectTensor a b c K) :
    Fin (b*b) → Mathproof.Problem18CoordinateAlgebra20261002.Mat F.e a a :=
  fun t => Mathproof.Problem18CoordinateCovariants20261002.second F.p
    (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
    (Mathproof.Problem18CoordinateCovariants20261002.tensor F.e a b c (tensorCoordinates F A))
    (finProdFinEquiv.symm t)

noncomputable def secondLaneCost {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)
    (a b c : Nat) (u : Bool) (q : Nat) : Nat :=
  20 + Mathproof.Problem18IMPAssignments20261002.cost bufferBindings +
    powerCost F u q (a*b*c) + Problem18P36LargeSecondRuntime20261004.programCost F a b c +
    (Mathproof.Problem18IMPAssignments20261002.cost secondABI +
      Problem18IMPAlgebraDenseGeneration20261002.budget F a (b*b))

theorem second_lane_run {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K) {W Sn a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {σ : Env}
    (h : PostGather F W Sn a b c u q A σ) :
    ∃ τ, Run W secondCovariantLane σ τ (secondLaneCost F a b c u q) ∧
      Problem18ClaudeIMPSlots20261001.Slots F canonical
        Problem18IMPAlgebraProductAppend20261002.q.WS Sn W τ ∧
      τ.vars Problem18IMPAlgebraGeneration20261002.result =
        (if Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
            (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
            (secondFamily F a b c u q A) then 1 else 0) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ3,hcont,hA,hin3,hout3⟩ := after_power h
  obtain ⟨τ4,hr4,hD,hin4,hout4⟩ := direct_run hA
  have hfam := hD.family
  have hH := hD.header
  have hW : (τ4.arrs canonical.mem).length < W := hD.valid.memory_word
  have hend := secondRight_le_layoutEnd a b c
  have hfit := hD.fit
  have hsnW := hD.sn_word
  have hSnLen : Sn ≤ (τ4.arrs canonical.mem).length := by
    rw [hD.length]; have := Nat.le_mul_of_pos_right Sn F.degree_pos; omega
  have hscr : secondScratchN a b c + 3 ≤ Sn := by
    simp only [secondScratchN, secondOutputN] at *; omega
  obtain ⟨c1,c2,c3,c4⟩ := slots_chain a b c
  have hFam := family_size_le a b c
  have hdA : τ4.vars Problem18P36LargeCovariantController20261003.dimA = a := hD.dims.1
  have hdB : τ4.vars Problem18P36LargeCovariantController20261003.dimB = b := hD.dims.2.1
  have hfam5 : 5 ≤ secondFamilyN a b c := by
    simp only [secondFamilyN, transposedN, poweredN, sortedN, prefixN, candEndN]; omega
  have hbb : b*b + 1 ≤ Sn := by
    have : b*b ≤ capGenN a b c := by
      simp only [capGenN, dimSumN]; exact Nat.mul_le_mul (by omega) (by omega)
    have : capGenN a b c * 1 ≤ capGenN a b c * capFlatN a b c :=
      Nat.mul_le_mul_left _ (by simp only [capFlatN, dimSumN]; nlinarith [hD.a_pos])
    have hR : secondRightN a b c = secondFamilyN a b c + capGenN a b c * capFlatN a b c := rfl
    omega
  have haa : a*a ≤ Sn := by
    have : a*a ≤ capFlatN a b c := by
      simp only [capFlatN, dimSumN]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [secondScratchN, secondOutputN] at hscr; omega
  have hpa : Pos τ4 secondSize := by
    show 1 ≤ τ4.vars _; rw [hdA]; exact hD.a_pos
  have hpb : Pos τ4 (.var Problem18P36LargeCovariantController20261003.dimB) := by
    show 1 ≤ τ4.vars _; rw [hdB]; exact hD.b_pos
  have nS : nom τ4 secondSize = a := by show τ4.vars _ = a; exact hdA
  have nG : nom τ4 secondGenerators = b*b := by
    show τ4.vars _ * τ4.vars _ = b*b; rw [hdB]
  have nF := nom_secondFamilySlot hH
  have nR := nom_secondRightSlot hH
  have nO := nom_secondOutputSlot hH
  have nC := nom_secondScratchSlot hH
  have nWS : nom τ4 (.add (.var canonical.e) (.lit 1)) = F.e + 1 := by
    show τ4.vars _ + 1 = _; rw [hH.e_reg]
  have hlenW : F.e + 1 < W := by
    have := hD.length; have := Nat.zero_le (Sn*F.e); omega
  -- ABI assignments
  have heval : ∀ p ∈ secondABI, p.2.evalB W τ4 = some (nom τ4 p.2) := by
    intro p hp
    simp only [secondABI, algebraBindings, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact evalB_pos τ4 _ ⟨by show 1 ≤ τ4.vars _; rw [hH.e_reg]; exact hH.e_pos, le_refl 1⟩
        (by rw [nWS]; exact hlenW)
    · exact evalB_pos τ4 _ ⟨hpa, hpa⟩ (by
        show nom τ4 secondSize * nom τ4 secondSize < W; rw [nS]; omega)
    · exact evalB_pos τ4 _ hpa (by rw [nS]; have : a ≤ a*a := Nat.le_mul_of_pos_left a hD.a_pos; omega)
    · exact evalB_lit (by omega)
    · exact evalB_pos τ4 _ ⟨hpb, hpb⟩ (by rw [nG]; omega)
    · exact evalB_pos τ4 _ (pos_secondFamilySlot hH) (by rw [nF]; omega)
    · exact evalB_pos τ4 _ (pos_secondRightSlot hH) (by rw [nR]; omega)
    · exact evalB_pos τ4 _ (pos_secondOutputSlot hH) (by rw [nO]; simp only [secondOutputN] at *; omega)
    · exact evalB_pos τ4 _ (pos_secondScratchSlot hH) (by rw [nC]; omega)
  have hrun5 := Mathproof.Problem18IMPAssignments20261002.run_assignments secondABI
    (nom τ4) τ4 heval secondABI_independent
  let γ := Mathproof.Problem18IMPAssignments20261002.applyValues secondABI (nom τ4) τ4
  obtain ⟨gWS,gN,gS,gB,gG,gGB,gR,gO,gC⟩ := secondABI_vars τ4 (nom τ4)
  have γarr : γ.arrs = τ4.arrs :=
    Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have γfr (x : String) (hx : x ∉ secondABI.map Prod.fst) : γ.vars x = τ4.vars x :=
    Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx
  have γe : γ.vars canonical.e = F.e := by
    rw [γfr _ (by simp [algebraBindings, canonical, Problem18IMPAlgebraProductAppend20261002.q,
      Problem18IMPAlgebraProductCall20261002.sizeReg, Problem18IMPAlgebraProductCall20261002.rightReg,
      Problem18IMPAlgebraProductCall20261002.outputReg, Problem18IMPAlgebraProductCall20261002.scratchReg,
      Problem18IMPAlgebraCandidateStep20261002.basisCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorBase])]
    exact hH.e_reg
  have γmod : γ.vars canonical.modBase = 0 := by
    rw [γfr _ (by simp [algebraBindings, canonical, Problem18IMPAlgebraProductAppend20261002.q,
      Problem18IMPAlgebraProductCall20261002.sizeReg, Problem18IMPAlgebraProductCall20261002.rightReg,
      Problem18IMPAlgebraProductCall20261002.outputReg, Problem18IMPAlgebraProductCall20261002.scratchReg,
      Problem18IMPAlgebraCandidateStep20261002.basisCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorBase])]
    exact hD.modBase
  have γexp : γ.vars canonical.exp < W := by
    rw [γfr _ (by simp [algebraBindings, canonical, Problem18IMPAlgebraProductAppend20261002.q,
      Problem18IMPAlgebraProductCall20261002.sizeReg, Problem18IMPAlgebraProductCall20261002.rightReg,
      Problem18IMPAlgebraProductCall20261002.outputReg, Problem18IMPAlgebraProductCall20261002.scratchReg,
      Problem18IMPAlgebraCandidateStep20261002.basisCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorBase])]
    exact hD.exp_word
  have γp : γ.vars canonical.p = τ4.vars canonical.p := by
    apply γfr
    simp [algebraBindings, canonical, Problem18IMPAlgebraProductAppend20261002.q,
      Problem18IMPAlgebraProductCall20261002.sizeReg, Problem18IMPAlgebraProductCall20261002.rightReg,
      Problem18IMPAlgebraProductCall20261002.outputReg, Problem18IMPAlgebraProductCall20261002.scratchReg,
      Problem18IMPAlgebraCandidateStep20261002.basisCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorCount,
      Problem18IMPAlgebraCandidateStep20261002.generatorBase]
  have γV : ValidMemory F W γ := validMemory_congr F hD.valid
    (by rw [γe]; exact hH.e_reg.symm) γp (by rw [γmod]; exact hD.modBase.symm) γarr
  have γlen : (γ.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by rw [γarr]; exact hD.length
  have γWS : γ.vars Problem18IMPAlgebraProductAppend20261002.q.WS = F.e + 1 := gWS.trans nWS
  have hslots := Mathproof.Problem18P36NativeSlots20261004.slots_of_valid F γV γlen γWS γmod
    (by rw [γarr]; exact hD.scratch_len) γexp hsnW
  have hall : AlgebraAllocation F W Sn a (b*b) γ := by
    refine ⟨hslots, γmod, γWS, γlen, gS.trans nS, ?_, gB, gG.trans nG, by omega, by omega,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [gN]; show nom τ4 secondSize * nom τ4 secondSize = a*a; rw [nS]
    · rw [gGB, nF]; exact candidates_le a b c
    · rw [gGB, gR, nF, nR]
      have : b*b*(a*a) ≤ capGenN a b c * capFlatN a b c := by
        have := family_size_le a b c; have e : b*b*(a*a) = b*b*a*a := by ring
        omega
      simp only [secondRightN]; omega
    · rw [gR, gO, nR, nO]
      have : a*a ≤ capFlatN a b c := by
        simp only [capFlatN, dimSumN]; exact Nat.mul_le_mul (by omega) (by omega)
      simp only [secondOutputN]; omega
    · rw [gO, gC, nO, nC]
      have : a*a ≤ capFlatN a b c := by
        simp only [capFlatN, dimSumN]; exact Nat.mul_le_mul (by omega) (by omega)
      simp only [secondScratchN]; omega
    · rw [gC, nC]; exact hscr
  -- generator matrices
  let S := secondFamily F a b c u q A
  have hg : ∀ i : Fin (b*b),
      Problem18IMPAlgebraSlotProduct20261002.slotMatrix F
        Problem18IMPAlgebraProductAppend20261002.q.WS γ
        (γ.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase + i.val*(a*a)) a =
      Mathproof.Problem18CoordinateAlgebra20261002.decodeMatrix F (S i) := by
    intro i
    funext r s
    rcases hlm : finProdFinEquiv.symm i with ⟨l, m⟩
    have hi : i.val = l.val*b + m.val := by
      have := congrArg (fun x => (finProdFinEquiv x).val) hlm
      simp only [Equiv.apply_symm_apply] at this
      rw [this, finProdFinEquiv_apply_val]; ring
    have hdec : Mathproof.Problem18CoordinateAlgebra20261002.decodeMatrix F (S i) r s =
        Problem18LargeRootPredicate20261001.rawSecond u q A (l,m) r s := by
      show Mathproof.Problem18CoordinateAlgebra20261002.decodeMatrix F
        (Mathproof.Problem18CoordinateCovariants20261002.second F.p
          (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
          (Mathproof.Problem18CoordinateCovariants20261002.tensor F.e a b c
            (tensorCoordinates F A)) (finProdFinEquiv.symm i)) r s = _
      rw [Mathproof.Problem18CoordinateCovariants20261002.second_decode,
        Mathproof.Problem18CoordinateCovariants20261002.tensor_decode, hlm]
    rw [hdec, ← hfam l m r s]
    unfold Problem18IMPAlgebraSlotProduct20261002.slotMatrix
      Problem18ClaudeIMPSlots20261001.val
    rw [gGB, nF, γWS]
    have haddr : F.e + 1 + (secondFamilyN a b c + i.val*(a*a) + r.val*a + s.val)*F.e =
        physN F.e (secondFamilyN a b c) +
          F.e * Problem18P36LargeSecondRuntime20261004.flatIndex l m r s := by
      unfold physN Problem18P36LargeSecondRuntime20261004.flatIndex
      rw [hi]; ring
    rw [haddr]
    rfl
  obtain ⟨τ6,hcore,hslots6,hres,hin6,hout6⟩ :=
    Problem18IMPAlgebraDenseGeneration20261002.dense_generation_run F hall.ready
      hall.size hall.generators hall.generation_word
      (fun i => Mathproof.Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)) hg
  refine ⟨τ6, ?_, hslots6, ?_, ?_, ?_⟩
  · have hfp := hcont Problem18P36LargeCovariantController20261003.program τ4 _ hr4
    have hlane := hfp.seq (hrun5.seq hcore)
    exact hlane.mono (by unfold secondLaneCost; omega)
  · rw [hres, Problem18P36LargeAlgebraController20261003.generationCheck_eq_rankCheck F S]
  · rw [hin6, Mathproof.Problem18IMPAssignments20261002.applyValues_inp, hin4, hin3]
  · rw [hout6, Mathproof.Problem18IMPAssignments20261002.applyValues_out, hout4, hout3]

/-! ## Polynomial cost envelope -/

theorem bufferBindings_cost_le :
    Mathproof.Problem18IMPAssignments20261002.cost bufferBindings ≤ 100000 := by
  simp [Mathproof.Problem18IMPAssignments20261002.cost, bufferBindings, Expr.size, sortedBase,
    physicalSlot, sortedSlot, Mathproof.Problem18P36RoutedAssembly20261003.poweredBase,
    Mathproof.Problem18P36RoutedAssembly20261003.transposedBase, poweredSlot, transposedSlot,
    secondFamilySlot, secondRightSlot, tensorSlots, algebraPrefix, candidateEnd, capFlat,
    capGen, dimSum]

theorem secondABI_cost_le :
    Mathproof.Problem18IMPAssignments20261002.cost secondABI ≤ 100000 := by
  simp [Mathproof.Problem18IMPAssignments20261002.cost, secondABI, algebraBindings, Expr.size,
    secondSize, secondGenerators, dA, dB, secondFamilySlot, secondRightSlot, secondOutputSlot,
    secondScratchSlot, transposedSlot, poweredSlot, sortedSlot, algebraPrefix, candidateEnd,
    capFlat, capGen, dimSum, tensorSlots]

theorem secondLaneCost_le {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K) {N a b c : Nat} {u : Bool} {q : Nat}
    (hN : 1 ≤ N) (he : F.e ≤ N) (hp : F.p.size ≤ N) (hq : q.size ≤ N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    secondLaneCost F a b c u q ≤ 10^41 * N^40 := by
  have hPB : 10^40 ≤ Mathproof.Problem18P36LargeCostBounds20261004.phaseBound N := by
    unfold Mathproof.Problem18P36LargeCostBounds20261004.phaseBound
    have : 1 ≤ N^40 := Nat.one_le_pow _ _ hN
    nlinarith
  have h1 := bufferBindings_cost_le
  have h2 := secondABI_cost_le
  have hx : (adjointExp u q).size ≤ N := by
    unfold adjointExp; cases u
    · simp; omega
    · simpa using hq
  have habc : a*b*c ≤ N*N*N := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have hpow : powerCost F u q (a*b*c) ≤ Mathproof.Problem18P36LargeCostBounds20261004.phaseBound N := by
    unfold powerCost
    exact Mathproof.Problem18P36LargeCostBounds20261004.power_map_cost_le hN he hx habc
  have hprog := Mathproof.Problem18P36LargeCostBounds20261004.second_program_cost_le F hN he ha hb hc
  have hdense := (Mathproof.Problem18P36LargeCostBounds20261004.dense_budget_le F hN he hp ha hb).1
  have hten : 10 * Mathproof.Problem18P36LargeCostBounds20261004.phaseBound N = 10^41 * N^40 := by
    unfold Mathproof.Problem18P36LargeCostBounds20261004.phaseBound; ring
  unfold secondLaneCost
  omega

end Mathproof.Problem18P36LargeSecondLane20261004
end

-- Module 1051/1686: Mathproof.Meta.Problem18P36LargeFirstPrep20261004
section
/-!
# P36 large route: raw-first preparation

Execution of the literal prefix
`firstGramProgram ; configureFirstController ; initializeOne`
from the post-gather state: adjoint exponent, Gram buffer registers, powered
copy, runtime transpose, Gram product `(A^q)ᵀ·A`, power/trace ABI, and the
field one.  The endpoint is the post-gather state again together with the
framed input contract `FullProgramInputF` of the certified raw-first
power/trace controller.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeFirstPrep20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36PosEval20261004

/-! ## Numeric layout -/

section numeric

theorem physN_le {e s t : Nat} (h : s ≤ t) : physN e s ≤ physN e t := by
  unfold physN; have := Nat.mul_le_mul_right e h; pomega

theorem physN_add (e s t : Nat) : physN e (s+t) = physN e s + t*e := by
  unfold physN; ring

theorem layout_chain (a b c : Nat) :
    sortedN a b c + a*b*c = poweredN a b c ∧
    poweredN a b c + a*b*c = transposedN a b c ∧
    transposedN a b c + a*b*c = firstGramN a b c ∧
    firstGramN a b c + (a+b+c)*(a+b+c)*((a+b+c)*(a+b+c)) = firstPowerN a b c ∧
    firstPowerN a b c + (2*(a+b+c))*((a+b+c)*(a+b+c)*((a+b+c)*(a+b+c))) =
      firstProductWorkN a b c ∧
    firstProductWorkN a b c + 3 = firstOneN a b c ∧
    firstOneN a b c + 1 = firstFamilyN a b c ∧
    firstFamilyN a b c + (a+b+c)*(a+b+c)*((a+b+c)*(a+b+c)) = firstScratchN a b c ∧
    firstScratchN a b c + 3 = firstRightN a b c ∧
    firstRightN a b c ≤ layoutEndN a b c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [sortedN, poweredN, transposedN, firstGramN, firstPowerN, firstProductWorkN,
      firstOneN, firstScratchN, firstFamilyN, firstRightN, firstOutputN, firstAlgScratchN,
      layoutEndN, tensorN, capSqN, capFlatN, capGenN, dimSumN, firstPowerCapN] <;> pomega

/-- The modulus/gap prefix `e+1` precedes every slot. -/
theorem physN_ge (e s : Nat) : e + 1 ≤ physN e s := by unfold physN; pomega

end numeric

/-! ## Nominal values of the layout expressions -/

section nominal

variable (τ : Env) {a b c : Nat}

theorem nom_slots
    (hs : τ.vars "a" + τ.vars "b" + τ.vars "c" = a+b+c)
    (hp : τ.vars "a" * τ.vars "b" * τ.vars "c" = a*b*c) :
    nom τ sortedSlot = sortedN a b c ∧
    nom τ poweredSlot = poweredN a b c ∧
    nom τ transposedSlot = transposedN a b c ∧
    nom τ firstGramSlot = firstGramN a b c ∧
    nom τ firstPowerSlot = firstPowerN a b c ∧
    nom τ firstProductWorkSlot = firstProductWorkN a b c ∧
    nom τ firstOneSlot = firstOneN a b c ∧
    nom τ firstScratchSlot = firstScratchN a b c ∧
    nom τ firstFamilySlot = firstFamilyN a b c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  · simp only [sortedSlot, poweredSlot, transposedSlot, firstGramSlot, firstPowerSlot,
      firstProductWorkSlot, firstOneSlot, firstScratchSlot, firstFamilySlot,
      algebraPrefix, candidateEnd, capFlat, capGen, capSq, dimSum, tensorSlots,
      firstPowerCapacity, Expr.add, Expr.mul, nom]
    simp only [hs, hp]
    simp only [sortedN, poweredN, transposedN, firstGramN, firstPowerN, firstProductWorkN,
      firstOneN, firstScratchN, firstFamilyN, prefixN, candEndN, capFlatN, capGenN, capSqN,
      dimSumN, tensorN, firstPowerCapN] <;> try ring

theorem pos_slots (ha : 1 ≤ τ.vars "a") (hb : 1 ≤ τ.vars "b") (hc : 1 ≤ τ.vars "c") :
    Pos τ sortedSlot ∧ Pos τ poweredSlot ∧ Pos τ transposedSlot ∧
    Pos τ firstGramSlot ∧ Pos τ firstPowerSlot ∧ Pos τ firstProductWorkSlot ∧
    Pos τ firstOneSlot ∧ Pos τ firstScratchSlot ∧ Pos τ firstFamilySlot := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  · simp only [sortedSlot, poweredSlot, transposedSlot, firstGramSlot, firstPowerSlot,
      firstProductWorkSlot, firstOneSlot, firstScratchSlot, firstFamilySlot,
      algebraPrefix, candidateEnd, capFlat, capGen, capSq, dimSum, tensorSlots,
      firstPowerCapacity, Expr.add, Expr.mul, Pos]
    simp [ha, hb, hc]

/-- One bound evaluates a physical slot address. -/
theorem phys_eval {B e n : Nat} (X : Expr) (hX : Pos τ X) (hn : nom τ X = n)
    (he : τ.vars canonical.e = e) (he1 : 1 ≤ e) (hB : physN e n < B) :
    (physicalSlot X).evalB B τ = some (physN e n) := by
  have hpos : Pos τ (physicalSlot X) := by
    simp only [physicalSlot, Expr.add, Expr.mul, Pos]
    exact ⟨⟨by rw [he]; exact he1, le_refl 1⟩, hX, by rw [he]; exact he1⟩
  have hnom : nom τ (physicalSlot X) = physN e n := by
    simp only [physicalSlot, Expr.add, Expr.mul, nom, hn, he, physN]
  rw [← hnom]
  exact evalB_pos τ _ hpos (by rw [hnom]; exact hB)

end nominal

/-! ## Generic assignment stage over positive expressions -/

theorem assignPos_run {B : Nat} (xs : List (String × Expr)) (τ : Env)
    (hpos : ∀ p ∈ xs, Pos τ p.2) (hlt : ∀ p ∈ xs, nom τ p.2 < B)
    (hfree : Mathproof.Problem18IMPAssignments20261002.Independent xs) :
    Run B (seqAssignments xs) τ
      (Mathproof.Problem18IMPAssignments20261002.applyValues xs (nom τ) τ)
      (Mathproof.Problem18IMPAssignments20261002.cost xs) :=
  Mathproof.Problem18IMPAssignments20261002.run_assignments xs (nom τ) τ
    (fun p hp => evalB_pos τ p.2 (hpos p hp) (hlt p hp)) hfree

/-! ## Stage 1: adjoint exponent -/

def adjointExp (u : Bool) (q : Nat) : Nat := if u then q else 1

theorem adjoint_run {W : Nat} (σ : Env) (u : Bool) (q : Nat)
    (hu : σ.vars "u" = u.toNat) (hqr : σ.vars "q" = q) (hq : q < W) (h1 : 1 < W) :
    Run W installAdjointExponent σ (σ.setVar canonical.exp (adjointExp u q)) 20 := by
  have hub : σ.vars "u" < W := by rw [hu]; cases u <;> simp <;> pomega
  have e := evalB_condEq (evalB_var (σ:=σ) (x:="u") hub) (evalB_lit h1)
  cases u with
  | false =>
      have hc : (Cond.eq (.var "u") (.lit 1)).evalB W σ = some false := by
        rw [e, hu]; rfl
      have hr := Run.ite_false (c:=.assign canonical.exp (.var "q")) hc
        (Run.assign (x:=canonical.exp) (σ:=σ) (evalB_lit h1))
      exact hr.mono (by simp [Cond.size, Expr.size])
  | true =>
      have hc : (Cond.eq (.var "u") (.lit 1)).evalB W σ = some true := by
        rw [e, hu]; rfl
      have eq : (Expr.var "q").evalB W σ = some q := by
        rw [← hqr]; exact evalB_var (by rw [hqr]; exact hq)
      have hr := Run.ite_true (d:=.assign canonical.exp (.lit 1)) hc
        (Run.assign (x:=canonical.exp) (σ:=σ) eq)
      exact hr.mono (by simp [Cond.size, Expr.size])

/-! ## Basic consequences of the post-gather state -/

section post

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem pg_len_lt (h : PostGather F W Sn a b c u q A σ) :
    F.e + 1 + Sn*F.e < W := by
  have := h.valid.memory_word; rw [h.length] at this; exact this

/-- Every slot below `Sn` (and its whole extent) lies in native memory. -/
theorem pg_phys_le (h : PostGather F W Sn a b c u q A σ) {n : Nat}
    (hn : n ≤ Sn) : physN F.e n ≤ F.e + 1 + Sn*F.e := by
  have := physN_le (e:=F.e) hn; unfold physN at this ⊢; pomega

theorem pg_layout_le (h : PostGather F W Sn a b c u q A σ) :
    firstRightN a b c ≤ Sn := by
  have hc := layout_chain a b c
  have := h.fit
  pomega

end post

/-! ## Assignment bookkeeping -/

theorem applyValues_get (xs : List (String × Expr)) (v : Expr → Nat) (σ : Env)
    (x : String) (e : Expr) (hmem : (x,e) ∈ xs) (hnd : (xs.map Prod.fst).Nodup) :
    (Mathproof.Problem18IMPAssignments20261002.applyValues xs v σ).vars x = v e := by
  induction xs generalizing σ with
  | nil => simp at hmem
  | cons p xs ih =>
      rw [Mathproof.Problem18IMPAssignments20261002.applyValues_cons]
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hp | hp
      · subst hp
        rw [Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ hnd.1]
        simp
      · exact ih _ hp hnd.2

/-- Header registers shared by every stage. -/
structure Hdr (σ τ : Env) : Prop where
  a : τ.vars "a" = σ.vars "a"
  b : τ.vars "b" = σ.vars "b"
  c : τ.vars "c" = σ.vars "c"
  e : τ.vars canonical.e = σ.vars canonical.e
  dA : τ.vars Problem18P36LargeCovariantController20261003.dimA =
    σ.vars Problem18P36LargeCovariantController20261003.dimA
  dB : τ.vars Problem18P36LargeCovariantController20261003.dimB =
    σ.vars Problem18P36LargeCovariantController20261003.dimB
  dC : τ.vars Problem18P36LargeCovariantController20261003.dimC =
    σ.vars Problem18P36LargeCovariantController20261003.dimC
  u : τ.vars "u" = σ.vars "u"
  q : τ.vars "q" = σ.vars "q"
  mb : τ.vars canonical.modBase = σ.vars canonical.modBase
  p : τ.vars canonical.p = σ.vars canonical.p

def hdrNames : List String :=
  ["a","b","c",canonical.e,
   Problem18P36LargeCovariantController20261003.dimA,
   Problem18P36LargeCovariantController20261003.dimB,
   Problem18P36LargeCovariantController20261003.dimC,
   "u","q",canonical.modBase,canonical.p]

theorem Hdr.refl (σ : Env) : Hdr σ σ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Registers outside a written set keep the header. -/
theorem Hdr.of_vars {σ τ ρ : Env} (h : Hdr σ τ) (P : String → Prop)
    (hf : ∀ x, ¬ P x → ρ.vars x = τ.vars x) (hL : ∀ x ∈ hdrNames, ¬ P x) :
    Hdr σ ρ :=
  ⟨(hf _ (hL _ (by simp [hdrNames]))).trans h.a, (hf _ (hL _ (by simp [hdrNames]))).trans h.b,
    (hf _ (hL _ (by simp [hdrNames]))).trans h.c, (hf _ (hL _ (by simp [hdrNames]))).trans h.e,
    (hf _ (hL _ (by simp [hdrNames]))).trans h.dA, (hf _ (hL _ (by simp [hdrNames]))).trans h.dB,
    (hf _ (hL _ (by simp [hdrNames]))).trans h.dC, (hf _ (hL _ (by simp [hdrNames]))).trans h.u,
    (hf _ (hL _ (by simp [hdrNames]))).trans h.q, (hf _ (hL _ (by simp [hdrNames]))).trans h.mb,
    (hf _ (hL _ (by simp [hdrNames]))).trans h.p⟩

section hdr

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem pg_hdr_nom (h : PostGather F W Sn a b c u q A σ) {τ : Env}
    (hτ : Hdr σ τ) :
    nom τ sortedSlot = sortedN a b c ∧
    nom τ poweredSlot = poweredN a b c ∧
    nom τ transposedSlot = transposedN a b c ∧
    nom τ firstGramSlot = firstGramN a b c ∧
    nom τ firstPowerSlot = firstPowerN a b c ∧
    nom τ firstProductWorkSlot = firstProductWorkN a b c ∧
    nom τ firstOneSlot = firstOneN a b c ∧
    nom τ firstScratchSlot = firstScratchN a b c ∧
    nom τ firstFamilySlot = firstFamilyN a b c :=
  nom_slots τ (by rw [hτ.a, hτ.b, hτ.c]; exact h.hdr_sum)
    (by rw [hτ.a, hτ.b, hτ.c]; exact h.hdr_prod)

theorem pg_hdr_pos (h : PostGather F W Sn a b c u q A σ) {τ : Env}
    (hτ : Hdr σ τ) :
    Pos τ sortedSlot ∧ Pos τ poweredSlot ∧ Pos τ transposedSlot ∧
    Pos τ firstGramSlot ∧ Pos τ firstPowerSlot ∧ Pos τ firstProductWorkSlot ∧
    Pos τ firstOneSlot ∧ Pos τ firstScratchSlot ∧ Pos τ firstFamilySlot :=
  pos_slots τ (by rw [hτ.a]; exact h.hdr_pos.1) (by rw [hτ.b]; exact h.hdr_pos.2.1)
    (by rw [hτ.c]; exact h.hdr_pos.2.2)

theorem pg_e_reg (h : PostGather F W Sn a b c u q A σ) {τ : Env}
    (hτ : Hdr σ τ) : τ.vars canonical.e = F.e := by
  rw [hτ.e]; exact h.valid.degree

theorem pg_phys_nom (h : PostGather F W Sn a b c u q A σ) {τ : Env}
    (hτ : Hdr σ τ) (X : Expr) (n : Nat) (hn : nom τ X = n) :
    nom τ (physicalSlot X) = physN F.e n := by
  simp only [physicalSlot, Expr.add, Expr.mul, nom, hn, pg_e_reg F h hτ, physN]

theorem pg_phys_pos (h : PostGather F W Sn a b c u q A σ) {τ : Env}
    (hτ : Hdr σ τ) (X : Expr) (hX : Pos τ X) : Pos τ (physicalSlot X) := by
  simp only [physicalSlot, Expr.add, Expr.mul, Pos]
  have := pg_e_reg F h hτ
  have := F.degree_pos
  exact ⟨⟨by pomega, le_refl 1⟩, hX, by pomega⟩

end hdr

/-! ## Stage 2: Gram buffer registers -/

def xsGram : List (String × Expr) :=
  [(Problem18P36LargeCovariantController20261003.sourceBase, sortedBase),
   (Problem18P36LargeCovariantController20261003.poweredBase, poweredBase),
   (Problem18P36LargeCovariantController20261003.transposedBase, transposedBase),
   (Problem18P36LargeCovariantController20261003.familyBase,
     physicalSlot firstGramSlot),
   (Problem18P36LargeCovariantController20261003.scratchBase,
     physicalSlot firstPowerSlot)]

theorem configureFirstGramBuffers_eq : configureFirstGramBuffers = seqAssignments xsGram := rfl

def gramBufferCost : Nat := Mathproof.Problem18IMPAssignments20261002.cost xsGram

section stage2

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem buffers_run (h : PostGather F W Sn a b c u q A σ) {τ : Env} (hτ : Hdr σ τ) :
    ∃ τ2, Run W configureFirstGramBuffers τ τ2 gramBufferCost ∧
      τ2.arrs = τ.arrs ∧ τ2.inp = τ.inp ∧ τ2.out = τ.out ∧
      (∀ x ∉ xsGram.map Prod.fst, τ2.vars x = τ.vars x) ∧
      τ2.vars Problem18P36LargeCovariantController20261003.sourceBase =
        physN F.e (sortedN a b c) ∧
      τ2.vars Problem18P36LargeCovariantController20261003.poweredBase =
        physN F.e (poweredN a b c) ∧
      τ2.vars Problem18P36LargeCovariantController20261003.transposedBase =
        physN F.e (transposedN a b c) ∧
      τ2.vars Problem18P36LargeCovariantController20261003.familyBase =
        physN F.e (firstGramN a b c) ∧
      τ2.vars Problem18P36LargeCovariantController20261003.scratchBase =
        physN F.e (firstPowerN a b c) := by
  obtain ⟨n1,n2,n3,n4,n5,-,-,-,-⟩ := pg_hdr_nom F h hτ
  obtain ⟨p1,p2,p3,p4,p5,-,-,-,-⟩ := pg_hdr_pos F h hτ
  have hc := layout_chain a b c
  have hlay := pg_layout_le F h
  have hlen := pg_len_lt F h
  have lt (n : Nat) (hn : n ≤ Sn) : physN F.e n < W :=
    lt_of_le_of_lt (pg_phys_le F h hn) hlen
  have hnd : (xsGram.map Prod.fst).Nodup := by decide
  have hpos : ∀ p ∈ xsGram, Pos τ p.2 := by
    intro p hp
    simp only [xsGram, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact pg_phys_pos F h hτ _ p1 | exact pg_phys_pos F h hτ _ p2
      | exact pg_phys_pos F h hτ _ p3 | exact pg_phys_pos F h hτ _ p4
      | exact pg_phys_pos F h hτ _ p5
  have v1 := pg_phys_nom F h hτ _ _ n1
  have v2 := pg_phys_nom F h hτ _ _ n2
  have v3 := pg_phys_nom F h hτ _ _ n3
  have v4 := pg_phys_nom F h hτ _ _ n4
  have v5 := pg_phys_nom F h hτ _ _ n5
  have hlt : ∀ p ∈ xsGram, nom τ p.2 < W := by
    intro p hp
    simp only [xsGram, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · simp only [sortedBase]; rw [v1]; exact lt _ (by pomega)
    · simp only [poweredBase]; rw [v2]; exact lt _ (by pomega)
    · simp only [transposedBase]; rw [v3]; exact lt _ (by pomega)
    · rw [v4]; exact lt _ (by pomega)
    · rw [v5]; exact lt _ (by pomega)
  have hfree : Mathproof.Problem18IMPAssignments20261002.Independent xsGram := by
    intro p hp r hr
    simp only [xsGram, List.mem_cons, List.not_mem_nil, or_false] at hp hr
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      simp [Problem18ClaudeIMPSlots20261001.NoVar, sortedBase, poweredBase, transposedBase,
        physicalSlot, sortedSlot, poweredSlot, transposedSlot, firstGramSlot, firstPowerSlot,
        algebraPrefix, candidateEnd, capFlat, capGen, capSq, dimSum, tensorSlots,
        Problem18P36LargeCovariantController20261003.sourceBase,
        Problem18P36LargeCovariantController20261003.poweredBase,
        Problem18P36LargeCovariantController20261003.transposedBase,
        Problem18P36LargeCovariantController20261003.familyBase,
        Problem18P36LargeCovariantController20261003.scratchBase, canonical]
  let τ2 := Mathproof.Problem18IMPAssignments20261002.applyValues xsGram (nom τ) τ
  have get (x : String) (X : Expr) (hm : (x,X) ∈ xsGram) : τ2.vars x = nom τ X :=
    applyValues_get xsGram (nom τ) τ x X hm hnd
  refine ⟨τ2, ?_, Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _,
    fun x hx => Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [configureFirstGramBuffers_eq]
    exact assignPos_run xsGram τ hpos hlt hfree
  · rw [get Problem18P36LargeCovariantController20261003.sourceBase sortedBase (by simp [xsGram])]; exact v1
  · rw [get Problem18P36LargeCovariantController20261003.poweredBase poweredBase (by simp [xsGram])]; exact v2
  · rw [get Problem18P36LargeCovariantController20261003.transposedBase transposedBase (by simp [xsGram])]; exact v3
  · rw [get Problem18P36LargeCovariantController20261003.familyBase (physicalSlot firstGramSlot) (by simp [xsGram])]; exact v4
  · rw [get Problem18P36LargeCovariantController20261003.scratchBase (physicalSlot firstPowerSlot) (by simp [xsGram])]; exact v5

end stage2

/-! ## Stage 3: powered copy -/

section stage3

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem powered_stage {W a b c src dst : Nat} (τ : Env) (hv : ValidMemory F W τ)
    (hsrc : τ.vars Problem18P36LargeCovariantController20261003.sourceBase = src)
    (hdst : τ.vars Problem18P36LargeCovariantController20261003.poweredBase = dst)
    (ha : τ.vars Problem18P36LargeCovariantController20261003.dimA = a)
    (hb : τ.vars Problem18P36LargeCovariantController20261003.dimB = b)
    (hc : τ.vars Problem18P36LargeCovariantController20261003.dimC = c)
    (ha1 : 0 < a) (hb1 : 0 < b) (hc1 : 0 < c) (hn : c*(a*b) < W)
    (hexp : τ.vars canonical.exp < W) (hsrcW : src < W) (hdstW : dst < W)
    (hS : src + F.e*(c*(a*b)) ≤ dst)
    (hD : dst + F.e*(c*(a*b)) ≤ (τ.arrs canonical.mem).length)
    (hmod : τ.vars canonical.modBase + F.e ≤ src) :
    ∃ τ3, Run W Problem18P36LargeCovariantController20261003.preparePowered τ τ3
        (10 + (Problem18IMPMatrixPowerMap20261001.stepCost F.e (τ.vars canonical.exp) + 4) *
          (c*(a*b)) + 6) ∧
      Problem18IMPMatrixPowerMap20261001.Invariant F W
        (Problem18P36LargeCovariantController20261003.powerInstalled τ src dst (c*(a*b)))
        τ3 ∧
      τ3.vars Problem18IMPMatrixPowerMap20261001.index = c*(a*b) := by
  let ρ := Problem18P36LargeCovariantController20261003.powerInstalled τ src dst (c*(a*b))
  have hρ : ∀ x, x ≠ Problem18IMPMatrixPowerMap20261001.inputBase →
      x ≠ Problem18IMPMatrixPowerMap20261001.outputBase →
      x ≠ Problem18IMPMatrixPowerMap20261001.count → ρ.vars x = τ.vars x := by
    intro x h1 h2 h3
    simp [ρ, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1, h1, h2, h3]
  have hin : ρ.vars Problem18IMPMatrixPowerMap20261001.inputBase = src := by
    simp [ρ, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1,
      Problem18IMPMatrixPowerMap20261001.inputBase,
      Problem18IMPMatrixPowerMap20261001.outputBase,
      Problem18IMPMatrixPowerMap20261001.count]
  have hout : ρ.vars Problem18IMPMatrixPowerMap20261001.outputBase = dst := by
    simp [ρ, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1,
      Problem18IMPMatrixPowerMap20261001.outputBase,
      Problem18IMPMatrixPowerMap20261001.count]
  have hcnt : ρ.vars Problem18IMPMatrixPowerMap20261001.count = c*(a*b) := by
    simp [ρ, Problem18P36LargeCovariantController20261003.powerInstalled]
  have hexpρ : ρ.vars canonical.exp = τ.vars canonical.exp := hρ _ (by decide) (by decide) (by decide)
  have hmodρ : ρ.vars canonical.modBase = τ.vars canonical.modBase :=
    hρ _ (by decide) (by decide) (by decide)
  have hvρ : ValidMemory F W ρ := by
    simp only [ρ, Problem18P36LargeCovariantController20261003.powerInstalled,
      Problem18P36LargeCovariantController20261003.powerS2,
      Problem18P36LargeCovariantController20261003.powerS1]
    repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
    all_goals first | exact hv | decide
  have hlen : (ρ.arrs canonical.mem).length = (τ.arrs canonical.mem).length := rfl
  have hinput : Problem18IMPMatrixPowerMap20261001.Input F W ρ := by
    refine ⟨hvρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcnt]; exact hn
    · rw [hexpρ]; exact hexp
    · rw [hin, hcnt, hlen]; pomega
    · rw [hout, hcnt, hlen]; exact hD
    · rw [hin, hout, hcnt]; exact Or.inr hS
    · rw [hout, hcnt, hmodρ]; exact Or.inr (by pomega)
  have e1 : (Expr.var Problem18P36LargeCovariantController20261003.sourceBase).evalB W τ =
      some src := by rw [← hsrc]; exact evalB_var (by rw [hsrc]; exact hsrcW)
  have e2 : (Expr.var Problem18P36LargeCovariantController20261003.poweredBase).evalB W
      (Problem18P36LargeCovariantController20261003.powerS1 τ src) = some dst := by
    have : (Problem18P36LargeCovariantController20261003.powerS1 τ src).vars
        Problem18P36LargeCovariantController20261003.poweredBase = dst := by
      simp [Problem18P36LargeCovariantController20261003.powerS1,
        Problem18IMPMatrixPowerMap20261001.inputBase,
        Problem18P36LargeCovariantController20261003.poweredBase]
      exact hdst
    rw [← this]; exact evalB_var (by rw [this]; exact hdstW)
  have e3 : (Expr.mul Problem18P36LargeCovariantController20261003.exC
      (.mul Problem18P36LargeCovariantController20261003.exA
        Problem18P36LargeCovariantController20261003.exB)).evalB W
      (Problem18P36LargeCovariantController20261003.powerS2 τ src dst) = some (c*(a*b)) := by
    let ξ := Problem18P36LargeCovariantController20261003.powerS2 τ src dst
    have hx : ∀ x, x ≠ Problem18IMPMatrixPowerMap20261001.inputBase →
        x ≠ Problem18IMPMatrixPowerMap20261001.outputBase → ξ.vars x = τ.vars x := by
      intro x h1 h2
      simp [ξ, Problem18P36LargeCovariantController20261003.powerS2,
        Problem18P36LargeCovariantController20261003.powerS1, h1, h2]
    have xa : ξ.vars Problem18P36LargeCovariantController20261003.dimA = a :=
      (hx _ (by decide) (by decide)).trans ha
    have xb : ξ.vars Problem18P36LargeCovariantController20261003.dimB = b :=
      (hx _ (by decide) (by decide)).trans hb
    have xc : ξ.vars Problem18P36LargeCovariantController20261003.dimC = c :=
      (hx _ (by decide) (by decide)).trans hc
    have hpos : Pos ξ (Expr.mul Problem18P36LargeCovariantController20261003.exC
        (.mul Problem18P36LargeCovariantController20261003.exA
          Problem18P36LargeCovariantController20261003.exB)) := by
      simp only [Problem18P36LargeCovariantController20261003.exA,
        Problem18P36LargeCovariantController20261003.exB,
        Problem18P36LargeCovariantController20261003.exC, Expr.mul, Pos, xa, xb, xc]
      pomega
    have hnom : nom ξ (Expr.mul Problem18P36LargeCovariantController20261003.exC
        (.mul Problem18P36LargeCovariantController20261003.exA
          Problem18P36LargeCovariantController20261003.exB)) = c*(a*b) := by
      simp only [Problem18P36LargeCovariantController20261003.exA,
        Problem18P36LargeCovariantController20261003.exB,
        Problem18P36LargeCovariantController20261003.exC, Expr.mul, nom, xa, xb, xc]
    rw [← hnom]; exact evalB_pos ξ _ hpos (by rw [hnom]; exact hn)
  obtain ⟨τ3, hr, hI, hidx⟩ :=
    Problem18P36LargeCovariantController20261003.preparePowered_run F e1 e2 e3 hinput
  refine ⟨τ3, ?_, hI, hidx⟩
  have : ρ.vars canonical.exp = τ.vars canonical.exp := hexpρ
  simpa [ρ, this] using hr

end stage3

/-! ## Stage 4: transpose ABI -/

def xsTranspose : List (String × Expr) :=
  [(canonical.aBase, poweredBase),
   (canonical.outBase, transposedBase),
   (Problem18IMPMatrixTranspose20261001.rowCount,
     .var Problem18P36LargeCovariantController20261003.dimC),
   (Problem18IMPMatrixTranspose20261001.colCount,
     .mul (.var Problem18P36LargeCovariantController20261003.dimA)
       (.var Problem18P36LargeCovariantController20261003.dimB)),
   (Problem18IMPMatrixTranspose20261001.total,
     .mul (.var canonical.e)
       (.mul (.var Problem18P36LargeCovariantController20261003.dimC)
         (.mul (.var Problem18P36LargeCovariantController20261003.dimA)
           (.var Problem18P36LargeCovariantController20261003.dimB))))]

theorem configureTransposeFrom_eq :
    configureTransposeFrom poweredBase = seqAssignments xsTranspose := rfl

def transposeConfigCost : Nat := Mathproof.Problem18IMPAssignments20261002.cost xsTranspose

section stage4

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem pg_dims (h : PostGather F W Sn a b c u q A σ) {τ : Env} (hτ : Hdr σ τ) :
    τ.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
    τ.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
    τ.vars Problem18P36LargeCovariantController20261003.dimC = c :=
  ⟨hτ.dA.trans h.dims.1, hτ.dB.trans h.dims.2.1, hτ.dC.trans h.dims.2.2⟩

/-- Tensor-sized regions fit the layout. -/
theorem pg_tensor_le (_h : PostGather F W Sn a b c u q A σ) :
    physN F.e (sortedN a b c) + F.e*(c*(a*b)) = physN F.e (poweredN a b c) ∧
    physN F.e (poweredN a b c) + F.e*(c*(a*b)) = physN F.e (transposedN a b c) ∧
    physN F.e (transposedN a b c) + F.e*(c*(a*b)) = physN F.e (firstGramN a b c) := by
  have hc := layout_chain a b c
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc.1, physN_add]; try ring
  · rw [← hc.2.1, physN_add]; try ring
  · rw [← hc.2.2.1, physN_add]; try ring

theorem pg_small (h : PostGather F W Sn a b c u q A σ) :
    F.e*(c*(a*b)) < W ∧ c*(a*b) < W ∧ a*b < W ∧ a < W ∧ b < W ∧ c < W ∧ F.e < W := by
  have ht := pg_tensor_le F h
  have hl := pg_layout_le F h
  have hc := layout_chain a b c
  have hle := pg_phys_le F h (n := firstGramN a b c) (by pomega)
  have hlen := pg_len_lt F h
  have he := F.degree_pos
  have ha := h.a_pos; have hb := h.b_pos; have hc0 := h.c_pos
  have h1 : F.e*(c*(a*b)) < W := by pomega
  have h2 : c*(a*b) ≤ F.e*(c*(a*b)) := Nat.le_mul_of_pos_left _ he
  have h3 : a*b ≤ c*(a*b) := Nat.le_mul_of_pos_left _ hc0
  have h4 : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
  have h5 : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have h6 : c ≤ c*(a*b) := Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hb)
  have h7 : F.e ≤ F.e*(c*(a*b)) := Nat.le_mul_of_pos_right _ (by positivity)
  pomega

theorem transposeConfig_run (h : PostGather F W Sn a b c u q A σ) {τ : Env}
    (hτ : Hdr σ τ) :
    ∃ τ4, Run W (configureTransposeFrom poweredBase) τ τ4 transposeConfigCost ∧
      τ4.arrs = τ.arrs ∧ τ4.inp = τ.inp ∧ τ4.out = τ.out ∧
      (∀ x ∉ xsTranspose.map Prod.fst, τ4.vars x = τ.vars x) ∧
      τ4.vars canonical.aBase = physN F.e (poweredN a b c) ∧
      τ4.vars canonical.outBase = physN F.e (transposedN a b c) ∧
      τ4.vars Problem18IMPMatrixTranspose20261001.rowCount = c ∧
      τ4.vars Problem18IMPMatrixTranspose20261001.colCount = a*b ∧
      τ4.vars Problem18IMPMatrixTranspose20261001.total = F.e*(c*(a*b)) := by
  obtain ⟨-,n2,n3,-,-,-,-,-,-⟩ := pg_hdr_nom F h hτ
  obtain ⟨-,p2,p3,-,-,-,-,-,-⟩ := pg_hdr_pos F h hτ
  obtain ⟨da,db,dc⟩ := pg_dims F h hτ
  have he := pg_e_reg F h hτ
  have hc := layout_chain a b c
  have hlay := pg_layout_le F h
  have hlen := pg_len_lt F h
  have hsm := pg_small F h
  have lt (n : Nat) (hn : n ≤ Sn) : physN F.e n < W :=
    lt_of_le_of_lt (pg_phys_le F h hn) hlen
  have ha := h.a_pos; have hb := h.b_pos; have hc0 := h.c_pos
  have hepos := F.degree_pos
  have hnd : (xsTranspose.map Prod.fst).Nodup := by decide
  have v2 := pg_phys_nom F h hτ _ _ n2
  have v3 := pg_phys_nom F h hτ _ _ n3
  have hpos : ∀ p ∈ xsTranspose, Pos τ p.2 := by
    intro p hp
    simp only [xsTranspose, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact pg_phys_pos F h hτ _ p2
    · exact pg_phys_pos F h hτ _ p3
    · simp only [Pos, dc]; pomega
    · simp only [Expr.mul, Pos, da, db]; pomega
    · simp only [Expr.mul, Pos, da, db, dc, he]; pomega
  have hlt : ∀ p ∈ xsTranspose, nom τ p.2 < W := by
    intro p hp
    simp only [xsTranspose, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · simp only [poweredBase]; rw [v2]; exact lt _ (by pomega)
    · simp only [transposedBase]; rw [v3]; exact lt _ (by pomega)
    · simp only [nom, dc]; pomega
    · simp only [Expr.mul, nom, da, db]; pomega
    · simp only [Expr.mul, nom, da, db, dc, he]; pomega
  have hfree : Mathproof.Problem18IMPAssignments20261002.Independent xsTranspose := by
    intro p hp r hr
    simp only [xsTranspose, List.mem_cons, List.not_mem_nil, or_false] at hp hr
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      simp [Problem18ClaudeIMPSlots20261001.NoVar, poweredBase, transposedBase,
        physicalSlot, poweredSlot, transposedSlot, sortedSlot,
        algebraPrefix, candidateEnd, capFlat, capGen, capSq, dimSum, tensorSlots,
        Problem18IMPMatrixTranspose20261001.rowCount,
        Problem18IMPMatrixTranspose20261001.colCount,
        Problem18IMPMatrixTranspose20261001.total,
        Problem18P36LargeCovariantController20261003.dimA,
        Problem18P36LargeCovariantController20261003.dimB,
        Problem18P36LargeCovariantController20261003.dimC, canonical]
  let τ4 := Mathproof.Problem18IMPAssignments20261002.applyValues xsTranspose (nom τ) τ
  have get (x : String) (X : Expr) (hm : (x,X) ∈ xsTranspose) : τ4.vars x = nom τ X :=
    applyValues_get xsTranspose (nom τ) τ x X hm hnd
  refine ⟨τ4, ?_, Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _,
    fun x hx => Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [configureTransposeFrom_eq]
    exact assignPos_run xsTranspose τ hpos hlt hfree
  · rw [get canonical.aBase poweredBase (by simp [xsTranspose])]; exact v2
  · rw [get canonical.outBase transposedBase (by simp [xsTranspose])]; exact v3
  · rw [get _ (.var Problem18P36LargeCovariantController20261003.dimC)
      (by simp [xsTranspose])]; simp only [nom, dc]
  · rw [get _ (.mul (.var Problem18P36LargeCovariantController20261003.dimA)
       (.var Problem18P36LargeCovariantController20261003.dimB))
      (by simp [xsTranspose])]; simp only [Expr.mul, nom, da, db]
  · rw [get _ (.mul (.var canonical.e)
       (.mul (.var Problem18P36LargeCovariantController20261003.dimC)
         (.mul (.var Problem18P36LargeCovariantController20261003.dimA)
           (.var Problem18P36LargeCovariantController20261003.dimB))))
      (by simp [xsTranspose])]; simp only [Expr.mul, nom, da, db, dc, he]

end stage4

/-! ## Stage 5: runtime transpose -/

section stage5

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem transpose_stage {W m n : Nat} (τ : Env) (hv : ValidMemory F W τ)
    (hm : τ.vars Problem18IMPMatrixTranspose20261001.rowCount = m)
    (hn : τ.vars Problem18IMPMatrixTranspose20261001.colCount = n)
    (hN : τ.vars Problem18IMPMatrixTranspose20261001.total = F.e*(m*n))
    (hmB : m < W) (hnB : n < W) (hNB : F.e*(m*n) < W)
    (hin : τ.vars canonical.aBase + F.e*(m*n) ≤ τ.vars canonical.outBase)
    (hout : τ.vars canonical.outBase + F.e*(m*n) ≤ (τ.arrs canonical.mem).length)
    (hmod : τ.vars canonical.modBase + F.e ≤ τ.vars canonical.outBase) :
    Run W Problem18IMPMatrixTranspose20261001.routine τ
        (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n)))
        (1010*(F.e*(m*n)+1)) ∧
      ValidMemory F W (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n))) ∧
      Problem18IMPMatrixMemory20261001.matrix F
          (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n)))
          (τ.vars canonical.outBase) n m =
        (Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars canonical.aBase) m n).transpose ∧
      (∀ x, x ≠ Problem18IMPMatrixTranspose20261001.index →
        (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n))).vars x = τ.vars x) ∧
      (∀ arr, arr ≠ canonical.mem →
        (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n))).arrs arr =
          τ.arrs arr) ∧
      (∀ arr, ((Problem18IMPMatrixTranspose20261001.state τ F.e m n
        (F.e*(m*n))).arrs arr).length = (τ.arrs arr).length) ∧
      (∀ j, j < τ.vars canonical.outBase ∨ τ.vars canonical.outBase + F.e*(m*n) ≤ j →
        ((Problem18IMPMatrixTranspose20261001.state τ F.e m n
          (F.e*(m*n))).arrs canonical.mem).getD j 0 = (τ.arrs canonical.mem).getD j 0) ∧
      (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n))).inp = τ.inp ∧
      (Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n))).out = τ.out := by
  let ξ := Problem18IMPMatrixTranspose20261001.state τ F.e m n (F.e*(m*n))
  have hlen := hv.memory_word
  have hp2 := F.prime.two_le
  have hpW : F.p < W := by have := hv.arithmetic_word; nlinarith
  have hepos := F.degree_pos
  have heW : F.e < W := by have := hv.modulus_fit; pomega
  have hvalues : ∀ k < (τ.arrs canonical.mem).length,
      (τ.arrs canonical.mem).getD k 0 < W := fun k hk =>
    (hv.coefficients k hk).trans hpW
  have hmem : ξ.arrs canonical.mem =
      Problem18IMPFieldAddition20261001.writeValues (τ.arrs canonical.mem)
        (τ.vars canonical.outBase)
        (Problem18IMPMatrixTranspose20261001.value τ F.e m n) (F.e*(m*n)) := by
    simp [ξ, Problem18IMPMatrixTranspose20261001.state,
      Problem18IMPFieldAddition20261001.pointState, Problem18IMPMatrixTranspose20261001.names]
  have hvars : ∀ x, x ≠ Problem18IMPMatrixTranspose20261001.index → ξ.vars x = τ.vars x := by
    intro x hx
    simp [ξ, Problem18IMPMatrixTranspose20261001.state,
      Problem18IMPFieldAddition20261001.pointState, Problem18IMPMatrixTranspose20261001.names, hx]
  have harrs : ∀ arr, arr ≠ canonical.mem → ξ.arrs arr = τ.arrs arr := by
    intro arr ha
    simp [ξ, Problem18IMPMatrixTranspose20261001.state,
      Problem18IMPFieldAddition20261001.pointState, Problem18IMPMatrixTranspose20261001.names, ha]
  have hmlen : (ξ.arrs canonical.mem).length = (τ.arrs canonical.mem).length := by
    rw [hmem, Problem18IMPFieldAddition20261001.writeValues_length]
  have hlens : ∀ arr, (ξ.arrs arr).length = (τ.arrs arr).length := by
    intro arr
    by_cases ha : arr = canonical.mem
    · subst ha; exact hmlen
    · rw [harrs arr ha]
  have houtside : ∀ j, j < τ.vars canonical.outBase ∨
      τ.vars canonical.outBase + F.e*(m*n) ≤ j →
      (ξ.arrs canonical.mem).getD j 0 = (τ.arrs canonical.mem).getD j 0 := by
    intro j hj
    by_cases hjl : j < (τ.arrs canonical.mem).length
    · rw [hmem]; exact Problem18IMPFieldAddition20261001.writeValues_outside _ _ _ _ _ hjl hj
    · have h1 : (ξ.arrs canonical.mem).length ≤ j := by rw [hmlen]; pomega
      rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ (by pomega)]
  have hrun := Problem18IMPMatrixTranspose20261001.routine_run τ hv.degree hm hn hN hepos
    heW hmB hnB hNB (by pomega) hout hlen hvalues (Or.inl hin)
  have hvalid : ValidMemory F W ξ := by
    have he' := hvars canonical.e (by decide)
    have hp' := hvars canonical.p (by decide)
    have hmb' := hvars canonical.modBase (by decide)
    have hsc := harrs canonical.scratch (by decide)
    refine ⟨?_, ?_, hv.arithmetic_word, hv.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he']; exact hv.degree
    · rw [hp']; exact hv.prime
    · rw [hmlen]; exact hlen
    · rw [hsc]; exact hv.scratch_word
    · rw [hsc]; exact hv.scratch_fit
    · rw [hmb', hmlen]; exact hv.modulus_fit
    · intro i
      have := hv.modulus_value i
      simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff] at this ⊢
      rw [hmb', houtside _ (Or.inl (by have := i.isLt; pomega))]
      exact this
    · intro j hj
      rw [hmlen] at hj
      by_cases hin2 : τ.vars canonical.outBase ≤ j ∧ j < τ.vars canonical.outBase + F.e*(m*n)
      · obtain ⟨k, rfl⟩ : ∃ k, j = τ.vars canonical.outBase + k :=
          ⟨j - τ.vars canonical.outBase, by pomega⟩
        rw [hmem, Problem18IMPFieldAddition20261001.writeValues_inside _ _ _ _ _ hout
          (by pomega)]
        unfold Problem18IMPMatrixTranspose20261001.value
        have hs := Problem18IMPMatrixTranspose20261001.sourceIndex_lt
          (base := τ.vars canonical.aBase) hepos (show k < F.e*(m*n) by pomega)
        exact hv.coefficients _ (by pomega)
      · rw [houtside j (by pomega)]; exact hv.coefficients j hj
  exact ⟨hrun, hvalid,
    Problem18IMPMatrixTranspose20261001.state_matrix F τ m n hout,
    hvars, harrs, hlens, houtside, rfl, rfl⟩

end stage5

/-! ## Rectangular product layout -/

section rect

open Problem18IMPMatrixDot20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixProductExecution20261001 Problem18IMPMatrixProductInitialization20261001
open Problem18IMPFieldCircuit20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Ordered modulus, right factor `p×n`, left factor `mr×p`, output `mr×n`, and
three work cells. -/
structure Rect (B mr p n : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  rows_eq : σ.vars rows=mr
  inner_eq : σ.vars count=p
  cols_eq : σ.vars columns=n
  m_pos : 0< mr
  p_pos : 0<p
  n_pos : 0<n
  p_word : p<B
  n_word : n<B
  mn_word : mr*n<B
  exponent : σ.vars canonical.exp<B
  modulus_before : σ.vars canonical.modBase+F.e≤σ.vars canonical.bBase
  right_before : σ.vars canonical.bBase+F.e*(p*n)≤σ.vars canonical.aBase
  left_before : σ.vars canonical.aBase+F.e*(mr*p)≤σ.vars canonical.outBase
  output_before : σ.vars canonical.outBase+F.e*(mr*n)≤σ.vars workBase
  work_fit : σ.vars workBase+3*F.e≤(σ.arrs canonical.mem).length

theorem rect_entry_bound (a e mr n i j : Nat) (hi : i< mr) (hj : j<n) :
    a+e*(i*n+j)+e≤a+e*(mr*n) := by
  have hh:=Nat.mul_le_mul_right n (show i+1≤ mr by pomega)
  have h2 : i*n+j+1≤ mr*n := by nlinarith
  have h3:=Nat.mul_le_mul_left e h2
  nlinarith

theorem rect_valid_initialized {B mr p n : Nat} {σ : Env} (h : Rect F B mr p n σ) :
    ValidMemory F B (initialized F σ) := by
  unfold initialized
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact h.valid | decide

theorem rect_valid_prepared {B mr p n : Nat} {σ : Env} (h : Rect F B mr p n σ) (t : Nat) :
    ValidMemory F B (prepared F ((initialized F σ).setVar outputIndex t) t) := by
  unfold prepared
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact rect_valid_initialized F h | exact h.valid | decide

theorem rect_loopInput {B mr p n : Nat} {σ : Env} (h : Rect F B mr p n σ) :
    LoopInput F B (initialized F σ) := by
  have he:=F.degree_pos
  have hmem:=h.valid.memory_word
  have hm:=h.modulus_before
  have ha:=h.left_before
  have hb:=h.right_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hn:=h.n_word
  have hpw:=h.p_word
  have hnn:=h.mn_word
  have hdeg:=h.valid.degree
  have hrows:=h.rows_eq
  have hinner:=h.inner_eq
  have hcols:=h.cols_eq
  have hex:=h.exponent
  have h1 : 1<B := by have hh:=h.valid.arithmetic_word; have hp:=F.prime.two_le; nlinarith
  have work_bounds (i : Nat) (hi : i≤2) :
      σ.vars workBase+i*F.e+F.e≤(σ.arrs canonical.mem).length := by nlinarith
  have mat_bounds (i j : Nat) (hi : i< mr) (hj : j<p) :
      σ.vars canonical.aBase+F.e*(i*p+j)+F.e≤σ.vars canonical.outBase :=
    (rect_entry_bound _ _ _ _ _ _ hi hj).trans ha
  have vec_bounds (i j : Nat) (hi : i<p) (hj : j<n) :
      σ.vars canonical.bBase+F.e*(i*n+j)+F.e≤σ.vars canonical.aBase :=
    (rect_entry_bound _ _ _ _ _ _ hi hj).trans hb
  have out_bounds (i : Nat) (hi : i< mr*n) :
      σ.vars canonical.outBase+F.e*i+F.e≤σ.vars workBase := by
    have hh:=Nat.mul_le_mul_left F.e (show i+1≤ mr*n by pomega)
    nlinarith
  simp only [canonical,workBase,rows,count,columns] at hmem hm ha hb ho hw hdeg hrows hinner hcols hex work_bounds mat_bounds vec_bounds out_bounds
  refine ⟨rect_valid_initialized F h,?_,?_,?_,?_,?_⟩
  · simp [initialized,outputIndex]
  · simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using hnn
  · intro t ht
    have ht' : t< mr*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := h.n_pos
    have hdiv : t/n< mr := (Nat.div_lt_iff_lt_mul hnpos).mpr ht'
    have hmod : t%n<n := Nat.mod_lt _ hnpos
    have hmt : σ.vars "P18.aBase"+F.e*((t/n)*p)<B := by
      have ht0:=mat_bounds (t/n) 0 hdiv h.p_pos
      simp only [Nat.add_zero] at ht0
      pomega
    have hbt : σ.vars "P18.bBase"+F.e*(t%n)<B := by
      have hh:=vec_bounds 0 (t%n) h.p_pos hmod
      simp only [Nat.zero_mul, Nat.zero_add] at hh
      pomega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Problem18IMPMatrixDot20261001.validMemory_setVar F (rect_valid_initialized F h)
      all_goals decide
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · refine ⟨rect_valid_prepared F h t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · intro i hi
        have hi' : i<p := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=mat_bounds (t/n) i hdiv hi'
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · intro i hi
        have hi' : i<p := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i (t%n) hi' hmod
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · intro i hi x hx
        have hi' : i<p := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=mat_bounds (t/n) i hdiv hi'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
      · intro i hi x hx
        have hi' : i<p := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i (t%n) hi' hmod
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · have hot:=out_bounds t ht'; (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · intro x hx
      have hot:=out_bounds t ht'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
  · intro t ht k hk a haddr
    have ht' : t< mr*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := h.n_pos
    have hdiv : t/n< mr := (Nat.div_lt_iff_lt_mul hnpos).mpr ht'
    have hmod : t%n<n := Nat.mod_lt _ hnpos
    have hk' : k<p := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds (t/n) k hdiv hk'
    have hvi:=vec_bounds k (t%n) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))
  · intro t ht k hk a haddr
    have ht' : t< mr*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := h.n_pos
    have hdiv : t/n< mr := (Nat.div_lt_iff_lt_mul hnpos).mpr ht'
    have hmod : t%n<n := Nat.mod_lt _ hnpos
    have hk' : k<p := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds (t/n) k hdiv hk'
    have hvi:=vec_bounds k (t%n) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl
    all_goals constructor
    all_goals first
    | (intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega)))
    | (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; pomega))

end rect

/-! ## Stage 7: Gram product -/

section stage7

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem product_stage {W a b c left right out scratch : Nat} (τ : Env)
    (hv : ValidMemory F W τ)
    (hl : τ.vars Problem18P36LargeCovariantController20261003.transposedBase = left)
    (hr : τ.vars Problem18P36LargeCovariantController20261003.poweredBase = right)
    (ho : τ.vars Problem18P36LargeCovariantController20261003.familyBase = out)
    (hs : τ.vars Problem18P36LargeCovariantController20261003.scratchBase = scratch)
    (ha : τ.vars Problem18P36LargeCovariantController20261003.dimA = a)
    (hb : τ.vars Problem18P36LargeCovariantController20261003.dimB = b)
    (hc : τ.vars Problem18P36LargeCovariantController20261003.dimC = c)
    (ha1 : 0 < a) (hb1 : 0 < b) (hc1 : 0 < c)
    (hexp : τ.vars canonical.exp < W)
    (hmod : τ.vars canonical.modBase + F.e ≤ right)
    (hRL : right + F.e*(c*(a*b)) ≤ left)
    (hLO : left + F.e*((a*b)*c) ≤ out)
    (hOW : out + F.e*((a*b)*(a*b)) ≤ scratch)
    (hW : scratch + 3*F.e ≤ (τ.arrs canonical.mem).length) :
    ∃ τ7, Run W Problem18P36LargeCovariantController20261003.productProgram τ τ7
        (18 + Problem18IMPMatrixProductLoop20261001.cost F.e (a*b) c (a*b)) ∧
      ValidMemory F W τ7 ∧
      Problem18IMPMatrixMemory20261001.matrix F τ7 out (a*b) (a*b) =
        Problem18IMPMatrixMemory20261001.matrix F τ left (a*b) c *
          Problem18IMPMatrixMemory20261001.matrix F τ right c (a*b) ∧
      (∀ j < (τ.arrs canonical.mem).length,
        (j < out ∨ out + F.e*((a*b)*(a*b)) ≤ j) →
        (j < scratch ∨ scratch + 3*F.e ≤ j) →
        (τ7.arrs canonical.mem).getD j 0 = (τ.arrs canonical.mem).getD j 0) ∧
      (∀ x, x ∉ scalarWrites Problem18P36LargeCovariantController20261003.productProgram →
        τ7.vars x = τ.vars x) ∧
      (∀ arr, (τ7.arrs arr).length = (τ.arrs arr).length) ∧
      τ7.inp = τ.inp ∧ τ7.out = τ.out := by
  have hlen := hv.memory_word
  have hepos := F.degree_pos
  have hab : 0 < a*b := Nat.mul_pos ha1 hb1
  have hsq1 : a*b ≤ (a*b)*(a*b) := Nat.le_mul_of_pos_right _ hab
  have e1 : (a*b)*(a*b) ≤ F.e*((a*b)*(a*b)) := Nat.le_mul_of_pos_left _ hepos
  have e2 : c ≤ F.e*(c*(a*b)) := le_trans (Nat.le_mul_of_pos_right _ hab)
    (Nat.le_mul_of_pos_left _ hepos)
  have hsqW : (a*b)*(a*b) < W := by pomega
  have habW : a*b < W := by pomega
  have hcW : c < W := by pomega
  have haW : a < W := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb1) habW
  have hbW : b < W := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha1) habW
  have hleftW : left < W := by pomega
  have hrightW : right < W := by pomega
  have houtW : out < W := by pomega
  have hscrW : scratch < W := by pomega
  let s1 := Problem18P36LargeCovariantController20261003.productS1 τ left
  let s2 := Problem18P36LargeCovariantController20261003.productS2 τ left right
  let s3 := Problem18P36LargeCovariantController20261003.productS3 τ left right out
  let s4 := Problem18P36LargeCovariantController20261003.productS4 τ left right out (a*b)
  let s5 := Problem18P36LargeCovariantController20261003.productS5 τ left right out (a*b)
  let s6 := Problem18P36LargeCovariantController20261003.productS6 τ left right out (a*b) c
  let ρ := Problem18P36LargeCovariantController20261003.productInstalled τ left right out
    (a*b) c scratch
  have v1 : s1.vars Problem18P36LargeCovariantController20261003.poweredBase = right := by
    simp [s1, Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18P36LargeCovariantController20261003.poweredBase]; exact hr
  have v2 : s2.vars Problem18P36LargeCovariantController20261003.familyBase = out := by
    simp [s2, Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18P36LargeCovariantController20261003.familyBase]; exact ho
  have v3a : s3.vars Problem18P36LargeCovariantController20261003.dimA = a := by
    simp [s3, Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18P36LargeCovariantController20261003.dimA]; exact ha
  have v3b : s3.vars Problem18P36LargeCovariantController20261003.dimB = b := by
    simp [s3, Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18P36LargeCovariantController20261003.dimB]; exact hb
  have v4a : s4.vars Problem18P36LargeCovariantController20261003.dimA = a := by
    simp [s4, Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18P36LargeCovariantController20261003.dimA]; exact ha
  have v4b : s4.vars Problem18P36LargeCovariantController20261003.dimB = b := by
    simp [s4, Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18P36LargeCovariantController20261003.dimB]; exact hb
  have v5c : s5.vars Problem18P36LargeCovariantController20261003.dimC = c := by
    simp [s5, Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18P36LargeCovariantController20261003.dimC]; exact hc
  have v6 : s6.vars Problem18P36LargeCovariantController20261003.scratchBase = scratch := by
    simp [s6, Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixDot20261001.count,
      Problem18P36LargeCovariantController20261003.scratchBase]; exact hs
  have eab (s : Env) (sa : s.vars Problem18P36LargeCovariantController20261003.dimA = a)
      (sb : s.vars Problem18P36LargeCovariantController20261003.dimB = b) :
      (Expr.mul Problem18P36LargeCovariantController20261003.exA
        Problem18P36LargeCovariantController20261003.exB).evalB W s = some (a*b) := by
    have ea : Problem18P36LargeCovariantController20261003.exA.evalB W s = some a := by
      rw [← sa]; exact evalB_var (by rw [sa]; exact haW)
    have eb : Problem18P36LargeCovariantController20261003.exB.evalB W s = some b := by
      rw [← sb]; exact evalB_var (by rw [sb]; exact hbW)
    exact evalB_bin ea eb habW
  have hinstall := Problem18P36LargeCovariantController20261003.installProduct_run
    (B := W) (sigma := τ) (left := left) (right := right) (out := out) (ab := a*b) (c := c)
    (scratch := scratch)
    (by rw [← hl]; exact evalB_var (by rw [hl]; exact hleftW))
    (by rw [← v1]; exact evalB_var (by rw [v1]; exact hrightW))
    (by rw [← v2]; exact evalB_var (by rw [v2]; exact houtW))
    (eab s3 v3a v3b) (eab s4 v4a v4b)
    (by rw [← v5c]; exact evalB_var (by rw [v5c]; exact hcW))
    (by rw [← v6]; exact evalB_var (by rw [v6]; exact hscrW))
  have hρv : ∀ x, x ≠ canonical.aBase → x ≠ canonical.bBase → x ≠ canonical.outBase →
      x ≠ Problem18IMPMatrixProductLoop20261001.rows →
      x ≠ Problem18IMPMatrixProductLoop20261001.columns →
      x ≠ Problem18IMPMatrixDot20261001.count →
      x ≠ Problem18IMPMatrixProductLoop20261001.workBase → ρ.vars x = τ.vars x := by
    intro x h1 h2 h3 h4 h5 h6 h7
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, h1, h2, h3, h4, h5, h6, h7]
  have rA : ρ.vars canonical.aBase = left := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixDot20261001.count]
  have rB : ρ.vars canonical.bBase = right := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixDot20261001.count]
  have rO : ρ.vars canonical.outBase = out := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3, canonical,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixDot20261001.count]
  have rR : ρ.vars Problem18IMPMatrixProductLoop20261001.rows = a*b := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixDot20261001.count]
  have rC : ρ.vars Problem18IMPMatrixProductLoop20261001.columns = a*b := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixDot20261001.count]
  have rK : ρ.vars Problem18IMPMatrixDot20261001.count = c := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixDot20261001.count]
  have rW : ρ.vars Problem18IMPMatrixProductLoop20261001.workBase = scratch := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled]
  have rE : ρ.vars canonical.e = F.e :=
    (hρv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hv.degree
  have rX : ρ.vars canonical.exp = τ.vars canonical.exp :=
    hρv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rM : ρ.vars canonical.modBase = τ.vars canonical.modBase :=
    hρv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rArr : ρ.arrs = τ.arrs := by
    simp [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1]
  have hρvalid : ValidMemory F W ρ := by
    simp only [ρ, Problem18P36LargeCovariantController20261003.productInstalled,
      Problem18P36LargeCovariantController20261003.productS6,
      Problem18P36LargeCovariantController20261003.productS5,
      Problem18P36LargeCovariantController20261003.productS4,
      Problem18P36LargeCovariantController20261003.productS3,
      Problem18P36LargeCovariantController20261003.productS2,
      Problem18P36LargeCovariantController20261003.productS1]
    repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
    all_goals first | exact hv | decide
  have hrect : Rect F W (a*b) c (a*b) ρ := by
    refine ⟨hρvalid, rR, rK, rC, hab, hc1, hab, hcW, habW, hsqW, by rw [rX]; exact hexp,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [rM, rB]; exact hmod
    · rw [rB, rA]; exact hRL
    · rw [rA, rO]; exact hLO
    · rw [rO, rW]; exact hOW
    · rw [rW, rArr]; exact hW
  have hli := rect_loopInput F hrect
  have hA' : ρ.vars canonical.aBase < W := by rw [rA]; exact hleftW
  have hB' : ρ.vars canonical.bBase < W := by rw [rB]; exact hrightW
  have hO' : ρ.vars canonical.outBase < W := by rw [rO]; exact houtW
  have hW' : ρ.vars Problem18IMPMatrixProductLoop20261001.workBase + 2*F.e < W := by
    rw [rW]; pomega
  have hR' : ρ.vars Problem18IMPMatrixProductLoop20261001.rows < W := by rw [rR]; exact habW
  have hC' : ρ.vars Problem18IMPMatrixProductLoop20261001.columns < W := by
    rw [rC]; exact habW
  have hRC' : ρ.vars Problem18IMPMatrixProductLoop20261001.rows *
      ρ.vars Problem18IMPMatrixProductLoop20261001.columns < W := by rw [rR, rC]; exact hsqW
  obtain ⟨τ7, hrun, hv7, -, -, -, hmat⟩ :=
    Problem18IMPMatrixProduct20261001.routine_run F rE hA' hB' hO' hW' hR' hC' hRC' hli
  have hall := hinstall.seq hrun
  have hfr := run_frame hall
  refine ⟨τ7, ?_, hv7, ?_, ?_, hfr.1, hfr.2.2.1, ?_, ?_⟩
  · have hc' : ρ.vars Problem18IMPMatrixDot20261001.count = c := rK
    rw [rR, rC, hc'] at hall
    exact hall
  · rw [rO, rR, rC, rK, rA, rB] at hmat
    have hm1 : Problem18IMPMatrixMemory20261001.matrix F ρ left (a*b) c =
        Problem18IMPMatrixMemory20261001.matrix F τ left (a*b) c := by
      unfold Problem18IMPMatrixMemory20261001.matrix slice; rw [rArr]
    have hm2 : Problem18IMPMatrixMemory20261001.matrix F ρ right c (a*b) =
        Problem18IMPMatrixMemory20261001.matrix F τ right c (a*b) := by
      unfold Problem18IMPMatrixMemory20261001.matrix slice; rw [rArr]
    rw [hmat, hm1, hm2]
  · intro j hj hjo hjw
    have := Problem18IMPMatrixProductFrame20261001.routine_memory_frame F rE hA' hB' hO' hW'
      hR' hC' hRC' hli hrun j (by rw [rArr]; exact hj)
      (by rw [rO, rR, rC]; exact hjo) (by rw [rW]; exact hjw)
    rw [rArr] at this; exact this
  · exact hfr.2.2.2.1 (by repeat constructor)
  · exact hfr.2.2.2.2 (by repeat constructor)

end stage7

/-! ## Stage 8: power/trace ABI -/

def xsCtrl : List (String × Expr) :=
  [(Problem18P36LargeFirstController20261003.gramBase, physicalSlot firstGramSlot),
   (Problem18P36LargeFirstController20261003.poweredGramBase, physicalSlot firstPowerSlot),
   (Problem18P36LargeFirstController20261003.productWork,
     physicalSlot firstProductWorkSlot),
   (Problem18P36LargeFirstController20261003.oneBase, physicalSlot firstOneSlot),
   (Problem18P36LargeFirstController20261003.scratchBase, physicalSlot firstScratchSlot),
   (Problem18P36LargeFirstController20261003.familyBase, physicalSlot firstFamilySlot)]

theorem configureFirstController_eq : configureFirstController = seqAssignments xsCtrl := rfl

def ctrlCost : Nat := Mathproof.Problem18IMPAssignments20261002.cost xsCtrl

section stage8

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem ctrl_run (h : PostGather F W Sn a b c u q A σ) {τ : Env} (hτ : Hdr σ τ) :
    ∃ τ8, Run W configureFirstController τ τ8 ctrlCost ∧
      τ8.arrs = τ.arrs ∧ τ8.inp = τ.inp ∧ τ8.out = τ.out ∧
      (∀ x ∉ xsCtrl.map Prod.fst, τ8.vars x = τ.vars x) ∧
      τ8.vars Problem18P36LargeFirstController20261003.gramBase =
        physN F.e (firstGramN a b c) ∧
      τ8.vars Problem18P36LargeFirstController20261003.poweredGramBase =
        physN F.e (firstPowerN a b c) ∧
      τ8.vars Problem18P36LargeFirstController20261003.productWork =
        physN F.e (firstProductWorkN a b c) ∧
      τ8.vars Problem18P36LargeFirstController20261003.oneBase =
        physN F.e (firstOneN a b c) ∧
      τ8.vars Problem18P36LargeFirstController20261003.scratchBase =
        physN F.e (firstScratchN a b c) ∧
      τ8.vars Problem18P36LargeFirstController20261003.familyBase =
        physN F.e (firstFamilyN a b c) := by
  obtain ⟨-,-,-,n4,n5,n6,n7,n8,n9⟩ := pg_hdr_nom F h hτ
  obtain ⟨-,-,-,p4,p5,p6,p7,p8,p9⟩ := pg_hdr_pos F h hτ
  have hc := layout_chain a b c
  have hlay := pg_layout_le F h
  have hlen := pg_len_lt F h
  have lt (n : Nat) (hn : n ≤ Sn) : physN F.e n < W :=
    lt_of_le_of_lt (pg_phys_le F h hn) hlen
  have hnd : (xsCtrl.map Prod.fst).Nodup := by decide
  have v4 := pg_phys_nom F h hτ _ _ n4
  have v5 := pg_phys_nom F h hτ _ _ n5
  have v6 := pg_phys_nom F h hτ _ _ n6
  have v7 := pg_phys_nom F h hτ _ _ n7
  have v8 := pg_phys_nom F h hτ _ _ n8
  have v9 := pg_phys_nom F h hτ _ _ n9
  have hpos : ∀ p ∈ xsCtrl, Pos τ p.2 := by
    intro p hp
    simp only [xsCtrl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pg_phys_pos F h hτ _ p4
    · exact pg_phys_pos F h hτ _ p5
    · exact pg_phys_pos F h hτ _ p6
    · exact pg_phys_pos F h hτ _ p7
    · exact pg_phys_pos F h hτ _ p8
    · exact pg_phys_pos F h hτ _ p9
  have hlt : ∀ p ∈ xsCtrl, nom τ p.2 < W := by
    intro p hp
    simp only [xsCtrl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [v4]; exact lt _ (by pomega)
    · rw [v5]; exact lt _ (by pomega)
    · rw [v6]; exact lt _ (by pomega)
    · rw [v7]; exact lt _ (by pomega)
    · rw [v8]; exact lt _ (by pomega)
    · rw [v9]; exact lt _ (by pomega)
  have hfree : Mathproof.Problem18IMPAssignments20261002.Independent xsCtrl := by
    intro p hp r hr
    simp only [xsCtrl, List.mem_cons, List.not_mem_nil, or_false] at hp hr
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Problem18ClaudeIMPSlots20261001.NoVar,
        physicalSlot, sortedSlot, poweredSlot, transposedSlot, firstGramSlot, firstPowerSlot,
        firstProductWorkSlot, firstOneSlot, firstScratchSlot, firstFamilySlot,
        firstPowerCapacity,
        algebraPrefix, candidateEnd, capFlat, capGen, capSq, dimSum, tensorSlots,
        Problem18P36LargeFirstController20261003.gramBase,
        Problem18P36LargeFirstController20261003.poweredGramBase,
        Problem18P36LargeFirstController20261003.productWork,
        Problem18P36LargeFirstController20261003.oneBase,
        Problem18P36LargeFirstController20261003.scratchBase,
        Problem18P36LargeFirstController20261003.familyBase, canonical]
  let τ8 := Mathproof.Problem18IMPAssignments20261002.applyValues xsCtrl (nom τ) τ
  have get (x : String) (X : Expr) (hm : (x,X) ∈ xsCtrl) : τ8.vars x = nom τ X :=
    applyValues_get xsCtrl (nom τ) τ x X hm hnd
  refine ⟨τ8, ?_, Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _,
    fun x hx => Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [configureFirstController_eq]
    exact assignPos_run xsCtrl τ hpos hlt hfree
  · rw [get _ (physicalSlot firstGramSlot) (by simp [xsCtrl])]; exact v4
  · rw [get _ (physicalSlot firstPowerSlot) (by simp [xsCtrl])]; exact v5
  · rw [get _ (physicalSlot firstProductWorkSlot) (by simp [xsCtrl])]; exact v6
  · rw [get _ (physicalSlot firstOneSlot) (by simp [xsCtrl])]; exact v7
  · rw [get _ (physicalSlot firstScratchSlot) (by simp [xsCtrl])]; exact v8
  · rw [get _ (physicalSlot firstFamilySlot) (by simp [xsCtrl])]; exact v9

end stage8

/-! ## Stage 9: field one -/

section stage9

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem decode_unit (v : Fin F.e → Nat) (hv : ∀ k : Fin F.e, v k = if k.val = 0 then 1 else 0) :
    decode F v = 1 := by
  have hpos := F.degree_pos
  unfold decode
  rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin F.e)]
  · simp [hv]
  · intro k _ hk
    have : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    simp [hv, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem one_stage {W d : Nat} (τ : Env) (hv : ValidMemory F W τ)
    (haddr : (physicalSlot firstOneSlot).evalB W τ = some d)
    (hmod : τ.vars canonical.modBase + F.e ≤ d)
    (hfit : d + F.e ≤ (τ.arrs canonical.mem).length) :
    ∃ τ9, Run W initializeOne τ τ9
        (Mathproof.Problem18P36LargeNativeReset20261004.resetCost
          (physicalSlot firstOneSlot) F.e) ∧
      ValidMemory F W τ9 ∧
      decode F (slice F τ9 canonical d) = 1 ∧
      (∀ j, j < d ∨ d + F.e ≤ j →
        (τ9.arrs canonical.mem).getD j 0 = (τ.arrs canonical.mem).getD j 0) ∧
      (∀ x, x ≠ Mathproof.Problem18P36LargeNativeReset20261004.resetBase →
        x ≠ Mathproof.Problem18P36LargeNativeReset20261004.resetIndex →
        τ9.vars x = τ.vars x) ∧
      (∀ arr, arr ≠ canonical.mem → τ9.arrs arr = τ.arrs arr) ∧
      (∀ arr, (τ9.arrs arr).length = (τ.arrs arr).length) ∧
      τ9.inp = τ.inp ∧ τ9.out = τ.out := by
  have he := hv.degree
  obtain ⟨τ9, hr, hval, hout, hvars, harr, hlens, hin, hou⟩ :=
    Mathproof.Problem18P36LargeNativeReset20261004.oneSlotReset_run
      (physicalSlot firstOneSlot) τ haddr (by rw [he]; exact hfit)
      (by rw [he]; exact F.degree_pos) hv.memory_word
  rw [he] at hr hval hout
  have hp2 := F.prime.two_le
  have e1 := hvars canonical.e (by decide) (by decide)
  have e2 := hvars canonical.p (by decide) (by decide)
  have e3 := hvars canonical.modBase (by decide) (by decide)
  have hsc := harr canonical.scratch (by decide)
  have hml := hlens canonical.mem
  have hvalid : ValidMemory F W τ9 := by
    refine ⟨by rw [e1]; exact hv.degree, by rw [e2]; exact hv.prime, hv.arithmetic_word,
      hv.inverse_word, by rw [hml]; exact hv.memory_word, by rw [hsc]; exact hv.scratch_word,
      by rw [hsc]; exact hv.scratch_fit, by rw [e3, hml]; exact hv.modulus_fit, ?_, ?_⟩
    · intro i
      have := hv.modulus_value i
      simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff] at this ⊢
      rw [e3, hout _ (Or.inl (by have := i.isLt; pomega))]
      exact this
    · intro j hj
      rw [hml] at hj
      by_cases hin2 : d ≤ j ∧ j < d + F.e
      · obtain ⟨k, rfl⟩ : ∃ k, j = d + k := ⟨j - d, by pomega⟩
        rw [hval k (by pomega)]
        split_ifs <;> pomega
      · rw [hout j (by pomega)]; exact hv.coefficients j hj
  refine ⟨τ9, hr, hvalid, ?_, hout, hvars, harr, hlens, hin, hou⟩
  apply decode_unit
  intro k
  exact hval k.val k.isLt

end stage9

/-! ## Gram semantics -/

section semantics

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem gramIndex_val {n a b : Nat} (hn : n = a*b) (y : Fin n) :
    y.val = (gramIndex hn y).1.val * b + (gramIndex hn y).2.val := by
  unfold gramIndex
  simp only [Equiv.trans_apply, finCongr_apply, finProdFinEquiv, Equiv.coe_fn_symm_mk,
    Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast]
  exact (Nat.div_add_mod' _ _).symm

/-- Abstract Gram assembly: `(P)ᵀ·A` with `P` the adjoint-powered source. -/
theorem gram_sem {a b c : Nat} (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (G : Matrix (Fin (a*b)) (Fin (a*b)) K) (Tm : Matrix (Fin (a*b)) (Fin c) K)
    (Sm : Matrix (Fin c) (Fin (a*b)) K) (hG : G = Tm * Sm)
    (hT : ∀ x k, Tm x k = (A k (gramIndex rfl x))^(adjointExp u q))
    (hS : ∀ k y, Sm k y = A k (gramIndex rfl y)) :
    ∀ x y : Fin (a*b), G x y =
      (Problem18LargeRootPredicate20261001.rawAdjoint u q A * A)
        (gramIndex rfl x) (gramIndex rfl y) := by
  intro x y
  rw [hG, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [hT, hS]
  cases u <;> simp [Problem18LargeRootPredicate20261001.rawAdjoint, adjointExp]

/-- A stored copy of the sorted tensor decodes, as a `c × (a*b)` matrix, to
the tensor itself. -/
theorem sorted_matrix {a b c base : Nat} (A : RectTensor a b c K) (τ : Env)
    (hs : ∀ j < a*b*c*F.e,
      (τ.arrs canonical.mem).getD (base + j) 0 = (tensorCoordinates F A).getD j 0) :
    ∀ k y, Problem18IMPMatrixMemory20261001.matrix F τ base c (a*b) k y =
      A k (gramIndex rfl y) := by
  intro k y
  unfold Problem18IMPMatrixMemory20261001.matrix
  conv_rhs => rw [← decode_coordinates F (A k (gramIndex rfl y))]
  apply congrArg (decode F)
  funext z
  unfold slice Problem18IMPMatrixMemory20261001.address
  have hy := gramIndex_val (rfl : a*b = a*b) y
  set i := (gramIndex (rfl : a*b = a*b) y).1
  set s := (gramIndex (rfl : a*b = a*b) y).2
  have hoff : base + F.e*(k.val*(a*b) + y.val) + z.val =
      base + Mathproof.Problem18EncodedTensorSort20261001.offset a b F.e k.val i.val s.val
        z.val := by
    unfold Mathproof.Problem18EncodedTensorSort20261001.offset; rw [hy]; ring
  have hlt := Mathproof.Problem18EncodedTensorSort20261001.offset_lt k i s z
  rw [hoff, hs _ (by
    have : c*(a*(b*F.e)) = a*b*c*F.e := by ring
    pomega),
    Mathproof.Problem18EncodedTensorSort20261001.tensorCoordinates_getD]

end semantics

/-! ## Trace-loop arithmetic -/

section tracearith

theorem trace_key {a b c t s r i : Nat} (ht : t<c) (hs : s<b) (hr : r<b) (hi : i<a) :
    t*(2*((a*b)*(a*b))) + (s*(a*b)+r) + i*(b*((a*b)+1)) + 1 ≤ c*(2*((a*b)*(a*b))) := by
  have h1 : i*b+s+1 ≤ a*b := by nlinarith
  have h2 : i*b+r+1 ≤ a*b := by nlinarith
  have h3 : (i*b+s)*(a*b) + (i*b+r) + 1 ≤ (a*b)*(a*b) := by
    have h3a := Nat.mul_le_mul_right (a*b) h1
    have h3b : (i*b+s+1)*(a*b) = (i*b+s)*(a*b) + a*b := by ring
    pomega
  have h4 : t + 1 ≤ c := ht
  have h5 : (t+1)*(2*((a*b)*(a*b))) ≤ c*(2*((a*b)*(a*b))) := Nat.mul_le_mul_right _ h4
  have eq : t*(2*((a*b)*(a*b))) + (s*(a*b)+r) + i*(b*((a*b)+1)) + 1 =
      t*(2*((a*b)*(a*b))) + ((i*b+s)*(a*b) + (i*b+r) + 1) := by ring
  rw [eq]; nlinarith

theorem trace_bound {a b c e t s r i : Nat} (ht : t<c) (hs : s<b) (hr : r<b) (hi : i<a) :
    e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) + e*(i*(b*((a*b)+1))) + e ≤
      c*(2*(e*((a*b)*(a*b)))) := by
  have k := Nat.mul_le_mul_left e (trace_key (a:=a) ht hs hr hi)
  have eq1 : e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) + e*(i*(b*((a*b)+1))) + e =
      e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r) + i*(b*((a*b)+1)) + 1) := by ring
  have eq2 : c*(2*(e*((a*b)*(a*b)))) = e*(c*(2*((a*b)*(a*b)))) := by ring
  rw [eq1, eq2]; exact k

/-- The flat trace cursor decomposes as `(t,s,r)`. -/
theorem flat_decomp {b c : Nat} (t : Fin c) (r s : Fin b) :
    let x := (t.val*b+s.val)*b+r.val
    x/(b*b) = t.val ∧ (x/b)%b = s.val ∧ x%b = r.val := by
  intro x
  have hb : 0 < b := Nat.zero_lt_of_lt r.isLt
  have e1 : x/b = t.val*b+s.val := by
    show ((t.val*b+s.val)*b+r.val)/b = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.isLt]; simp
  have e2 : x%b = r.val := by
    show ((t.val*b+s.val)*b+r.val)%b = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  refine ⟨?_, ?_, e2⟩
  · rw [← Nat.div_div_eq_div_mul, e1, Nat.add_comm, Nat.add_mul_div_right _ _ hb,
      Nat.div_eq_of_lt s.isLt]; simp
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]

theorem cursor_decomp_lt {b c x : Nat} (hx : x < c*b*b) (hb : 0 < b) :
    x/(b*b) < c ∧ (x/b)%b < b ∧ x%b < b := by
  refine ⟨?_, Nat.mod_lt _ hb, Nat.mod_lt _ hb⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hb hb)).mpr
  calc x < c*b*b := hx
    _ = c*(b*b) := by ring

end tracearith

/-! ## Trace-loop entry contract -/

section traceentry

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem trace_entry {W a b c x base one scr fam len : Nat} (ρ : Env)
    (hv : ValidMemory F W ρ)
    (hda : ρ.vars Problem18P36LargeFirstController20261003.dimA = a)
    (hdb : ρ.vars Problem18P36LargeFirstController20261003.dimB = b)
    (hdc : ρ.vars Problem18P36LargeFirstController20261003.dimC = c)
    (hcur : ρ.vars Problem18P36LargeFirstController20261003.cursor = x)
    (hx : x < c*b*b)
    (hbase : ρ.vars Problem18P36LargeFirstController20261003.poweredGramBase = base)
    (hone : ρ.vars Problem18P36LargeFirstController20261003.oneBase = one)
    (hscr : ρ.vars Problem18P36LargeFirstController20261003.scratchBase = scr)
    (hfam : ρ.vars Problem18P36LargeFirstController20261003.familyBase = fam)
    (hmod : ρ.vars canonical.modBase + F.e ≤ base)
    (hexp : ρ.vars canonical.exp < W)
    (hlen : (ρ.arrs canonical.mem).length = len)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpow : base + c*(2*(F.e*((a*b)*(a*b)))) ≤ one)
    (hone2 : one + F.e ≤ fam) (hfam2 : fam + F.e*(c*b*b) ≤ scr)
    (hscr2 : scr + 3*F.e ≤ len) :
    Problem18P36LargeFirstFullExecution20261004.EntryInput F W ρ a
      (base + F.e*((x/(b*b))*(2*((a*b)*(a*b))) + ((x/b)%b)*(a*b) + x%b))
      one (b*(a*b+1)) scr (scr+F.e) (scr+2*F.e) (fam + F.e*x) := by
  have hlenW : len < W := by rw [← hlen]; exact hv.memory_word
  have hepos := F.degree_pos
  have he : ρ.vars canonical.e = F.e := hv.degree
  obtain ⟨ht, hs, hr⟩ := cursor_decomp_lt hx hb
  set t := x/(b*b) with htdef
  set s := (x/b)%b with hsdef
  set r := x%b with hrdef
  have hbnd := trace_bound (e := F.e) ht hs hr ha
  have hbnd0 := trace_bound (e := F.e) ht hs hr (i := 0) ha
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hbnd0
  -- all relevant naturals are below the memory length
  have hn1 : a*b ≥ 1 := Nat.mul_pos ha hb
  have hnn : (a*b)*(a*b) ≥ a*b := Nat.le_mul_of_pos_right _ hn1
  have hblock : 2*((a*b)*(a*b)) ≤ c*(2*(F.e*((a*b)*(a*b)))) := by
    have h1 : 2*((a*b)*(a*b)) ≤ 2*(F.e*((a*b)*(a*b))) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hepos)
    exact h1.trans (Nat.le_mul_of_pos_left _ hc)
  have hidx : t*(2*((a*b)*(a*b))) + (s*(a*b)+r) ≤
      F.e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) := Nat.le_mul_of_pos_left _ hepos
  have hxW : x < W := by
    have : x ≤ F.e*(c*b*b) := le_trans (le_of_lt hx) (Nat.le_mul_of_pos_left _ hepos)
    pomega
  have hcbb : c*b*b < W := by
    have : c*b*b ≤ F.e*(c*b*b) := Nat.le_mul_of_pos_left _ hepos
    pomega
  have hbb : b*b ≤ c*b*b := by
    have : 1*(b*b) ≤ c*(b*b) := Nat.mul_le_mul_right _ hc
    have e : c*b*b = c*(b*b) := by ring
    pomega
  have hab_le : a*b ≤ (a*b)*(a*b) := hnn
  have hb_le : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have ha_le : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
  have hstr : b*(a*b+1) ≤ 2*((a*b)*(a*b)) := by
    have : b*(a*b+1) = b*(a*b) + b := by ring
    have h2 : b*(a*b) ≤ (a*b)*(a*b) := Nat.mul_le_mul_right _ hb_le
    pomega
  have hW1 : 2*((a*b)*(a*b)) < W := by pomega
  -- expression evaluations at ρ
  have eA : Problem18P36LargeFirstController20261003.exA.evalB W ρ = some a := by
    rw [← hda]; exact evalB_var (by rw [hda]; pomega)
  have eB : Problem18P36LargeFirstController20261003.exB.evalB W ρ = some b := by
    rw [← hdb]; exact evalB_var (by rw [hdb]; pomega)
  have eT : Problem18P36LargeFirstController20261003.exT.evalB W ρ = some x := by
    rw [← hcur]; exact evalB_var (by rw [hcur]; exact hxW)
  have eN : Problem18P36LargeFirstController20261003.exN.evalB W ρ = some (a*b) :=
    evalB_bin eA eB (show a*b < W by pomega)
  have eE : (Expr.var canonical.e).evalB W ρ = some F.e := by
    rw [← he]; exact evalB_var (by rw [he]; pomega)
  have eR : Problem18P36LargeFirstController20261003.rExpr.evalB W ρ = some r := by
    simpa [Problem18P36LargeFirstController20261003.rExpr,
      Problem18P36LargeFirstController20261003.remExpr,
      Problem18IMPModularArithmetic20261001.modExpr] using
      (Problem18IMPModularArithmetic20261001.modExpr_evalB eT eB)
  have eDB : (Expr.div Problem18P36LargeFirstController20261003.exT
      Problem18P36LargeFirstController20261003.exB).evalB W ρ = some (x/b) :=
    evalB_bin eT eB ((Nat.div_le_self _ _).trans_lt hxW)
  have eS : Problem18P36LargeFirstController20261003.sExpr.evalB W ρ = some s := by
    simpa [Problem18P36LargeFirstController20261003.sExpr,
      Problem18P36LargeFirstController20261003.remExpr,
      Problem18IMPModularArithmetic20261001.modExpr] using
      (Problem18IMPModularArithmetic20261001.modExpr_evalB eDB eB)
  have eBB : (Expr.mul Problem18P36LargeFirstController20261003.exB
      Problem18P36LargeFirstController20261003.exB).evalB W ρ = some (b*b) :=
    evalB_bin eB eB (show b*b < W by pomega)
  have eTt : Problem18P36LargeFirstController20261003.tExpr.evalB W ρ = some t :=
    evalB_bin eT eBB ((Nat.div_le_self _ _).trans_lt hxW)
  have e2 : (Expr.lit 2).evalB W ρ = some 2 := evalB_lit (by pomega)
  have eNN : (Expr.mul Problem18P36LargeFirstController20261003.exN
      Problem18P36LargeFirstController20261003.exN).evalB W ρ = some ((a*b)*(a*b)) :=
    evalB_bin eN eN (show (a*b)*(a*b) < W by pomega)
  have e2NN := evalB_bin (op := Bop.mul) e2 eNN hW1
  have eT1 := evalB_bin (op := Bop.mul) eTt e2NN
    (show t*(2*((a*b)*(a*b))) < W by pomega)
  have eSN := evalB_bin (op := Bop.mul) eS eN (show s*(a*b) < W by pomega)
  have eSNR := evalB_bin (op := Bop.add) eSN eR (show s*(a*b)+r < W by pomega)
  have eIn := evalB_bin (op := Bop.add) eT1 eSNR
    (show t*(2*((a*b)*(a*b))) + (s*(a*b)+r) < W by pomega)
  have eMul := evalB_bin (op := Bop.mul) eE eIn
    (show F.e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) < W by pomega)
  have eBase : (Expr.var Problem18P36LargeFirstController20261003.poweredGramBase).evalB W ρ =
      some base := by rw [← hbase]; exact evalB_var (by rw [hbase]; pomega)
  have hleftEq : base + F.e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) =
      base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r) := by ring
  have eLeft : Problem18P36LargeFirstController20261003.traceBase.evalB W ρ =
      some (base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r)) := by
    rw [← hleftEq]
    exact evalB_bin (op := Bop.add) eBase eMul
      (show base + F.e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) < W by pomega)
  have eOne : (Expr.var Problem18P36LargeFirstController20261003.oneBase).evalB W ρ =
      some one := by rw [← hone]; exact evalB_var (by rw [hone]; pomega)
  have eStride : Problem18P36LargeFirstController20261003.traceStride.evalB W ρ =
      some (b*(a*b+1)) :=
    evalB_bin (op := Bop.mul) eB (evalB_bin (op := Bop.add) eN (evalB_lit (by pomega))
      (show a*b+1 < W by pomega)) (show b*(a*b+1) < W by pomega)
  have eScr : (Expr.var Problem18P36LargeFirstController20261003.scratchBase).evalB W ρ =
      some scr := by rw [← hscr]; exact evalB_var (by rw [hscr]; pomega)
  have eProd : (Expr.add (.var Problem18P36LargeFirstController20261003.scratchBase)
      (.var canonical.e)).evalB W ρ = some (scr+F.e) :=
    evalB_bin (op := Bop.add) eScr eE (show scr+F.e < W by pomega)
  have eNext : (Expr.add (.var Problem18P36LargeFirstController20261003.scratchBase)
      (.mul (.lit 2) (.var canonical.e))).evalB W ρ = some (scr+2*F.e) :=
    evalB_bin (op := Bop.add) eScr (evalB_bin (op := Bop.mul) e2 eE (show 2*F.e < W by pomega))
      (show scr+2*F.e < W by pomega)
  have eFam : (Expr.var Problem18P36LargeFirstController20261003.familyBase).evalB W ρ =
      some fam := by rw [← hfam]; exact evalB_var (by rw [hfam]; pomega)
  have hout_lt : fam + F.e*x + F.e ≤ scr := by
    have : F.e*x + F.e ≤ F.e*(c*b*b) := by
      have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hx)
      simpa [Nat.mul_succ] using this
    pomega
  have eOut : Problem18P36LargeFirstController20261003.outputEntry.evalB W ρ =
      some (fam + F.e*x) :=
    evalB_bin (op := Bop.add) eFam (evalB_bin (op := Bop.mul) eE eT (show F.e*x < W by pomega))
      (show fam + F.e*x < W by pomega)
  -- the installed state
  let π := Problem18P36LargeFirstFullExecution20261004.installed ρ a
    (base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r)) one (b*(a*b+1)) scr
    (scr+F.e) (scr+2*F.e)
  have hinst : Problem18P36LargeFirstFullExecution20261004.Installable W ρ a
      (base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r)) one (b*(a*b+1)) scr
      (scr+F.e) (scr+2*F.e) (fam + F.e*x) := by
    refine ⟨eA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Problem18P36LargeFirstFullExecution20261004.installed,
        Problem18P36LargeFirstFullExecution20261004.s7,
        Problem18P36LargeFirstFullExecution20261004.s6,
        Problem18P36LargeFirstFullExecution20261004.s5,
        Problem18P36LargeFirstFullExecution20261004.s4,
        Problem18P36LargeFirstFullExecution20261004.s3,
        Problem18P36LargeFirstFullExecution20261004.s2,
        Problem18P36LargeFirstFullExecution20261004.s1]
      repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact eLeft | exact eOne | exact eStride | exact evalB_lit (by pomega)
      | exact eScr | exact eProd | exact eNext | exact eOut
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,
          Problem18P36LargeFirstController20261003.traceBase,
          Problem18P36LargeFirstController20261003.tExpr,
          Problem18P36LargeFirstController20261003.sExpr,
          Problem18P36LargeFirstController20261003.rExpr,
          Problem18P36LargeFirstController20261003.remExpr,
          Problem18P36LargeFirstController20261003.exA,
          Problem18P36LargeFirstController20261003.exB,
          Problem18P36LargeFirstController20261003.exC,
          Problem18P36LargeFirstController20261003.exN,
          Problem18P36LargeFirstController20261003.exT,
          Problem18P36LargeFirstController20261003.traceStride,
          Problem18P36LargeFirstController20261003.outputEntry,
          Problem18P36LargeFirstController20261003.poweredGramBase,
          Problem18P36LargeFirstController20261003.oneBase,
          Problem18P36LargeFirstController20261003.scratchBase,
          Problem18P36LargeFirstController20261003.familyBase,
          Problem18P36LargeFirstController20261003.cursor,
          Problem18P36LargeFirstController20261003.dimA,
          Problem18P36LargeFirstController20261003.dimB,
          Problem18P36LargeFirstController20261003.dimC,
          Problem18IMPMatrixDot20261001.count, Problem18IMPMatrixDot20261001.baseA,
          Problem18IMPMatrixDot20261001.baseB, Problem18IMPMatrixDot20261001.strideA,
          Problem18IMPMatrixDot20261001.strideB, Problem18IMPMatrixDot20261001.acc,
          Problem18IMPMatrixDot20261001.prod, Problem18IMPMatrixDot20261001.next,
          canonical]; try decide)
  -- the dot contract
  have hpilen : (π.arrs canonical.mem).length = len := by
    rw [← hlen]
    simp [π, Problem18P36LargeFirstFullExecution20261004.installed,
      Problem18P36LargeFirstFullExecution20261004.s7,
      Problem18P36LargeFirstFullExecution20261004.s6,
      Problem18P36LargeFirstFullExecution20261004.s5,
      Problem18P36LargeFirstFullExecution20261004.s4,
      Problem18P36LargeFirstFullExecution20261004.s3,
      Problem18P36LargeFirstFullExecution20261004.s2,
      Problem18P36LargeFirstFullExecution20261004.s1, Env.setVar]
  have hpivars : ∀ y, y ∉ [Problem18IMPMatrixDot20261001.count,
      Problem18IMPMatrixDot20261001.baseA, Problem18IMPMatrixDot20261001.baseB,
      Problem18IMPMatrixDot20261001.strideA, Problem18IMPMatrixDot20261001.strideB,
      Problem18IMPMatrixDot20261001.acc, Problem18IMPMatrixDot20261001.prod,
      Problem18IMPMatrixDot20261001.next] → π.vars y = ρ.vars y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hy
    simp [π, Problem18P36LargeFirstFullExecution20261004.installed,
      Problem18P36LargeFirstFullExecution20261004.s7,
      Problem18P36LargeFirstFullExecution20261004.s6,
      Problem18P36LargeFirstFullExecution20261004.s5,
      Problem18P36LargeFirstFullExecution20261004.s4,
      Problem18P36LargeFirstFullExecution20261004.s3,
      Problem18P36LargeFirstFullExecution20261004.s2,
      Problem18P36LargeFirstFullExecution20261004.s1, Env.setVar,
      h1, h2, h3, h4, h5, h6, h7, h8]
  have hpiexp : π.vars canonical.exp = ρ.vars canonical.exp := hpivars _ (by decide)
  have hpimod : π.vars canonical.modBase = ρ.vars canonical.modBase := hpivars _ (by decide)
  have hacc : π.vars Problem18IMPMatrixDot20261001.acc = scr := by simp [π]
  have hprod : π.vars Problem18IMPMatrixDot20261001.prod = scr + F.e := by simp [π]
  have hnext : π.vars Problem18IMPMatrixDot20261001.next = scr + 2*F.e := by simp [π]
  have hcount : π.vars Problem18IMPMatrixDot20261001.count = a := by simp [π]
  have hbA : π.vars Problem18IMPMatrixDot20261001.baseA =
      base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r) := by simp [π]
  have hbB : π.vars Problem18IMPMatrixDot20261001.baseB = one := by simp [π]
  have hsA : π.vars Problem18IMPMatrixDot20261001.strideA = b*(a*b+1) := by simp [π]
  have hsB : π.vars Problem18IMPMatrixDot20261001.strideB = 0 := by simp [π]
  have hleft_i (i : Nat) (hi : i < a) :
      base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r) + F.e*(i*(b*(a*b+1))) + F.e ≤ one := by
    have := trace_bound (e := F.e) ht hs hr hi
    have eq : F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r) =
        F.e*(t*(2*((a*b)*(a*b))) + (s*(a*b)+r)) := by ring
    rw [eq]; pomega
  have hmodv : ρ.vars canonical.modBase + F.e ≤ base := hmod
  have hdot : Problem18IMPMatrixDot20261001.Input F W π := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
      exact hv
      all_goals decide
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · rw [hcount]; pomega
      · rw [hbA]; have := hleft_i 0 ha; pomega
      · rw [hbB]; pomega
      · rw [hsA]; pomega
      · rw [hsB]; pomega
    · rw [hpiexp]; exact hexp
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · rw [hacc]; unfold Fits; rw [hpilen]; pomega
      · rw [hprod]; unfold Fits; rw [hpilen]; pomega
      · rw [hnext]; unfold Fits; rw [hpilen]; pomega
    · rw [hacc, hprod, hnext]
      exact ⟨Or.inl (by pomega), Or.inr (by pomega), Or.inr (by pomega)⟩
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rw [hpimod]
      rcases hy with rfl|rfl|rfl
      · rw [hacc]; exact Or.inr (by pomega)
      · rw [hprod]; exact Or.inr (by pomega)
      · rw [hnext]; exact Or.inr (by pomega)
    · intro i hi
      rw [hcount] at hi
      unfold Fits Problem18IMPMatrixDot20261001.address
      rw [hpilen, hbA, hsA]
      have := hleft_i i hi; pomega
    · intro i hi
      unfold Fits Problem18IMPMatrixDot20261001.address
      rw [hpilen, hbB, hsB]
      simp; pomega
    · intro i hi y hy
      rw [hcount] at hi
      unfold Problem18IMPMatrixDot20261001.address
      rw [hbA, hsA]
      have := hleft_i i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · rw [hacc]; exact Or.inr (by pomega)
      · rw [hprod]; exact Or.inr (by pomega)
      · rw [hnext]; exact Or.inr (by pomega)
    · intro i hi y hy
      unfold Problem18IMPMatrixDot20261001.address
      rw [hbB, hsB]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · rw [hacc]; exact Or.inr (by simp; pomega)
      · rw [hprod]; exact Or.inr (by simp; pomega)
      · rw [hnext]; exact Or.inr (by simp; pomega)
  have heqleft : base + F.e*((x/(b*b))*(2*((a*b)*(a*b))) + ((x/b)%b)*(a*b) + x%b) =
      base + F.e*(t*(2*((a*b)*(a*b))) + s*(a*b) + r) := rfl
  rw [heqleft]
  refine ⟨hinst, hdot, ?_, ?_, ?_⟩
  · unfold Fits; rw [hpilen]; pomega
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · show _ ∨ _
      rw [hacc]; exact Or.inl (by pomega)
    · show _ ∨ _
      rw [hprod]; exact Or.inl (by pomega)
    · show _ ∨ _
      rw [hnext]; exact Or.inl (by pomega)
  · show _ ∨ _
    rw [hpimod]; exact Or.inr (by pomega)

end traceentry

/-! ## Assembly helpers -/

section helpers

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem valid_of_regs {W : Nat} {τ ρ : Env} (hv : ValidMemory F W τ)
    (he : ρ.vars canonical.e = τ.vars canonical.e) (hp : ρ.vars canonical.p = τ.vars canonical.p)
    (hm : ρ.vars canonical.modBase = τ.vars canonical.modBase) (ha : ρ.arrs = τ.arrs) :
    ValidMemory F W ρ := by
  refine ⟨by rw [he]; exact hv.degree, by rw [hp]; exact hv.prime, hv.arithmetic_word,
    hv.inverse_word, by rw [ha]; exact hv.memory_word, by rw [ha]; exact hv.scratch_word,
    by rw [ha]; exact hv.scratch_fit, by rw [hm, ha]; exact hv.modulus_fit, ?_, ?_⟩
  · intro i
    have := hv.modulus_value i
    simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff] at this ⊢
    rw [hm, ha]; exact this
  · intro j hj; rw [ha] at hj ⊢; exact hv.coefficients j hj

theorem matrix_arrs {τ ρ : Env} (ha : ρ.arrs = τ.arrs) (base m n : Nat) :
    Problem18IMPMatrixMemory20261001.matrix F ρ base m n =
      Problem18IMPMatrixMemory20261001.matrix F τ base m n := by
  unfold Problem18IMPMatrixMemory20261001.matrix slice; rw [ha]

theorem matrix_congr {τ ρ : Env} (base m n : Nat)
    (hm : ∀ z < F.e*(m*n), (ρ.arrs canonical.mem).getD (base+z) 0 =
      (τ.arrs canonical.mem).getD (base+z) 0) :
    Problem18IMPMatrixMemory20261001.matrix F ρ base m n =
      Problem18IMPMatrixMemory20261001.matrix F τ base m n := by
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix
  apply congrArg (decode F)
  funext t
  unfold slice Problem18IMPMatrixMemory20261001.address
  have hij := Problem18IMPMatrixMemory20261001.index_lt i j
  have hh := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hij)
  have ht := t.isLt
  simp only [Nat.add_assoc]
  apply hm
  simp only [Nat.mul_succ] at hh
  pomega

end helpers

section nums

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

/-- All physical layout relations used by the assembly. -/
theorem pg_nums (h : PostGather F W Sn a b c u q A σ) :
    let S := a+b+c
    physN F.e (sortedN a b c) + F.e*(c*(a*b)) = physN F.e (poweredN a b c) ∧
    physN F.e (poweredN a b c) + F.e*(c*(a*b)) = physN F.e (transposedN a b c) ∧
    physN F.e (transposedN a b c) + F.e*(c*(a*b)) = physN F.e (firstGramN a b c) ∧
    physN F.e (firstGramN a b c) + F.e*((a*b)*(a*b)) ≤ physN F.e (firstPowerN a b c) ∧
    physN F.e (firstPowerN a b c) + c*(2*(F.e*((a*b)*(a*b)))) ≤
      physN F.e (firstProductWorkN a b c) ∧
    physN F.e (firstProductWorkN a b c) + 3*F.e = physN F.e (firstOneN a b c) ∧
    physN F.e (firstOneN a b c) + F.e = physN F.e (firstFamilyN a b c) ∧
    physN F.e (firstFamilyN a b c) + F.e*(c*b*b) ≤ physN F.e (firstScratchN a b c) ∧
    physN F.e (firstScratchN a b c) + 3*F.e ≤ F.e + 1 + Sn*F.e ∧
    F.e + 1 ≤ physN F.e (sortedN a b c) ∧
    F.e + 1 + Sn*F.e < W := by
  intro S
  have hc := layout_chain a b c
  have ht := pg_tensor_le F h
  have hlen := pg_len_lt F h
  have hfit := h.fit
  have ha := h.a_pos; have hb := h.b_pos; have hc0 := h.c_pos
  have hS : 1 ≤ S := by pomega
  have haS : a ≤ S := by pomega
  have hbS : b ≤ S := by pomega
  have hcS : c ≤ S := by pomega
  have hab : a*b ≤ S*S := Nat.mul_le_mul haS hbS
  have habab : (a*b)*(a*b) ≤ S*S*(S*S) := Nat.mul_le_mul hab hab
  have hcbb : c*b*b ≤ S*S*(S*S) := by
    have h1 : c*b*b ≤ S*S*S := Nat.mul_le_mul (Nat.mul_le_mul hcS hbS) hbS
    have h2 : S*S*S ≤ S*S*(S*S) := by
      have := Nat.mul_le_mul_left (S*S) (show S ≤ S*S from Nat.le_mul_of_pos_left _ hS)
      simpa [Nat.mul_assoc] using this
    pomega
  have hpow : c*(2*((a*b)*(a*b))) ≤ (2*S)*(S*S*(S*S)) := by
    have := Nat.mul_le_mul hcS (Nat.mul_le_mul_left 2 habab)
    have e : S*(2*(S*S*(S*S))) = (2*S)*(S*S*(S*S)) := by ring
    pomega
  have p4 : physN F.e (firstPowerN a b c) =
      physN F.e (firstGramN a b c) + F.e*(S*S*(S*S)) := by
    rw [← hc.2.2.2.1, physN_add]; try ring
  have p5 : physN F.e (firstProductWorkN a b c) =
      physN F.e (firstPowerN a b c) + F.e*((2*S)*(S*S*(S*S))) := by
    rw [← hc.2.2.2.2.1, physN_add]; try ring
  have p6 : physN F.e (firstOneN a b c) = physN F.e (firstProductWorkN a b c) + 3*F.e := by
    rw [← hc.2.2.2.2.2.1, physN_add]; try ring
  have p7 : physN F.e (firstFamilyN a b c) = physN F.e (firstOneN a b c) + F.e := by
    rw [← hc.2.2.2.2.2.2.1, physN_add]; try ring
  have p8 : physN F.e (firstScratchN a b c) =
      physN F.e (firstFamilyN a b c) + F.e*(S*S*(S*S)) := by
    rw [← hc.2.2.2.2.2.2.2.1, physN_add]; try ring
  have p9 : physN F.e (firstRightN a b c) = physN F.e (firstScratchN a b c) + 3*F.e := by
    rw [← hc.2.2.2.2.2.2.2.2.1, physN_add]; try ring
  have p10 := pg_phys_le F h (n := firstRightN a b c) (by pomega)
  have m1 := Nat.mul_le_mul_left F.e habab
  have m2 := Nat.mul_le_mul_left F.e hpow
  have m3 := Nat.mul_le_mul_left F.e hcbb
  have e2 : F.e*(c*(2*((a*b)*(a*b)))) = c*(2*(F.e*((a*b)*(a*b)))) := by ring
  refine ⟨ht.1, ht.2.1, ht.2.2, by pomega, by pomega, p6.symm, p7.symm, by pomega, by pomega,
    physN_ge _ _, hlen⟩

end nums

/-! ## The complete preparation run -/

/-- Exact cost envelope of the literal preparation prefix (independent of `u`). -/
def firstPrepCost {K : Type} [Field K] (F : FieldPresentation K) (a b c q : Nat) : Nat :=
  20 + (gramBufferCost +
    ((10 + (Problem18IMPMatrixPowerMap20261001.stepCost F.e q +
        Problem18IMPMatrixPowerMap20261001.stepCost F.e 1 + 4) * (c*(a*b)) + 6) +
    (transposeConfigCost + (1010*(F.e*(c*(a*b))+1) + ((1 + sortedBase.size) +
      (18 + Problem18IMPMatrixProductLoop20261001.cost F.e (a*b) c (a*b))))))) +
  (ctrlCost + Mathproof.Problem18P36LargeNativeReset20261004.resetCost
    (physicalSlot firstOneSlot) F.e)

section chain

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem stepCost_adj_le (e : Nat) (u : Bool) (q : Nat) :
    Problem18IMPMatrixPowerMap20261001.stepCost e (adjointExp u q) ≤
      Problem18IMPMatrixPowerMap20261001.stepCost e q +
        Problem18IMPMatrixPowerMap20261001.stepCost e 1 := by
  cases u <;> simp [adjointExp]

/-- Everything the preparation prefix establishes. -/
structure PrepOut (F : FieldPresentation K) (W a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (σ τ : Env) : Prop where
  valid : ValidMemory F W τ
  hdr : Hdr σ τ
  lens : ∀ arr, (τ.arrs arr).length = (σ.arrs arr).length
  sorted : ∀ j < a*b*c*F.e,
    (τ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 =
      (σ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0
  gram : ∀ x y : Fin (a*b),
    Problem18IMPMatrixMemory20261001.matrix F τ (physN F.e (firstGramN a b c)) (a*b) (a*b) x y =
      (Problem18LargeRootPredicate20261001.rawAdjoint u q A * A)
        (gramIndex rfl x) (gramIndex rfl y)
  one : decode F (slice F τ canonical (physN F.e (firstOneN a b c))) = 1
  gramR : τ.vars Problem18P36LargeFirstController20261003.gramBase =
    physN F.e (firstGramN a b c)
  powR : τ.vars Problem18P36LargeFirstController20261003.poweredGramBase =
    physN F.e (firstPowerN a b c)
  workR : τ.vars Problem18P36LargeFirstController20261003.productWork =
    physN F.e (firstProductWorkN a b c)
  oneR : τ.vars Problem18P36LargeFirstController20261003.oneBase =
    physN F.e (firstOneN a b c)
  scrR : τ.vars Problem18P36LargeFirstController20261003.scratchBase =
    physN F.e (firstScratchN a b c)
  famR : τ.vars Problem18P36LargeFirstController20261003.familyBase =
    physN F.e (firstFamilyN a b c)
  expR : τ.vars canonical.exp = adjointExp u q
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

end chain

section chain2

theorem powerInstalled_vars (τ : Env) (s d n : Nat) (x : String)
    (h1 : x ≠ Problem18IMPMatrixPowerMap20261001.inputBase)
    (h2 : x ≠ Problem18IMPMatrixPowerMap20261001.outputBase)
    (h3 : x ≠ Problem18IMPMatrixPowerMap20261001.count) :
    (Problem18P36LargeCovariantController20261003.powerInstalled τ s d n).vars x =
      τ.vars x := by
  simp [Problem18P36LargeCovariantController20261003.powerInstalled,
    Problem18P36LargeCovariantController20261003.powerS2,
    Problem18P36LargeCovariantController20261003.powerS1, h1, h2, h3]

theorem powerInstalled_regs (τ : Env) (s d n : Nat) :
    (Problem18P36LargeCovariantController20261003.powerInstalled τ s d n).vars
        Problem18IMPMatrixPowerMap20261001.inputBase = s ∧
    (Problem18P36LargeCovariantController20261003.powerInstalled τ s d n).vars
        Problem18IMPMatrixPowerMap20261001.outputBase = d ∧
    (Problem18P36LargeCovariantController20261003.powerInstalled τ s d n).vars
        Problem18IMPMatrixPowerMap20261001.count = n ∧
    (Problem18P36LargeCovariantController20261003.powerInstalled τ s d n).arrs = τ.arrs := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
  simp [Problem18P36LargeCovariantController20261003.powerInstalled,
    Problem18P36LargeCovariantController20261003.powerS2,
    Problem18P36LargeCovariantController20261003.powerS1,
    Problem18IMPMatrixPowerMap20261001.inputBase,
    Problem18IMPMatrixPowerMap20261001.outputBase,
    Problem18IMPMatrixPowerMap20261001.count]

/-- Names written by the power-map stage (installer and loop). -/
def PowWrites (x : String) : Prop :=
  x = Problem18IMPMatrixPowerMap20261001.index ∨
  x ∈ Problem18IMPFieldCircuit20261001.callRegisters ∨
  x = Problem18IMPMatrixPowerMap20261001.inputBase ∨
  x = Problem18IMPMatrixPowerMap20261001.outputBase ∨
  x = Problem18IMPMatrixPowerMap20261001.count

instance : DecidablePred PowWrites := fun x => by unfold PowWrites; infer_instance

theorem pow_frame {K : Type} [Field K] (F : FieldPresentation K) {W : Nat} {τ τ3 : Env}
    {s d n : Nat}
    (hI : Problem18IMPMatrixPowerMap20261001.Invariant F W
      (Problem18P36LargeCovariantController20261003.powerInstalled τ s d n) τ3) :
    ∀ x, ¬ PowWrites x → τ3.vars x = τ.vars x := by
  intro x hx
  simp only [PowWrites, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  rw [hI.frame.1 x h1 h2, powerInstalled_vars τ s d n x h3 h4 h5]

end chain2

section chain3

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ : Env}

theorem adj_lt (h : PostGather F W Sn a b c u q A σ) : adjointExp u q < W := by
  have := pg_small F h
  have := h.q_word
  have := F.degree_pos
  unfold adjointExp; split <;> pomega

theorem prep_chain (h : PostGather F W Sn a b c u q A σ)
    (hPo : physN F.e (firstOneN a b c) + F.e ≤ F.e + 1 + Sn*F.e) :
    ∃ τ, Run W (.seq firstGramProgram (.seq configureFirstController initializeOne)) σ τ
        (firstPrepCost F a b c q) ∧ PrepOut F W a b c u q A σ τ := by
  obtain ⟨n1,n2,n3,n4,n5,n6,-,-,-,n10,n11⟩ := pg_nums F h
  have hsm := pg_small F h
  have hlen0 : (σ.arrs canonical.mem).length = F.e + 1 + Sn*F.e := h.length
  have hv0 := h.valid
  have hepos := F.degree_pos
  have ha := h.a_pos
  have hb := h.b_pos
  have hc := h.c_pos
  have hlay := pg_layout_le F h
  have hchain := layout_chain a b c
  have hPgW := pg_phys_le F h (n := firstGramN a b c) (by pomega)
  have hadj := adj_lt F h
  ---------------- stage 1
  have h1W : 1 < W := by pomega
  have r1 := adjoint_run σ u q h.u_reg h.q_reg h.q_word h1W
  let τ1 := σ.setVar canonical.exp (adjointExp u q)
  have f1 : ∀ x, ¬ (x = canonical.exp) → τ1.vars x = σ.vars x := by
    intro x hx; simp [τ1, hx]
  have hd1 : Hdr σ τ1 := Hdr.of_vars (Hdr.refl σ) _ f1 (by decide)
  have hv1 : ValidMemory F W τ1 :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F hv0 _ _ (by decide) (by decide)
      (by decide)
  have hx1 : τ1.vars canonical.exp = adjointExp u q := by simp [τ1]
  ---------------- stage 2
  obtain ⟨τ2, r2, a2, i2, o2, f2, s2, p2, t2, g2, w2⟩ := buffers_run F h hd1
  have hd2 := Hdr.of_vars hd1 (· ∈ xsGram.map Prod.fst) f2 (by decide)
  have hv2 := valid_of_regs F hv1 (f2 _ (by decide)) (f2 _ (by decide)) (f2 _ (by decide)) a2
  have hx2 : τ2.vars canonical.exp = adjointExp u q := (f2 _ (by decide)).trans hx1
  have len2 : (τ2.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by rw [a2]; exact hlen0
  obtain ⟨da2, db2, dc2⟩ := pg_dims F h hd2
  have mb2 : τ2.vars canonical.modBase = 0 := hd2.mb.trans h.modBase
  ---------------- stage 3
  obtain ⟨τ3, r3, I3, idx3⟩ := powered_stage F τ2 hv2 s2 p2 da2 db2 dc2 ha hb hc hsm.2.1
    (by rw [hx2]; exact hadj) (by pomega) (by pomega) (by pomega) (by rw [len2]; pomega)
    (by rw [mb2]; pomega)
  obtain ⟨ρin, ρout, ρcnt, ρarr⟩ := powerInstalled_regs τ2 (physN F.e (sortedN a b c))
    (physN F.e (poweredN a b c)) (c*(a*b))
  have f3 := pow_frame F I3
  have hd3 := Hdr.of_vars hd2 PowWrites f3 (by decide)
  have hv3 := I3.valid
  have hx3 : τ3.vars canonical.exp = adjointExp u q := (f3 _ (by decide)).trans hx2
  have t3 : τ3.vars Problem18P36LargeCovariantController20261003.transposedBase =
      physN F.e (transposedN a b c) := (f3 _ (by decide)).trans t2
  have g3 : τ3.vars Problem18P36LargeCovariantController20261003.familyBase =
      physN F.e (firstGramN a b c) := (f3 _ (by decide)).trans g2
  have w3 : τ3.vars Problem18P36LargeCovariantController20261003.scratchBase =
      physN F.e (firstPowerN a b c) := (f3 _ (by decide)).trans w2
  have lens3 : ∀ arr, (τ3.arrs arr).length = (σ.arrs arr).length := by
    intro arr; rw [I3.frame.2.1 arr, ρarr, a2]; rfl
  have mem3 : ∀ j, j < physN F.e (poweredN a b c) →
      (τ3.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj
    by_cases hjl : j < (σ.arrs canonical.mem).length
    · have := I3.memory j (by rw [ρarr, a2]; exact hjl) (by rw [ρout]; exact Or.inl hj)
      rw [this, ρarr, a2]; rfl
    · rw [List.getD_eq_default _ _ (by rw [lens3]; pomega),
        List.getD_eq_default _ _ (by pomega)]
  ---------------- stage 4
  obtain ⟨τ4, r4, a4, i4, o4, f4, ab4, ob4, rc4, cc4, tt4⟩ := transposeConfig_run F h hd3
  have hd4 := Hdr.of_vars hd3 (· ∈ xsTranspose.map Prod.fst) f4 (by decide)
  have hv4 := valid_of_regs F hv3 (f4 _ (by decide)) (f4 _ (by decide)) (f4 _ (by decide)) a4
  have hx4 : τ4.vars canonical.exp = adjointExp u q := (f4 _ (by decide)).trans hx3
  have len4 : (τ4.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [a4, lens3]; exact hlen0
  have mb4 : τ4.vars canonical.modBase = 0 := hd4.mb.trans h.modBase
  ---------------- stage 5
  obtain ⟨r5, hv5, mat5, vars5, arrs5, lens5, out5, inp5, outp5⟩ :=
    transpose_stage F (m := c) (n := a*b) τ4 hv4 rc4 cc4 tt4 hsm.2.2.2.2.2.1 hsm.2.2.1
      hsm.1 (by rw [ab4, ob4]; pomega) (by rw [ob4, len4]; pomega) (by rw [mb4, ob4]; pomega)
  let τ5 := Problem18IMPMatrixTranspose20261001.state τ4 F.e c (a*b) (F.e*(c*(a*b)))
  have hd5 := Hdr.of_vars hd4 (· = Problem18IMPMatrixTranspose20261001.index) vars5 (by decide)
  ---------------- stage 6
  let τ6 := τ5.setVar Problem18P36LargeCovariantController20261003.poweredBase
    (physN F.e (sortedN a b c))
  have r6 : Run W (.assign Problem18P36LargeCovariantController20261003.poweredBase sortedBase)
      τ5 τ6 (1 + sortedBase.size) := by
    apply Run.assign
    obtain ⟨nn1,-,-,-,-,-,-,-,-⟩ := pg_hdr_nom F h hd5
    obtain ⟨pp1,-,-,-,-,-,-,-,-⟩ := pg_hdr_pos F h hd5
    exact phys_eval τ5 sortedSlot pp1 nn1 (pg_e_reg F h hd5) hepos (by pomega)
  have f6 : ∀ x, ¬ (x = Problem18P36LargeCovariantController20261003.poweredBase) →
      τ6.vars x = τ5.vars x := by
    intro x hx; simp [τ6, hx]
  have hd6 := Hdr.of_vars hd5 _ f6 (by decide)
  have hv6 : ValidMemory F W τ6 :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F hv5 _ _ (by decide) (by decide)
      (by decide)
  have x6 : ∀ x, x ≠ Problem18P36LargeCovariantController20261003.poweredBase →
      x ≠ Problem18IMPMatrixTranspose20261001.index → x ∉ xsTranspose.map Prod.fst →
      τ6.vars x = τ3.vars x := by
    intro x h1 h2 h3
    rw [f6 x h1, vars5 x h2, f4 x h3]
  have hx6 : τ6.vars canonical.exp = adjointExp u q :=
    (x6 _ (by decide) (by decide) (by decide)).trans hx3
  have mb6 : τ6.vars canonical.modBase = 0 := hd6.mb.trans h.modBase
  have arr6 : τ6.arrs = τ5.arrs := rfl
  have len6 : (τ6.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [arr6, lens5, len4]
  obtain ⟨da6, db6, dc6⟩ := pg_dims F h hd6
  ---------------- stage 7
  obtain ⟨τ7, r7, hv7, mat7, mem7, vars7, lens7, inp7, outp7⟩ :=
    product_stage F τ6 hv6
      ((x6 _ (by decide) (by decide) (by decide)).trans t3)
      (show τ6.vars Problem18P36LargeCovariantController20261003.poweredBase =
        physN F.e (sortedN a b c) by simp [τ6])
      ((x6 _ (by decide) (by decide) (by decide)).trans g3)
      ((x6 _ (by decide) (by decide) (by decide)).trans w3)
      da6 db6 dc6 ha hb hc (by rw [hx6]; exact hadj) (by rw [mb6]; pomega)
      (by pomega) (by rw [show a*b*c = c*(a*b) by ring]; pomega) (by pomega)
      (by rw [len6]; pomega)
  have hd7 := Hdr.of_vars hd6 (· ∈ scalarWrites
    Problem18P36LargeCovariantController20261003.productProgram) vars7 (by decide)
  have hx7 : τ7.vars canonical.exp = adjointExp u q := (vars7 _ (by decide)).trans hx6
  ---------------- stage 8
  obtain ⟨τ8, r8, a8, i8, o8, f8, gR, pR, wR, oR, sR, fR⟩ := ctrl_run F h hd7
  have hd8 := Hdr.of_vars hd7 (· ∈ xsCtrl.map Prod.fst) f8 (by decide)
  have hv8 := valid_of_regs F hv7 (f8 _ (by decide)) (f8 _ (by decide)) (f8 _ (by decide)) a8
  have hx8 : τ8.vars canonical.exp = adjointExp u q := (f8 _ (by decide)).trans hx7
  have len8 : (τ8.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [a8, lens7, len6]
  ---------------- stage 9
  obtain ⟨-,-,-,-,-,-,nn7,-,-⟩ := pg_hdr_nom F h hd8
  obtain ⟨-,-,-,-,-,-,pp7,-,-⟩ := pg_hdr_pos F h hd8
  obtain ⟨τ9, r9, hv9, one9, out9, vars9, arrs9, lens9, inp9, outp9⟩ :=
    one_stage F τ8 hv8 (phys_eval τ8 firstOneSlot pp7 nn7 (pg_e_reg F h hd8) hepos (by pomega))
      (by rw [hd8.mb.trans h.modBase]; have := physN_ge F.e (firstOneN a b c); pomega)
      (by rw [len8]; exact hPo)
  have hd9 := Hdr.of_vars hd8 (fun x => x = Mathproof.Problem18P36LargeNativeReset20261004.resetBase ∨
      x = Mathproof.Problem18P36LargeNativeReset20261004.resetIndex)
    (fun x hx => by simp only [not_or] at hx; exact vars9 x hx.1 hx.2) (by decide)
  have f9 : ∀ x, x ≠ Mathproof.Problem18P36LargeNativeReset20261004.resetBase →
      x ≠ Mathproof.Problem18P36LargeNativeReset20261004.resetIndex →
      τ9.vars x = τ8.vars x := vars9
  ---------------- run
  have rG := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
  have rall := rG.seq (r8.seq r9)
  refine ⟨τ9, ?_, ?_⟩
  · apply rall.mono
    have hs := stepCost_adj_le F.e u q
    have hm := Nat.mul_le_mul_right (c*(a*b)) (Nat.add_le_add_right hs 4)
    rw [hx2]
    unfold firstPrepCost
    pomega
  ---------------- outputs
  have sorted6 : ∀ j < a*b*c*F.e,
      (τ6.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 =
        (σ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 := by
    intro j hj
    have hjN : j < F.e*(c*(a*b)) := by
      have : a*b*c*F.e = F.e*(c*(a*b)) := by ring
      pomega
    rw [arr6, out5 _ (Or.inl (by rw [ob4]; pomega)), a4, mem3 _ (by pomega)]
  have sorted9 : ∀ j < a*b*c*F.e,
      (τ9.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 =
        (σ.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 := by
    intro j hj
    have hjN : j < F.e*(c*(a*b)) := by
      have : a*b*c*F.e = F.e*(c*(a*b)) := by ring
      pomega
    rw [out9 _ (Or.inl (by pomega)), a8,
      mem7 _ (by rw [len6]; pomega) (Or.inl (by pomega)) (Or.inl (by pomega)), sorted6 j hj]
  have gram97 : Problem18IMPMatrixMemory20261001.matrix F τ9 (physN F.e (firstGramN a b c))
      (a*b) (a*b) =
      Problem18IMPMatrixMemory20261001.matrix F τ7 (physN F.e (firstGramN a b c))
        (a*b) (a*b) := by
    apply matrix_congr
    intro z hz
    rw [out9 _ (Or.inl (by pomega)), a8]
  have hsortedσ := h.sorted
  have Sm : ∀ k y, Problem18IMPMatrixMemory20261001.matrix F τ6
      (physN F.e (sortedN a b c)) c (a*b) k y = A k (gramIndex rfl y) := by
    apply sorted_matrix F A τ6
    intro j hj; rw [sorted6 j hj]; exact hsortedσ j hj
  have Tm : ∀ x k, Problem18IMPMatrixMemory20261001.matrix F τ6
      (physN F.e (transposedN a b c)) (a*b) c x k = (A k (gramIndex rfl x))^(adjointExp u q) := by
    intro x k
    rw [matrix_arrs F arr6, ← ob4, mat5, Matrix.transpose_apply, ab4,
      matrix_arrs F a4]
    have hidx : k.val*(a*b) + x.val < τ3.vars Problem18IMPMatrixPowerMap20261001.index := by
      rw [idx3]
      have := Problem18IMPMatrixMemory20261001.index_lt k x
      exact this
    have hval := I3.values _ hidx
    rw [ρout, ρin, powerInstalled_vars τ2 _ _ _ _ (by decide) (by decide) (by decide), hx2]
      at hval
    unfold Problem18IMPMatrixMemory20261001.matrix Problem18IMPMatrixMemory20261001.address
    rw [hval]
    have hs := sorted_matrix F A σ (base := physN F.e (sortedN a b c)) hsortedσ k x
    unfold Problem18IMPMatrixMemory20261001.matrix Problem18IMPMatrixMemory20261001.address at hs
    rw [← hs]
    unfold slice; rw [ρarr, a2]; rfl
  have hgram := gram_sem u q A _ _ _ (gram97.trans mat7) Tm Sm
  have lens9 : ∀ arr, (τ9.arrs arr).length = (σ.arrs arr).length := by
    intro arr; rw [lens9, a8, lens7, arr6, lens5, a4, lens3]
  have one9' : decode F (slice F τ9 canonical (physN F.e (firstOneN a b c))) = 1 := one9
  exact ⟨hv9, hd9, lens9, sorted9, hgram, one9',
    (f9 _ (by decide) (by decide)).trans gR, (f9 _ (by decide) (by decide)).trans pR,
    (f9 _ (by decide) (by decide)).trans wR, (f9 _ (by decide) (by decide)).trans oR,
    (f9 _ (by decide) (by decide)).trans sR, (f9 _ (by decide) (by decide)).trans fR,
    ((f9 _ (by decide) (by decide)).trans (f8 _ (by decide))).trans hx7,
    inp9.trans (i8.trans (inp7.trans ((show τ6.inp = τ4.inp from inp5).trans
      (i4.trans (I3.frame.2.2.1.trans (i2.trans rfl)))))),
    outp9.trans (o8.trans (outp7.trans ((show τ6.out = τ4.out from outp5).trans
      (o4.trans (I3.frame.2.2.2.trans (o2.trans rfl))))))⟩

end chain3

/-! ## Endpoint contracts -/

section endpoint

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ τ : Env}

theorem pg_of_prep (h : PostGather F W Sn a b c u q A σ) (hp : PrepOut F W a b c u q A σ τ) :
    PostGather F W Sn a b c u q A τ := by
  obtain ⟨da, db, dc⟩ := pg_dims F h hp.hdr
  refine ⟨hp.valid, by rw [hp.lens]; exact h.length, h.a_pos, h.b_pos, h.c_pos, h.fit,
    by rw [hp.lens]; exact h.scratch_len, h.sn_word, h.q_word, ⟨da, db, dc⟩, ?_, ?_, ?_,
    by rw [hp.hdr.u]; exact h.u_reg, by rw [hp.hdr.q]; exact h.q_reg,
    by rw [hp.hdr.mb]; exact h.modBase, ?_⟩
  · rw [hp.hdr.a, hp.hdr.b, hp.hdr.c]; exact h.hdr_pos
  · rw [hp.hdr.a, hp.hdr.b, hp.hdr.c]; exact h.hdr_prod
  · rw [hp.hdr.a, hp.hdr.b, hp.hdr.c]; exact h.hdr_sum
  · intro j hj; rw [hp.sorted j hj]; exact h.sorted j hj

theorem runtime_of_prep (h : PostGather F W Sn a b c u q A σ)
    (hp : PrepOut F W a b c u q A σ τ) :
    Problem18P36LargeFirstExecution20261004.RuntimeLayout F W a b c (a*b)
      (physN F.e (firstGramN a b c)) (physN F.e (firstPowerN a b c))
      (physN F.e (firstProductWorkN a b c)) τ := by
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11⟩ := pg_nums F h
  obtain ⟨da, db, dc⟩ := pg_dims F h hp.hdr
  have hsm := pg_small F h
  have hlen : (τ.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [hp.lens]; exact h.length
  have hepos := F.degree_pos
  have ha := h.a_pos; have hb := h.b_pos; have hc := h.c_pos
  have hab : 0 < a*b := Nat.mul_pos ha hb
  have h1 : (a*b)*(a*b) ≤ F.e*((a*b)*(a*b)) := Nat.le_mul_of_pos_left _ hepos
  have h2 : F.e*((a*b)*(a*b)) ≤ c*(2*(F.e*((a*b)*(a*b)))) := by
    have : F.e*((a*b)*(a*b)) ≤ 2*(F.e*((a*b)*(a*b))) := by pomega
    exact this.trans (Nat.le_mul_of_pos_left _ hc)
  have h3 : a*b ≤ (a*b)*(a*b) := Nat.le_mul_of_pos_right _ hab
  have hmb : τ.vars canonical.modBase = 0 := hp.hdr.mb.trans h.modBase
  have hbw : Problem18P36LargeFirstLayout20261003.blockWords F (a*b) = F.e*((a*b)*(a*b)) := rfl
  refine ⟨⟨hp.valid, hab, by pomega, by pomega, hsm.2.2.2.2.2.1,
      by rw [hp.expR]; exact adj_lt F h, by rw [hmb]; pomega,
      by rw [hbw]; pomega, by rw [hlen]; pomega⟩,
    rfl, hsm.2.2.2.1, hsm.2.2.2.2.1, hc, hsm.2.2.2.2.2.1, by pomega, by pomega, by pomega,
    by rw [hbw]; pomega, by rw [hbw]; pomega, by rw [hbw]; pomega,
    by rw [hbw, hlen]; pomega, by rw [hbw]; pomega, da, db, dc, hp.gramR, hp.powR, hp.workR⟩

end endpoint

/-! ## Trace-controller input after the power loop -/

section traceinput

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
variable {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {σ τ : Env}

theorem trace_input (h : PostGather F W Sn a b c u q A σ) (hp : PrepOut F W a b c u q A σ τ)
    (ρ : Env)
    (hR : Problem18P36LargeFirstExecution20261004.RuntimeLayout F W a b c (a*b)
      (physN F.e (firstGramN a b c)) (physN F.e (firstPowerN a b c))
      (physN F.e (firstProductWorkN a b c)) ρ)
    (hI : Problem18P36LargeFirstLayout20261003.PowerInvariant F W (a*b)
      (physN F.e (firstPowerN a b c)) (physN F.e (firstGramN a b c)) c
      (Problem18IMPMatrixMemory20261001.matrix F τ (physN F.e (firstGramN a b c)) (a*b) (a*b))
      ρ)
    (hregs : ∀ x, x ∉ scalarWrites Problem18P36LargeFirstController20261003.powerProgram →
      ρ.vars x = τ.vars x)
    (hmem : ∀ j < (τ.arrs canonical.mem).length,
      Problem18P36LargeFirstFullExecution20261004.PowerOutside F (a*b) c
        (physN F.e (firstPowerN a b c)) (physN F.e (firstProductWorkN a b c)) j →
      (ρ.arrs canonical.mem).getD j 0 = (τ.arrs canonical.mem).getD j 0)
    (hlenρ : (ρ.arrs canonical.mem).length = (τ.arrs canonical.mem).length) :
    Problem18P36LargeFirstFullExecution20261004.ProgramInput F W a b c u q A ρ := by
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11⟩ := pg_nums F h
  have hsm := pg_small F h
  have hepos := F.degree_pos
  have ha := h.a_pos; have hb := h.b_pos; have hc := h.c_pos
  have hlenτ : (τ.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [hp.lens]; exact h.length
  have hlen : (ρ.arrs canonical.mem).length = F.e + 1 + Sn*F.e := hlenρ.trans hlenτ
  have hfamρ : ρ.vars Problem18P36LargeFirstController20261003.familyBase =
      physN F.e (firstFamilyN a b c) := (hregs _ (by decide)).trans hp.famR
  have honeρ : ρ.vars Problem18P36LargeFirstController20261003.oneBase =
      physN F.e (firstOneN a b c) := (hregs _ (by decide)).trans hp.oneR
  have hscrρ : ρ.vars Problem18P36LargeFirstController20261003.scratchBase =
      physN F.e (firstScratchN a b c) := (hregs _ (by decide)).trans hp.scrR
  have hexpρ : ρ.vars canonical.exp = adjointExp u q := (hregs _ (by decide)).trans hp.expR
  have hmbρ : ρ.vars canonical.modBase = 0 :=
    ((hregs _ (by decide)).trans hp.hdr.mb).trans h.modBase
  have hpowρ := hR.base_eq
  let L := Problem18P36LargeFirstFullExecution20261004.loopStart ρ (c*b*b)
  have Lv : ∀ x, x ≠ Problem18P36LargeFirstController20261003.cursor →
      x ≠ Problem18P36LargeFirstController20261003.limit → L.vars x = ρ.vars x := by
    intro x h1 h2
    simp [L, Problem18P36LargeFirstFullExecution20261004.loopStart,
      Problem18P36LargeFirstFullExecution20261004.start1, h1, h2]
  have Larr : L.arrs = ρ.arrs := rfl
  have hcbb : c*b*b ≤ F.e*(c*b*b) := Nat.le_mul_of_pos_left _ hepos
  have hcbbW : c*b*b < W := by pomega
  have hvL : ValidMemory F W L := by
    simp only [L, Problem18P36LargeFirstFullExecution20261004.loopStart,
      Problem18P36LargeFirstFullExecution20261004.start1]
    repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
    all_goals first | exact hI.valid | decide
  have Lfam : L.vars Problem18P36LargeFirstController20261003.familyBase =
      physN F.e (firstFamilyN a b c) := (Lv _ (by decide) (by decide)).trans hfamρ
  have Lone : L.vars Problem18P36LargeFirstController20261003.oneBase =
      physN F.e (firstOneN a b c) := (Lv _ (by decide) (by decide)).trans honeρ
  have Lscr : L.vars Problem18P36LargeFirstController20261003.scratchBase =
      physN F.e (firstScratchN a b c) := (Lv _ (by decide) (by decide)).trans hscrρ
  have Lpow : L.vars Problem18P36LargeFirstController20261003.poweredGramBase =
      physN F.e (firstPowerN a b c) := (Lv _ (by decide) (by decide)).trans hpowρ
  have hLlen : (L.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by rw [Larr]; exact hlen
  have Lda : L.vars Problem18P36LargeFirstController20261003.dimA = a :=
    (Lv _ (by decide) (by decide)).trans hR.dimA_eq
  have Ldb : L.vars Problem18P36LargeFirstController20261003.dimB = b :=
    (Lv _ (by decide) (by decide)).trans hR.dimB_eq
  have Ldc : L.vars Problem18P36LargeFirstController20261003.dimC = c :=
    (Lv _ (by decide) (by decide)).trans hR.dimC_eq
  -- limit evaluation
  have hlimit : Problem18P36LargeFirstFullExecution20261004.limitExpr.evalB W
      (Problem18P36LargeFirstFullExecution20261004.start1 ρ) = some (c*b*b) := by
    let s := Problem18P36LargeFirstFullExecution20261004.start1 ρ
    have sv : ∀ x, x ≠ Problem18P36LargeFirstController20261003.cursor → s.vars x = ρ.vars x := by
      intro x h1; simp [s, Problem18P36LargeFirstFullExecution20261004.start1, h1]
    have eB : Problem18P36LargeFirstController20261003.exB.evalB W s = some b := by
      have := (sv _ (by decide)).trans hR.dimB_eq
      rw [← this]; exact evalB_var (by rw [this]; exact hsm.2.2.2.2.1)
    have eC : Problem18P36LargeFirstController20261003.exC.evalB W s = some c := by
      have := (sv _ (by decide)).trans hR.dimC_eq
      rw [← this]; exact evalB_var (by rw [this]; exact hsm.2.2.2.2.2.1)
    have hbb : b*b ≤ c*b*b := by
      have : 1*(b*b) ≤ c*(b*b) := Nat.mul_le_mul_right _ hc
      have e : c*b*b = c*(b*b) := by ring
      pomega
    have e1 := evalB_bin (op := Bop.mul) eB eB (show b*b < W by pomega)
    have e2 := evalB_bin (op := Bop.mul) eC e1 (show c*(b*b) < W by
      have e : c*b*b = c*(b*b) := by ring
      pomega)
    rw [show c*b*b = c*(b*b) by ring]
    exact e2
  -- address facts
  have haddr : FirstTraceAddressFacts F W a b c L := by
    refine ⟨hvL, ha, hb, hc, ⟨Lda, Ldb, Ldc⟩, by simp [L,
      Problem18P36LargeFirstFullExecution20261004.loopStart,
      Problem18P36LargeFirstFullExecution20261004.start1,
      Problem18P36LargeFirstController20261003.cursor,
      Problem18P36LargeFirstController20261003.limit],
      by simp [L, Problem18P36LargeFirstFullExecution20261004.loopStart], hcbbW,
      by rw [Lfam, hLlen]; pomega, by rw [Lfam, Lscr]; pomega, ?_⟩
    intro ρ' hv' hfr hcur
    have pr : ∀ x ∈ Problem18P36LargeFirstFullExecution20261004.protectedRegs,
        ρ'.vars x = L.vars x := hfr.1
    have hlen' : (ρ'.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
      rw [hfr.2.2.1 canonical.mem]; exact hLlen
    exact trace_entry F ρ' hv'
      ((pr _ (by decide)).trans Lda) ((pr _ (by decide)).trans Ldb)
      ((pr _ (by decide)).trans Ldc) rfl hcur
      (pr _ (by decide)) (pr _ (by decide)) (pr _ (by decide)) (pr _ (by decide))
      (by rw [pr _ (by decide), Lv _ (by decide) (by decide), hmbρ, Lpow]; pomega)
      (by rw [pr _ (by decide), Lv _ (by decide) (by decide), hexpρ]; exact adj_lt F h)
      hlen' ha hb hc
      (by simp only [Problem18P36LargeFirstFullExecution20261004.oneAt, Problem18P36LargeFirstFullExecution20261004.scratchAt]; rw [Lpow, Lone]; pomega) (by simp only [Problem18P36LargeFirstFullExecution20261004.oneAt, Problem18P36LargeFirstFullExecution20261004.scratchAt]; rw [Lone, Lfam]; pomega)
      (by simp only [Problem18P36LargeFirstFullExecution20261004.oneAt, Problem18P36LargeFirstFullExecution20261004.scratchAt]; rw [Lfam, Lscr]; pomega)
      (by simp only [Problem18P36LargeFirstFullExecution20261004.oneAt, Problem18P36LargeFirstFullExecution20261004.scratchAt]; rw [Lscr]; pomega)
  -- value facts
  have hval : FirstTraceValueFacts F W a b c (a*b) (physN F.e (firstGramN a b c))
      (physN F.e (firstPowerN a b c)) u q A
      (Problem18IMPMatrixMemory20261001.matrix F τ (physN F.e (firstGramN a b c)) (a*b) (a*b))
      ρ L := by
    have taddr : ∀ (t : Fin c) (r s : Fin b) (i : Fin a),
        Problem18P36LargeFirstFullExecution20261004.traceAt F L a b
            (Problem18P36LargeFirstFullExecution20261004.flatIndex t r s) +
          F.e*(i.val*Problem18P36LargeFirstFullExecution20261004.strideAt a b) =
        Problem18IMPMatrixMemory20261001.address F
          (Problem18P36LargeFirstLayout20261003.powerAt F (physN F.e (firstPowerN a b c))
            (a*b) t.val) (a*b) (i.val*b+s.val) (i.val*b+r.val) := by
      intro t r s i
      obtain ⟨d1, d2, d3⟩ := flat_decomp (b := b) t r s
      unfold Problem18P36LargeFirstFullExecution20261004.traceAt
        Problem18P36LargeFirstFullExecution20261004.flatIndex
        Problem18P36LargeFirstFullExecution20261004.strideAt
        Problem18IMPMatrixMemory20261001.address Problem18P36LargeFirstLayout20261003.powerAt
        Problem18P36LargeFirstLayout20261003.blockWords
      rw [Lpow, d1, d2, d3]
      ring
    have tbound : ∀ (t : Fin c) (r s : Fin b) (i : Fin a),
        Problem18P36LargeFirstFullExecution20261004.traceAt F L a b
            (Problem18P36LargeFirstFullExecution20261004.flatIndex t r s) +
          F.e*(i.val*Problem18P36LargeFirstFullExecution20261004.strideAt a b) + F.e ≤
        physN F.e (firstProductWorkN a b c) := by
      intro t r s i
      obtain ⟨d1, d2, d3⟩ := flat_decomp (b := b) t r s
      have := trace_bound (e := F.e) t.isLt s.isLt r.isLt i.isLt
      unfold Problem18P36LargeFirstFullExecution20261004.traceAt
        Problem18P36LargeFirstFullExecution20261004.flatIndex
        Problem18P36LargeFirstFullExecution20261004.strideAt
      rw [Lpow, d1, d2, d3]
      have eq : F.e*(t.val*(2*((a*b)*(a*b))) + s.val*(a*b) + r.val) =
          F.e*(t.val*(2*((a*b)*(a*b))) + (s.val*(a*b)+r.val)) := by ring
      rw [eq]; pomega
    refine ⟨rfl, rfl, hI, hp.gram, taddr, ?_, ?_, ?_, ?_, ?_⟩
    · intro t r s i
      have := tbound t r s i
      unfold Fits; rw [hLlen]; pomega
    · intro t r s i z
      have := tbound t r s i
      have hz := z.isLt
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      · rw [Lfam]; pomega
      · rw [Lscr]; pomega
    · unfold Fits Problem18P36LargeFirstFullExecution20261004.oneAt; rw [Lone, hLlen]; pomega
    · intro z
      have hz := z.isLt
      unfold Problem18P36LargeFirstFullExecution20261004.oneAt
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      · rw [Lone, Lfam]; pomega
      · rw [Lone, Lscr]; pomega
    · unfold Problem18P36LargeFirstFullExecution20261004.oneAt
      rw [Lone, ← hp.one]
      apply congrArg (decode F)
      funext z
      unfold slice
      rw [Larr]
      have hz := z.isLt
      apply hmem _ (by rw [hlenτ]; pomega)
      unfold Problem18P36LargeFirstFullExecution20261004.PowerOutside
        Problem18P36LargeFirstLayout20261003.blockWords
      exact ⟨Or.inr (by pomega), Or.inr (by pomega)⟩
  exact firstProgramInput F hlimit haddr hval

end traceinput

/-! ## Polynomial envelope of the preparation cost -/

section costbound

theorem gramBufferCost_le : gramBufferCost ≤ 100000 := by decide
theorem transposeConfigCost_le : transposeConfigCost ≤ 100000 := by decide
theorem ctrlCost_le : ctrlCost ≤ 100000 := by decide
theorem sortedBase_size_le : sortedBase.size ≤ 100000 := by decide
theorem firstOneSlot_size_le : (physicalSlot firstOneSlot).size ≤ 100000 := by decide

theorem firstPrepCost_le {K : Type} [Field K] (F : FieldPresentation K)
    {N a b c q : Nat} (hN : 1 ≤ N) (he : F.e ≤ N) (_hp : F.p.size ≤ N) (hq : q.size ≤ N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    firstPrepCost F a b c q ≤ 10^41 * N^40 := by
  have hab : a*b ≤ N*N := Nat.mul_le_mul ha hb
  have hcab : c*(a*b) ≤ N*N*N := by
    have := Nat.mul_le_mul hc hab
    calc c*(a*b) ≤ N*(N*N) := this
      _ = N*N*N := by ring
  have h1 := Problem18P36LargeCostBounds20261004.power_map_cost_le (x := q) hN he hq hcab
  have h2 := Problem18P36LargeCostBounds20261004.power_map_cost_le (x := 1) hN he
    (by simp; pomega) hcab
  have h3 := Problem18P36LargeCostBounds20261004.transpose_cost_le (m := c) (n := a*b)
    hN he hc hab
  have h4 := Problem18P36LargeCostBounds20261004.product_loop_cost_le (n := a*b) (k := c)
    hN he hab hc
  have c1 := gramBufferCost_le
  have c2 := transposeConfigCost_le
  have c3 := ctrlCost_le
  have c4 := sortedBase_size_le
  have c5 := firstOneSlot_size_le
  have hP : 1 ≤ N^40 := Nat.one_le_pow _ _ hN
  have hNP : N ≤ N^40 := by
    calc N = N^1 := (pow_one N).symm
      _ ≤ N^40 := Nat.pow_le_pow_right hN (by norm_num)
  have hsplit : (Problem18IMPMatrixPowerMap20261001.stepCost F.e q +
      Problem18IMPMatrixPowerMap20261001.stepCost F.e 1 + 4) * (c*(a*b)) ≤
      (Problem18IMPMatrixPowerMap20261001.stepCost F.e q + 4) * (c*(a*b)) +
      (Problem18IMPMatrixPowerMap20261001.stepCost F.e 1 + 4) * (c*(a*b)) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by pomega)
  have h10 : 10^41 * N^40 = 10 * (10^40 * N^40) := by ring
  have hbig : 10^6 ≤ 10^40 * N^40 := by
    have : 10^6 ≤ 10^40 := by norm_num
    calc 10^6 ≤ 10^40 := this
      _ = 10^40 * 1 := by ring
      _ ≤ 10^40 * N^40 := Nat.mul_le_mul_left _ hP
  have hbigN : 13 * F.e ≤ 10^40 * N^40 := by
    have : 13 * N^40 ≤ 10^40 * N^40 := Nat.mul_le_mul_right _ (by norm_num)
    pomega
  unfold Problem18P36LargeCostBounds20261004.phaseBound at h1 h2 h3 h4
  unfold firstPrepCost Mathproof.Problem18P36LargeNativeReset20261004.resetCost
  pomega

end costbound

/-! ## Main theorem -/

/-- The literal raw-first preparation prefix, from the post-gather state, returns
to the post-gather state and supplies the complete framed input contract of the
certified raw-first power/trace controller. -/
theorem first_prep_run {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)
    {W Sn a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K} {sigma : Env}
    (h : PostGather F W Sn a b c u q A sigma) :
    ∃ tau, Run W (.seq firstGramProgram (.seq configureFirstController initializeOne))
        sigma tau (firstPrepCost F a b c q) ∧
      PostGather F W Sn a b c u q A tau ∧
      Problem18P36LargeFirstFullExecution20261004.FullProgramInputF F W a b c (a*b)
        (physN F.e (firstGramN a b c)) (physN F.e (firstPowerN a b c))
        (physN F.e (firstProductWorkN a b c)) u q A
        (Problem18IMPMatrixMemory20261001.matrix F tau
          (physN F.e (firstGramN a b c)) (a*b) (a*b)) tau ∧
      tau.vars Problem18P36LargeFirstController20261003.familyBase =
        physN F.e (firstFamilyN a b c) ∧
      tau.vars canonical.exp < W ∧
      tau.inp = sigma.inp ∧ tau.out = sigma.out := by
  obtain ⟨-,-,-,-,-,-,n7,n8,n9,-,-⟩ := pg_nums F h
  obtain ⟨tau, hrun, hp⟩ := prep_chain F h (by pomega)
  refine ⟨tau, hrun, pg_of_prep F h hp, ⟨runtime_of_prep F h hp, rfl, ?_⟩, hp.famR,
    by rw [hp.expR]; exact adj_lt F h, hp.inp, hp.out⟩
  intro rho hR hI hregs _harr hlens hmem
  exact trace_input F h hp rho hR hI hregs hmem (hlens canonical.mem)

end Mathproof.Problem18P36LargeFirstPrep20261004
end

-- Module 1052/1686: Mathproof.Meta.Problem18P36LargeSourceRun20261004
section
/-!
# P36 large route (route code 3): canonical source run

Target (BRIEF.md):

  theorem canonical_large_source_run {K : Type} [Field K] [Fintype K] [BEq K]
    [LawfulBEq K] [DecidableEq K] (F : FieldPresentation K) (cutoff : Nat) (u : Bool)
    (q : Nat) {a b c : Nat} (A : RectTensor a b c K) (timePolynomial : Polynomial Nat)
    (hv : validSize K u q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3)
    (htime : ∀ n, largeTimeBound n ≤ timePolynomial.eval n) :
    ∃ result, CanonicalOneBitRun program sourceWordPolynomial timePolynomial
        (routedSourceWords F cutoff u q A) result ∧
      result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Mathproof.Problem18P36LargeSourceRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18TensorSorting20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36LargeState20261004

/-- Constant of the large-route time bound. -/
def largeTimeConstant : Nat := 10 ^ 100

/-- Degree of the large-route time bound. -/
def largeTimeDegree : Nat := 100

/-- Explicit polynomial time bound for route code 3, in `n = bitSize words`. -/
def largeTimeBound (n : Nat) : Nat := largeTimeConstant * (n+1) ^ largeTimeDegree

theorem largeTimeBound_eq (n : Nat) :
    largeTimeBound n = largeTimeConstant * (n+1) ^ largeTimeDegree := rfl

/-! ## Bit-size bounds of a genuine routed source record -/

theorem routedSourceWords_bounds {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)
    F.e ≤ n ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ a*b*c*F.e ≤ n ∧
      F.p.size + 1 ≤ n ∧ q.size + 1 ≤ n ∧
      (routedSourceWords F cutoff u q A).length ≤ n := by
  intro n
  have hlen := Lax51Proofs.Encoding.length_le_bitSize (routedSourceWords F cutoff u q A)
  rw [routedSourceWords_length] at hlen
  have he := F.degree_pos
  have hae : a ≤ a*b*c*F.e := by
    calc a ≤ a*b := Nat.le_mul_of_pos_right _ hb
      _ ≤ a*b*c := Nat.le_mul_of_pos_right _ hc
      _ ≤ a*b*c*F.e := Nat.le_mul_of_pos_right _ he
  have hbe : b ≤ a*b*c*F.e := by
    calc b ≤ a*b := Nat.le_mul_of_pos_left _ ha
      _ ≤ a*b*c := Nat.le_mul_of_pos_right _ hc
      _ ≤ a*b*c*F.e := Nat.le_mul_of_pos_right _ he
  have hce : c ≤ a*b*c*F.e := by
    calc c ≤ a*b*c := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
      _ ≤ a*b*c*F.e := Nat.le_mul_of_pos_right _ he
  have hp := Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem
    (show F.p ∈ routedSourceWords F cutoff u q A by simp [routedSourceWords])
  have hq := Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem
    (show q ∈ routedSourceWords F cutoff u q A by simp [routedSourceWords])
  rw [Nat.size_eq_bits_len] at hp hq
  have hlen' := Lax51Proofs.Encoding.length_le_bitSize (routedSourceWords F cutoff u q A)
  exact ⟨by omega, by omega, by omega, by omega, by omega, hp, hq, hlen'⟩

/-- Every sorted dimension is one of the three header dimensions. -/
theorem shape_le {a b c n : Nat} (o : Order) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (shape o a b c).1 ≤ n ∧ (shape o a b c).2.1 ≤ n ∧ (shape o a b c).2.2 ≤ n := by
  cases o <;> simp only [shape] <;> omega

theorem shape_pos {a b c : Nat} (o : Order) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (shape o a b c).1 ∧ 0 < (shape o a b c).2.1 ∧ 0 < (shape o a b c).2.2 := by
  cases o <;> simp only [shape] <;> omega

theorem shape_sum (o : Order) (a b c : Nat) :
    (shape o a b c).1 + (shape o a b c).2.1 + (shape o a b c).2.2 = a + b + c := by
  cases o <;> simp only [shape] <;> ring

theorem shape_prod (o : Order) (a b c : Nat) :
    (shape o a b c).1 * (shape o a b c).2.1 * (shape o a b c).2.2 = a * b * c := by
  cases o <;> simp only [shape] <;> ring

/-! ## Final multiply and write -/

def finalTail : Com :=
  .seq (.assign finalResult
      (.mul (.var savedSecond)
        (.var Problem18IMPAlgebraGeneration20261002.result))) <|
    .write (.var finalResult)

theorem finalTail_run {W r2 r1 : Nat} (sigma : Env)
    (hW : 2 < W) (hr2 : r2 ≤ 1) (hr1 : r1 ≤ 1)
    (hs : sigma.vars savedSecond = r2)
    (hr : sigma.vars Problem18IMPAlgebraGeneration20261002.result = r1) :
    ∃ tau, Run W finalTail sigma tau 8 ∧ tau.out = sigma.out ++ [r2*r1] ∧
      tau.inp = sigma.inp := by
  have e2 : (Expr.var savedSecond).evalB W sigma = some r2 := by
    rw [← hs]; exact evalB_var (by omega)
  have e1 : (Expr.var Problem18IMPAlgebraGeneration20261002.result).evalB W sigma =
      some r1 := by
    rw [← hr]; exact evalB_var (by omega)
  have hprod : r2*r1 ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr2 with h | h <;> subst h <;> omega
  have em := evalB_bin (op:=Bop.mul) e2 e1 (show r2*r1 < W by
    change r2*r1 < W; omega)
  have h1 := Run.assign (x:=finalResult) em
  let s1 := sigma.setVar finalResult (Bop.mul.apply r2 r1)
  have ef : (Expr.var finalResult).evalB W s1 = some (r2*r1) := by
    have : s1.vars finalResult = r2*r1 := by simp [s1, Bop.apply]
    rw [← this]; exact evalB_var (by rw [this]; omega)
  have h2 := Run.write ef
  refine ⟨_, (h1.seq h2).mono ?_, ?_, ?_⟩
  · simp [Expr.size]
  · simp [s1]
  · simp [s1]

/-! ## Correctness of the emitted bit -/

theorem large_bit_correct {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K]
    [DecidableEq K] (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3) :
    let s := shape (sortOrder a b c) a b c
    let A' := tensorEquiv (sortOrder a b c) A
    (if Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
        (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
        (fun t : Fin (s.2.1*s.2.1) =>
          Mathproof.Problem18CoordinateCovariants20261002.second F.p
            (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
            (Mathproof.Problem18CoordinateCovariants20261002.tensor
              F.e s.1 s.2.1 s.2.2 (tensorCoordinates F A'))
            (finProdFinEquiv.symm t))
      then 1 else 0) *
    (if Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
        (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
        (Mathproof.Problem18CoordinateCovariants20261002.first F.p
          (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
          (Mathproof.Problem18CoordinateCovariants20261002.tensor
            F.e s.1 s.2.1 s.2.2 (tensorCoordinates F A')))
      then 1 else 0) =
    (if Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A
      then 1 else 0) := by
  intro s A'
  rw [coordinate_rank_product_eq_rawCheck F u q A',
    sourceCheck_of_large_branch cutoff u q A hbranch]

theorem answerWords_bit (r : Bool) :
    Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some r) =
      [if r then 1 else 0] := by
  cases r <;> rfl

/-! ## Sequencing helpers -/

theorem seq2_compose {B k1 k2 : Nat} {a b d : Com} {σ τ υ : Env}
    (h1 : Run B (.seq a b) σ τ k1) (h2 : Run B d τ υ k2) :
    Run B (.seq a (.seq b d)) σ υ (k1+k2) := by
  obtain ⟨t1,ht1,hb1⟩ := h1
  obtain ⟨t2,ht2,hb2⟩ := h2
  cases hb1 with
  | seq ha hb => exact ⟨_, by omega, .seq ha (.seq hb hb2)⟩

theorem seq3_compose {B k1 k2 : Nat} {a b c d : Com} {σ τ υ : Env}
    (h1 : Run B (.seq a (.seq b c)) σ τ k1) (h2 : Run B d τ υ k2) :
    Run B (.seq a (.seq b (.seq c d))) σ υ (k1+k2) := by
  obtain ⟨t1,ht1,hb1⟩ := h1
  obtain ⟨t2,ht2,hb2⟩ := h2
  cases hb1 with
  | seq ha hbc =>
    cases hbc with
    | seq hb hc => exact ⟨_, by omega, .seq ha (.seq hb (.seq hc hb2))⟩

/-! ## Wrapper: length guard, header, route dispatch -/

theorem large_wrapper {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3)
    (timePolynomial : Polynomial Nat) (r : Bool) {tau : Env} {tailCost : Nat}
    (hrun : Run (2 ^ (sourceWordPolynomial.eval
        (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
      (.seq loadPayloadProgram (.seq sortedTensorProgram largeTail))
      (afterRoutedHeader (canonicalExtent sourceWordPolynomial
        (routedSourceWords F cutoff u q A)) (routedSourceWords F cutoff u q A))
      tau tailCost)
    (hcost : tailCost + 60 ≤ timePolynomial.eval
      (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)))
    (hout : tau.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some r)) :
    CanonicalOneBitRun program sourceWordPolynomial timePolynomial
      (routedSourceWords F cutoff u q A) r := by
  let words := routedSourceWords F cutoff u q A
  let n := Lax51.BinaryWordEncoding.bitSize words
  let W := 2 ^ (sourceWordPolynomial.eval n + n + 1)
  let ext := canonicalExtent sourceWordPolynomial words
  have hlenW : words.length < W := by
    have hlen := Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one words
    have hmono : 2^(n+1) ≤ 2^(sourceWordPolynomial.eval n+n+1) := by
      apply Nat.pow_le_pow_right (by decide)
      simp [sourceWordPolynomial_eval]
    exact hlen.trans_le hmono
  have hfour : 4 ≤ sourceWordPolynomial.eval n+n+1 := by
    rw [sourceWordPolynomial_eval]
    have hp : 1 ≤ (n+1)^10 := Nat.one_le_pow 10 _ (by omega)
    nlinarith
  have h16 : 16 ≤ W := by
    calc 16 = 2^4 := by norm_num
      _ ≤ W := Nat.pow_le_pow_right (by decide) hfour
  have hf := routedSourceHeader_fields F cutoff u q A ext
  have hbr : (afterRoutedHeader ext words).vars branchReg = 3 := by
    simpa [words] using hf.2.2.2.2.2.2.2.2.2.1.trans hbranch
  have h3 : 3 < W := by omega
  have h1 : 1 < W := by omega
  have h2 : 2 < W := by omega
  have hroute := routedBranch_large_run hbr h3 h1 h2 hrun
  have hguard : Run W guardedBody (afterLength ext words) tau (tailCost+30+20) := by
    apply guardedBody_run_of_sourceTail
    · simp [routedHeaderNames,words,routedSourceWords,
        Problem18IMPSourceDispatch20261001.routeWords_source]
    · simpa [words] using hf.1
    · omega
    · exact hroute
  have hfull : Run W program (initEnv ext (words.length::words)) tau (tailCost+30+20+10) := by
    apply program_run_of_guardedBody hlenW (by omega)
    · rw [routedSourceWords_length]
      omega
    · exact hguard
  refine ⟨tau, tailCost+30+20+10, by omega, ?_, hout⟩
  simpa [W,ext,words] using hfull

/-! ## First-core cost and register frames of the first lane -/

theorem firstCoreCost_le {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K) {N a b c : Nat} (hN : 1 ≤ N) (he : F.e ≤ N)
    (hs : F.p.size ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    Mathproof.Problem18P36LargeFirstCore20261004.firstCoreCost F a b c ≤ 10^41 * N^40 := by
  have h1 := Mathproof.Problem18P36LargeCostBounds20261004.first_full_cost_le F hN he ha hb hc
  have h2 := (Mathproof.Problem18P36LargeCostBounds20261004.dense_budget_le F hN he hs hb hc).2
  have h3 : Mathproof.Problem18IMPAssignments20261002.cost
      Mathproof.Problem18P36LargeFirstCore20261004.firstBindings ≤ 1000000 := by decide
  have hp : 1 ≤ N^40 := Nat.one_le_pow _ _ hN
  unfold Mathproof.Problem18P36LargeFirstCore20261004.firstCoreCost
  unfold Mathproof.Problem18P36LargeCostBounds20261004.phaseBound at h1 h2
  have : 10^40 * N^40 + 1000000 + 10^40 * N^40 ≤ 10^41 * N^40 := by nlinarith
  omega

theorem savedSecond_not_in_prep :
    savedSecond ∉ scalarWrites (.seq firstGramProgram
      (.seq configureFirstController initializeOne)) := by decide

theorem savedSecond_not_in_core : savedSecond ∉ scalarWrites firstCertifiedCore := by
  decide

/-! ## Assembly from the four delegated phase runs

Intermediate theorem: the four phase statements are explicit premises here;
`canonical_large_source_run` below discharges them from their proved
versions. -/

theorem canonical_large_source_run_of {K : Type} [Field K] [Fintype K] [BEq K]
    [LawfulBEq K] [DecidableEq K] (F : FieldPresentation K) (cutoff : Nat) (u : Bool)
    (q : Nat) {a b c : Nat} (A : RectTensor a b c K) (timePolynomial : Polynomial Nat)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3)
    {cP cS cR cF : Nat}
    (hP : ∃ t1, Run (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (.seq loadPayloadProgram sortedTensorProgram)
        (afterRoutedHeader (canonicalExtent sourceWordPolynomial
          (routedSourceWords F cutoff u q A)) (routedSourceWords F cutoff u q A)) t1 cP ∧
      PostGather F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) t1 ∧
      GatherSource F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        a b c A t1 ∧ t1.inp = [] ∧ t1.out = [])
    (hS : ∀ sigma, PostGather F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) sigma →
      ∃ t2, Run (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        secondCovariantLane sigma t2 cS ∧
      Problem18ClaudeIMPSlots20261001.Slots F canonical
        Problem18IMPAlgebraProductAppend20261002.q.WS
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1)) t2 ∧
      t2.vars Problem18IMPAlgebraGeneration20261002.result =
        (if Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
            (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
            (fun t : Fin ((shape (sortOrder a b c) a b c).2.1 *
                (shape (sortOrder a b c) a b c).2.1) =>
              Mathproof.Problem18CoordinateCovariants20261002.second F.p
                (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
                (Mathproof.Problem18CoordinateCovariants20261002.tensor F.e
                  (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
                  (shape (sortOrder a b c) a b c).2.2
                  (tensorCoordinates F (tensorEquiv (sortOrder a b c) A)))
                (finProdFinEquiv.symm t))
          then 1 else 0) ∧
      t2.inp = sigma.inp ∧ t2.out = sigma.out)
    (hR : ∀ sigma0 sigma1 t, PostGather F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) sigma0 →
      GatherSource F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        a b c A sigma0 →
      Run (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (.seq secondCovariantLane
          (.assign savedSecond (.var Problem18IMPAlgebraGeneration20261002.result)))
        sigma0 sigma1 t →
      Problem18ClaudeIMPSlots20261001.Slots F canonical
        Problem18IMPAlgebraProductAppend20261002.q.WS
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1)) sigma1 →
      ∃ t4, Run (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (.seq Mathproof.Problem18P36LargeNativeReset20261004.gapClear sortedTensorProgram)
        sigma1 t4 cR ∧
      PostGather F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) t4 ∧
      t4.vars savedSecond = sigma1.vars savedSecond ∧
      t4.inp = sigma1.inp ∧ t4.out = sigma1.out)
    (hF : ∀ sigma, PostGather F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) sigma →
      ∃ t5 gram base work G, Run (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (.seq firstGramProgram (.seq configureFirstController initializeOne)) sigma t5 cF ∧
      PostGather F (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) t5 ∧
      Problem18P36LargeFirstFullExecution20261004.FullProgramInputF F
        (2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1))
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2
        ((shape (sortOrder a b c) a b c).1 * (shape (sortOrder a b c) a b c).2.1)
        gram base work u q (tensorEquiv (sortOrder a b c) A) G t5 ∧
      t5.vars Problem18P36LargeFirstController20261003.familyBase =
        physN F.e (firstFamilyN (shape (sortOrder a b c) a b c).1
          (shape (sortOrder a b c) a b c).2.1 (shape (sortOrder a b c) a b c).2.2) ∧
      t5.vars canonical.exp < 2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1) ∧
      t5.inp = sigma.inp ∧ t5.out = sigma.out)
    (hcost : cP + (cS + (2 + (cR + (cF +
        Mathproof.Problem18P36LargeFirstCore20261004.firstCoreCost F
          (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
          (shape (sortOrder a b c) a b c).2.2 + 8)))) + 60 ≤
      timePolynomial.eval (Lax51.BinaryWordEncoding.bitSize
        (routedSourceWords F cutoff u q A))) :
    ∃ result, CanonicalOneBitRun program sourceWordPolynomial timePolynomial
        (routedSourceWords F cutoff u q A) result ∧
      result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A := by
  set W := 2 ^ (sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
          Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1) with hW
  obtain ⟨t1, hr1, hpg1, hsrc1, hin1, hout1⟩ := hP
  obtain ⟨t2, hr2, hslots2, hres2, hin2, hout2⟩ := hS t1 hpg1
  have hWbig : 2 < W := by
    have h1 := hpg1.sn_word
    have h2 := hpg1.fit
    unfold layoutEndN at h2
    omega
  -- save the second bit
  have hR2le : t2.vars Problem18IMPAlgebraGeneration20261002.result ≤ 1 := by
    rw [hres2]; split <;> omega
  let t3 := t2.setVar savedSecond (t2.vars Problem18IMPAlgebraGeneration20261002.result)
  have hr3 : Run W (.assign savedSecond (.var Problem18IMPAlgebraGeneration20261002.result))
      t2 t3 2 := by
    have := Run.assign (x := savedSecond) (σ := t2)
      (evalB_var (B := W) (x := Problem18IMPAlgebraGeneration20261002.result) (σ := t2)
        (by omega))
    simpa [Expr.size] using this
  have hslots3 : Problem18ClaudeIMPSlots20261001.Slots F canonical
      Problem18IMPAlgebraProductAppend20261002.q.WS
      (nativeSlotCount sourceWordPolynomial (routedSourceWords F cutoff u q A)) W t3 :=
    Problem18ClaudeIMPSlots20261001.Slots.setVar F canonical hslots2 (by decide) (by decide) _
  obtain ⟨t4, hr4, hpg4, hsaved4, hin4, hout4⟩ := hR t1 t3 _ hpg1 hsrc1 (hr2.seq hr3) hslots3
  obtain ⟨t5, gram, base, work, G, hr5, hpg5, hfull5, hfam5, hexp5, hin5, hout5⟩ := hF t4 hpg4
  obtain ⟨t6, hr6, hres6, hin6, hout6⟩ :=
    Mathproof.Problem18P36LargeFirstCore20261004.first_core_run F hpg5 hfam5 hexp5 hfull5
  -- the saved bit survives the first lane
  have hsaved5 : t5.vars savedSecond = t4.vars savedSecond :=
    (run_frame hr5).1 _ savedSecond_not_in_prep
  have hsaved6 : t6.vars savedSecond = t5.vars savedSecond :=
    (run_frame hr6).1 _ savedSecond_not_in_core
  have hsaved : t6.vars savedSecond =
      t2.vars Problem18IMPAlgebraGeneration20261002.result := by
    rw [hsaved6, hsaved5, hsaved4]; simp [t3]
  have hR1le : t6.vars Problem18IMPAlgebraGeneration20261002.result ≤ 1 := by
    rw [hres6]; split <;> omega
  obtain ⟨t7, hr7, hout7, hin7⟩ := finalTail_run t6 hWbig hR2le hR1le hsaved rfl
  -- compose the literal tail
  have hlane : Run W firstCovariantLane t4 t6 (cF +
      Mathproof.Problem18P36LargeFirstCore20261004.firstCoreCost F
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2) := by
    have := seq3_compose hr5 hr6
    simpa [firstCovariantLane, firstCertifiedCore] using this
  have htail : Run W largeTail t1 t7 (cS + (2 + (cR + ((cF +
      Mathproof.Problem18P36LargeFirstCore20261004.firstCoreCost F
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2) + 8)))) := by
    have h45 := seq2_compose hr4 (hlane.seq hr7)
    have h35 := hr3.seq h45
    have h25 := hr2.seq h35
    simpa [largeTail, finalTail] using h25
  have hall := seq2_compose hr1 htail
  have hout6 : t6.out = [] := by
    rw [hout6, hout5, hout4]
    simp [t3, hout2, hout1]
  have hbit := large_bit_correct F cutoff u q A hbranch
  dsimp only at hbit
  refine ⟨Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A, ?_, rfl⟩
  apply large_wrapper F cutoff u q A hbranch timePolynomial _ hall
  · omega
  · rw [hout7, hout6, answerWords_bit, hres2, hres6]
    simp only [List.nil_append]
    exact congrArg (fun x => [x]) hbit

/-! ## Time-bound arithmetic -/

theorem sum_le_largeTimeBound {n : Nat} (xs : List Nat)
    (hlen : xs.length ≤ 100)
    (hx : ∀ x ∈ xs, x ≤ 10^41 * (n+1)^40) :
    xs.sum ≤ largeTimeBound n := by
  have hsum : xs.sum ≤ xs.length * (10^41 * (n+1)^40) := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.sum_cons, List.length_cons]
      have hy := hx y (by simp)
      have := ih (by simp at hlen; omega) (fun x hx' => hx x (by simp [hx']))
      nlinarith
  have hpow : (n+1)^40 ≤ (n+1)^100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold largeTimeBound largeTimeConstant largeTimeDegree
  calc xs.sum ≤ xs.length * (10^41 * (n+1)^40) := hsum
    _ ≤ 100 * (10^41 * (n+1)^100) := by
        apply Nat.mul_le_mul hlen
        exact Nat.mul_le_mul_left _ hpow
    _ ≤ 10^100 * (n+1)^100 := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by norm_num)

theorem final_cost_le {n cP cS cR cF cC : Nat} (timePolynomial : Polynomial Nat)
    (htime : ∀ m, largeTimeBound m ≤ timePolynomial.eval m)
    (hP : cP ≤ 10^41 * (n+1)^40) (hS : cS ≤ 10^41 * (n+1)^40)
    (hR : cR ≤ 10^41 * (n+1)^40) (hF : cF ≤ 10^41 * (n+1)^40)
    (hC : cC ≤ 10^41 * (n+1)^40) :
    cP + (cS + (2 + (cR + (cF + cC + 8)))) + 60 ≤ timePolynomial.eval n := by
  have hone : 70 ≤ 10^41 * (n+1)^40 := by
    have h1 : 1 ≤ (n+1)^40 := Nat.one_le_pow _ _ (by omega)
    calc 70 ≤ 10^41 * 1 := by norm_num
      _ ≤ 10^41 * (n+1)^40 := Nat.mul_le_mul_left _ h1
  have hsum := sum_le_largeTimeBound (n := n) [cP, cS, cR, cF, cC, 70]
    (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | assumption | exact hone)
  simp only [List.sum_cons, List.sum_nil] at hsum
  have := htime n
  omega

/-! ## The route-3 canonical source run -/

theorem canonical_large_source_run {K : Type} [Field K] [Fintype K] [BEq K]
    [LawfulBEq K] [DecidableEq K] (F : FieldPresentation K) (cutoff : Nat) (u : Bool)
    (q : Nat) {a b c : Nat} (A : RectTensor a b c K) (timePolynomial : Polynomial Nat)
    (hv : validSize K u q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3)
    (htime : ∀ n, largeTimeBound n ≤ timePolynomial.eval n) :
    ∃ result, CanonicalOneBitRun program sourceWordPolynomial timePolynomial
        (routedSourceWords F cutoff u q A) result ∧
      result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A := by
  have _hv := hv
  obtain ⟨hbe, hba, hbb, hbc, -, hbp, hbq, -⟩ :=
    routedSourceWords_bounds F cutoff u q A ha hb hc
  have hN : 1 ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 :=
    by omega
  have hsl := shape_le (sortOrder a b c)
    (show a ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 by omega)
    (show b ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 by omega)
    (show c ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 by omega)
  have he1 : F.e ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 := by
    omega
  have hp1 : F.p.size ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 := by
    omega
  have hq1 : q.size ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) + 1 := by
    omega
  apply canonical_large_source_run_of F cutoff u q A timePolynomial hbranch
    (cP := Mathproof.Problem18P36LargePrefix20261004.largePrefixCost F a b c)
    (cS := Mathproof.Problem18P36LargeSecondLane20261004.secondLaneCost F
      (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
      (shape (sortOrder a b c) a b c).2.2 u q)
    (cR := Mathproof.Problem18P36LargePrefix20261004.regatherCost F
      (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
      (shape (sortOrder a b c) a b c).2.2)
    (cF := Mathproof.Problem18P36LargeFirstPrep20261004.firstPrepCost F
      (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
      (shape (sortOrder a b c) a b c).2.2 q)
  · exact Mathproof.Problem18P36LargePrefix20261004.large_prefix_run F cutoff u q A
      ha hb hc hbranch
  · intro sigma h
    exact Mathproof.Problem18P36LargeSecondLane20261004.second_lane_run F h
  · intro sigma0 sigma1 t h0 hs hr hsl'
    obtain ⟨t4, h1, h2, -, h4, h5, h6⟩ :=
      Mathproof.Problem18P36LargePrefix20261004.regather_run F h0 hs rfl rfl rfl rfl hr hsl'
    exact ⟨t4, h1, h2, h4, h5, h6⟩
  · intro sigma h
    obtain ⟨t5, h1, h2, h3, h4, h5, h6, h7⟩ :=
      Mathproof.Problem18P36LargeFirstPrep20261004.first_prep_run F h
    exact ⟨t5, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩
  · apply final_cost_le timePolynomial htime
    · exact Mathproof.Problem18P36LargePrefix20261004.largePrefixCost_le F a b c _ hN
        (by omega) (by omega) (by omega) he1
    · exact Mathproof.Problem18P36LargeSecondLane20261004.secondLaneCost_le F hN he1 hp1 hq1
        hsl.1 hsl.2.1 hsl.2.2
    · exact Mathproof.Problem18P36LargePrefix20261004.regatherCost_le F _ _ _ _ hN
        hsl.1 hsl.2.1 hsl.2.2 he1
    · exact Mathproof.Problem18P36LargeFirstPrep20261004.firstPrepCost_le F hN he1 hp1 hq1
        hsl.1 hsl.2.1 hsl.2.2
    · exact firstCoreCost_le F hN he1 hp1 hsl.1 hsl.2.1 hsl.2.2

end Mathproof.Problem18P36LargeSourceRun20261004
end

-- Module 1053/1686: Mathproof.Meta.Problem18P36SourceAssembly20261004
section
/-!
# P36 source assembly

The three route codes of the audited dispatcher are exhaustive
(`branch_range`).  The small, boundary and large canonical source runs share
the fixed word polynomial; their explicit polynomial time bounds are dominated
by one common time polynomial.  This discharges `SourceAssemblyClosed` for
every cutoff.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36SourceAssembly20261004

open Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18P36RoutedAssembly20261003

/-- Common time polynomial dominating the wrapper and both certified lanes. -/
noncomputable def sourceTime : Polynomial Nat :=
  Polynomial.C 50 +
    Polynomial.C Mathproof.Problem18P36BoundarySourceRun20261004.boundaryTimeConstant *
      (Polynomial.X + 1) ^ Mathproof.Problem18P36BoundarySourceRun20261004.boundaryTimeDegree +
    Polynomial.C Mathproof.Problem18P36LargeSourceRun20261004.largeTimeConstant *
      (Polynomial.X + 1) ^ Mathproof.Problem18P36LargeSourceRun20261004.largeTimeDegree

theorem sourceTime_eval (n : Nat) :
    sourceTime.eval n =
      50 + Mathproof.Problem18P36BoundarySourceRun20261004.boundaryTimeConstant *
          (n+1) ^ Mathproof.Problem18P36BoundarySourceRun20261004.boundaryTimeDegree +
        Mathproof.Problem18P36LargeSourceRun20261004.largeTimeConstant *
          (n+1) ^ Mathproof.Problem18P36LargeSourceRun20261004.largeTimeDegree := by
  simp [sourceTime]

theorem small_le (n : Nat) : 50 ≤ sourceTime.eval n := by
  rw [sourceTime_eval]; omega

theorem boundary_le (n : Nat) :
    Mathproof.Problem18P36BoundarySourceRun20261004.boundaryTimeBound n ≤
      sourceTime.eval n := by
  rw [sourceTime_eval, Mathproof.Problem18P36BoundarySourceRun20261004.boundaryTimeBound_eq]
  omega

theorem large_le (n : Nat) :
    Mathproof.Problem18P36LargeSourceRun20261004.largeTimeBound n ≤
      sourceTime.eval n := by
  rw [sourceTime_eval, Mathproof.Problem18P36LargeSourceRun20261004.largeTimeBound_eq]
  omega

/-- Small route under the common time polynomial. -/
theorem small_source {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K]
    [DecidableEq K] (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K)
    (hsmall : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 1) :
    ∃ result, CanonicalOneBitRun program sourceWordPolynomial sourceTime
        (routedSourceWords F cutoff u q A) result ∧
      result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A := by
  refine ⟨true, ?_, canonical_small_source_correct F cutoff u q A hsmall⟩
  apply canonical_small_source_run F cutoff u q A
    sourceWordPolynomial sourceTime hsmall
  · dsimp only
    let words := routedSourceWords F cutoff u q A
    let n := Lax51.BinaryWordEncoding.bitSize words
    have hlen := Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one words
    have hmono : 2^(n+1) ≤ 2^(sourceWordPolynomial.eval n+n+1) := by
      apply Nat.pow_le_pow_right (by decide)
      simp [sourceWordPolynomial_eval]
    constructor
    · exact hlen.trans_le hmono
    · have hfour : 4 ≤ sourceWordPolynomial.eval n+n+1 := by
        rw [sourceWordPolynomial_eval]
        have hp : 1 ≤ (n+1)^10 := Nat.one_le_pow 10 _ (by omega)
        nlinarith
      calc
        10 < 2^4 := by decide
        _ ≤ 2^(sourceWordPolynomial.eval n+n+1) :=
          Nat.pow_le_pow_right (by decide) hfour
  · exact small_le _

/-- Every cutoff admits the canonical source-run family. -/
theorem sourceAssemblyClosed (cutoff : Nat) : SourceAssemblyClosed cutoff := by
  refine ⟨sourceWordPolynomial, sourceTime, ?_⟩
  intro K _ _ _ _ _ F u q a b c hv ha hb hc A
  have hr := Problem18EncodedSourceCheck20261001.branch_range cutoff a b c
  have hcases : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 1 ∨
      Problem18EncodedSourceCheck20261001.branch cutoff a b c = 2 ∨
      Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · simpa [routedSourceWords] using small_source F cutoff u q A h1
  · simpa [routedSourceWords] using
      Mathproof.Problem18P36BoundarySourceRun20261004.canonical_boundary_source_run
        F cutoff u q A sourceTime hv ha hb hc h2 boundary_le
  · simpa [routedSourceWords] using
      Mathproof.Problem18P36LargeSourceRun20261004.canonical_large_source_run
        F cutoff u q A sourceTime hv ha hb hc h3 large_le

end Mathproof.Problem18P36SourceAssembly20261004
end

-- Module 1054/1686: Mathproof.Meta.Problem18RecursiveMemoryWords20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18RecursiveMemoryWords20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning

def Words (B : Nat) (a : String) (σ : Env) : Prop := ∀ v ∈ σ.arrs a, v < B

theorem bigStep_words {B k : Nat} {c : Com} {σ τ : Env}
    (h : BigStepB B c σ τ k) (a : String) (hw : Words B a σ) : Words B a τ := by
  induction h with
  | skip => exact hw
  | assign _ => exact hw
  | @store σ dst i e k v hi he hk =>
    intro u hu
    have hv : v < B := Expr.lt_of_evalB he
    by_cases had : a=dst
    · subst dst
      simp only [Env.setArr,if_pos rfl] at hu
      rcases List.mem_or_eq_of_mem_set hu with h | h
      · exact hw u h
      · subst u; exact hv
    · apply hw u
      simpa [Env.setArr,had] using hu
  | seq _ _ ih ih' => exact ih' (ih hw)
  | ite_true _ _ ih => exact ih hw
  | ite_false _ _ ih => exact ih hw
  | while_true _ _ _ ih ih' => exact ih' (ih hw)
  | while_false _ => exact hw
  | read _ => exact hw
  | write _ => exact hw

theorem run_words {B k : Nat} {c : Com} {σ τ : Env}
    (h : Run B c σ τ k) (a : String) (hw : Words B a σ) : Words B a τ := by
  obtain ⟨t,_,ht⟩ := h
  exact bigStep_words ht a hw
end Mathproof.Problem18RecursiveMemoryWords20261002
end

-- Module 1055/1686: Mathproof.Meta.Problem18RecursiveSlotInstall20261002
section
/-! A digit-block installation preserves the complete global field workspace.
The bank may have been extracted from a different local workspace origin. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18RecursiveSlotInstall20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSlotTransport20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Logical interpretation of the exact framed block-copy result. No execution
is assumed by the exported run theorem below. -/
theorem slots_of_copy (F : FieldPresentation K) (r : FieldNames) (WS : String)
    (S B lo W src : Nat) (bank : String) (σ τ : Env)
    (hS : Slots F r WS S B σ) (hfit : lo+W ≤ S)
    (hcanon : ∀ k, k < W → Canonical F (fun i => (σ.arrs bank).getD (src+k*F.e+i.val) 0))
    (hkeys : ∀ x ∈ [r.e,r.p,r.modBase,r.exp,WS],τ.vars x=σ.vars x)
    (hlen : (τ.arrs r.mem).length=(σ.arrs r.mem).length)
    (hscratch : τ.arrs r.scratch=σ.arrs r.scratch)
    (hcopy : ∀ j, j < W*F.e → (τ.arrs r.mem).getD (σ.vars WS+lo*F.e+j) 0=
      (σ.arrs bank).getD (src+j) 0)
    (hout : ∀ j, j < σ.vars WS+lo*F.e ∨ σ.vars WS+lo*F.e+W*F.e ≤ j →
      (τ.arrs r.mem).getD j 0=(σ.arrs r.mem).getD j 0) :
    Slots F r WS S B τ ∧
      (∀ k, k < W → val F r WS τ (lo+k)=
        decode F (fun i => (σ.arrs bank).getD (src+k*F.e+i.val) 0)) ∧
      (∀ k, k < S → k < lo ∨ lo+W ≤ k → val F r WS τ k=val F r WS σ k) := by
  have he := hkeys r.e (by simp)
  have hp := hkeys r.p (by simp)
  have hm := hkeys r.modBase (by simp)
  have hx := hkeys r.exp (by simp)
  have hw := hkeys WS (by simp)
  have hepos := F.degree_pos
  have htotal : (lo+W)*F.e ≤ S*F.e := Nat.mul_le_mul_right F.e hfit
  have hmod (i : Fin F.e) :
      (τ.arrs r.mem).getD (σ.vars r.modBase+i.val) 0=
      (σ.arrs r.mem).getD (σ.vars r.modBase+i.val) 0 := by
    apply hout
    have hi := i.isLt
    rcases hS.modulus_apart with h | h
    · left; omega
    · right; rw [Nat.add_mul] at htotal; omega
  have hslice (k : Nat) (hk : k < W) :
      slice F τ r (τ.vars WS+(lo+k)*F.e)=
        fun i => (σ.arrs bank).getD (src+k*F.e+i.val) 0 := by
    funext i
    simp only [slice,hw,Nat.add_mul,Nat.add_assoc]
    simpa only [Nat.add_assoc] using hcopy (k*F.e+i.val) (by
      have hi:=i.isLt
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hh
      omega)
  have hframe (k : Nat) (hk : k < S) (ho : k < lo ∨ lo+W ≤ k) :
      slice F τ r (τ.vars WS+k*F.e)=slice F σ r (σ.vars WS+k*F.e) := by
    funext i
    simp only [slice,hw]
    apply hout
    have hi:=i.isLt
    rcases ho with ho | ho
    · left
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt ho)
      rw [Nat.succ_mul] at hh
      omega
    · right
      have hh:=Nat.mul_le_mul_right F.e ho
      rw [Nat.add_mul] at hh
      omega
  refine ⟨?_,?_,?_⟩
  · refine ⟨?_,hS.ws_reg,?_,?_,?_,hS.slots_word⟩
    · refine ⟨hS.base.names,he.trans hS.base.degree,hp.trans hS.base.prime,
        hS.base.arithmetic_word,hS.base.inverse_word,?_,?_,?_,?_,?_,?_,hS.base.priv⟩
      · rw [hlen]; exact hS.base.memory_word
      · rw [hscratch]; exact hS.base.scratch_word
      · rw [hscratch]; exact hS.base.scratch_fit
      · rw [hm,hlen]; exact hS.base.modulus_fit
      · intro i; rw [hm,hmod]; exact hS.base.modulus_value i
      · rw [hx]; exact hS.base.exp_word
    · rw [hw,hlen]; exact hS.fit
    · rw [hm,hw]; exact hS.modulus_apart
    · intro k hk
      by_cases hkl : k < lo
      · rw [hframe k hk (Or.inl hkl)]; exact hS.canon k hk
      by_cases hku : lo+W ≤ k
      · rw [hframe k hk (Or.inr hku)]; exact hS.canon k hk
      have hke : k=lo+(k-lo) := by omega
      rw [hke,hslice (k-lo) (by omega)]
      exact hcanon _ (by omega)
  · intro k hk; unfold val; rw [hslice k hk]
  · intro k hk ho; unfold val; rw [hframe k hk ho]

/-- Execute the C-derived digit copy and recover Slots for the entire reserved
extent, even though the source bank contains only a local child row block. -/
theorem run (F : FieldPresentation K) (r : FieldNames) (WS bank idx count source dest : String)
    (S B lo W src : Nat) (σ : Env)
    (hS : Slots F r WS S B σ) (hfit : lo+W ≤ S)
    (hb : bank ≠ r.mem) (hm : r.scratch ≠ r.mem)
    (hic : idx ≠ count) (his : idx ≠ source) (hid : idx ≠ dest)
    (hidx : ∀ x ∈ [r.e,r.p,r.modBase,r.exp,WS],x ≠ idx)
    (hc : σ.vars count=W*F.e) (hs : σ.vars source=src)
    (hd : σ.vars dest=σ.vars WS+lo*F.e)
    (hsrc : src+W*F.e ≤ (σ.arrs bank).length) (hsrcB : src+W*F.e < B)
    (hcanon : ∀ k, k < W → Canonical F (fun i => (σ.arrs bank).getD (src+k*F.e+i.val) 0)) :
    ∃ τ, Run B (Problem18RecursiveBlockCopy20261002.program bank r.mem idx count source dest)
        σ τ (16*(W*F.e)+6) ∧
      Slots F r WS S B τ ∧
      (∀ k, k < W → val F r WS τ (lo+k)=
        decode F (fun i => (σ.arrs bank).getD (src+k*F.e+i.val) 0)) ∧
      (∀ k, k < S → k < lo ∨ lo+W ≤ k → val F r WS τ k=val F r WS σ k) ∧
      (∀ a, a ≠ r.mem → τ.arrs a=σ.arrs a) ∧
      (∀ x, x ≠ idx → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have htotal := Nat.mul_le_mul_right F.e hfit
  rw [Nat.add_mul] at htotal
  have hsf := hS.fit
  have hmw := hS.base.memory_word
  have hpB : F.p < B := by have := hS.base.arithmetic_word; nlinarith
  have hword : ∀ j, j < W*F.e → (σ.arrs bank).getD (src+j) 0 < B := by
    intro j hj
    have hepos:=F.degree_pos
    have hk : j/F.e < W := (Nat.div_lt_iff_lt_mul hepos).mpr hj
    have hv := hcanon (j/F.e) hk ⟨j%F.e,Nat.mod_lt j hepos⟩
    have heq := Nat.div_add_mod j F.e
    simp only at hv
    have hm : j/F.e*F.e+j%F.e=j := by nlinarith [Nat.div_add_mod j F.e]
    rw [Nat.add_assoc,hm] at hv
    exact hv.trans hpB
  obtain ⟨τ,hr,hcopy,hout,ha,hv,hi,ho⟩ :=
    Problem18RecursiveBlockCopy20261002.run bank r.mem idx count source dest hb hic his hid
      B (W*F.e) src (σ.vars WS+lo*F.e) σ (by omega) hsrcB (by omega)
      hc hs hd hsrc (by omega) hword
  have hf := slots_of_copy F r WS S B lo W src bank σ τ hS hfit hcanon
    (fun x hx => hv x (hidx x hx)) ((run_frame hr).2.2.1 r.mem) (ha r.scratch hm) hcopy hout
  exact ⟨τ,hr,hf.1,hf.2.1,hf.2.2,ha,hv,hi,ho⟩
end Mathproof.Problem18RecursiveSlotInstall20261002
end

-- Module 1088/1686: Mathproof.Meta.Problem18ConcreteClauseAutoPoint20261002
section
/-! Constructive sufficient storage and word bounds for every collision clause.
The point workspace and copy separation are derived, not assumed by the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteClauseAutoPoint20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPGeometric20261001
open Problem18FiniteParameterDecision20261001 Problem18FixedComponentTest20261001
open Problem18QuantifierElimination20261001 Problem18ClaudeIMPClauseLoad20261001
open Problem18ClaudePolyExprCom20261001 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteFixedStaticBounds20261002

noncomputable section

def pointCount {c m : Nat} (cl : Clause (Fin (c+m)) Int) := (sysExprs cl).length+(m+1)
def pointDegree {c m : Nat} (cl : Clause (Fin (c+m)) Int) := frobeniusDegree (m+1) (clauseDeg cl)
def pointSize {c m : Nat} (cl : Clause (Fin (c+m)) Int) :=
  Problem18ConcretePointStep20261002.size (m+1) (pointDegree cl) (pointCount cl)
def exprDepth {c m : Nat} (cl : Clause (Fin (c+m)) Int) :=
  maxList ((sysExprs cl).flatMap fun p => (rowExprs p (clauseDeg cl)).map polyDepth)
def depth {c m : Nat} (cl : Clause (Fin (c+m)) Int) := max (exprDepth cl) (pointSize cl)
def words {c m : Nat} (cl : Clause (Fin (c+m)) Int) :=
  (sysExprs cl).length+(m+1)+lenM (m+1) (eliminantShift (m+1) (clauseDeg cl))+
  lenD (m+1) (clauseDeg cl)+lenM (m+1) (geoE (m+1) (pointDegree cl))+
  rowLength (m+1) (clauseDeg cl)
def wordNeed {c m : Nat} (cl : Clause (Fin (c+m)) Int) :=
  max (maxList ((sysExprs cl).flatMap fun p =>
    (rowExprs p (clauseDeg cl)).map constBound))
    (words cl+lenM (m+1) (Problem18ConcretePointStep20261002.E (m+1) (pointDegree cl)))

theorem point_le_reserve {c m : Nat} (cl : Clause (Fin (c+m)) Int) :
    pointSize cl ≤ Problem18ConcreteClauseDecision20261002.reserve cl (depth cl) := by
  have h₁ : pointSize cl ≤ depth cl := Nat.le_max_right _ _
  have h₂ := Nat.le_max_right
    (Problem18ConcreteFiniteParameterSolver20261002.reserve (m+1) (clauseDeg cl) (sysExprs cl).length)
    (5+c+depth cl)
  change pointSize cl ≤ max _ _
  omega

theorem reserve_le_system (n d R S : Nat) : S ≤ system n d R S := by
  have h : S ≤ source n d R S := Nat.le_max_left _ _
  unfold system temp2 temp1 residueBase coefficients query
  omega

theorem point_size_le {c m : Nat} (cl : Clause (Fin (c+m)) Int) :
    pointSize cl ≤ Problem18ConcreteClauseDecision20261002.size cl (depth cl) := by
  have h := (point_le_reserve cl).trans (reserve_le_system (m+1) (clauseDeg cl)
    (sysExprs cl).length (Problem18ConcreteClauseDecision20261002.reserve cl (depth cl)))
  unfold Problem18ConcreteClauseDecision20261002.size slots original
  omega

theorem point_copy_disjoint {c m : Nat} (cl : Clause (Fin (c+m)) Int) :
    Problem18ConcretePointInputLoader20261002.destination (m+1) (pointDegree cl) (pointCount cl) +
      Problem18ConcretePointInputLoader20261002.words (m+1) (pointDegree cl) (pointCount cl) ≤
    system (m+1) (clauseDeg cl) (sysExprs cl).length
      (Problem18ConcreteClauseDecision20261002.reserve cl (depth cl)) := by
  have h := (point_le_reserve cl).trans (reserve_le_system (m+1) (clauseDeg cl)
    (sysExprs cl).length (Problem18ConcreteClauseDecision20261002.reserve cl (depth cl)))
  unfold pointSize Problem18ConcretePointStep20261002.size at h
  unfold Problem18ConcretePointInputLoader20261002.destination
    Problem18ConcretePointInputLoader20261002.words
  omega

theorem expression_bounds {c m : Nat} (cl : Clause (Fin (c+m)) Int) (B : Nat)
    (hB : wordNeed cl < B) : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ depth cl ∧ constBound e < B := by
  intro p hp e he
  have hd : polyDepth e ≤ exprDepth cl := by
    apply le_maxList_of_mem
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p,hp,e,he,rfl⟩
  have hc : constBound e ≤ maxList ((sysExprs cl).flatMap fun p =>
      (rowExprs p (clauseDeg cl)).map constBound) := by
    apply le_maxList_of_mem
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p,hp,e,he,rfl⟩
  exact ⟨hd.trans (Nat.le_max_left _ _),
    lt_of_le_of_lt (hc.trans (Nat.le_max_left _ _)) hB⟩

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Actual clause evaluation, finite-field decision and point-system loading.
Storage separation and expression depth are computed from the clause itself. -/
theorem run (F : FieldPresentation K) {c m : Nat}
    (cl : Clause (Fin (c+m)) Int) (B : Nat) (a : Fin c → K) (σ : Env)
    (hS : Slots F canonical names.q.WS
      (Problem18ConcreteClauseDecision20261002.size cl (depth cl)) B σ)
    (hz : val F canonical names.q.WS σ 0 = 0)
    (hQ : σ.vars names.qr = Fintype.card K) (hQB : Fintype.card K < B)
    (hw : wordNeed cl < B)
    (ha : ∀ i : Fin c, val F canonical names.q.WS σ (5+i.val) = a i)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (Problem18ConcreteClausePointBridge20261002.program cl (depth cl) (Fintype.card K))
        σ τ (Problem18ConcreteClausePointBridge20261002.cost F cl (depth cl)) ∧
      Problem18ConcretePointStep20261002.Input F (m+1) (pointDegree cl) B
        (frobeniusSystem (Fintype.card K) (clauseDeg cl)
          ((clauseRows cl a).map Prod.fst)) τ ∧
      (τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z = 1 ↔
        (clauseRun cl a).1 = true) ∧
      τ.vars Problem18ConcreteFiniteParameterSolver20261002.geoNames.z ≤ 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  apply Problem18ConcreteClausePointBridge20261002.run F cl (depth cl) B a σ
    hS hz hQ hQB (expression_bounds cl B hw) ha
  · change words cl < B
    have h := Nat.le_max_right
      (maxList ((sysExprs cl).flatMap fun p => (rowExprs p (clauseDeg cl)).map constBound))
      (words cl+lenM (m+1) (Problem18ConcretePointStep20261002.E (m+1) (pointDegree cl)))
    change max _ _ < B at hw
    omega
  · exact htape
  · simpa [pointSize, pointCount, pointDegree, frobeniusSystem, coordinateSteps, clauseRows]
      using point_size_le cl
  · have h := Nat.le_max_right
      (maxList ((sysExprs cl).flatMap fun p => (rowExprs p (clauseDeg cl)).map constBound))
      (words cl+lenM (m+1) (Problem18ConcretePointStep20261002.E (m+1) (pointDegree cl)))
    change max _ _ < B at hw
    change lenM (m+1) (Problem18ConcretePointStep20261002.E (m+1) (pointDegree cl)) < B
    omega
  · left
    simpa [pointCount, pointDegree, frobeniusSystem, coordinateSteps, clauseRows]
      using point_copy_disjoint cl

end
end Mathproof.Problem18ConcreteClauseAutoPoint20261002
end

-- Module 1093/1686: Mathproof.Meta.Problem18ConcreteCollisionChildProgram20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18ConcreteCollisionChildProgram20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18DenseMonomialEnumeration20260930 Problem18ConcreteSolverNames20261002
open Problem18ComponentParameters20261001
open Problem18ClaudeIMPSlots20261001 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18PointExtraction20261001
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18ConcretePointStep20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Number of quantified coordinates in a collision clause, including the
nonvanishing witness coordinate used by `extractPoint`. -/
def parameterCount {n d : Nat} (pc : Cand n d) : Nat :=
  pc.1.1 * childBox n d + 1

/-- The concrete finite-field system from which `childFrom` extracts its
parameter vector. -/
def pointSystem (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) :
    List (DenseInput (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) K) :=
  frobeniusSystem (Fintype.card K) (clauseDeg pc.2)
    ((clauseRows pc.2 a).map Prod.fst)

/-- The literal IMP command that extracts every coordinate of one selected
collision candidate. The caller supplies the already constructed Frobenius
system in the standard point-loop layout. -/
def program (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Com :=
  Problem18ConcretePointLoop20261002.program (parameterCount pc)
    (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
    (pointSystem n d a pc).length (parameterCount pc)

variable (F : FieldPresentation K)

/-- Exact native cost of the selected-candidate extraction. -/
def cost (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Nat :=
  parameterCount pc * Problem18ConcretePointStep20261002.cost F
    (parameterCount pc)
    (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
    (pointSystem n d a pc).length + 1

/-- The output prefix containing the actual child coefficient vector. -/
def extracted (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) (τ : Env) : Fin (pc.1.1 * childBox n d) → K :=
  fun i => val F canonical names.q.WS τ
    (outBase (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
      (pointSystem n d a pc).length + i.val)

/-- A uniform implementation-derived polynomial budget for the same selected
candidate program. -/
def polynomialCost (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Nat :=
  Problem18IMPConcreteEliminationBounds20261001.macroBudget F *
    Problem18ConcretePointLoop20261002.coefficient (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
      (pointSystem n d a pc).length

theorem selected_candidate_run_bounded (n d B : Nat)
    (a : Fin (boxSize n d * boxSize n d) → K) (pc : Cand n d) (σ : Env)
    (h : Input F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d a pc) σ) :
    ∃ τ, Run B (program n d a pc) σ τ (polynomialCost F n d a pc) ∧
      Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
        (pointSystem n d a pc) τ ∧
      (childFrom n d a pc).1 = childRowsOf pc.1.1 (extracted F n d a pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hv,hi,ho⟩ :=
    Problem18ConcretePointLoop20261002.run_bounded F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d a pc) σ h
  refine ⟨τ,?_,hτ,?_,hi,ho⟩
  · simpa only [program,polynomialCost] using hr
  · unfold childFrom
    simp only
    apply congrArg (childRowsOf pc.1.1)
    funext i
    have hh := hv (Fin.castSucc i)
    have hic : (Fin.castSucc i).val = i.val := rfl
    rw [hic] at hh
    change coordValue _ _ (Fin.castSucc i) =
      val F canonical names.q.WS τ (_ + i.val)
    simpa only [parameterCount, pointSystem] using hh.symm

/-- Once the finite static selector has returned its first passing candidate,
the concrete extractor writes exactly the rows of the functional collision
child. This isolates the remaining selector/loading bridge from point
extraction and its cost. -/
theorem selected_child_run_bounded (n d B : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d)
    (hfind : (childCands n d).find? (fun pc =>
      (candRun n d (flatData (rowData n d rows)) pc).1) = some pc)
    (σ : Env)
    (h : Input F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d (flatData (rowData n d rows)) pc) σ) :
    ∃ τ, Run B (program n d (flatData (rowData n d rows)) pc) σ τ
        (polynomialCost F n d (flatData (rowData n d rows)) pc) ∧
      Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
        (pointSystem n d (flatData (rowData n d rows)) pc) τ ∧
      (child n d rows).1 =
        childRowsOf pc.1.1
          (extracted F n d (flatData (rowData n d rows)) pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hrows,hi,ho⟩ := selected_candidate_run_bounded F n d B
    (flatData (rowData n d rows)) pc σ h
  refine ⟨τ,hr,hτ,?_,hi,ho⟩
  rw [show (child n d rows).1 =
      (childFrom n d (flatData (rowData n d rows)) pc).1 by
    simp only [child,hfind]]
  exact hrows

end
end Mathproof.Problem18ConcreteCollisionChildProgram20261002
end

