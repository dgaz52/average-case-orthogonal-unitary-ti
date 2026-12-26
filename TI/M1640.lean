/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1579
public import TI.M1581

@[expose] public section
set_option linter.all false

-- Module 1578/1686: Mathproof.Meta.Problem18PairLargeFinalStepsA20261004
section
/-!
# PAIR-LARGE-FINAL: run lemmas for the stages of `partA`

`init_run` (rN, scalars, mode), `copy_run` (H, B into the work array), `gramStep_run`
(one Gram matrix), `cmp_run` (scaled comparison).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeFinalStepsA20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Mathproof.Problem18PairLargeFinalAug20261004 Mathproof.Problem18PairLargeFinalKernel20261004
open Mathproof.Problem18PairLargeFinalKle20261004 Mathproof.Problem18PairLargeFinalBridge20261004
open Mathproof.Problem18PairLargeFinalMath20261004 Mathproof.Problem18PairLargeFinalProgram20261004

noncomputable section

theorem fine_of_mono {B : Nat} {σ : Env} : ∀ (e : Expr), Mono σ e → evalN σ e < B → Fine B σ e
  | .lit _, _, h => h
  | .var _, _, h => h
  | .get _ _, hm, _ => absurd hm id
  | .bin op e f, hm, h => by
    cases op with
    | add =>
      have he : evalN σ e < B := by simp only [evalN, Bop.apply] at h; omega
      have hf : evalN σ f < B := by simp only [evalN, Bop.apply] at h; omega
      exact ⟨fine_of_mono e hm.1 he, fine_of_mono f hm.2 hf, h⟩
    | mul =>
      obtain ⟨hme, hmf, h1, h2⟩ := hm
      have hv : evalN σ (.bin .mul e f) = evalN σ e * evalN σ f := rfl
      have he : evalN σ e < B := by
        rw [hv] at h; exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h2) h
      have hf : evalN σ f < B := by
        rw [hv] at h; exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1) h
      exact ⟨fine_of_mono e hme he, fine_of_mono f hmf hf, h⟩
    | sub => exact absurd hm id
    | div => exact absurd hm id
    | and => exact absurd hm id
    | or => exact absurd hm id
    | xor => exact absurd hm id
    | shiftl => exact absurd hm id
    | shiftr => exact absurd hm id

/-! ## Offsets -/

section Off
variable (e N c : Nat)

def oH : Nat := e * 8
def oB : Nat := e * 8 + e * (c * N)
def oGH : Nat := oB e N c + e * (c * N)
def oGHs : Nat := oGH e N c + e * (N * N)
def oGB : Nat := oGHs e N c + e * (N * N)
def oP : Nat := oGB e N c + e * (N * N)
def oQ : Nat := oP e N c + e * (c * (N + 1))
def oEnd : Nat := oQ e N c + e * (c * (N + 1))

theorem offs (ρ : Env) (he : ρ.vars canonical.e = e) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N) :
    evalN ρ (wo iHW) = oH e ∧ evalN ρ (wo iBW) = oB e N c ∧ evalN ρ (wo iGH) = oGH e N c ∧
    evalN ρ (wo iGHs) = oGHs e N c ∧ evalN ρ (wo iGB) = oGB e N c ∧
    evalN ρ (wo iP) = oP e N c ∧ evalN ρ (wo iQ) = oQ e N c ∧
    evalN ρ (wo cNe) = e * (c * N) ∧ evalN ρ (wo nnE) = e * (N * N) := by
  simp only [wo, iHW, iBW, iGH, iGHs, iGB, iP, iQ, cNe, nnE, evalN, Bop.apply, he, hc, hn,
    oH, oB, oGH, oGHs, oGB, oP, oQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | ring

theorem monos (ρ : Env) (he : ρ.vars canonical.e = e) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N)
    (he1 : 1 ≤ e) (hN1 : 1 ≤ N) (hc1 : 1 ≤ c) :
    ∀ E ∈ [iHW, iBW, iGH, iGHs, iGB, iP, iQ, cNe, nnE], Mono ρ (wo E) := by
  have h1 : 1 ≤ c * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  intro E hE
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Mono, wo, iHW, iBW, iGH, iGHs, iGB, iP, iQ, cNe, nnE, evalN, Bop.apply, he, hc, hn] <;>
    (repeat' apply And.intro) <;> first | trivial | omega

/-- All offsets are below the end of the layout. -/
theorem offs_le : oH e ≤ oB e N c ∧ oB e N c ≤ oGH e N c ∧ oGH e N c ≤ oGHs e N c ∧
    oGHs e N c ≤ oGB e N c ∧ oGB e N c ≤ oP e N c ∧ oP e N c ≤ oQ e N c ∧ oQ e N c ≤ oEnd e N c := by
  simp only [oH, oB, oGH, oGHs, oGB, oP, oQ, oEnd]; omega

/-- Evaluation of an offset expression at a state with the right registers. -/
theorem off_eval {W : Nat} (ρ : Env) (he : ρ.vars canonical.e = e) (hc : ρ.vars rC = c)
    (hn : ρ.vars rN = N) (he1 : 1 ≤ e) (hN1 : 1 ≤ N) (hc1 : 1 ≤ c) (hW : oEnd e N c < W)
    (E : Expr) (hE : E ∈ [iHW, iBW, iGH, iGHs, iGB, iP, iQ, cNe, nnE]) :
    (wo E).evalB W ρ = some (evalN ρ (wo E)) ∧ Fine W ρ (wo E) := by
  have hm := monos e N c ρ he hc hn he1 hN1 hc1 E hE
  have hb : evalN ρ (wo E) < W := by
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := offs e N c ρ he hc hn
    have hl := offs_le e N c
    have hcN : e * (c * N) ≤ oB e N c := by simp only [oB]; omega
    have hNN : e * (N * N) ≤ oGHs e N c := by simp only [oGHs]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [o1]; omega
    · rw [o2]; omega
    · rw [o3]; omega
    · rw [o4]; omega
    · rw [o5]; omega
    · rw [o6]; omega
    · rw [o7]; omega
    · rw [o8]; omega
    · rw [o9]; omega
  exact ⟨evalB_mono _ hm hb, fine_of_mono _ hm hb⟩

end Off

section Init
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def nfVal (u : Bool) (p q : Nat) (dx dy : K) : Nat :=
  if oddMode u p then (if dx^(q/2) = 1 ∧ dy^(q/2) = 1 ∧ (dy*dx)⁻¹^(q/2) = 1 then 1 else 0) else 1

theorem init_run {W Sn bankLen workLen : Nat} {u : Bool} {q : Nat} {a b c : Nat}
    {H B : RectTensor a b c K} {dx dy : K} {hO tO xO yO : Nat} {vH vB : Nat → K} {σ : Env}
    (hin : FinalInput F W Sn bankLen workLen u q H B dx dy hO tO xO yO vH vB σ) :
    ∃ ρ, Run W stInit σ ρ (4 + scalCost F Sn q + 40) ∧ FState F W Sn bankLen workLen ρ ∧
      ρ.vars rC = c ∧ ρ.vars rN = a * b ∧ ρ.vars rH = hO ∧ ρ.vars rT = tO ∧
      ρ.vars rW = widthOf u F.p ∧ ρ.vars rSi = (if twoMode u F.p then 6 else 7) ∧
      ρ.vars rEx = expOf u q ∧ ρ.vars rNf = nfVal u F.p q dx dy ∧
      Vals F work ρ 0 8 (scalVals dx dy q) ∧ ρ.arrs bank = σ.arrs bank ∧
      ρ.inp = σ.inp ∧ ρ.out = σ.out := by
  have he := F.degree_pos
  have hS := hin.state
  have hWw := hS.wword
  have hpW := hS.p_lt
  have hqW := hin.qword
  have ha1 := hin.posA
  have hb1 := hin.posB
  have hc1 := hin.posC
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hw8 : F.e * 8 ≤ workLen := by
    have h := hin.wcap
    have : F.e * 8 ≤ F.e * finalWords a b c :=
      Nat.mul_le_mul_left _ (by simp only [finalWords]; omega)
    omega
  have hNW : a * b < W := by
    have h := hin.wcap
    have h1 : a * b ≤ finalWords a b c := by
      simp only [finalWords]
      have : a * b ≤ c * (a * b) := Nat.le_mul_of_pos_left _ hc1
      omega
    have : finalWords a b c ≤ F.e * finalWords a b c := Nat.le_mul_of_pos_left _ he
    omega
  have haN : a ≤ a * b := Nat.le_mul_of_pos_right _ hb1
  have hbN : b ≤ a * b := Nat.le_mul_of_pos_left _ ha1
  have hw1 : widthOf u F.p ≤ 1 := by unfold widthOf; split_ifs <;> omega
  have c9 : 9 ≤ Sn := (cap_facts hw1 (hin.cap : 10 * (a * b + c + 4) ^ 3 ≤ Sn)).1
  -- step 0
  have eN0 : (Expr.mul (.var rA) (.var rB)).evalB W σ = some (a * b) := by
    have := evalB_bin (op := Bop.mul) (evalB_var (σ := σ) (x := rA) (B := W)
      (by rw [hin.ra]; omega)) (evalB_var (σ := σ) (x := rB) (B := W) (by rw [hin.rb]; omega))
      (by show σ.vars rA * σ.vars rB < W; rw [hin.ra, hin.rb]; omega)
    simpa [hin.ra, hin.rb] using this
  let σ0 := σ.setVar rN (a * b)
  have r0 : Run W (.assign rN (.mul (.var rA) (.var rB))) σ σ0 (1 + 3) := by
    have := Run.assign (x := rN) eN0; simpa [Expr.size] using this
  have hS0 : FState F W Sn bankLen workLen σ0 :=
    FState.setVar F hS _ _ (by decide) (by decide) (by decide) (by decide)
  have s0 : ∀ x, x ≠ rN → σ0.vars x = σ.vars x := fun x hx => by simp [σ0, hx]
  -- step 1
  obtain ⟨σ1, r1, hS1, v1, nf1, -, a1, i1, o1⟩ := scal_run F (xo := xO) (yo := yO) (q := q)
    (dx := dx) (dy := dy) hS0 ((s0 _ (by decide)).trans hin.rdx) ((s0 _ (by decide)).trans hin.rdy)
    ((s0 _ (by decide)).trans hin.rq) hqW hin.bankDx hin.bankDy hin.fitDx hin.fitDy hw8 c9
  have g1 : ∀ x ∈ ALL, x ≠ rNf → σ1.vars x = σ0.vars x :=
    fun x hx h => (run_frame r1).1 x (scal_keeps x hx h)
  -- step 2
  have hu1 : σ1.vars rU = if u then 1 else 0 :=
    (g1 _ (by decide) (by decide)).trans ((s0 _ (by decide)).trans hin.ru)
  have hq1 : σ1.vars rQ = q :=
    (g1 _ (by decide) (by decide)).trans ((s0 _ (by decide)).trans hin.rq)
  obtain ⟨σ2, r2, w2, si2, ex2, nf2, o2, a2, i2, oo2⟩ := modeSel_run u F.p q hu1
    hS1.glob.p_reg hq1 hqW hpW (by omega)
  have hS2 : FState F W Sn bankLen workLen σ2 :=
    FState.transfer F hS1 (Glob.transfer F hS1.glob (o2 _ (by decide)) (o2 _ (by decide))
      (o2 _ (by decide)) (by intro i; rw [a2]) (by intro x; rw [a2])) (o2 _ (by decide))
      (by rw [a2])
  refine ⟨σ2, (r0.seq (r1.seq r2)).mono (by omega), hS2, ?_, ?_, ?_, ?_, w2, si2, ex2, ?_,
    vals_eq F v1 (by rw [a2]), ?_, ?_, ?_⟩
  · rw [o2 _ (by decide), g1 _ (by decide) (by decide), s0 _ (by decide)]; exact hin.rc
  · rw [o2 _ (by decide), g1 _ (by decide) (by decide)]; simp [σ0]
  · rw [o2 _ (by decide), g1 _ (by decide) (by decide), s0 _ (by decide)]; exact hin.rh
  · rw [o2 _ (by decide), g1 _ (by decide) (by decide), s0 _ (by decide)]; exact hin.rt
  · rw [nf2, nf1]; rfl
  · rw [a2, a1 _ (by decide) (by decide) (by decide)]; rfl
  · rw [i2, i1]; rfl
  · rw [oo2, o1]; rfl

end Init

section Steps
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def copyCost (N c : Nat) : Nat :=
  (20 * (F.e * (c * N)) + 13 + (Expr.var rH).size + (wo iHW).size + (wo cNe).size) +
  (20 * (F.e * (c * N)) + 13 + (Expr.var rT).size + (wo iBW).size + (wo cNe).size)

theorem copy_run {W Sn bankLen workLen N c hO tO : Nat} {vH vB sv : Nat → K} {ρ : Env}
    (hS : FState F W Sn bankLen workLen ρ) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N)
    (hH : ρ.vars rH = hO) (hT : ρ.vars rT = tO) (hN1 : 1 ≤ N) (hc1 : 1 ≤ c)
    (hEnd : oEnd F.e N c ≤ workLen)
    (bH : Vals F bank ρ hO (c * N) vH) (bB : Vals F bank ρ tO (c * N) vB)
    (fH : hO + F.e * (c * N) ≤ bankLen) (fB : tO + F.e * (c * N) ≤ bankLen)
    (v0 : Vals F work ρ 0 8 sv) :
    ∃ ρ', Run W stCopy ρ ρ' (copyCost F N c) ∧ FState F W Sn bankLen workLen ρ' ∧
      Vals F work ρ' 0 8 sv ∧ Vals F work ρ' (oH F.e) (c * N) vH ∧
      Vals F work ρ' (oB F.e N c) (c * N) vB ∧
      (∀ x, x ∉ wcRegs → ρ'.vars x = ρ.vars x) ∧ ρ'.arrs bank = ρ.arrs bank ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hbW := hS.glob.bank_word
  have hl := offs_le F.e N c
  have hEW : oEnd F.e N c < W := by omega
  have e0 := hS.glob.e_reg
  have oo := offs F.e N c ρ e0 hc hn
  have eH := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW iHW (by simp)
  have eC := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW cNe (by simp)
  have eRH : (Expr.var rH).evalB W ρ = some hO := by
    rw [← hH]; exact evalB_var (by rw [hH]; omega)
  obtain ⟨ρ1, r1, hS1, vH1, f1, k1, a1, i1, o1⟩ := bankCopy_run F hS (v := vH)
    (s := .var rH) (d := wo iHW) (n := wo cNe)
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eRH
    (by rw [eH.1, oo.1]) (by rw [eC.1, oo.2.2.2.2.2.2.2.1]) bH fH
    (by simp only [oH, oB, oEnd, oQ, oP, oGB, oGHs, oGH] at hEnd ⊢; omega)
  have e1 := hS1.glob.e_reg
  have c1 : ρ1.vars rC = c := (k1 _ (by decide)).trans hc
  have n1 : ρ1.vars rN = N := (k1 _ (by decide)).trans hn
  have oo1 := offs F.e N c ρ1 e1 c1 n1
  have eB := off_eval F.e N c (W := W) ρ1 e1 c1 n1 he hN1 hc1 hEW iBW (by simp)
  have eC1 := off_eval F.e N c (W := W) ρ1 e1 c1 n1 he hN1 hc1 hEW cNe (by simp)
  have eRT : (Expr.var rT).evalB W ρ1 = some tO := by
    have h : ρ1.vars rT = tO := (k1 _ (by decide)).trans hT
    rw [← h]; exact evalB_var (by rw [h]; omega)
  have bk1 : ρ1.arrs bank = ρ.arrs bank := a1 _ (by decide)
  obtain ⟨ρ2, r2, hS2, vB2, f2, k2, a2, i2, o2⟩ := bankCopy_run F hS1 (v := vB)
    (s := .var rT) (d := wo iBW) (n := wo cNe)
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eRT
    (by rw [eB.1, oo1.2.1]) (by rw [eC1.1, oo1.2.2.2.2.2.2.2.1]) (vals_eq F bB bk1) fB
    (by simp only [oB, oEnd, oQ, oP, oGB, oGHs, oGH] at hEnd ⊢; omega)
  refine ⟨ρ2, (r1.seq r2).mono (by simp only [copyCost]; omega), hS2, ?_, ?_, vB2, ?_, ?_, ?_, ?_⟩
  · exact vals_keep F (vals_keep F v0 f1 (by simp only [oH]; omega)) f2
      (by simp only [oB]; omega)
  · exact vals_keep F vH1 f2 (by simp only [oH, oB]; omega)
  · intro x hx; rw [k2 x hx, k1 x hx]
  · rw [a2 _ (by decide), bk1]
  · rw [i2, i1]
  · rw [o2, o1]

theorem gramStep_run {W Sn bankLen workLen N c ex : Nat} (S O : Expr)
    (hSm : S ∈ [iHW, iBW]) (hOm : O ∈ [iGH, iGB]) {vX : Nat → K} {ρ : Env}
    (hS : FState F W Sn bankLen workLen ρ) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N)
    (hex : ρ.vars rEx = ex) (hexW : ex < W) (hN1 : 1 ≤ N) (hc1 : 1 ≤ c)
    (hEnd : oEnd F.e N c ≤ workLen)
    (hX : Vals F work ρ (evalN ρ (wo S)) (c * N) vX)
    (hfS : evalN ρ (wo S) + F.e * (c * N) ≤ workLen)
    (hfO : evalN ρ (wo O) + F.e * (N * N) ≤ workLen)
    (hcap : 2 * (c * N) + N * N + 3 ≤ Sn) :
    ∃ ρ', Run W (gramStep S O) ρ ρ'
        (Problem18IMPAssignments20261002.cost [(canonical.exp, .var rEx), (gS, wo S), (gO, wo O)] +
          gramCost F Sn N c ex) ∧ FState F W Sn bankLen workLen ρ' ∧
      Vals F work ρ' (evalN ρ (wo O)) (N * N) (gramF ex c N vX) ∧
      (∀ j, (j < evalN ρ (wo O) ∨ evalN ρ (wo O) + F.e * (N * N) ≤ j) →
        (ρ'.arrs work).getD j 0 = (ρ.arrs work).getD j 0) ∧
      (∀ x ∈ ALL, ρ'.vars x = ρ.vars x) ∧ ρ'.arrs bank = ρ.arrs bank ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hl := offs_le F.e N c
  have hEW : oEnd F.e N c < W := by omega
  have e0 := hS.glob.e_reg
  have eS := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW S
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSm ⊢; tauto)
  have eO := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW O
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hOm ⊢; tauto)
  have hr : ∀ p ∈ [(canonical.exp, Expr.var rEx), (gS, wo S), (gO, wo O)], ∀ x ∈ reads p.2,
      x ∉ [(canonical.exp, Expr.var rEx), (gS, wo S), (gO, wo O)].map Prod.fst := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSm hOm
    rcases hSm with rfl | rfl <;> rcases hOm with rfl | rfl <;> decide
  have hnd : ([(canonical.exp, Expr.var rEx), (gS, wo S), (gO, wo O)].map Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil]; decide
  have hnot : ∀ x, x ∉ [canonical.exp, gS, gO] →
      x ∉ [(canonical.exp, Expr.var rEx), (gS, wo S), (gO, wo O)].map Prod.fst := by
    intro x hx; simpa using hx
  obtain ⟨ρ1, r1, hv1, ho1, ha1, hi1, hout1⟩ := asg_run _ ρ
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show ρ.vars rEx < W; rw [hex]; exact hexW
      · exact eS.2
      · exact eO.2)
    hr hnd
  have hS1 : FState F W Sn bankLen workLen ρ1 :=
    FState.transfer F hS (Glob.transfer F hS.glob (ho1 _ (hnot _ (by decide))) (ho1 _ (hnot _ (by decide)))
      (ho1 _ (hnot _ (by decide))) (by intro i; rw [ha1]) (by intro x; rw [ha1])) (ho1 _ (hnot _ (by decide)))
      (by rw [ha1])
  obtain ⟨ρ2, r2, hS2, vG2, f2, a2, i2, o2⟩ := gram_run F (vX := vX) hS1
    ((ho1 _ (hnot _ (by decide))).trans hn) ((ho1 _ (hnot _ (by decide))).trans hc)
    (hv1 gS (wo S) (by simp)) (hv1 gO (wo O) (by simp))
    (by rw [hv1 canonical.exp (.var rEx) (by simp)]; exact hex) hexW hN1 hc1
    (vals_eq F hX (by rw [ha1])) hfS hfO hcap
  refine ⟨ρ2, r1.seq r2 |>.mono (by
      omega),
    hS2, vG2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [f2 j hj, ha1]
  · intro x hx
    rw [(run_frame r2).1 x (gram_keeps x hx), ho1 x (hnot x (by revert hx x; decide))]
  · rw [a2 _ (by decide) (by decide) (by decide), ha1]
  · rw [i2, hi1]
  · rw [o2, hout1]

theorem cmp_run {W Sn bankLen workLen N c : Nat} {dinv : K} {g1 g2 : Nat → K} {ρ : Env}
    (hS : FState F W Sn bankLen workLen ρ) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N)
    (hN1 : 1 ≤ N) (hc1 : 1 ≤ c) (hEnd : oEnd F.e N c ≤ workLen)
    (vd : Vals F work ρ (F.e * 2) 1 (fun _ => dinv))
    (vGH : Vals F work ρ (oGH F.e N c) (N * N) g1) (vGB : Vals F work ρ (oGB F.e N c) (N * N) g2)
    (hcap : 3 * (N * N) ≤ Sn) :
    ∃ ρ', Run W stCmp ρ ρ'
        (2 + (setOpCost (wo iGH) (wo (.lit 2)) (wo iGHs) nnE (.lit 1) (.lit 0) +
          opCost F Sn .multiply 0 (N * N) 1) + 2 +
          cmpVCost (wo iGHs) (wo iGB) (wo nnE) (F.e * (N * N))) ∧
      FState F W Sn bankLen workLen ρ' ∧
      ρ'.vars rGf = (if ∀ i < N * N, g1 i * dinv = g2 i then 1 else 0) ∧
      (∀ j, (j < oGHs F.e N c ∨ oGHs F.e N c + F.e * (N * N) ≤ j) →
        (ρ'.arrs work).getD j 0 = (ρ.arrs work).getD j 0) ∧
      (∀ x ∈ ALL, x ≠ rGf → ρ'.vars x = ρ.vars x) ∧ ρ'.arrs bank = ρ.arrs bank ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hl := offs_le F.e N c
  have hEW : oEnd F.e N c < W := by omega
  have hNN1 : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hW2 : 1 < W := by have := hS.mem_lt; omega
  -- exp := 0
  let ρ0 := ρ.setVar canonical.exp 0
  have r0 : Run W (.assign canonical.exp (.lit 0)) ρ ρ0 2 := Run.assign (evalB_lit (by omega))
  have hS0 : FState F W Sn bankLen workLen ρ0 :=
    FState.setVar F hS _ _ (by decide) (by decide) (by decide) (by decide)
  have e0 : ρ0.vars canonical.e = F.e := hS0.glob.e_reg
  have c0 : ρ0.vars rC = c := by simp [ρ0, show rC ≠ canonical.exp by decide, hc]
  have n0 : ρ0.vars rN = N := by simp [ρ0, show rN ≠ canonical.exp by decide, hn]
  have oo0 := offs F.e N c ρ0 e0 c0 n0
  have eG := off_eval F.e N c (W := W) ρ0 e0 c0 n0 he hN1 hc1 hEW iGH (by simp)
  have eGs := off_eval F.e N c (W := W) ρ0 e0 c0 n0 he hN1 hc1 hEW iGHs (by simp)
  have eNN := off_eval F.e N c (W := W) ρ0 e0 c0 n0 he hN1 hc1 hEW nnE (by simp)
  have hf2 : Fine W ρ0 (wo (.lit 2)) := by
    simp only [Fine, wo, evalN, Bop.apply, e0]; simp only [oEnd, oQ, oP, oGB, oGHs, oGH, oB] at hEW; omega
  have hfN : Fine W ρ0 nnE := by
    have := eNN.2; simp only [Fine, wo] at this; exact this.2.1
  have hNNv : evalN ρ0 nnE = N * N := by simp [nnE, evalN, n0]
  obtain ⟨ρ1, r1, hS1, vS1, f1, a1, k1, i1, o1⟩ := opCall_run F .multiply
    (wo iGH) (wo (.lit 2)) (wo iGHs) nnE (.lit 1) (.lit 0)
    (av := oGH F.e N c) (bv := F.e * 2) (ov := oGHs F.e N c) (nv := N * N) (bcv := 1) (bsv := 0)
    (va := g1) (vb := fun _ => dinv) hS0 (by decide)
    eG.2 hf2 eGs.2 hfN (by simp only [Fine]; omega) (by simp only [Fine]; omega)
    oo0.2.2.1 (by simp [wo, evalN, e0]) oo0.2.2.2.1 hNNv rfl rfl
    (Or.inr ⟨rfl, rfl⟩) hNN1 vGH vd
    (by simp only [oGH, oGHs, oGB, oP, oQ, oEnd] at hEnd ⊢; omega)
    (by simp only [oGH, oGHs, oGB, oP, oQ, oEnd, oB] at hEnd ⊢; omega)
    (by simp only [oGH, oGHs, oGB, oP, oQ, oEnd] at hEnd ⊢; omega) hcap (by simp [ρ0]; omega)
  have x0 : ρ0.vars canonical.exp = 0 := by simp [ρ0]
  rw [x0] at vS1 r1
  have g1' : ∀ x ∈ ALL, ρ1.vars x = ρ0.vars x := fun x hx => k1 x (scale_keeps x hx)
  -- rGf := 1
  let ρ2 := ρ1.setVar rGf 1
  have r2 : Run W (.assign rGf (.lit 1)) ρ1 ρ2 2 := Run.assign (evalB_lit (by omega))
  have hS2 : FState F W Sn bankLen workLen ρ2 :=
    FState.setVar F hS1 _ _ (by decide) (by decide) (by decide) (by decide)
  have e2 : ρ2.vars canonical.e = F.e := hS2.glob.e_reg
  have c2 : ρ2.vars rC = c := by
    simp only [ρ2, vars_setVar, if_neg (show rC ≠ rGf by decide)]; rw [g1' _ (by decide)]; exact c0
  have n2 : ρ2.vars rN = N := by
    simp only [ρ2, vars_setVar, if_neg (show rN ≠ rGf by decide)]; rw [g1' _ (by decide)]; exact n0
  have oo2 := offs F.e N c ρ2 e2 c2 n2
  have eS2 := off_eval F.e N c (W := W) ρ2 e2 c2 n2 he hN1 hc1 hEW iGHs (by simp)
  have eB2 := off_eval F.e N c (W := W) ρ2 e2 c2 n2 he hN1 hc1 hEW iGB (by simp)
  have eN2 := off_eval F.e N c (W := W) ρ2 e2 c2 n2 he hN1 hc1 hEW nnE (by simp)
  have vGB2 : Vals F work ρ2 (oGB F.e N c) (N * N) g2 :=
    vals_keep F vGB f1 (by simp only [oGB]; omega)
  obtain ⟨ρ3, r3, fl3, k3, a3, i3, o3⟩ := cmpV_run F rGf hS2 (wo iGHs) (wo iGB) (wo nnE)
    (sv := oGHs F.e N c) (dv := oGB F.e N c) (nv := N * N)
    (x := fun i => Primitive.multiply.value 0 (g1 i) dinv) (y := g2) (by decide) (by decide)
    eS2.2 eB2.2 eN2.2 oo2.2.2.2.1 oo2.2.2.2.2.1 oo2.2.2.2.2.2.2.2.2
    (vals_eq F vS1 rfl) vGB2
    (by simp only [oGHs, oGB, oP, oQ, oEnd] at hEnd ⊢; omega)
    (by simp only [oGB, oP, oQ, oEnd] at hEnd ⊢; omega)
  refine ⟨ρ3, (r0.seq (r1.seq (r2.seq r3))).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FState.transfer F hS2 (Glob.transfer F hS2.glob (k3 _ (by decide)) (k3 _ (by decide))
      (k3 _ (by decide)) (by intro i; rw [a3]) (by intro x; rw [a3])) (k3 _ (by decide))
      (by rw [a3])
  · rw [fl3]
    have h2 : ρ2.vars rGf = 1 := by simp [ρ2]
    rw [h2]
    simp only [Primitive.value]
  · intro j hj; rw [a3]; exact f1 j hj
  · intro x hx h
    rw [k3 x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, h⟩ <;> (intro h'; subst h'; revert hx; decide))]
    simp only [ρ2, vars_setVar, if_neg h]
    rw [g1' x hx]
    simp only [ρ0, vars_setVar, if_neg (show x ≠ canonical.exp by intro h'; subst h'; revert hx; decide)]
  · rw [a3]; show ρ1.arrs bank = ρ.arrs bank
    rw [a1 _ (by decide) (by decide) (by decide)]; rfl
  · rw [i3]; show ρ1.inp = ρ.inp; rw [i1]; rfl
  · rw [o3]; show ρ1.out = ρ.out; rw [o1]; rfl

end Steps

end

end Mathproof.Problem18PairLargeFinalStepsA20261004
end

-- Module 1579/1686: Mathproof.Meta.Problem18PairLargeFinalStepsB20261004
section
/-!
# PAIR-LARGE-FINAL: run lemmas for the stages of `partB`

`augStep_run` (one augmented matrix) and `kleStep_run` (one kernel inclusion).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeFinalStepsB20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Mathproof.Problem18PairLargeFinalAug20261004 Mathproof.Problem18PairLargeFinalKernel20261004
open Mathproof.Problem18PairLargeFinalKle20261004 Mathproof.Problem18PairLargeFinalBridge20261004
open Mathproof.Problem18PairLargeFinalMath20261004 Mathproof.Problem18PairLargeFinalProgram20261004
open Mathproof.Problem18PairLargeFinalStepsA20261004

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem augStep_run {W Sn bankLen workLen N c w si : Nat} (S SC O : Expr)
    (hSm : S ∈ [iHW, iBW]) (hSC : SC = .var rSi ∨ SC = .lit 7) (hOm : O ∈ [iP, iQ])
    {vX : Nat → K} {s : K} {ρ : Env}
    (hS : FState F W Sn bankLen workLen ρ) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N)
    (hw : ρ.vars rW = w) (hw1 : w ≤ 1) (hsiv : evalN ρ SC = si) (hsi : si ≤ 7)
    (hN1 : 1 ≤ N) (hc1 : 1 ≤ c) (hEnd : oEnd F.e N c ≤ workLen)
    (hX : Vals F work ρ (evalN ρ (wo S)) (c * N) vX)
    (hsv : Vals F work ρ (F.e * si) 1 (fun _ => s))
    (hone : Vals F work ρ (F.e * 7) 1 (fun _ => 1))
    (hcap : 2 + c * N + c * (N + w) ≤ Sn) :
    ∃ ρ', Run W (augStep S SC O) ρ ρ'
        (Problem18IMPAssignments20261002.cost
          [(canonical.exp, .lit 0), (aS, wo S), (aSc, wo SC), (aO, wo O)] +
          augCost F Sn N c w 0) ∧ FState F W Sn bankLen workLen ρ' ∧
      Vals F work ρ' (evalN ρ (wo O)) (c * (N + w)) (augF w N s vX) ∧
      (∀ j, (j < evalN ρ (wo O) ∨ evalN ρ (wo O) + F.e * (c * (N + w)) ≤ j) →
        (ρ'.arrs work).getD j 0 = (ρ.arrs work).getD j 0) ∧
      (∀ x ∈ ALL, ρ'.vars x = ρ.vars x) ∧ ρ'.arrs bank = ρ.arrs bank ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hl := offs_le F.e N c
  have hEW : oEnd F.e N c < W := by omega
  have hW8 : F.e * 8 ≤ oH F.e := by simp [oH]
  have e0 := hS.glob.e_reg
  have oo := offs F.e N c ρ e0 hc hn
  have eS := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW S
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSm ⊢; tauto)
  have eO := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW O
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hOm ⊢; tauto)
  have hcw : F.e * (c * (N + w)) ≤ F.e * (c * (N + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hOv : evalN ρ (wo O) + F.e * (c * (N + w)) ≤ workLen := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOm
    rcases hOm with rfl | rfl
    · rw [oo.2.2.2.2.2.1]; simp only [oP, oQ, oEnd] at hEnd ⊢; omega
    · rw [oo.2.2.2.2.2.2.1]; simp only [oQ, oEnd] at hEnd ⊢; omega
  have hSv : evalN ρ (wo S) + F.e * (c * N) ≤ workLen := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSm
    rcases hSm with rfl | rfl
    · rw [oo.1]; simp only [oH, Problem18PairLargeFinalStepsA20261004.oB, oGH, oGHs, oGB, oP, oQ, oEnd] at hEnd ⊢; omega
    · rw [oo.2.1]; simp only [Problem18PairLargeFinalStepsA20261004.oB, oGH, oGHs, oGB, oP, oQ, oEnd] at hEnd ⊢; omega
  have hSC' : Fine W ρ (wo SC) ∧ evalN ρ (wo SC) = F.e * si := by
    have h8 : F.e * si ≤ F.e * 8 := Nat.mul_le_mul_left _ (by omega)
    rcases hSC with rfl | rfl
    · simp only [Fine, wo, evalN, Bop.apply, e0] at hsiv ⊢
      rw [hsiv]; refine ⟨⟨by omega, by omega, by omega⟩, rfl⟩
    · simp only [Fine, wo, evalN, Bop.apply, e0] at hsiv ⊢
      rw [← hsiv]; refine ⟨⟨by omega, by omega, by omega⟩, rfl⟩
  have hr : ∀ p ∈ [(canonical.exp, Expr.lit 0), (aS, wo S), (aSc, wo SC), (aO, wo O)],
      ∀ x ∈ reads p.2,
      x ∉ [(canonical.exp, Expr.lit 0), (aS, wo S), (aSc, wo SC), (aO, wo O)].map Prod.fst := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSm hOm
    rcases hSm with rfl | rfl <;> rcases hSC with rfl | rfl <;> rcases hOm with rfl | rfl <;> decide
  have hnd : ([(canonical.exp, Expr.lit 0), (aS, wo S), (aSc, wo SC), (aO, wo O)].map
      Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil]; decide
  have hnot : ∀ x, x ∉ [canonical.exp, aS, aSc, aO] →
      x ∉ [(canonical.exp, Expr.lit 0), (aS, wo S), (aSc, wo SC), (aO, wo O)].map Prod.fst := by
    intro x hx; simpa using hx
  obtain ⟨ρ1, r1, hv1, ho1, ha1, hi1, hout1⟩ := asg_run _ ρ
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 0 < W; omega
      · exact eS.2
      · exact hSC'.1
      · exact eO.2)
    hr hnd
  have hS1 : FState F W Sn bankLen workLen ρ1 :=
    FState.transfer F hS (Glob.transfer F hS.glob (ho1 _ (hnot _ (by decide)))
      (ho1 _ (hnot _ (by decide))) (ho1 _ (hnot _ (by decide))) (by intro i; rw [ha1])
      (by intro x; rw [ha1])) (ho1 _ (hnot _ (by decide))) (by rw [ha1])
  have hx1 : ρ1.vars canonical.exp = 0 := by rw [hv1 canonical.exp (.lit 0) (by simp)]; rfl
  obtain ⟨ρ2, r2, hS2, vA2, f2, a2, i2, o2⟩ := aug_run F (vX := vX) (sv := s) hS1
    ((ho1 _ (hnot _ (by decide))).trans hn) ((ho1 _ (hnot _ (by decide))).trans hc)
    ((ho1 _ (hnot _ (by decide))).trans hw) hw1
    (hv1 aS (wo S) (by simp)) ((hv1 aSc (wo SC) (by simp)).trans hSC'.2)
    (hv1 aO (wo O) (by simp)) hN1 hc1
    (vals_eq F hX (by rw [ha1])) (vals_eq F hsv (by rw [ha1])) (vals_eq F hone (by rw [ha1]))
    hSv (by have : F.e * si ≤ F.e * 7 := Nat.mul_le_mul_left _ hsi
            simp only [oH, Problem18PairLargeFinalStepsA20261004.oB, oGH, oGHs, oGB, oP, oQ, oEnd] at hEnd; omega)
    (by simp only [oH, Problem18PairLargeFinalStepsA20261004.oB, oGH, oGHs, oGB, oP, oQ, oEnd] at hEnd; omega) hOv hcap
    (by rw [hx1]; omega)
  refine ⟨ρ2, r1.seq r2 |>.mono (by rw [hx1]), hS2, vA2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [f2 j hj, ha1]
  · intro x hx
    rw [(run_frame r2).1 x (aug_keeps x hx), ho1 x (hnot x (by revert hx x; decide))]
  · rw [a2 _ (by decide) (by decide) (by decide), ha1]
  · rw [i2, hi1]
  · rw [o2, hout1]

open Classical in
theorem kleStep_run {W Sn bankLen workLen N c w : Nat} (P Q : Expr)
    (hPm : P ∈ [iP, iQ]) (hQm : Q ∈ [iP, iQ]) {vP vQ : Nat → K} {ρ : Env}
    (hS : FState F W Sn bankLen workLen ρ) (hc : ρ.vars rC = c) (hn : ρ.vars rN = N)
    (hw : ρ.vars rW = w) (hw1 : w ≤ 1) (hN1 : 1 ≤ N) (hc1 : 1 ≤ c)
    (hEnd : oEnd F.e N c ≤ workLen)
    (hPv : Vals F work ρ (evalN ρ (wo P)) (c * (N + w)) vP)
    (hQv : Vals F work ρ (evalN ρ (wo Q)) (c * (N + w)) vQ)
    (hcap : (c + 2) * Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) ≤ Sn) :
    ∃ ρ', Run W (kleStep P Q) ρ ρ'
        (Problem18IMPAssignments20261002.cost [(canonical.exp, .lit 0), (pP, wo P), (pQ, wo Q)] +
          kleCost F Sn N c w) ∧ FState F W Sn bankLen workLen ρ' ∧
      ρ'.arrs work = ρ.arrs work ∧
      ρ'.vars rKf = (if Problem18KernelBoolean20261001.kernelLeCheck (matOf c (N + w) vP)
        (matOf c (N + w) vQ) then 1 else 0) ∧
      (∀ x ∈ ALL, ρ'.vars x = ρ.vars x) ∧ ρ'.arrs bank = ρ.arrs bank ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hl := offs_le F.e N c
  have hEW : oEnd F.e N c < W := by omega
  have e0 := hS.glob.e_reg
  have oo := offs F.e N c ρ e0 hc hn
  have eP := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW P
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hPm ⊢; tauto)
  have eQ := off_eval F.e N c (W := W) ρ e0 hc hn he hN1 hc1 hEW Q
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hQm ⊢; tauto)
  have hcw : F.e * (c * (N + w)) ≤ F.e * (c * (N + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hfit : ∀ E ∈ [iP, iQ], evalN ρ (wo E) + F.e * (c * (N + w)) ≤ workLen := by
    intro E hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl
    · rw [oo.2.2.2.2.2.1]; simp only [oP, oQ, oEnd] at hEnd ⊢; omega
    · rw [oo.2.2.2.2.2.2.1]; simp only [oQ, oEnd] at hEnd ⊢; omega
  have hr : ∀ p ∈ [(canonical.exp, Expr.lit 0), (pP, wo P), (pQ, wo Q)], ∀ x ∈ reads p.2,
      x ∉ [(canonical.exp, Expr.lit 0), (pP, wo P), (pQ, wo Q)].map Prod.fst := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPm hQm
    rcases hPm with rfl | rfl <;> rcases hQm with rfl | rfl <;> decide
  have hnd : ([(canonical.exp, Expr.lit 0), (pP, wo P), (pQ, wo Q)].map Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil]; decide
  have hnot : ∀ x, x ∉ [canonical.exp, pP, pQ] →
      x ∉ [(canonical.exp, Expr.lit 0), (pP, wo P), (pQ, wo Q)].map Prod.fst := by
    intro x hx; simpa using hx
  obtain ⟨ρ1, r1, hv1, ho1, ha1, hi1, hout1⟩ := asg_run _ ρ
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show 0 < W; omega
      · exact eP.2
      · exact eQ.2)
    hr hnd
  have hS1 : FState F W Sn bankLen workLen ρ1 :=
    FState.transfer F hS (Glob.transfer F hS.glob (ho1 _ (hnot _ (by decide)))
      (ho1 _ (hnot _ (by decide))) (ho1 _ (hnot _ (by decide))) (by intro i; rw [ha1])
      (by intro x; rw [ha1])) (ho1 _ (hnot _ (by decide))) (by rw [ha1])
  have hx1 : ρ1.vars canonical.exp = 0 := by rw [hv1 canonical.exp (.lit 0) (by simp)]; rfl
  obtain ⟨ρ2, r2, hS2, hw2, ha2, hk2, hfr2, hex2, hi2, ho2⟩ := kle_run F (vP := vP) (vQ := vQ) hS1
    ((ho1 _ (hnot _ (by decide))).trans hn) ((ho1 _ (hnot _ (by decide))).trans hc)
    ((ho1 _ (hnot _ (by decide))).trans hw) (hv1 pP (wo P) (by simp)) (hv1 pQ (wo Q) (by simp))
    hw1 hN1 (vals_eq F hPv (by rw [ha1])) (vals_eq F hQv (by rw [ha1]))
    (hfit P (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hPm ⊢; tauto))
    (hfit Q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hQm ⊢; tauto))
    hcap (by rw [hx1]; omega)
  refine ⟨ρ2, r1.seq r2 |>.mono (by omega), hS2, by rw [hw2, ha1], hk2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hfr2 x (kle_keeps x hx), ho1 x (hnot x (by revert hx x; decide))]
  · rw [ha2 _ (by decide) (by decide), ha1]
  · rw [hi2, hi1]
  · rw [ho2, hout1]

end

end Mathproof.Problem18PairLargeFinalStepsB20261004
end

-- Module 1580/1686: Mathproof.Meta.Problem18PairLargeFinalRun20261004
section
/-!
# PAIR-LARGE-FINAL: the final checks run

`final_run`: from PAIR-LARGE's stage state with `H`, `B`, `dx`, `dy` in the bank
(`FinalInput`), the uniform `finalProgram` terminates within `finalCost`, leaves
`res = [finalClause u p q H B dx dy]`, keeps PAIR-LARGE's stage invariant, never writes the
bank and preserves every register it does not syntactically write.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeFinalRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Mathproof.Problem18PairLargeFinalAug20261004 Mathproof.Problem18PairLargeFinalKernel20261004
open Mathproof.Problem18PairLargeFinalKle20261004 Mathproof.Problem18PairLargeFinalBridge20261004
open Mathproof.Problem18PairLargeFinalMath20261004 Mathproof.Problem18PairLargeFinalProgram20261004
open Mathproof.Problem18PairLargeFinalStepsA20261004 Mathproof.Problem18PairLargeFinalStepsB20261004

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The explicit cost of `finalProgram` (mode-dependent pieces summed over both modes). -/
def finalCost (Sn a b c q : Nat) : Nat :=
  let N := a * b
  (4 + scalCost F Sn q + 40) + copyCost F N c +
  (Problem18IMPAssignments20261002.cost [(canonical.exp, .var rEx), (gS, wo iHW), (gO, wo iGH)] +
    (gramCost F Sn N c q + gramCost F Sn N c 1)) +
  (Problem18IMPAssignments20261002.cost [(canonical.exp, .var rEx), (gS, wo iBW), (gO, wo iGB)] +
    (gramCost F Sn N c q + gramCost F Sn N c 1)) +
  (2 + (setOpCost (wo iGH) (wo (.lit 2)) (wo iGHs) nnE (.lit 1) (.lit 0) +
    opCost F Sn .multiply 0 (N * N) 1) + 2 + cmpVCost (wo iGHs) (wo iGB) (wo nnE) (F.e * (N * N))) +
  (Problem18IMPAssignments20261002.cost
      [(canonical.exp, .lit 0), (aS, wo iHW), (aSc, wo (.var rSi)), (aO, wo iP)] +
    (augCost F Sn N c 0 0 + augCost F Sn N c 1 0)) +
  (Problem18IMPAssignments20261002.cost
      [(canonical.exp, .lit 0), (aS, wo iBW), (aSc, wo (.lit 7)), (aO, wo iQ)] +
    (augCost F Sn N c 0 0 + augCost F Sn N c 1 0)) +
  (Problem18IMPAssignments20261002.cost [(canonical.exp, .lit 0), (pP, wo iP), (pQ, wo iQ)] +
    (kleCost F Sn N c 0 + kleCost F Sn N c 1)) + 2 +
  (Problem18IMPAssignments20261002.cost [(canonical.exp, .lit 0), (pP, wo iQ), (pQ, wo iP)] +
    (kleCost F Sn N c 0 + kleCost F Sn N c 1)) + (1 + resE.size)

theorem nf_eq (u : Bool) (p q : Nat) (dx dy : K) :
    nfVal u p q dx dy = if normOK u p q dx dy = true then 1 else 0 := by
  unfold nfVal normOK
  by_cases ho : oddMode u p = true
  · simp only [ho, if_true]
    by_cases h1 : dx^(q/2) = 1 <;> by_cases h2 : dy^(q/2) = 1 <;>
      by_cases h3 : (dy*dx)⁻¹^(q/2) = 1 <;> simp [h1, h2, h3]
  · simp [ho]

theorem gram_cost_split' (Sn N c q ex : Nat) (h : ex = q ∨ ex = 1) :
    gramCost F Sn N c ex ≤ gramCost F Sn N c q + gramCost F Sn N c 1 := by
  rcases h with rfl | rfl <;> omega

theorem aug_cost_split (Sn N c w : Nat) (hw : w ≤ 1) :
    augCost F Sn N c w 0 ≤ augCost F Sn N c 0 0 + augCost F Sn N c 1 0 := by
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl <;> omega

theorem kle_cost_split (Sn N c w : Nat) (hw : w ≤ 1) :
    kleCost F Sn N c w ≤ kleCost F Sn N c 0 + kleCost F Sn N c 1 := by
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl <;> omega

theorem final_run {W Sn bankLen workLen : Nat} {u : Bool} {q : Nat} {a b c : Nat}
    {H B : RectTensor a b c K} {dx dy : K} {hO tO xO yO : Nat} {vH vB : Nat → K} {σ : Env}
    (hin : FinalInput F W Sn bankLen workLen u q H B dx dy hO tO xO yO vH vB σ) :
    ∃ τ, Run W finalProgram σ τ (finalCost F Sn a b c q) ∧
      τ.vars rRes = (if finalClause u F.p q H B dx dy then 1 else 0) ∧
      FState F W Sn bankLen workLen τ ∧ τ.arrs bank = σ.arrs bank ∧
      (∀ x, x ∉ scalarWrites finalProgram → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hS := hin.state
  have hWw := hS.wword
  have hc1 := hin.posC
  have ha1 := hin.posA
  have hb1 := hin.posB
  set N := a * b with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hEnd : oEnd F.e N c ≤ workLen := by
    have h := hin.wcap
    have hx : F.e * finalWords a b c = oEnd F.e N c := by
      simp only [finalWords, oEnd, oQ, oP, oGB, oGHs, oGH,
        Problem18PairLargeFinalStepsA20261004.oB, ← hNdef]; ring
    omega
  have hl := offs_le F.e N c
  set w := widthOf u F.p with hwdef
  have hw1 : w ≤ 1 := by rw [hwdef]; unfold widthOf; split_ifs <;> omega
  obtain ⟨c9, cG, cO, cA, cK⟩ := cap_facts hw1 (hin.cap : 10 * (N + c + 4) ^ 3 ≤ Sn)
  have hex : expOf u q = q ∨ expOf u q = 1 := by unfold expOf; split_ifs <;> simp
  have hexW : expOf u q < W := by
    have := hin.qword; have := hS.mem_lt; rcases hex with h | h <;> rw [h] <;> omega
  -- stage 1: init
  obtain ⟨ρ1, r1, hS1, c1, n1, hH1, hT1, w1, si1, ex1, nf1, v1, bk1, i1, o1⟩ := init_run F hin
  -- stage 2: copies
  obtain ⟨ρ2, r2, hS2, v2, vH2, vB2, k2, bk2, i2, o2⟩ := copy_run F (vH := vH) (vB := vB) hS1 c1 n1
    hH1 hT1 hN1 hc1 hEnd (vals_eq F hin.bankH bk1) (vals_eq F hin.bankB bk1) hin.fitH hin.fitB v1
  have g2 : ∀ x ∈ ALL, ρ2.vars x = ρ1.vars x := by
    intro x hx; apply k2; intro h
    simp only [wcRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> revert hx <;> decide
  have e2 := hS2.glob.e_reg
  have c2 : ρ2.vars rC = c := (g2 _ (by decide)).trans c1
  have n2 : ρ2.vars rN = N := (g2 _ (by decide)).trans n1
  have oo2 := offs F.e N c ρ2 e2 c2 n2
  -- stage 3: Gram(H)
  obtain ⟨ρ3, r3, hS3, vGH3, f3, g3, bk3, i3, o3⟩ := gramStep_run F (ex := expOf u q) iHW iGH
    (by simp) (by simp) (vX := vH) hS2 c2 n2 ((g2 _ (by decide)).trans ex1) hexW hN1 hc1 hEnd
    (by rw [oo2.1]; exact vH2)
    (by rw [oo2.1]; simp only [oH, oEnd, oQ, oP, oGB, oGHs, oGH,
      Problem18PairLargeFinalStepsA20261004.oB] at hEnd ⊢; omega)
    (by rw [oo2.2.2.1]; simp only [oEnd, oQ, oP, oGB, oGHs, oGH] at hEnd ⊢; omega) cG
  rw [oo2.2.2.1] at vGH3 f3
  have e3 := hS3.glob.e_reg
  have c3 : ρ3.vars rC = c := (g3 _ (by decide)).trans c2
  have n3 : ρ3.vars rN = N := (g3 _ (by decide)).trans n2
  have oo3 := offs F.e N c ρ3 e3 c3 n3
  have vB3 : Vals F work ρ3 (Problem18PairLargeFinalStepsA20261004.oB F.e N c) (c * N) vB :=
    vals_keep F vB2 f3 (by simp only [oGH]; omega)
  -- stage 4: Gram(B)
  obtain ⟨ρ4, r4, hS4, vGB4, f4, g4, bk4, i4, o4⟩ := gramStep_run F (ex := expOf u q) iBW iGB
    (by simp) (by simp) (vX := vB) hS3 c3 n3
    (((g3 _ (by decide)).trans (g2 _ (by decide))).trans ex1) hexW hN1 hc1 hEnd
    (by rw [oo3.2.1]; exact vB3)
    (by rw [oo3.2.1]; simp only [oEnd, oQ, oP, oGB, oGHs, oGH] at hEnd ⊢; omega)
    (by rw [oo3.2.2.2.2.1]; simp only [oEnd, oQ, oP, oGB] at hEnd ⊢; omega) cG
  rw [oo3.2.2.2.2.1] at vGB4 f4
  have e4 := hS4.glob.e_reg
  have c4 : ρ4.vars rC = c := (g4 _ (by decide)).trans c3
  have n4 : ρ4.vars rN = N := (g4 _ (by decide)).trans n3
  -- values at ρ4
  have v4 : Vals F work ρ4 0 8 (scalVals dx dy q) :=
    vals_keep F (vals_keep F v2 f3 (by simp only [oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega))
      f4 (by simp only [oGB, oGHs, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega)
  have vH4 : Vals F work ρ4 (oH F.e) (c * N) vH :=
    vals_keep F (vals_keep F vH2 f3 (by simp only [oH, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega))
      f4 (by simp only [oH, oGB, oGHs, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega)
  have vB4 : Vals F work ρ4 (Problem18PairLargeFinalStepsA20261004.oB F.e N c) (c * N) vB :=
    vals_keep F vB3 f4 (by simp only [oGB, oGHs, oGH]; omega)
  have vGH4 : Vals F work ρ4 (oGH F.e N c) (N * N) (gramF (expOf u q) c N vH) :=
    vals_keep F vGH3 f4 (by simp only [oGB, oGHs]; omega)
  have vd4 : Vals F work ρ4 (F.e * 2) 1 (fun _ => (dy * dx)⁻¹) := by
    have := vals_one F v4 2 (by omega); simpa [scalVals] using this
  -- stage 5: compare
  obtain ⟨ρ5, r5, hS5, gf5, f5, g5, bk5, i5, o5⟩ := cmp_run F (dinv := (dy * dx)⁻¹) hS4 c4 n4
    hN1 hc1 hEnd vd4 vGH4 vGB4 cO
  have e5 := hS5.glob.e_reg
  have c5 : ρ5.vars rC = c := (g5 _ (by decide) (by decide)).trans c4
  have n5 : ρ5.vars rN = N := (g5 _ (by decide) (by decide)).trans n4
  have w5 : ρ5.vars rW = w := by
    rw [g5 _ (by decide) (by decide), g4 _ (by decide), g3 _ (by decide), g2 _ (by decide)]; exact w1
  have si5 : ρ5.vars rSi = (if twoMode u F.p then 6 else 7) := by
    rw [g5 _ (by decide) (by decide), g4 _ (by decide), g3 _ (by decide), g2 _ (by decide)]; exact si1
  have v5 : Vals F work ρ5 0 8 (scalVals dx dy q) :=
    vals_keep F v4 f5 (by simp only [oGHs, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega)
  have vH5 : Vals F work ρ5 (oH F.e) (c * N) vH :=
    vals_keep F vH4 f5 (by simp only [oH, oGHs, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega)
  have vB5 : Vals F work ρ5 (Problem18PairLargeFinalStepsA20261004.oB F.e N c) (c * N) vB :=
    vals_keep F vB4 f5 (by simp only [oGHs, oGH]; omega)
  have oo5 := offs F.e N c ρ5 e5 c5 n5
  -- stage 6: P' = [s•H | 1^w]
  set si := (if twoMode u F.p then 6 else 7) with hsidef
  have hsi7 : si ≤ 7 := by rw [hsidef]; split_ifs <;> omega
  have vs5 : Vals F work ρ5 (F.e * si) 1 (fun _ => scaleOf u F.p q (dy * dx)) := by
    have := vals_one F v5 si (by omega)
    rw [Nat.zero_add] at this
    refine vals_congr_fun F this (fun _ _ => ?_)
    simp only [hsidef, scaleOf]
    split_ifs <;> rfl
  have vone5 : Vals F work ρ5 (F.e * 7) 1 (fun _ => (1 : K)) := by
    have := vals_one F v5 7 (by omega); simpa [scalVals] using this
  obtain ⟨ρ6, r6, hS6, vP6, f6, g6, bk6, i6, o6⟩ := augStep_run F (si := si) iHW (.var rSi) iP
    (by simp) (Or.inl rfl) (by simp) (vX := vH) hS5 c5 n5 w5 hw1 (by simp [evalN, si5])
    hsi7 hN1 hc1 hEnd (by rw [oo5.1]; exact vH5) vs5 vone5 cA
  rw [oo5.2.2.2.2.2.1] at vP6 f6
  have e6 := hS6.glob.e_reg
  have c6 : ρ6.vars rC = c := (g6 _ (by decide)).trans c5
  have n6 : ρ6.vars rN = N := (g6 _ (by decide)).trans n5
  have w6 : ρ6.vars rW = w := (g6 _ (by decide)).trans w5
  have oo6 := offs F.e N c ρ6 e6 c6 n6
  have hcw : F.e * (c * (N + w)) ≤ F.e * (c * (N + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  -- stage 7: Q' = [B | 1^w]
  obtain ⟨ρ7, r7, hS7, vQ7, f7, g7, bk7, i7, o7⟩ := augStep_run F (si := 7) iBW (.lit 7) iQ
    (by simp) (Or.inr rfl) (by simp) (vX := vB) (s := 1) hS6 c6 n6 w6 hw1 rfl le_rfl hN1 hc1 hEnd
    (by rw [oo6.2.1]; exact vals_keep F vB5 f6 (by simp only [oP, oGB, oGHs, oGH]; omega))
    (vals_keep F vone5 f6 (by simp only [oP, oGB, oGHs, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega))
    (vals_keep F vone5 f6 (by simp only [oP, oGB, oGHs, oGH, Problem18PairLargeFinalStepsA20261004.oB]; omega))
    cA
  rw [oo6.2.2.2.2.2.2.1] at vQ7 f7
  have e7 := hS7.glob.e_reg
  have c7 : ρ7.vars rC = c := (g7 _ (by decide)).trans c6
  have n7 : ρ7.vars rN = N := (g7 _ (by decide)).trans n6
  have w7 : ρ7.vars rW = w := (g7 _ (by decide)).trans w6
  have oo7 := offs F.e N c ρ7 e7 c7 n7
  have vP7 : Vals F work ρ7 (oP F.e N c) (c * (N + w)) (augF w N (scaleOf u F.p q (dy * dx)) vH) :=
    vals_keep F vP6 f7 (by simp only [oQ]; omega)
  -- stage 8: kle(P', Q')
  obtain ⟨ρ8, r8, hS8, wk8, kf8, g8, bk8, i8, o8⟩ := kleStep_run F iP iQ (by simp) (by simp)
    (vP := augF w N (scaleOf u F.p q (dy * dx)) vH) (vQ := augF w N 1 vB) hS7 c7 n7 w7 hw1 hN1 hc1
    hEnd (by rw [oo7.2.2.2.2.2.1]; exact vP7) (by rw [oo7.2.2.2.2.2.2.1]; exact vQ7) cK
  -- stage 9: rK1 := rKf
  have hkfW : ρ8.vars rKf < W := by rw [kf8]; split_ifs <;> (have := hS.mem_lt; omega)
  let ρ9 := ρ8.setVar rK1 (ρ8.vars rKf)
  have r9 : Run W (.assign rK1 (.var rKf)) ρ8 ρ9 2 := Run.assign (evalB_var hkfW)
  have hS9 : FState F W Sn bankLen workLen ρ9 :=
    FState.setVar F hS8 _ _ (by decide) (by decide) (by decide) (by decide)
  have s9 : ∀ x, x ≠ rK1 → ρ9.vars x = ρ8.vars x := fun x hx => by simp [ρ9, hx]
  have e9 := hS9.glob.e_reg
  have c9' : ρ9.vars rC = c := (s9 _ (by decide)).trans ((g8 _ (by decide)).trans c7)
  have n9 : ρ9.vars rN = N := (s9 _ (by decide)).trans ((g8 _ (by decide)).trans n7)
  have w9 : ρ9.vars rW = w := (s9 _ (by decide)).trans ((g8 _ (by decide)).trans w7)
  have oo9 := offs F.e N c ρ9 e9 c9' n9
  -- stage 10: kle(Q', P')
  obtain ⟨ρ10, r10, hS10, wk10, kf10, g10, bk10, i10, o10⟩ := kleStep_run F iQ iP (by simp) (by simp)
    (vP := augF w N 1 vB) (vQ := augF w N (scaleOf u F.p q (dy * dx)) vH) hS9 c9' n9 w9 hw1 hN1 hc1
    hEnd (by rw [oo9.2.2.2.2.2.2.1]; exact vals_eq F vQ7 (by show ρ8.arrs work = _; rw [wk8]))
    (by rw [oo9.2.2.2.2.2.1]; exact vals_eq F vP7 (by show ρ8.arrs work = _; rw [wk8])) cK
  -- the register values at ρ10
  have nf10 : ρ10.vars rNf = nfVal u F.p q dx dy := by
    rw [g10 _ (by decide), s9 _ (by decide), g8 _ (by decide), g7 _ (by decide), g6 _ (by decide),
      g5 _ (by decide) (by decide), g4 _ (by decide), g3 _ (by decide), g2 _ (by decide)]
    exact nf1
  have gf10 : ρ10.vars rGf = ρ5.vars rGf := by
    rw [g10 _ (by decide), s9 _ (by decide), g8 _ (by decide), g7 _ (by decide), g6 _ (by decide)]
  have k110 : ρ10.vars rK1 = ρ8.vars rKf := by
    rw [g10 _ (by decide)]; simp [ρ9]
  -- the result
  have hrW : resE.evalB W ρ10 = some (evalN ρ10 resE) := by
    apply evalB_fine
    have h1 : ρ10.vars rNf ≤ 1 := by rw [nf10]; unfold nfVal; split_ifs <;> omega
    have h2 : ρ10.vars rKf ≤ 1 := by rw [kf10]; split_ifs <;> omega
    have h3 : ρ10.vars rK1 ≤ 1 := by rw [k110, kf8]; split_ifs <;> omega
    have h4 : ρ10.vars rGf ≤ 1 := by rw [gf10, gf5]; split_ifs <;> omega
    have hW2 : 1 < W := by have := hS.mem_lt; omega
    have m1 := Nat.mul_le_mul h1 h2
    have m2 := Nat.mul_le_mul h3 h4
    have m3 := Nat.mul_le_mul m1 m2
    simp only [Fine, resE, evalN, Bop.apply]
    repeat' apply And.intro
    all_goals omega
  let τ := ρ10.setVar rRes (evalN ρ10 resE)
  have r11 : Run W (.assign rRes resE) ρ10 τ (1 + resE.size) := Run.assign hrW
  have hall := (r1.seq (r2.seq (r3.seq (r4.seq r5)))).seq
    (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq r11)))))
  refine ⟨τ, ?_, ?_, FState.setVar F hS10 _ _ (by decide) (by decide) (by decide) (by decide),
    ?_, ?_, ?_, ?_⟩
  · apply hall.mono
    have hg1 := gram_cost_split' F Sn N c q (expOf u q) hex
    have ha := aug_cost_split F Sn N c w hw1
    have hk := kle_cost_split F Sn N c w hw1
    simp only [finalCost, ← hNdef]
    omega
  · -- value
    have hval : evalN ρ10 resE = ρ10.vars rNf * ρ10.vars rKf * (ρ10.vars rK1 * ρ10.vars rGf) := rfl
    show (ρ10.setVar rRes (evalN ρ10 resE)).vars rRes = _
    simp only [vars_setVar, if_true]
    rw [hval, nf10, kf10, k110, kf8, gf10, gf5, nf_eq, finalClause_eq]
    have hHm := matOf_flat H vH hin.specH
    have hBm := matOf_flat B vB hin.specB
    have hP : matOf c (N + w) (augF w N (scaleOf u F.p q (dy * dx)) vH) =
        augM w (scaleOf u F.p q (dy * dx) • flat H) := matOf_aug w N _ vH (flat H) hHm
    have hQ : matOf c (N + w) (augF w N 1 vB) = augM w (flat B) := by
      rw [matOf_aug w N 1 vB (flat B) hBm, one_smul]
    have hG : (∀ i < N * N, gramF (expOf u q) c N vH i * (dy * dx)⁻¹ = gramF (expOf u q) c N vB i) ↔
        gramOK (expOf u q) (dy * dx) (flat H) (flat B) = true := by
      rw [gram_iff (expOf u q) N (dy * dx)⁻¹ vH vB (flat H) (flat B) hHm hBm]
      simp [gramOK]
    rw [hP, hQ]
    unfold machineClause kerOK
    simp only [Problem18KernelBoolean20261001.kernelEqCheck]
    rw [← hwdef]
    by_cases hA : normOK u F.p q dx dy = true <;>
    by_cases hB : Problem18KernelBoolean20261001.kernelLeCheck (augM w (scaleOf u F.p q (dy * dx) • flat H))
      (augM w (flat B)) = true <;>
    by_cases hC : Problem18KernelBoolean20261001.kernelLeCheck (augM w (flat B))
      (augM w (scaleOf u F.p q (dy * dx) • flat H)) = true <;>
    by_cases hD : gramOK (expOf u q) (dy * dx) (flat H) (flat B) = true <;>
    simp_all
  · rw [show τ.arrs = ρ10.arrs from rfl, bk10]
    show ρ9.arrs bank = σ.arrs bank
    rw [show ρ9.arrs = ρ8.arrs from rfl, bk8, bk7, bk6, bk5, bk4, bk3, bk2, bk1]
  · exact (run_frame hall).1
  · show ρ10.inp = σ.inp
    rw [i10]; show ρ8.inp = σ.inp; rw [i8, i7, i6, i5, i4, i3, i2, i1]
  · show ρ10.out = σ.out
    rw [o10]; show ρ8.out = σ.out; rw [o8, o7, o6, o5, o4, o3, o2, o1]

end

end Mathproof.Problem18PairLargeFinalRun20261004
end

-- Module 1581/1686: Mathproof.Meta.Problem18PairLargeAsmC20261004
section
/-!
# PAIR-LARGE assembly, phase C: Y, the outer image, the final checks, the bit

On the success branch of the second intertwiner: store `Y`, compute
`H = outerImage As Y X` and `dy` (MID), run the final checks (FINAL) and write
the result bit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeAsmC20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18ClaudeIMPSlots20261001 Problem18LargeRootPredicate20261001
open Problem18LargeRootDecision20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004 Mathproof.Problem18PairLargeInterStore20261004
open Mathproof.Problem18PairLargeSetup20261004 Mathproof.Problem18PairLargeAsmInv20261004
open Mathproof.Problem18PairLargeAsmA20261004 Mathproof.Problem18PairLargeAsmB20261004
open Mathproof.Problem18PairLargeMidMath20261004

noncomputable section

abbrev mY := Mathproof.Problem18PairLargeMidKronH20261004.mY
abbrev mAo := Mathproof.Problem18PairLargeMidKronH20261004.mAo
abbrev mH := Mathproof.Problem18PairLargeMidKronH20261004.mH
abbrev mDy := Mathproof.Problem18PairLargeMidKronH20261004.mDy
abbrev fA := Mathproof.Problem18PairLargeFinalEval20261004.rA
abbrev fB := Mathproof.Problem18PairLargeFinalEval20261004.rB
abbrev fC := Mathproof.Problem18PairLargeFinalEval20261004.rC
abbrev fU := Mathproof.Problem18PairLargeFinalEval20261004.rU
abbrev fQ := Mathproof.Problem18PairLargeFinalEval20261004.rQ
abbrev fH := Mathproof.Problem18PairLargeFinalEval20261004.rH
abbrev fT := Mathproof.Problem18PairLargeFinalEval20261004.rT
abbrev fDx := Mathproof.Problem18PairLargeFinalEval20261004.rDx
abbrev fDy := Mathproof.Problem18PairLargeFinalEval20261004.rDy
abbrev fRes := Mathproof.Problem18PairLargeFinalEval20261004.rRes

def kronList : List (String × Expr) :=
  [(mA, .var rA), (mB, .var rB), (mC, .var rC), (mU, .var "u"), (mQ, .var "q"),
   (mX, .var o6), (mY, .var o12), (mAo, .var o2), (mH, .var o13), (mDy, .var o14)]

def finalList : List (String × Expr) :=
  [(fA, .var rA), (fB, .var rB), (fC, .var rC), (fU, .var "u"), (fQ, .var "q"),
   (fH, .var o13), (fT, .var o3), (fDx, .var o7), (fDy, .var o14)]

def phaseC : Com :=
  .seq (storeX o12) <|
  .seq (Mathproof.Problem18IMPAssignments20261002.program kronList) <|
  .seq Mathproof.Problem18PairLargeMidKronH20261004.kronHProgram <|
  .seq (Mathproof.Problem18IMPAssignments20261002.program finalList) <|
  .seq Mathproof.Problem18PairLargeFinalProgram20261004.finalProgram <|
    .write (.var fRes)

theorem kronList_ok : (∀ p ∈ kronList, ∀ r ∈ kronList, p.1 ∉ reads r.2) ∧
    (kronList.map Prod.fst).Nodup ∧ (∀ x ∈ invRegs, x ∉ kronList.map Prod.fst) := by decide
theorem finalList_ok : (∀ p ∈ finalList, ∀ r ∈ finalList, p.1 ∉ reads r.2) ∧
    (finalList.map Prod.fst).Nodup ∧ (∀ x ∈ invRegs, x ∉ finalList.map Prod.fst) := by decide
theorem kronH_keeps : ∀ x ∈ invRegs,
    x ∉ scalarWrites Mathproof.Problem18PairLargeMidKronH20261004.kronHProgram := by decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def phaseCCost (Sn a b c q : Nat) (u : Bool) : Nat :=
  (20 * (F.e * (a * a)) + 13 + (physE bsE).size + 1 + nnWords.size) +
  Mathproof.Problem18IMPAssignments20261002.cost kronList +
  Mathproof.Problem18PairLargeMidKronH20261004.kronHCost F Sn a b c (ex u q) +
  Mathproof.Problem18IMPAssignments20261002.cost finalList +
  Mathproof.Problem18PairLargeFinalRun20261004.finalCost F Sn a b c q + 2

theorem phaseC_run {W Sn bankLen gLen workLen a b c cw L sb tb : Nat} {u : Bool} {q : Nat}
    {σ : Env} (As Ts : RectTensor a b c K) (X : Matrix (Fin b) (Fin b) K)
    (Y : Matrix (Fin a) (Fin a) K) (ha0 : 0 < a) (hb0 : 0 < b)
    (hI : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb σ)
    (hAs : TensorAt F bank σ (2 * cw) As) (hTs : TensorAt F bank σ (3 * cw) Ts)
    (hX : Vals F bank σ (6 * cw) (b * b) (flat2 X))
    (hdx : Vals F bank σ (7 * cw) 1 (fun _ => rawGram hb0 u q X))
    (hS : Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W σ)
    (hws : σ.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1)
    (hdec : (Problem18IMPKernelWitness20261001.decoded F (b * b * (a * a)) (a * a) σ).map
      Problem18EliminationWords20260929.encoding.symm = some Y)
    (hiN : σ.vars iN = a) (hiM : σ.vars iM = b * b) (hc0 : 0 < c)
    (hcw1 : a * b * c * F.e ≤ cw) (hcw3 : F.e * (b * b) ≤ cw) (hcw4 : F.e * (a * a) ≤ cw)
    (hbank : 16 * cw ≤ bankLen) (hqW : q + 1 < W)
    (hcapY : Problem18IMPIntertwinerScan20261001.blockSize (b * b * (a * a)) (a * a) + a * a ≤ Sn)
    (hworkK : F.e * Mathproof.Problem18PairLargeMidKronH20261004.kronHWords a b c ≤ workLen)
    (hcapK : Mathproof.Problem18PairLargeMidKronH20261004.kronHSlots a b c ≤ Sn)
    (hcapF : Mathproof.Problem18PairLargeFinalProgram20261004.finalSlots a b c ≤ Sn)
    (hworkF : F.e * Mathproof.Problem18PairLargeFinalProgram20261004.finalWords a b c ≤ workLen) :
    ∃ τ, Run W phaseC σ τ (phaseCCost F Sn a b c q u) ∧
      τ.out = σ.out ++ [if Mathproof.Problem18PairLargeFinalMath20261004.finalClause u F.p q
        (Problem18LargeRecoveryCriterion20261001.outerImage As Y X) Ts
        (rawGram hb0 u q X) (rawGram ha0 u q Y) then 1 else 0] ∧
      τ.inp = σ.inp := by
  have he := F.degree_pos
  have hbW := hI.glob.bank_word
  have hcwW : 15 * cw < W := by omega
  have haa1 : 1 ≤ a * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbb1 : 1 ≤ b * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcabe : F.e * (c * (a * b)) ≤ cw := by
    have : F.e * (c * (a * b)) = a * b * c * F.e := by ring
    omega
  have heCw : F.e ≤ cw := by
    have : F.e ≤ F.e * (b * b) := Nat.le_mul_of_pos_right _ hbb1
    omega
  have hqW' : q < W := by omega
  have hu1 : u.toNat ≤ 1 := by cases u <;> simp
  have hdims : a < W ∧ b < W ∧ c < W := by
    have h1 : a ≤ a * b * c * F.e := le_trans (le_trans (Nat.le_mul_of_pos_right a hb0)
      (Nat.le_mul_of_pos_right _ hc0)) (Nat.le_mul_of_pos_right _ he)
    have h2 : b ≤ a * b * c * F.e := le_trans (le_trans (Nat.le_mul_of_pos_left b ha0)
      (Nat.le_mul_of_pos_right _ hc0)) (Nat.le_mul_of_pos_right _ he)
    have h3 : c ≤ a * b * c * F.e := le_trans (Nat.le_mul_of_pos_left c (Nat.mul_pos ha0 hb0))
      (Nat.le_mul_of_pos_right _ he)
    omega
  -- (1) store Y
  obtain ⟨σ1, hr1, hG1, hY1, hbf1, hv1, ha1, hi1, ho1⟩ := storeX_run F o12 Y (n := a)
    (m := b * b) hI.glob hS hws hdec hiN hiM (hI.regions 12 (by norm_num)) (by omega) hbb1 hcapY
    (by omega) (by decide)
  have hwc : ∀ x ∈ invRegs, x ∉ wcRegs := by decide
  have hI1 := hI.transfer F hG1 (gstore_of' F hI.gstore (ha1 _ (Ne.symm bank_ne_gmem)))
    (fun x hx => hv1 x (hwc x hx)) (by rw [ha1 _ (by decide)])
  have k1 : ∀ j, (j < 12 * cw ∨ 13 * cw ≤ j) → (σ1.arrs bank).getD j 0 = (σ.arrs bank).getD j 0 :=
    fun j hj => hbf1 j (by omega)
  have hAs1 := tensorAt_keep F hAs (fun j h1 h2 => k1 j (by omega))
  have hTs1 := tensorAt_keep F hTs (fun j h1 h2 => k1 j (by omega))
  have hX1 := vals_keep F hX (fun j h1 h2 => k1 j (by omega))
  have hdx1 := vals_keep F hdx (fun j h1 h2 => k1 j (by omega))
  -- (2) kronH registers
  obtain ⟨hr2, hget2, hkeep2, harr2, hi2, ho2⟩ := assign_list_run (W := W) kronList σ1
    kronList_ok.1 kronList_ok.2.1 (by
      intro p hp
      simp only [kronList, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [evalN] <;> apply evalB_var
      · rw [hI1.rA_reg]; exact hdims.1
      · rw [hI1.rB_reg]; exact hdims.2.1
      · rw [hI1.rC_reg]; exact hdims.2.2
      · rw [hI1.u_reg]; omega
      · rw [hI1.q_reg]; exact hqW'
      · rw [show σ1.vars o6 = 6 * cw from hI1.regions 6 (by norm_num)]; omega
      · rw [show σ1.vars o12 = 12 * cw from hI1.regions 12 (by norm_num)]; omega
      · rw [show σ1.vars o2 = 2 * cw from hI1.regions 2 (by norm_num)]; omega
      · rw [show σ1.vars o13 = 13 * cw from hI1.regions 13 (by norm_num)]; omega
      · rw [show σ1.vars o14 = 14 * cw from hI1.regions 14 (by norm_num)]; omega)
  set σ2 := Mathproof.Problem18IMPAssignments20261002.applyValues kronList (evalN σ1) σ1 with hσ2
  have hI2 := hI1.transfer F
    (Glob.transfer F hI1.glob (hkeep2 _ (by decide)) (hkeep2 _ (by decide)) (hkeep2 _ (by decide))
      (fun i => by rw [harr2]) (fun arr => by rw [harr2]))
    (gstore_of' F hI1.gstore (by rw [harr2]))
    (fun x hx => hkeep2 x (kronList_ok.2.2 x hx)) (by rw [harr2])
  -- (3) kronH
  obtain ⟨σ3, hr3, hFS3, hH3, hdy3, hbf3, harr3, hvr3, hi3, ho3⟩ :=
    Mathproof.Problem18PairLargeMidKronH20261004.kronH_run F (xo := 6 * cw) (yo := 12 * cw)
      (ao := 2 * cw) (ho := 13 * cw) (dyo := 14 * cw) (u := u) (q := q) ha0 X Y As (Inv.fstate F hI2)
      ((hget2 mA (.var rA) (by simp [kronList])).trans hI1.rA_reg)
      ((hget2 mB (.var rB) (by simp [kronList])).trans hI1.rB_reg)
      ((hget2 mC (.var rC) (by simp [kronList])).trans hI1.rC_reg)
      ((hget2 mU (.var "u") (by simp [kronList])).trans (by
        rw [show evalN σ1 (.var "u") = σ1.vars "u" from rfl, hI1.u_reg]; cases u <;> rfl))
      ((hget2 mQ (.var "q") (by simp [kronList])).trans hI1.q_reg)
      ((hget2 mX (.var o6) (by simp [kronList])).trans (hI1.regions 6 (by norm_num)))
      ((hget2 mY (.var o12) (by simp [kronList])).trans (hI1.regions 12 (by norm_num)))
      ((hget2 mAo (.var o2) (by simp [kronList])).trans (hI1.regions 2 (by norm_num)))
      ((hget2 mH (.var o13) (by simp [kronList])).trans (hI1.regions 13 (by norm_num)))
      ((hget2 mDy (.var o14) (by simp [kronList])).trans (hI1.regions 14 (by norm_num)))
      (by omega) (by omega) hqW
      (by intro i hi t; rw [harr2]; exact hX1 i hi t) (by intro i hi t; rw [harr2]; exact hY1 i hi t)
      (by intro j hj; rw [harr2]; exact hAs1 j hj)
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega))
      hworkK hcapK
  have hI3 := hI2.transfer F hFS3.glob (gstore_of' F hI2.gstore (harr3 _ (by decide) (by decide)
      (by decide) (by decide))) (fun x hx => hvr3 x (kronH_keeps x hx)) (hFS3.wlen.trans hI2.wlen.symm)
  have k3 : ∀ j, (j < 13 * cw ∨ 15 * cw ≤ j) → (σ3.arrs bank).getD j 0 = (σ1.arrs bank).getD j 0 := by
    intro j hj; rw [hbf3 j (by omega) (by omega), harr2]
  have hTs3 := tensorAt_keep F hTs1 (fun j h1 h2 => k3 j (by omega))
  have hdx3 := vals_keep F hdx1 (fun j h1 h2 => k3 j (by omega))
  -- (4) final registers
  obtain ⟨hr4, hget4, hkeep4, harr4, hi4, ho4⟩ := assign_list_run (W := W) finalList σ3
    finalList_ok.1 finalList_ok.2.1 (by
      intro p hp
      simp only [finalList, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [evalN] <;> apply evalB_var
      · rw [hI3.rA_reg]; exact hdims.1
      · rw [hI3.rB_reg]; exact hdims.2.1
      · rw [hI3.rC_reg]; exact hdims.2.2
      · rw [hI3.u_reg]; omega
      · rw [hI3.q_reg]; exact hqW'
      · rw [show σ3.vars o13 = 13 * cw from hI3.regions 13 (by norm_num)]; omega
      · rw [show σ3.vars o3 = 3 * cw from hI3.regions 3 (by norm_num)]; omega
      · rw [show σ3.vars o7 = 7 * cw from hI3.regions 7 (by norm_num)]; omega
      · rw [show σ3.vars o14 = 14 * cw from hI3.regions 14 (by norm_num)]; omega)
  set σ4 := Mathproof.Problem18IMPAssignments20261002.applyValues finalList (evalN σ3) σ3 with hσ4
  have hI4 := hI3.transfer F
    (Glob.transfer F hI3.glob (hkeep4 _ (by decide)) (hkeep4 _ (by decide)) (hkeep4 _ (by decide))
      (fun i => by rw [harr4]) (fun arr => by rw [harr4]))
    (gstore_of' F hI3.gstore (by rw [harr4]))
    (fun x hx => hkeep4 x (finalList_ok.2.2 x hx)) (by rw [harr4])
  -- (5) final checks
  have hfin : Mathproof.Problem18PairLargeFinalProgram20261004.FinalInput F W Sn bankLen workLen
      u q (Problem18LargeRecoveryCriterion20261001.outerImage As Y X) Ts
      (rawGram hb0 u q X) (rawGram ha0 u q Y) (13 * cw) (3 * cw) (7 * cw) (14 * cw)
      (tflat (Problem18LargeRecoveryCriterion20261001.outerImage As Y X)) (tflat Ts) σ4 := {
    state := Inv.fstate F hI4
    ra := (hget4 fA (.var rA) (by simp [finalList])).trans hI3.rA_reg
    rb := (hget4 fB (.var rB) (by simp [finalList])).trans hI3.rB_reg
    rc := (hget4 fC (.var rC) (by simp [finalList])).trans hI3.rC_reg
    ru := (hget4 fU (.var "u") (by simp [finalList])).trans (by
      rw [show evalN σ3 (.var "u") = σ3.vars "u" from rfl, hI3.u_reg]; cases u <;> rfl)
    rq := (hget4 fQ (.var "q") (by simp [finalList])).trans hI3.q_reg
    rh := (hget4 fH (.var o13) (by simp [finalList])).trans (hI3.regions 13 (by norm_num))
    rt := (hget4 fT (.var o3) (by simp [finalList])).trans (hI3.regions 3 (by norm_num))
    rdx := (hget4 fDx (.var o7) (by simp [finalList])).trans (hI3.regions 7 (by norm_num))
    rdy := (hget4 fDy (.var o14) (by simp [finalList])).trans (hI3.regions 14 (by norm_num))
    qword := hqW'
    bankH := by
      have := (tensorAt_iff_vals F bank σ3 (13 * cw) _).mp hH3
      intro i hi t; rw [harr4]; exact this i hi t
    specH := fun k i j => tflat_apply _ k i j
    bankB := by
      have := (tensorAt_iff_vals F bank σ3 (3 * cw) _).mp hTs3
      intro i hi t; rw [harr4]; exact this i hi t
    specB := fun k i j => tflat_apply _ k i j
    bankDx := by intro i hi t; rw [harr4]; exact hdx3 i hi t
    bankDy := by intro i hi t; rw [harr4]; exact hdy3 i hi t
    fitH := by omega
    fitB := by omega
    fitDx := by omega
    fitDy := by omega
    posA := ha0
    posB := hb0
    posC := hc0
    cap := hcapF
    wcap := hworkF }
  obtain ⟨σ5, hr5, hres5, hFS5, hb5, hv5, hi5, ho5⟩ :=
    Mathproof.Problem18PairLargeFinalRun20261004.final_run F hfin
  set bit := (if Mathproof.Problem18PairLargeFinalMath20261004.finalClause u F.p q
    (Problem18LargeRecoveryCriterion20261001.outerImage As Y X) Ts
    (rawGram hb0 u q X) (rawGram ha0 u q Y) then 1 else 0) with hbit
  have hbitW : bit < W := by
    have : bit ≤ 1 := by rw [hbit]; split_ifs <;> omega
    omega
  have hw : Run W (.write (.var fRes)) σ5 { σ5 with out := σ5.out ++ [bit] } 2 := by
    have := Run.write (B := W) (σ := σ5) (e := .var fRes) (evalB_var (by rw [hres5]; exact hbitW))
    rw [hres5] at this
    simpa [Expr.size] using this
  refine ⟨{ σ5 with out := σ5.out ++ [bit] }, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq (hr4.seq (hr5.seq hw))))
    exact hall.mono (by simp only [phaseCCost]; omega)
  · show σ5.out ++ [bit] = _
    rw [ho5, ho4, ho3, ho2, ho1]
  · show σ5.inp = _
    rw [hi5, hi4, hi3, hi2, hi1]

end

end Mathproof.Problem18PairLargeAsmC20261004
end

-- Module 1582/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCodeCongruenceUniform20261002
section
/-! # Presentation-independent code and a cubic cost: uniform normalized banks

`ubankCom` (Agent 1's uniform bank builder) has the same code for any two macro packages with
the same programs, hence for every concrete package; its cost is at most
`1000 · macroBudget F · (n+m+2)^3`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCodeCongruenceUniform20261002
open Lax13Proofs.Imp
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeIMPNormalizedBanks20261001
open Mathproof.Problem18ClaudeIMPUniformBanks20261002
open Mathproof.Problem18ClaudeCodeCongruence20261001
open Mathproof.Problem18ClaudeCodeCongruenceLoaders20261002
open Mathproof.Problem18IMPConcreteEliminationBounds20261001 (macroBudget concrete_costBound)

variable {K₁ K₂ : Type} [Field K₁] [Fintype K₁] [DecidableEq K₁] [Field K₂] [Fintype K₂]
  [DecidableEq K₂] {F₁ : FieldPresentation K₁} {F₂ : FieldPresentation K₂} {r : FieldNames}

section Congr
variable {M₁ : FieldMacros F₁ r} {M₂ : FieldMacros F₂ r} (hc : CodeEq M₁ M₂)
include hc

end Congr

section Uniform
variable (F₁ : FieldPresentation K₁) (F₂ : FieldPresentation K₂)

end Uniform

section Costs
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem bankL_le (n m : ℕ) : bankL n m ≤ 7 * ((n + m + 2) * (n + m + 2)) := by
  unfold bankL bankN
  have h := Nat.mul_le_mul (show m ≤ n + m + 2 by omega) (show n + 1 + m ≤ n + m + 2 by omega)
  have h2 : n + m + 2 ≤ (n + m + 2) * (n + m + 2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A constant load at an address expression of size `≤ 20` costs at most `60 · W`. -/
theorem constCost_le (S : Expr) (hS : S.size ≤ 20) : constCost S F.e ≤ 60 * macroBudget F := by
  have he := e_succ_le F
  unfold constCost
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e, F.e = e := ⟨_, rfl⟩
  rw [hWd, hed] at he; rw [hWd, hed]
  have : (4 + (S.size + 12)) * e ≤ 36 * e := Nat.mul_le_mul_right _ (by omega)
  omega

theorem zeroStep_le : 4 + zeroStep uw F.e ≤ 21 * macroBudget F := by
  have he := e_succ_le F
  have h : zeroStep uw F.e = 2 + (4 + (1 + 12)) * F.e + 4 + (1 + 6) + 4 := by
    unfold zeroStep constCost; rfl
  rw [h]; omega

theorem bodyCost_le (n : ℕ) :
    6 + bodyCost (fieldMacros F) uw n ≤ 300 * (macroBudget F * (n + 1)) := by
  have hW := one_le_budget F
  have hcp := costPoint_le F
  have hq := constCost_le F (qExpr uw) (by simp [qExpr, plus, Expr.size])
  have hE := constCost_le F (eExpr uw) (by simp [eExpr, plus, Expr.size])
  have hd := constCost_le F (dExpr uw) (by simp [dExpr, plus, Expr.size])
  have hcopy : copyCost (fieldMacros F) (.var uw.base) (.var uw.src) n =
      2 + (4 + (30 + 1 + 2 * 1 + (fieldMacros F).costPoint)) * n + 4 := by
    unfold copyCost copyStep; rfl
  unfold bodyCost
  rw [hcopy]
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨cp, hcpd⟩ : ∃ cp, (fieldMacros F).costPoint = cp := ⟨_, rfl⟩
  rw [hWd] at hW hq hE hd; rw [hWd, hcpd] at hcp; rw [hcpd, hWd]
  have h1 : (4 + (30 + 1 + 2 * 1 + cp)) * n ≤ (38 * W) * n := Nat.mul_le_mul_right _ (by omega)
  have r1 : 300 * (W * (n + 1)) = 300 * (W * n) + 300 * W := by ring
  have r2 : (38 * W) * n = 38 * (W * n) := by ring
  rw [r1]; rw [r2] at h1
  omega

/-- **The uniform bank builder is cubic in `n + m`.** -/
theorem ubankCost_le (n m : ℕ) :
    ubankCost (fieldMacros F) uw n m ≤ 1000 * macroBudget F * (n + m + 2) ^ 3 := by
  have hW := one_le_budget F
  have hz := zeroStep_le F
  have hb := bodyCost_le F n
  have hL := bankL_le n m
  unfold ubankCost zeroCost
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z, zeroStep uw F.e = Z := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd, bodyCost (fieldMacros F) uw n = Bd := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, bankL n m = L := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, n + m + 2 = P := ⟨_, rfl⟩
  rw [hWd] at hW hz hb; rw [hZd] at hz; rw [hBd] at hb; rw [hLd, hPd] at hL
  rw [hWd, hZd, hBd, hLd, hPd]
  have hmP : m ≤ P := by omega
  have hnP : n + 1 ≤ P := by omega
  have hb' : 6 + Bd ≤ 300 * (W * P) :=
    le_trans hb (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnP))
  have T1 : (4 + Z) * (m * L) ≤ (21 * W) * (P * (7 * (P * P))) :=
    Nat.mul_le_mul hz (Nat.mul_le_mul hmP hL)
  have T2 : (6 + Bd) * (m * m) ≤ (300 * (W * P)) * (P * P) :=
    Nat.mul_le_mul hb' (Nat.mul_le_mul hmP hmP)
  have r1 : (21 * W) * (P * (7 * (P * P))) = 147 * (W * (P * (P * P))) := by ring
  have r2 : (300 * (W * P)) * (P * P) = 300 * (W * (P * (P * P))) := by ring
  have r3 : 1000 * W * P ^ 3 = 1000 * (W * (P * (P * P))) := by ring
  rw [r1] at T1; rw [r2] at T2; rw [r3]
  have hX : 1 ≤ W * (P * (P * P)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega))))
  omega

end Costs

end Mathproof.Problem18ClaudeCodeCongruenceUniform20261002
end

-- Module 1583/1686: Mathproof.Meta.Problem18PairLargeBoundCost20261004
section
/-!
# PAIR-LARGE bounds (B3, B4): explicit polynomial envelopes of the stage costs

All in one variable `N ≥ 1` dominating the relevant dimensions, `F.e`,
`F.p.size`, `q.size` and the slot count `Sn`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Mathproof.Problem18PairLargeBoundCost20261004

open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930
open Mathproof.Problem18P36LargePolyBound20261004

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-! ## B3: dense intertwiner -/

theorem interBudget_le {N n m : Nat} (hN : 1 ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (he : F.e ≤ N) (hp : F.p.size ≤ N) :
    Problem18IMPDenseIntertwiner20261002.budget F n m ≤ 10^14 * N^13 := by
  have hub := Mathproof.Problem18ClaudeCodeCongruenceUniform20261002.ubankCost_le F
    (m*(n*n)) (n*n)
  have hb : Problem18IMPDenseIntertwiner20261002.budget F n m ≤
      12 + (2 + (100 + (1000 + 3*(1000*(F.e+1)))) * (n*n*(m*(n*n))) + 100) +
        (1000 * Problem18IMPConcreteEliminationBounds20261001.macroBudget F *
            (m*(n*n) + n*n + 2)^3 +
          4000 * Problem18IMPConcreteEliminationBounds20261001.macroBudget F *
            (m*(n*n) + n*n + 2) * (n*n+1)^3) := by
    simp only [Problem18IMPDenseIntertwiner20261002.budget,
      Problem18IMPUniformKernelFromMatrix20261002.budget,
      Problem18ClaudeIMPIntertwinerEquations20261002.eqCost,
      Problem18ClaudeIMPIntertwinerEquations20261002.eqStep,
      Problem18P36LargeCostBounds20261004.costPoint_eq]
    omega
  exact hb.trans (PB.bound
    (by simp only [Problem18IMPConcreteEliminationBounds20261001.macroBudget]; pb_solve hN)
    (by decide) (by decide))

theorem interCost_le {N Sn n m : Nat} (hN : 1 ≤ N) (hS : Sn ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    (he : F.e ≤ N) (hp : F.p.size ≤ N) :
    Mathproof.Problem18PairLargeInter20261004.interCost F Sn n m ≤ 10^15 * N^13 := by
  have hB : PB N (Problem18IMPDenseIntertwiner20261002.budget F n m) (10^14) 13 :=
    ⟨hN, interBudget_le F hN hn hm he hp⟩
  unfold Mathproof.Problem18PairLargeInter20261004.interCost
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

/-! ## B4: gather, first, second, storeX -/

theorem gatherCost_le {N Sn a b c : Nat} (hN : 1 ≤ N) (hS : Sn ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hc : c ≤ N) (he : F.e ≤ N) :
    Mathproof.Problem18PairLargeGather20261004.gatherCost F Sn a b c ≤ 10^4 * N^4 := by
  have hg := Mathproof.Problem18P36BoundarySourceRun20261004.gather_cost_le
    (Problem18TensorSorting20261001.sortOrder a b c)
  have hG : PB N (Mathproof.Problem18IMPAssignments20261002.cost
      (Problem18P36RoutedAssembly20261003.gatherBindings
        (Problem18TensorSorting20261001.sortOrder a b c))) 1000 0 := ⟨hN, by simpa using hg⟩
  unfold Mathproof.Problem18PairLargeGather20261004.gatherCost
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

theorem transAddr_size_le : Mathproof.Problem18PairLargeFirst20261004.transAddr.size ≤ 100 := by
  decide

theorem firstCost_le {N Sn a b c q : Nat} (hN : 1 ≤ N) (hS : Sn ≤ N) (ha : a ≤ N)
    (hb : b ≤ N) (hc : c ≤ N) (he : F.e ≤ N) (hp : F.p.size ≤ N) (hq : q.size ≤ N) :
    Mathproof.Problem18PairLargeFirst20261004.firstCost F Sn a b c q ≤ 10^42 * N^40 := by
  have h1 : PB N (Mathproof.Problem18PairLargeGather20261004.gatherCost F Sn a b c)
      (10^4) 4 := ⟨hN, gatherCost_le F hN hS ha hb hc he⟩
  have h2 : PB N (Mathproof.Problem18P36LargeFirstPrep20261004.firstPrepCost F a b c q)
      (10^41) 40 := ⟨hN, Mathproof.Problem18P36LargeFirstPrep20261004.firstPrepCost_le F
        hN he hp hq ha hb hc⟩
  have h3 : PB N (Problem18P36LargeFirstFullExecution20261004.fullProgramCost F a b c (a*b))
      (10^40) 40 := ⟨hN, Problem18P36LargeCostBounds20261004.first_full_cost_le F
        hN he ha hb hc⟩
  have h4 : PB N Mathproof.Problem18PairLargeFirst20261004.transAddr.size 100 0 :=
    ⟨hN, by simpa using transAddr_size_le⟩
  unfold Mathproof.Problem18PairLargeFirst20261004.firstCost
  simp only [Mathproof.Problem18PairLargeFieldMap20261004.mapCost,
    Problem18P36LargeCostBounds20261004.point_cost_eq]
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

theorem secondCost_le {N Sn a b c q : Nat} (u : Bool) (hN : 1 ≤ N) (hS : Sn ≤ N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (he : F.e ≤ N) (hq : q.size ≤ N) :
    Mathproof.Problem18PairLargeSecond20261004.secondCost F Sn a b c q u ≤ 10^42 * N^40 := by
  have h1 : PB N (Mathproof.Problem18PairLargeGather20261004.gatherCost F Sn a b c)
      (10^4) 4 := ⟨hN, gatherCost_le F hN hS ha hb hc he⟩
  have hx : (Mathproof.Problem18P36LargeSecondLane20261004.adjointExp u q).size ≤ N := by
    unfold Mathproof.Problem18P36LargeSecondLane20261004.adjointExp; cases u
    · simp; omega
    · simpa using hq
  have habc : a*b*c ≤ N*N*N := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have h2 : PB N (Mathproof.Problem18P36LargeSecondLane20261004.powerCost F u q (a*b*c))
      (10^40) 40 := ⟨hN, by
        unfold Mathproof.Problem18P36LargeSecondLane20261004.powerCost
        exact Problem18P36LargeCostBounds20261004.power_map_cost_le hN he hx habc⟩
  have h3 : PB N (Problem18P36LargeSecondRuntime20261004.programCost F a b c) (10^40) 40 :=
    ⟨hN, Problem18P36LargeCostBounds20261004.second_program_cost_le F hN he ha hb hc⟩
  have h4 : PB N (Mathproof.Problem18IMPAssignments20261002.cost
      Mathproof.Problem18P36LargeSecondLane20261004.bufferBindings) 100000 0 :=
    ⟨hN, by simpa using Mathproof.Problem18P36LargeSecondLane20261004.bufferBindings_cost_le⟩
  unfold Mathproof.Problem18PairLargeSecond20261004.secondCost
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

theorem storeX_sizes :
    (Mathproof.Problem18PairLargeInter20261004.physE
        Mathproof.Problem18PairLargeInterStore20261004.bsE).size ≤ 100 ∧
      Mathproof.Problem18PairLargeInterStore20261004.nnWords.size ≤ 100 := by
  decide

theorem storeXCost_le {N n : Nat} (hN : 1 ≤ N) (hn : n ≤ N) (he : F.e ≤ N) :
    20 * (F.e * (n * n)) + 13 +
        (Mathproof.Problem18PairLargeInter20261004.physE
          Mathproof.Problem18PairLargeInterStore20261004.bsE).size + 1 +
        Mathproof.Problem18PairLargeInterStore20261004.nnWords.size ≤ 1000 * N^3 := by
  have h1 : PB N (Mathproof.Problem18PairLargeInter20261004.physE
      Mathproof.Problem18PairLargeInterStore20261004.bsE).size 100 0 :=
    ⟨hN, by simpa using storeX_sizes.1⟩
  have h2 : PB N Mathproof.Problem18PairLargeInterStore20261004.nnWords.size 100 0 :=
    ⟨hN, by simpa using storeX_sizes.2⟩
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

end Mathproof.Problem18PairLargeBoundCost20261004
end

-- Module 1584/1686: Mathproof.Meta.Problem18PairLargeMidCost20261004
section
/-!
# PAIR-LARGE-MID: polynomial cost bounds

With every dimension, the field degree `F.e`, `F.p.size`, the exponent size and the
native slot count bounded by `X ≥ 1`:

* `undoCost  ≤ 14000000 * X^7`,
* `scaleCost ≤ 41000 * X^7`,
* `kronHCost ≤ 1400000 * X^7`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairLargeMidCost20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalEval20261004 Mathproof.Problem18PairLargeFinalOp20261004
open Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeMidMath20261004 Mathproof.Problem18PairLargeMidProd20261004
open Mathproof.Problem18PairLargeMidKron20261004 Mathproof.Problem18PairLargeMidGram20261004
open Mathproof.Problem18PairLargeMidUndo20261004 Mathproof.Problem18PairLargeMidScale20261004
open Mathproof.Problem18PairLargeMidKronH20261004

macro "costsimp" : tactic => `(tactic| simp only [undoCost, scaleCost, kronHCost, gramCost, kronCost,
  opCost, mapCost, prodCost, setOpCost, Primitive.cost, Problem18IMPMatrixProductLoop20261001.cost,
  Problem18IMPAssignments20261002.cost, undoGramSetup, undoProdSetup, kronSetup2, hProdSetup,
  dyGramSetup, gramProdSetup, kronSetup, setupList, Expr.size, faOp, fbOp, faK, fbK, ph, wo, gnn, g2, g3,
  g3n, exE, dinvS, mS, tS, caE, cabE, fE, f1E, NNE, abE, cabH, yIE, xIE, sE, rE, NE, aaE, bbK, oK,
  nnE, mnE, npE, mpE, outE, workE, Nat.size_zero])

theorem pow_le7 {X : Nat} (hX : 1 ≤ X) (k : Nat) (hk : k ≤ 7) : X ^ k ≤ X ^ 7 :=
  Nat.pow_le_pow_right hX hk

theorem undoCost_le {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K) {X Sn a b c x : Nat}
    (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) (he : F.e ≤ X) (hp : F.p.size ≤ X) (hx : x.size ≤ X) (hS : Sn ≤ X) :
    undoCost F Sn a b c x ≤ 14000000 * X ^ 7 := by
  costsimp
  generalize F.e = e at he ⊢
  generalize F.p.size = ps at hp ⊢
  generalize x.size = xs at hx ⊢
  have m0 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ hX
  have m1 : e ≤ X ^ 7 := le_trans (show e ≤ X by gcongr)
    (by simpa using pow_le7 hX 1 (by norm_num))
  have m2 : e * b ≤ X ^ 7 := le_trans (show e * b ≤ X * X by gcongr)
    (Eq.trans_le (show X * X = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m3 : e * b * c * a ≤ X ^ 7 := le_trans (show e * b * c * a ≤ X * X * X * X by gcongr)
    (Eq.trans_le (show X * X * X * X = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m4 : e * b^2 ≤ X ^ 7 := le_trans (show e * b^2 ≤ X * X ^ 2 by gcongr)
    (Eq.trans_le (show X * X ^ 2 = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m5 : e * b^2 * xs ≤ X ^ 7 := le_trans (show e * b^2 * xs ≤ X * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X * X ^ 2 * X = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m6 : e * b^2 * c * a ≤ X ^ 7 := le_trans (show e * b^2 * c * a ≤ X * X ^ 2 * X * X by gcongr)
    (Eq.trans_le (show X * X ^ 2 * X * X = X ^ 5 by ring) (pow_le7 hX 5 (by norm_num)))
  have m7 : e * Sn ≤ X ^ 7 := le_trans (show e * Sn ≤ X * X by gcongr)
    (Eq.trans_le (show X * X = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m8 : e * ps ≤ X ^ 7 := le_trans (show e * ps ≤ X * X by gcongr)
    (Eq.trans_le (show X * X = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m9 : e^2 ≤ X ^ 7 := le_trans (show e^2 ≤ X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m10 : e^2 * b ≤ X ^ 7 := le_trans (show e^2 * b ≤ X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m11 : e^2 * b^2 ≤ X ^ 7 := le_trans (show e^2 * b^2 ≤ X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m12 : e^2 * b^2 * xs ≤ X ^ 7 := le_trans (show e^2 * b^2 * xs ≤ X ^ 2 * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X = X ^ 5 by ring) (pow_le7 hX 5 (by norm_num)))
  have m13 : e^2 * b^2 * c * a ≤ X ^ 7 := le_trans (show e^2 * b^2 * c * a ≤ X ^ 2 * X ^ 2 * X * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X * X = X ^ 6 by ring) (pow_le7 hX 6 (by norm_num)))
  have m14 : e^2 * ps ≤ X ^ 7 := le_trans (show e^2 * ps ≤ X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m15 : e^3 ≤ X ^ 7 := le_trans (show e^3 ≤ X ^ 3 by gcongr)
    (Eq.trans_le (show X ^ 3 = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m16 : e^3 * ps ≤ X ^ 7 := le_trans (show e^3 * ps ≤ X ^ 3 * X by gcongr)
    (Eq.trans_le (show X ^ 3 * X = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m17 : b ≤ X ^ 7 := le_trans (show b ≤ X by gcongr)
    (by simpa using pow_le7 hX 1 (by norm_num))
  have m18 : b * c * a ≤ X ^ 7 := le_trans (show b * c * a ≤ X * X * X by gcongr)
    (Eq.trans_le (show X * X * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m19 : b^2 ≤ X ^ 7 := le_trans (show b^2 ≤ X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m20 : b^2 * xs ≤ X ^ 7 := le_trans (show b^2 * xs ≤ X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m21 : b^2 * c * a ≤ X ^ 7 := le_trans (show b^2 * c * a ≤ X ^ 2 * X * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X * X = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  ring_nf
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21]

theorem scaleCost_le {K : Type} [Field K] [DecidableEq K] (F : FieldPresentation K) {X Sn a b : Nat}
    (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (he : F.e ≤ X) (hp : F.p.size ≤ X) (hS : Sn ≤ X) :
    scaleCost F Sn a b ≤ 41000 * X ^ 7 := by
  costsimp
  generalize F.e = e at he ⊢
  generalize F.p.size = ps at hp ⊢
  have m0 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ hX
  have m1 : e ≤ X ^ 7 := le_trans (show e ≤ X by gcongr)
    (by simpa using pow_le7 hX 1 (by norm_num))
  have m2 : e * b^2 * a^2 ≤ X ^ 7 := le_trans (show e * b^2 * a^2 ≤ X * X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X * X ^ 2 * X ^ 2 = X ^ 5 by ring) (pow_le7 hX 5 (by norm_num)))
  have m3 : e * Sn ≤ X ^ 7 := le_trans (show e * Sn ≤ X * X by gcongr)
    (Eq.trans_le (show X * X = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m4 : e^2 * b^2 * a^2 ≤ X ^ 7 := le_trans (show e^2 * b^2 * a^2 ≤ X ^ 2 * X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X ^ 2 = X ^ 6 by ring) (pow_le7 hX 6 (by norm_num)))
  have m5 : b^2 * a^2 ≤ X ^ 7 := le_trans (show b^2 * a^2 ≤ X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  ring_nf
  linarith [m0, m1, m2, m3, m4, m5]

theorem kronHCost_le {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K) {X Sn a b c x : Nat}
    (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) (he : F.e ≤ X) (hp : F.p.size ≤ X) (hx : x.size ≤ X) (hS : Sn ≤ X) :
    kronHCost F Sn a b c x ≤ 1400000 * X ^ 7 := by
  costsimp
  generalize F.e = e at he ⊢
  generalize F.p.size = ps at hp ⊢
  generalize x.size = xs at hx ⊢
  have m0 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ hX
  have m1 : Sn * e ≤ X ^ 7 := le_trans (show Sn * e ≤ X * X by gcongr)
    (Eq.trans_le (show X * X = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m2 : e ≤ X ^ 7 := le_trans (show e ≤ X by gcongr)
    (by simpa using pow_le7 hX 1 (by norm_num))
  have m3 : e * a ≤ X ^ 7 := le_trans (show e * a ≤ X * X by gcongr)
    (Eq.trans_le (show X * X = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m4 : e * a * b * c ≤ X ^ 7 := le_trans (show e * a * b * c ≤ X * X * X * X by gcongr)
    (Eq.trans_le (show X * X * X * X = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m5 : e * a^2 ≤ X ^ 7 := le_trans (show e * a^2 ≤ X * X ^ 2 by gcongr)
    (Eq.trans_le (show X * X ^ 2 = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m6 : e * a^2 * b^2 ≤ X ^ 7 := le_trans (show e * a^2 * b^2 ≤ X * X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X * X ^ 2 * X ^ 2 = X ^ 5 by ring) (pow_le7 hX 5 (by norm_num)))
  have m7 : e * a^2 * b^2 * c ≤ X ^ 7 := le_trans (show e * a^2 * b^2 * c ≤ X * X ^ 2 * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X * X ^ 2 * X ^ 2 * X = X ^ 6 by ring) (pow_le7 hX 6 (by norm_num)))
  have m8 : e * a^2 * xs ≤ X ^ 7 := le_trans (show e * a^2 * xs ≤ X * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X * X ^ 2 * X = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m9 : e * b^2 ≤ X ^ 7 := le_trans (show e * b^2 ≤ X * X ^ 2 by gcongr)
    (Eq.trans_le (show X * X ^ 2 = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m10 : e^2 * a ≤ X ^ 7 := le_trans (show e^2 * a ≤ X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m11 : e^2 * a^2 ≤ X ^ 7 := le_trans (show e^2 * a^2 ≤ X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m12 : e^2 * a^2 * b^2 ≤ X ^ 7 := le_trans (show e^2 * a^2 * b^2 ≤ X ^ 2 * X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X ^ 2 = X ^ 6 by ring) (pow_le7 hX 6 (by norm_num)))
  have m13 : e^2 * a^2 * b^2 * c ≤ X ^ 7 := le_trans (show e^2 * a^2 * b^2 * c ≤ X ^ 2 * X ^ 2 * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X ^ 2 * X = X ^ 7 by ring) (pow_le7 hX 7 (by norm_num)))
  have m14 : e^2 * a^2 * xs ≤ X ^ 7 := le_trans (show e^2 * a^2 * xs ≤ X ^ 2 * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X = X ^ 5 by ring) (pow_le7 hX 5 (by norm_num)))
  have m15 : a ≤ X ^ 7 := le_trans (show a ≤ X by gcongr)
    (by simpa using pow_le7 hX 1 (by norm_num))
  have m16 : a * b * c ≤ X ^ 7 := le_trans (show a * b * c ≤ X * X * X by gcongr)
    (Eq.trans_le (show X * X * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  have m17 : a^2 ≤ X ^ 7 := le_trans (show a^2 ≤ X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 = X ^ 2 by ring) (pow_le7 hX 2 (by norm_num)))
  have m18 : a^2 * b^2 ≤ X ^ 7 := le_trans (show a^2 * b^2 ≤ X ^ 2 * X ^ 2 by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 = X ^ 4 by ring) (pow_le7 hX 4 (by norm_num)))
  have m19 : a^2 * b^2 * c ≤ X ^ 7 := le_trans (show a^2 * b^2 * c ≤ X ^ 2 * X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X ^ 2 * X = X ^ 5 by ring) (pow_le7 hX 5 (by norm_num)))
  have m20 : a^2 * xs ≤ X ^ 7 := le_trans (show a^2 * xs ≤ X ^ 2 * X by gcongr)
    (Eq.trans_le (show X ^ 2 * X = X ^ 3 by ring) (pow_le7 hX 3 (by norm_num)))
  ring_nf
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20]

end Mathproof.Problem18PairLargeMidCost20261004
end

-- Module 1585/1686: Mathproof.Meta.Problem18PairLargeMidAudit20261004
section
/-! # PAIR-LARGE-MID: exponent size helper and axiom audit -/

set_option autoImplicit false

namespace Mathproof.Problem18PairLargeMidAudit20261004

open Mathproof.Problem18PairLargeMidMath20261004

/-- The Frobenius exponent `ex u q` has bit size at most `max q.size 1`. -/
theorem ex_size_le {X q : Nat} (u : Bool) (hX : 1 ≤ X) (hq : q.size ≤ X) : (ex u q).size ≤ X := by
  cases u
  · simp only [ex, Bool.false_eq_true, if_false]
    have : (1 : Nat).size = 1 := by decide
    omega
  · simpa [ex] using hq

end Mathproof.Problem18PairLargeMidAudit20261004
end

-- Module 1586/1686: Mathproof.Meta.Problem18PairLargeFinalCost20261004
section
/-!
# PAIR-LARGE-FINAL: the cost of `finalProgram` is polynomial

`finalCost_le`: with `X ≥ 1` bounding `a, b, c, F.e, F.p.size, q.size` and the native slot
count `Sn`, `finalCost F Sn a b c q ≤ 10^80 * X^80`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

namespace Mathproof.Problem18PairLargeFinalCost20261004

open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001
open Mathproof.Problem18P36LargePolyBound20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Mathproof.Problem18PairLargeFinalAug20261004 Mathproof.Problem18PairLargeFinalKernel20261004
open Mathproof.Problem18PairLargeFinalKle20261004 Mathproof.Problem18PairLargeFinalProgram20261004
open Mathproof.Problem18PairLargeFinalStepsA20261004 Mathproof.Problem18PairLargeFinalRun20261004

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem costPoint_eq :
    (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F).costPoint = 1000 * (F.e + 1) :=
  rfl

theorem finalCost_le {X Sn a b c q : Nat} (hX : 1 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (he : F.e ≤ X) (hp : F.p.size ≤ X) (hq : q.size ≤ X) (hS : Sn ≤ X) :
    finalCost F Sn a b c q ≤ 10 ^ 80 * X ^ 80 := by
  have hq2 : (q / 2).size ≤ X := le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hq
  have h1 : (1 : Nat).size ≤ X := by simpa using hX
  have h0 : (0 : Nat).size ≤ X := by simp
  simp only [finalCost, scalCost, copyCost, gramCost, augCost, kleCost, kRowCost, opCost,
    setOpCost, cmpWCost, cmpVCost, mapCost, Primitive.cost,
    Problem18IMPAssignments20261002.cost, Problem18IMPMatrixProductLoop20261001.cost,
    Problem18IMPUniformKernelFromMatrix20261002.budget,
    Problem18ClaudeIMPUniformBanks20261002.ubankCost, Problem18ClaudeIMPUniformBanks20261002.zeroCost,
    Problem18ClaudeIMPUniformBanks20261002.zeroStep, Problem18ClaudeIMPUniformBanks20261002.bodyCost,
    Problem18ClaudeIMPConst20261001.constCost, Problem18ClaudeIMPCopy20261001.copyCost,
    Problem18ClaudeIMPCopy20261001.copyStep, Problem18ClaudeIMPNormalizedBanks20261001.bankL,
    Problem18ClaudeIMPNormalizedBanks20261001.bankN,
    Problem18IMPConcreteEliminationBounds20261001.macroBudget, costPoint_eq,
    Expr.size, Cond.size, faOp, fbOp, outOp, ph, wo, cNe, nnE, iHW, iBW, iGH, iGHs, iGB, iP, iQ,
    faT, modC, outG, wsG, faG, fbG, outA, augN, nwE, kE, tE, zE, qOff, cnE, Problem18PairLargeFinalKernel20261004.LE, bsE, resE, rhsPair,
    kRegs, Problem18ClaudeIMPUniformBanks20261002.qExpr, Problem18ClaudeIMPUniformBanks20261002.eExpr,
    Problem18ClaudeIMPUniformBanks20261002.dExpr, Problem18ClaudeIMPUniformBanks20261002.baseExpr,
    Problem18ClaudeIMPUniformBanks20261002.srcExpr, Problem18ClaudeIMPAxpy20261001.plus, prodRegs]
  exact PB.bound (by pb_solve hX) (by norm_num) (by norm_num)

end Mathproof.Problem18PairLargeFinalCost20261004
end

-- Module 1587/1686: Mathproof.Meta.Problem18PairLargeTotalCost20261004
section
/-!
# PAIR-LARGE: one polynomial bound for every phase

With `X ≥ 1` bounding the header and sorted dimensions, `e`, `p.size`, `q.size`,
`b*b` and `Sn`, the four phases together cost at most `10^90 * X^80`.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Mathproof.Problem18PairLargeTotalCost20261004

open Problem18AllFormatRoot20260930
open Mathproof.Problem18PairLargeSetup20261004 Mathproof.Problem18PairLargeSort20261004
open Mathproof.Problem18PairLargeAsmA1_20261004 Mathproof.Problem18PairLargeAsmA20261004
open Mathproof.Problem18PairLargeAsmB20261004 Mathproof.Problem18PairLargeAsmC20261004

theorem up {X x c d : Nat} (hX : 1 ≤ X) (h : x ≤ c * X ^ d) (hd : d ≤ 80) : x ≤ c * X ^ 80 :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX hd))

theorem prod4 {X a b c e : Nat} (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) (he : e ≤ X) :
    a * b * c * e ≤ 1 * X ^ 4 := by
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he
  have h : X * X * X * X = 1 * X ^ 4 := by ring
  omega

theorem consts : Mathproof.Problem18IMPAssignments20261002.cost setupList ≤ 100000 ∧
    Mathproof.Problem18IMPAssignments20261002.cost inter1List ≤ 1000 ∧
    Mathproof.Problem18IMPAssignments20261002.cost undoList ≤ 1000 ∧
    Mathproof.Problem18IMPAssignments20261002.cost scaleList ≤ 1000 ∧
    Mathproof.Problem18IMPAssignments20261002.cost inter2List ≤ 1000 ∧
    Mathproof.Problem18IMPAssignments20261002.cost kronList ≤ 1000 ∧
    Mathproof.Problem18IMPAssignments20261002.cost finalList ≤ 1000 ∧
    hdrWords.size ≤ 100 ∧ Problem18P36RoutedAssembly20261003.sortedBase.size ≤ 1000 ∧
    (Mathproof.Problem18PairLargeGather20261004.tensorWords rA rB rC).size ≤ 100 := by
  decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem total_le {X Sn a0 b0 c0 a b c q : Nat} (u : Bool) (hX : 1 ≤ X)
    (ha0 : a0 ≤ X) (hb0 : b0 ≤ X) (hc0 : c0 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hbb : b * b ≤ X) (he : F.e ≤ X) (hp : F.p.size ≤ X) (hq : q.size ≤ X) (hS : Sn ≤ X)
    (hSn : snOf a0 b0 c0 ≤ X) :
    phaseA1Cost F F.e a0 b0 c0 + phaseA2Cost F Sn a b c q + phaseBCost F Sn a b c q u +
      phaseCCost F Sn a b c q u + 100 ≤ 10 ^ 90 * X ^ 80 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := consts
  have x1 : 1 ≤ X ^ 80 := Nat.one_le_pow _ _ hX
  -- phase A1
  have g0 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.gatherCost_le F hX hSn ha0 hb0 hc0 he)
    (by norm_num)
  have p0 := up hX (prod4 ha0 hb0 hc0 he) (by norm_num)
  have heX := up (c := 1) (d := 1) hX (by simpa using he) (by norm_num)
  have hA1 : phaseA1Cost F F.e a0 b0 c0 ≤ 10 ^ 8 * X ^ 80 := by
    simp only [phaseA1Cost, sortCost]
    omega
  -- phase A2
  have f1 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.firstCost_le F hX hS ha hb hc he hp hq)
    (by norm_num)
  have i1 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.interCost_le F hX hS hb hc he hp)
    (by norm_num)
  have hA2 : phaseA2Cost F Sn a b c q ≤ 10 ^ 44 * X ^ 80 := by
    simp only [phaseA2Cost]; omega
  -- phase B
  have s1 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.storeXCost_le F hX hb he)
    (by norm_num)
  have u1 := up hX (Mathproof.Problem18PairLargeMidCost20261004.undoCost_le F hX ha hb hc he hp
    (Mathproof.Problem18PairLargeMidAudit20261004.ex_size_le u hX hq) hS) (by norm_num)
  have c1 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.secondCost_le F u hX hS ha hb hc he hq)
    (by norm_num)
  have sc1 := up hX (Mathproof.Problem18PairLargeMidCost20261004.scaleCost_le F hX ha hb he hp hS)
    (by norm_num)
  have i2 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.interCost_le F hX hS ha hbb he hp)
    (by norm_num)
  have hB : phaseBCost F Sn a b c q u ≤ 10 ^ 44 * X ^ 80 := by
    simp only [phaseBCost]; omega
  -- phase C
  have s2 := up hX (Mathproof.Problem18PairLargeBoundCost20261004.storeXCost_le F hX ha he)
    (by norm_num)
  have kh := up hX (Mathproof.Problem18PairLargeMidCost20261004.kronHCost_le F hX ha hb hc he hp
    (Mathproof.Problem18PairLargeMidAudit20261004.ex_size_le u hX hq) hS) (by norm_num)
  have fc := up hX (Mathproof.Problem18PairLargeFinalCost20261004.finalCost_le F hX ha hb hc he hp hq hS)
    (le_refl _)
  have hC : phaseCCost F Sn a b c q u ≤ 10 ^ 81 * X ^ 80 := by
    simp only [phaseCCost]; omega
  omega

end Mathproof.Problem18PairLargeTotalCost20261004
end

-- Module 1588/1686: Mathproof.Meta.Problem18PairLargeBoundWords20261004
section
/-!
# PAIR-LARGE bounds (B1, B2): query-word sizes and the pair word polynomial

`queryWords_bounds`: every header quantity of a genuine P37 query record is
dominated by its bit size `n`.  `pairWordPoly = 10^9 (X+1)^10`: every
`10^40 (n+1)^40` quantity, the modulus power `(p+1)^(e+1)` and `q*q` fit the
word `2^(pairWordPoly.eval n + n + 1)`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18PairLargeBoundWords20261004

open Mathproof.Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly

/-! ## B1 -/

theorem queryWords_length {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) :
    (Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords F u q A T).length =
      8 + F.e + 2*(a*b*c*F.e) := by
  simp [Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords, header,
    Problem18TensorGatherRefinement20261002.tensorCoordinates_length]
  omega

theorem queryWords_bounds {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let words := Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords F u q A T
    let n := Lax51.BinaryWordEncoding.bitSize words
    F.e ≤ n ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ 2*(a*b*c*F.e) ≤ n ∧
      F.p.size + 1 ≤ n ∧ q.size + 1 ≤ n ∧ words.length ≤ n := by
  intro words n
  have hlen := Lax51Proofs.Encoding.length_le_bitSize words
  have hL : words.length = 8 + F.e + 2*(a*b*c*F.e) := queryWords_length F u q A T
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
    (show F.p ∈ words by
      simp [words, Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords, header])
  have hq := Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem
    (show q ∈ words by
      simp [words, Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords, header])
  rw [Nat.size_eq_bits_len] at hp hq
  rw [hL] at hlen
  refine ⟨by omega, by omega, by omega, by omega, by omega, hp, hq, ?_⟩
  rw [hL]; exact hlen

/-! ## B2 -/

/-- The pair word polynomial (the same envelope as the routed source word). -/
noncomputable def pairWordPoly : Polynomial Nat :=
  Polynomial.C 1000000000 * (Polynomial.X + 1) ^ 10

@[simp] theorem pairWordPoly_eval (n : Nat) :
    pairWordPoly.eval n = 1000000000 * (n+1)^10 := by
  simp [pairWordPoly]

theorem pairWordPoly_eval_eq (n : Nat) :
    pairWordPoly.eval n =
      Mathproof.Problem18P36RoutedAssembly20261003.sourceWordPolynomial.eval n := by
  rw [pairWordPoly_eval, Mathproof.Problem18P36RoutedAssembly20261003.sourceWordPolynomial_eval]

theorem lt_word {n x : Nat} (h : x ≤ 10^40 * (n+1)^40) :
    x < 2^(pairWordPoly.eval n + n + 1) := by
  rw [pairWordPoly_eval_eq]
  have := Mathproof.Problem18P36BoundarySourceRun20261004.poly_fits
    (Q := x) (N := n) (h.trans (Nat.mul_le_mul (by norm_num)
      (Nat.pow_le_pow_right (by omega) (by norm_num))))
  exact this.1

theorem modulus_lt_word {K : Type} [Field K] (F : FieldPresentation K) {n : Nat}
    (hp : F.p.size + 1 ≤ n) (he : F.e ≤ n) :
    (F.p+1)^(F.e+1) < 2^(pairWordPoly.eval n + n + 1) ∧
      (F.p+1)^2 < 2^(pairWordPoly.eval n + n + 1) := by
  rw [pairWordPoly_eval_eq]
  exact ⟨Mathproof.Problem18P36BoundarySourceRun20261004.prime_power_fits (by omega) he,
    Mathproof.Problem18P36BoundarySourceRun20261004.prime_power_fits (e := 1) (by omega)
      (by omega)⟩

end Mathproof.Problem18PairLargeBoundWords20261004
end

-- Module 1589/1686: Mathproof.Meta.Problem18PairLargeFlag20261004
section
/-!
# PAIR-LARGE: the intertwiner flag stays a bit

If every assignment to `x` in a command is a literal `0` or `1` and `x` is
never read from input, any terminating run keeps `x ≤ 1` once it starts so.
-/

set_option autoImplicit false

namespace Mathproof.Problem18PairLargeFlag20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning

def bitAssigns (x : String) : Com → Bool
  | .assign y e => if y = x then (match e with | .lit v => decide (v ≤ 1) | _ => false) else true
  | .read y => !(decide (y = x))
  | .seq c d => bitAssigns x c && bitAssigns x d
  | .ite _ c d => bitAssigns x c && bitAssigns x d
  | .while _ c => bitAssigns x c
  | _ => true

theorem bigStep_bit {x : String} : ∀ {c : Com} {σ τ : Env} {k : Nat}, BigStep c σ τ k →
    bitAssigns x c = true → σ.vars x ≤ 1 → τ.vars x ≤ 1 := by
  intro c σ τ k h
  induction h with
  | skip => exact fun _ h => h
  | @assign σ y e v he =>
    intro hb h1
    simp only [Env.setVar]
    by_cases hy : x = y
    · subst hy
      simp only [bitAssigns, if_true] at hb
      rw [if_pos rfl]
      cases e with
      | lit w =>
        simp only [decide_eq_true_eq] at hb
        simp [Expr.eval] at he; omega
      | _ => simp at hb
    · rw [if_neg hy]; exact h1
  | store => exact fun _ h => h
  | seq _ _ ih1 ih2 =>
    intro hb h1
    simp only [bitAssigns, Bool.and_eq_true] at hb
    exact ih2 hb.2 (ih1 hb.1 h1)
  | ite_true _ _ ih =>
    intro hb h1
    simp only [bitAssigns, Bool.and_eq_true] at hb
    exact ih hb.1 h1
  | ite_false _ _ ih =>
    intro hb h1
    simp only [bitAssigns, Bool.and_eq_true] at hb
    exact ih hb.2 h1
  | while_true _ _ _ ih1 ih2 =>
    intro hb h1
    exact ih2 hb (ih1 (by simpa [bitAssigns] using hb) h1)
  | while_false => exact fun _ h => h
  | @read σ y v rest hin =>
    intro hb h1
    simp only [bitAssigns, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    show (σ.setVar y v).vars x ≤ 1
    simp only [Env.setVar, if_neg (Ne.symm hb)]; exact h1
  | write => exact fun _ h => h

theorem run_bit {B K : Nat} {c : Com} {σ τ : Env} {x : String} (h : Run B c σ τ K)
    (hb : bitAssigns x c = true) (h1 : σ.vars x ≤ 1) : τ.vars x ≤ 1 := by
  obtain ⟨k, -, hk⟩ := h.bigStep
  exact bigStep_bit hk hb h1

end Mathproof.Problem18PairLargeFlag20261004
end

-- Module 1590/1686: Mathproof.Meta.Problem18PairLargeProgram20261004
section
/-!
# PAIR-LARGE: the dimension-uniform large pair-decision program

`pairProgram` is ONE literal `Com` (no profile, field, `q` or dimension in its
syntax).  On every P37 query routed to the large branch whose source is
accepted, it writes exactly `answerWords (pairAnswer x)`, i.e. the bit of
`equivalent u q source target`, within `pairTimePoly` steps at word bound
`pairWordPoly`.  `large` packages it as the P37 slot `PairProgram B 3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeProgram20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax51.BinaryWordEncoding
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Problem18ExecutableIntertwiner20261001
open Mathproof.Problem18PairLargeBank20261004 Mathproof.Problem18PairLargeStage20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeInterStore20261004
open Mathproof.Problem18PairLargeSetup20261004 Mathproof.Problem18PairLargeAsmInv20261004
open Mathproof.Problem18PairLargeAsmA1_20261004 Mathproof.Problem18PairLargeAsmA20261004
open Mathproof.Problem18PairLargeAsmB20261004 Mathproof.Problem18PairLargeAsmC20261004
open Mathproof.Problem18PairLargeBoundWords20261004
open Mathproof.Problem18P37DispatchBridge20261004 Mathproof.Problem18P37BranchSlots20261004
open Mathproof.Problem18RAMUniformRootRuntime20261001

noncomputable section

def pairProgram : Com :=
  .seq phaseA1 <| .seq phaseA2 <|
  .ite (.eq (.var kflag) (.lit 0))
    (.seq phaseB (.ite (.eq (.var kflag) (.lit 0)) phaseC (.write (.lit 0))))
    (.write (.lit 0))

def pairTimePoly : Polynomial Nat :=
  Polynomial.C (10 ^ 2490) * (Polynomial.X + 1) ^ 1600

theorem pairTimePoly_eval (n : Nat) : pairTimePoly.eval n = 10 ^ 2490 * (n + 1) ^ 1600 := by
  simp [pairTimePoly]

theorem phases_bit : Mathproof.Problem18PairLargeFlag20261004.bitAssigns kflag phaseA1 = true ∧
    Mathproof.Problem18PairLargeFlag20261004.bitAssigns kflag phaseA2 = true ∧
    Mathproof.Problem18PairLargeFlag20261004.bitAssigns kflag phaseB = true := by decide

theorem answerWords_bit (r : Bool) :
    Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some r) = [if r then 1 else 0] := by
  cases r <;> rfl

theorem to40 {x c k t : Nat} (ht : 1 ≤ t) (h : x ≤ c * t ^ k) (hk : k ≤ 40) (hc : c ≤ 10 ^ 40) :
    x ≤ 10 ^ 40 * t ^ 40 :=
  le_trans h (Nat.mul_le_mul hc (Nat.pow_le_pow_right ht hk))

theorem spow {s t : Nat} (k : Nat) (h : s ≤ 3 * t) : s ^ k ≤ 3 ^ k * t ^ k := by
  have := Nat.pow_le_pow_left h k; rwa [mul_pow] at this

/-- Word-size facts for the layout of a query with header sum `S1 - 1`. -/
theorem word_facts {t e s : Nat} (ht : 1 ≤ t) (hs : s ≤ 3 * t) (he : e + 1 ≤ t) :
    2 * 10 ^ 20 * s ^ 20 * (e + 1) + 1 ≤ 10 ^ 40 * t ^ 40 ∧
    e + 1 + 2 * 10 ^ 20 * s ^ 20 * e ≤ 10 ^ 40 * t ^ 40 ∧
    16 * (e * s ^ 4) ≤ 10 ^ 40 * t ^ 40 ∧
    e * (100 * s ^ 8) ≤ 10 ^ 40 * t ^ 40 ∧
    16 * (e + 1) ≤ 10 ^ 40 * t ^ 40 := by
  have A20 := spow 20 hs
  have A4 := spow 4 hs
  have A8 := spow 8 hs
  have t21 : t ≤ t ^ 21 := Nat.le_self_pow (by norm_num) t
  have e1 : e ≤ t := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply to40 ht (c := 2 * 10 ^ 20 * 3 ^ 20 + 1) (k := 21) _ (by norm_num) (by norm_num)
    calc 2 * 10 ^ 20 * s ^ 20 * (e + 1) + 1
        ≤ 2 * 10 ^ 20 * (3 ^ 20 * t ^ 20) * t + t :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ A20) he) ht
      _ ≤ 2 * 10 ^ 20 * (3 ^ 20 * t ^ 20) * t + t ^ 21 := Nat.add_le_add_left t21 _
      _ = (2 * 10 ^ 20 * 3 ^ 20 + 1) * t ^ 21 := by ring
  · apply to40 ht (c := 2 * 10 ^ 20 * 3 ^ 20 + 1) (k := 21) _ (by norm_num) (by norm_num)
    calc e + 1 + 2 * 10 ^ 20 * s ^ 20 * e
        ≤ t + 2 * 10 ^ 20 * (3 ^ 20 * t ^ 20) * t :=
          Nat.add_le_add he (Nat.mul_le_mul (Nat.mul_le_mul_left _ A20) e1)
      _ ≤ t ^ 21 + 2 * 10 ^ 20 * (3 ^ 20 * t ^ 20) * t := Nat.add_le_add_right t21 _
      _ = (2 * 10 ^ 20 * 3 ^ 20 + 1) * t ^ 21 := by ring
  · apply to40 ht (c := 16 * 3 ^ 4) (k := 5) _ (by norm_num) (by norm_num)
    calc 16 * (e * s ^ 4) ≤ 16 * (t * (3 ^ 4 * t ^ 4)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul e1 A4)
      _ = 16 * 3 ^ 4 * t ^ 5 := by ring
  · apply to40 ht (c := 100 * 3 ^ 8) (k := 9) _ (by norm_num) (by norm_num)
    calc e * (100 * s ^ 8) ≤ t * (100 * (3 ^ 8 * t ^ 8)) :=
          Nat.mul_le_mul e1 (Nat.mul_le_mul_left _ A8)
      _ = 100 * 3 ^ 8 * t ^ 9 := by ring
  · apply to40 ht (c := 16) (k := 1) _ (by norm_num) (by norm_num)
    calc 16 * (e + 1) ≤ 16 * t := Nat.mul_le_mul_left _ he
      _ = 16 * t ^ 1 := by ring

theorem cost_side {n a0 b0 c0 a b c e ps qs Sn : Nat} (ha0 : a0 ≤ n) (hb0 : b0 ≤ n) (hc0 : c0 ≤ n)
    (hsum : a + b + c = a0 + b0 + c0) (he : e ≤ n) (hp : ps + 1 ≤ n) (hq : qs + 1 ≤ n)
    (hS : Sn ≤ 1000000000000000000000000000000 * (n + 1) ^ 20) :
    let X := 10 ^ 30 * (n + 1) ^ 20
    1 ≤ X ∧ a0 ≤ X ∧ b0 ≤ X ∧ c0 ≤ X ∧ a ≤ X ∧ b ≤ X ∧ c ≤ X ∧ b * b ≤ X ∧ e ≤ X ∧
      ps ≤ X ∧ qs ≤ X ∧ Sn ≤ X := by
  intro X
  have hX : X = 1000000000000000000000000000000 * (n + 1) ^ 20 := by norm_num [X]
  have hn20 : n + 1 ≤ (n + 1) ^ 20 := Nat.le_self_pow (by norm_num) _
  have hn2 : (n + 1) ^ 2 ≤ (n + 1) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hb3 : b ≤ 3 * n := by omega
  have hbb : b * b ≤ 9 * (n + 1) ^ 2 := by
    have := Nat.mul_le_mul hb3 hb3
    have h : 3 * n * (3 * n) ≤ 9 * (n + 1) ^ 2 := by nlinarith
    omega
  rw [hX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS⟩ <;> omega

theorem sn_bound {n s : Nat} (hs : s ≤ 3 * (n + 1)) :
    200000000000000000000 * s ^ 20 ≤ 1000000000000000000000000000000 * (n + 1) ^ 20 := by
  have h := spow 20 hs
  have h3 : (3 : Nat) ^ 20 = 3486784401 := by norm_num
  rw [h3] at h
  have := Nat.mul_le_mul_left 200000000000000000000 h
  omega

/-- All capacity facts used by phases A2, B, C, from `a,b,c ≤ s` and `s ≥ 1`. -/
theorem caps {a b c e s : Nat} (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) (hs : 1 ≤ s) :
    Mathproof.Problem18PairLargeMidUndo20261004.undoWords a b c ≤ 100 * s ^ 8 ∧
    Mathproof.Problem18PairLargeMidUndo20261004.undoSlots a b c ≤ 100 * s ^ 8 ∧
    Mathproof.Problem18PairLargeMidKronH20261004.kronHWords a b c ≤ 100 * s ^ 8 ∧
    Mathproof.Problem18PairLargeMidKronH20261004.kronHSlots a b c ≤ 100 * s ^ 8 ∧
    Mathproof.Problem18PairLargeFinalProgram20261004.finalSlots a b c ≤ 10000 * s ^ 8 ∧
    Mathproof.Problem18PairLargeFinalProgram20261004.finalWords a b c ≤ 100 * s ^ 8 ∧
    2 * (b * b * (a * a)) + 1 ≤ 100 * s ^ 8 ∧ a * a ≤ s ^ 4 ∧ 1 ≤ s ^ 8 := by
  have p1 : s ≤ s ^ 8 := Nat.le_self_pow (by norm_num) _
  have p2 : s ^ 2 ≤ s ^ 8 := Nat.pow_le_pow_right hs (by norm_num)
  have p3 : s ^ 3 ≤ s ^ 8 := Nat.pow_le_pow_right hs (by norm_num)
  have p4 : s ^ 4 ≤ s ^ 8 := Nat.pow_le_pow_right hs (by norm_num)
  have p6 : s ^ 6 ≤ s ^ 8 := Nat.pow_le_pow_right hs (by norm_num)
  have q2 : ∀ x y, x ≤ s → y ≤ s → x * y ≤ s ^ 2 := fun x y hx hy => by
    have := Nat.mul_le_mul hx hy; rw [pow_two]; exact this
  have bb := q2 b b hb hb
  have aa := q2 a a ha ha
  have ab := q2 a b ha hb
  have cab : c * a * b ≤ s ^ 3 := by
    have := Nat.mul_le_mul (q2 c a hc ha) hb; rw [pow_succ]; exact this
  have cab' : c * (a * b) ≤ s ^ 3 := by rw [← Nat.mul_assoc]; exact cab
  have abab : a * b * (a * b) ≤ s ^ 4 := by
    have := Nat.mul_le_mul ab ab; rw [← pow_add] at this; exact this
  have bbaa : b * b * (a * a) ≤ s ^ 4 := by
    have := Nat.mul_le_mul bb aa; rw [← pow_add] at this; exact this
  have aa4 : a * a ≤ s ^ 4 := le_trans aa (Nat.pow_le_pow_right hs (by norm_num))
  have s1 : 1 ≤ s ^ 8 := Nat.one_le_pow _ _ hs
  have fs : a * b + c + 4 ≤ 6 * s ^ 2 := by
    have : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
    omega
  have fs3 : (a * b + c + 4) ^ 3 ≤ 216 * s ^ 6 := by
    have := Nat.pow_le_pow_left fs 3
    rw [mul_pow, ← pow_mul] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, aa4, s1⟩
  · simp only [Mathproof.Problem18PairLargeMidUndo20261004.undoWords]; omega
  · simp only [Mathproof.Problem18PairLargeMidUndo20261004.undoSlots]; omega
  · simp only [Mathproof.Problem18PairLargeMidKronH20261004.kronHWords]; omega
  · simp only [Mathproof.Problem18PairLargeMidKronH20261004.kronHSlots]; omega
  · simp only [Mathproof.Problem18PairLargeFinalProgram20261004.finalSlots]; omega
  · simp only [Mathproof.Problem18PairLargeFinalProgram20261004.finalWords]
    have : c * (a * b + 1) = c * (a * b) + c := by ring
    omega
  · omega

theorem pair_run (B : Nat) (x : Query)
    (hbr : Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 3)
    (hacc : accepted B x = true) :
    ∃ (ext : String → Nat) (σ : Env),
      Run (2 ^ (pairWordPoly.eval (bitSize (words x)) + bitSize (words x) + 1)) pairProgram
        (initEnv ext ((words x).length :: words x)) σ (pairTimePoly.eval (bitSize (words x))) ∧
      σ.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (pairAnswer x) := by
  classical
  have hsem := Mathproof.Problem18PairLargeSemantic20261004.pairAnswer_eq_sorted x hbr hacc
  have hgood := Mathproof.Problem18PairLargeSemantic20261004.accepted_rawGood x hbr hacc
  obtain ⟨fd, u, q, a0, b0, c0, hv, ha0, hb0, hc0, A, T⟩ := x
  simp only at hsem hgood hbr ⊢
  set F := fd.presentation with hF
  set wds := words ⟨fd, u, q, a0, b0, c0, hv, ha0, hb0, hc0, A, T⟩ with hwds
  have hwq : wds = queryWords F u q A T := rfl
  set n := bitSize wds with hn
  obtain ⟨hen, han, hbn, hcn, habcn, hpn, hqn, -⟩ :=
    queryWords_bounds F u q A T ha0 hb0 hc0
  rw [← hwq, ← hn] at hen han hbn hcn habcn hpn hqn
  set W := 2 ^ (pairWordPoly.eval n + n + 1) with hW
  have he := F.degree_pos
  have hS1t : S1 a0 b0 c0 ≤ 3 * (n + 1) := by simp only [S1]; omega
  obtain ⟨w1, w2, w3, w4, w5⟩ := word_facts (t := n + 1) (e := F.e) (by omega) hS1t (by omega)
  have hsetW : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) + 1 < W := lt_word w1
  have hmemW : F.e + 1 + snOf a0 b0 c0 * F.e < W := lt_word (by simp only [snOf]; exact w2)
  have hbankW : bankLenOf F.e a0 b0 c0 < W := lt_word (by
    simp only [bankLenOf, cwOf]; exact w3)
  have hworkW : workLenOf F.e a0 b0 c0 < W := lt_word (by simp only [workLenOf]; exact w4)
  have hscrW : 16 * (F.e + 1) < W := lt_word w5
  have hgW : 2 * (a0 * b0 * c0 * F.e) < W := lt_word (by
    have : n + 1 ≤ (n + 1) ^ 40 := Nat.le_self_pow (by norm_num) _
    have : (n + 1) ^ 40 ≤ 10 ^ 40 * (n + 1) ^ 40 := Nat.le_mul_of_pos_left _ (by positivity)
    omega)
  obtain ⟨hpe, hp2⟩ := modulus_lt_word F hpn hen
  have hqW : q + 1 < W := by
    have h := Mathproof.Problem18P36BoundarySourceRun20261004.prime_power_fits (p := q) (e := 1)
      (N := n) (by omega) (by omega)
    rw [← pairWordPoly_eval_eq] at h
    have : q + 1 ≤ (q + 1) ^ (1 + 1) := Nat.le_self_pow (by norm_num) _
    omega
  -- phase A1
  obtain ⟨σ1, hr1, hI1, hAs1, hTs1, hin1, hout1⟩ :=
    phaseA1_run F u q A T ha0 hb0 hc0 hsetW hmemW hbankW hscrW hgW hp2 hpe hqW hworkW
  -- sorted shape
  have hpos := shape_positive (sortOrder a0 b0 c0) ha0 hb0 hc0
  have hsrt := sorted_shape a0 b0 c0
  have hsum := Mathproof.Problem18P36LargeSourceRun20261004.shape_sum (sortOrder a0 b0 c0) a0 b0 c0
  have hprod := Mathproof.Problem18P36LargeSourceRun20261004.shape_prod (sortOrder a0 b0 c0) a0 b0 c0
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15⟩ :=
    Mathproof.Problem18PairLargeLayout20261004.layout_facts (e := F.e)
      (s := S1 a0 b0 c0) hpos.1 hsrt.1 hsrt.2 (by simp only [S1]; omega) he
  have hP4 : S1 a0 b0 c0 ^ 4 ≤ S1 a0 b0 c0 ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hP6 : S1 a0 b0 c0 ^ 6 ≤ S1 a0 b0 c0 ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hP1 : 1 ≤ S1 a0 b0 c0 ^ 20 := Nat.one_le_pow _ _ (by omega)
  have hP8 : S1 a0 b0 c0 ^ 8 ≤ S1 a0 b0 c0 ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsn : snOf a0 b0 c0 = 200000000000000000000 * S1 a0 b0 c0 ^ 20 := by
    simp only [snOf]; norm_num
  have hfr : freeOf a0 b0 c0 = 100000000000000000000 * S1 a0 b0 c0 ^ 20 := by
    simp only [freeOf]; norm_num
  have hcwd : cwOf F.e a0 b0 c0 = F.e * S1 a0 b0 c0 ^ 4 := rfl
  have hsbd : sbOf a0 b0 c0 = 5 + S1 a0 b0 c0 ^ 6 := rfl
  have htbd : tbOf a0 b0 c0 = 5 + S1 a0 b0 c0 ^ 6 + S1 a0 b0 c0 ^ 4 := rfl
  have hSnW : snOf a0 b0 c0 < W := by
    have : snOf a0 b0 c0 ≤ snOf a0 b0 c0 * F.e := Nat.le_mul_of_pos_right _ he
    omega
  have hqW' : q < W := by omega
  have hgl : (shape (sortOrder a0 b0 c0) a0 b0 c0).1 * (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1 *
      (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2 * F.e ≤ 2 * (a0 * b0 * c0 * F.e) := by
    rw [hprod]; omega
  -- phase A2
  obtain ⟨σ2, hr2, hI2, hAs2, hTs2, hV4, hV5, hS2, hws2, hdec2, hiN2, hiM2, -, hin2, hout2⟩ :=
    phaseA2_run F _ _ hI1 hAs1 hTs1 hpos.1 hsrt.1 hsrt.2 (by rw [hcwd]; exact L1)
      (by rw [hcwd]; exact L2) (le_of_eq rfl) hgl (by rw [hfr]; exact L6)
      (by rw [hfr, hsn]; omega) hSnW hqW' (by rw [hsbd]; omega) (by rw [hsbd, htbd]; omega)
      (by rw [htbd, hsn]; omega) (by rw [hsbd]; omega) (by rw [hsn]; omega)
  have hcs := cost_side (Sn := snOf a0 b0 c0) (a := (shape (sortOrder a0 b0 c0) a0 b0 c0).1)
    (b := (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1) (c := (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2)
    han hbn hcn hsum hen hpn hqn (by rw [hsn]; exact sn_bound hS1t)
  have hcostTot := Mathproof.Problem18PairLargeTotalCost20261004.total_le F
    (X := 10 ^ 30 * (n + 1) ^ 20)
    (Sn := snOf a0 b0 c0) (a0 := a0) (b0 := b0) (c0 := c0)
    (a := (shape (sortOrder a0 b0 c0) a0 b0 c0).1) (b := (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1)
    (c := (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2) (q := q) u
    hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2.1
    hcs.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.2.1
    hcs.2.2.2.2.2.2.2.2.2.2.2 hcs.2.2.2.2.2.2.2.2.2.2.2
  have htime : 10 ^ 90 * (10 ^ 30 * (n + 1) ^ 20) ^ 80 ≤ pairTimePoly.eval n := by
    rw [pairTimePoly_eval, mul_pow, ← pow_mul, ← mul_assoc, ← pow_mul, ← pow_add]
  have hTot := le_trans hcostTot htime
  have hcond : ∀ σ : Env, σ.vars kflag < W →
      (Cond.eq (.var kflag) (.lit 0)).evalB W σ = some (σ.vars kflag == 0) :=
    fun σ h => evalB_condEq (evalB_var h) (evalB_lit (by omega))
  have hW2 : 2 ≤ W := by
    have : 1 ≤ pairWordPoly.eval n + n + 1 := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ W := Nat.pow_le_pow_right (by norm_num) this
  obtain ⟨cU, cUs, cKw, cKs, cFs, cFw, cSw, caa, c1⟩ :=
    caps (a := (shape (sortOrder a0 b0 c0) a0 b0 c0).1) (b := (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1) (c := (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2) (e := F.e) (s := S1 a0 b0 c0)
      (by simp only [S1]; omega) (by simp only [S1]; omega) (by simp only [S1]; omega) (by omega)
  have hbits := phases_bit
  have hf1 : σ1.vars kflag ≤ 1 :=
    Mathproof.Problem18PairLargeFlag20261004.run_bit hr1 hbits.1 (by simp [initEnv])
  have hf2 : σ2.vars kflag ≤ 1 := Mathproof.Problem18PairLargeFlag20261004.run_bit hr2 hbits.2.1 hf1
  have hans : Mathproof.Problem18RAMAnswerCodec20261001.answerWords
      (pairAnswer ⟨fd, u, q, a0, b0, c0, hv, ha0, hb0, hc0, A, T⟩) =
      [if rawLargeCheck hpos.1 hpos.2.1 u F.p q (tensorEquiv (sortOrder a0 b0 c0) A)
        (tensorEquiv (sortOrder a0 b0 c0) T) then 1 else 0] := by
    rw [hsem, answerWords_bit]
    congr 2
  rw [hans, Mathproof.Problem18PairLargeFinalMath20261004.rawLargeCheck_eq_final]
  have hcwd' : ∀ k, F.e * k ≤ F.e * S1 a0 b0 c0 ^ 4 → F.e * k ≤ cwOf F.e a0 b0 c0 :=
    fun k h => by rw [hcwd]; exact h
  rcases h1 : intertwiner (rawFirst u q (tensorEquiv (sortOrder a0 b0 c0) A))
      (rawFirst u q (tensorEquiv (sortOrder a0 b0 c0) T)) with _ | X
  · -- first intertwiner fails
    rw [h1] at hdec2
    have hfl : σ2.vars kflag ≠ 0 :=
      (decoded_none_iff F).mp (Option.map_eq_none_iff.mp hdec2)
    have hf : σ2.vars kflag = 1 := by omega
    have hc : (Cond.eq (.var kflag) (.lit 0)).evalB W σ2 = some false := by
      rw [hcond σ2 (by omega), hf]; rfl
    refine ⟨extOf F.e a0 b0 c0, { σ2 with out := σ2.out ++ [0] }, ?_, ?_⟩
    · have hw : Run W (.write (.lit 0)) σ2 { σ2 with out := σ2.out ++ [0] } 2 :=
        Run.write (evalB_lit (by omega))
      have hall := hr1.seq (hr2.seq (Run.ite_false (c := .seq phaseB (.ite (.eq (.var kflag) (.lit 0)) phaseC (.write (.lit 0)))) hc hw))
      apply hall.mono
      have := hTot
      simp only [Cond.size, Expr.size] at this ⊢
      omega
    · show σ2.out ++ [0] = _
      rw [hout2, hout1]; rfl
  · -- first intertwiner succeeds
    rw [h1] at hdec2
    obtain ⟨hf0, -⟩ := decoded_values F hdec2
    have hc : (Cond.eq (.var kflag) (.lit 0)).evalB W σ2 = some true := by
      rw [hcond σ2 (by omega), hf0]; rfl
    obtain ⟨hgram, hd⟩ := Mathproof.Problem18PairLargeSemantic20261004.first_gram hpos.2.1 u q hv
      _ _ hgood X h1
    obtain ⟨σ3, hr3, hI3, hAs3, hTs3, hX3, hdx3, hS3, hws3, hdec3, hiN3, hiM3, hin3, hout3⟩ :=
      phaseB_run F _ _ X hI2 hAs2 hTs2 hS2 hws2 hdec2 hiN2 hiM2 hpos.1 hsrt.1 hsrt.2 hpos.2.1
        hgram hd (by rw [hcwd]; exact L1) (hcwd' _ L3) (hcwd' _ L4) (le_of_eq rfl) hgl
        (by rw [hsn]; have h := L6; rw [show (10:ℕ) ^ 20 = 100000000000000000000 by norm_num] at h; omega) hSnW hqW (by rw [hsn]; omega)
        (by simp only [workLenOf]; exact Nat.mul_le_mul_left _ cU) (by rw [hsn]; omega)
        (by simp only [workLenOf]; exact Nat.mul_le_mul_left _ cSw) (by rw [hsn]; omega)
        (by rw [hsbd]; omega) (by rw [hsbd, htbd]; omega) (by rw [htbd, hsn]; omega)
        (by rw [hsbd]; omega) (by rw [hsn]; omega)
    have hf3 : σ3.vars kflag ≤ 1 :=
      Mathproof.Problem18PairLargeFlag20261004.run_bit hr3 hbits.2.2 (by omega)
    simp only
    rcases Option.eq_none_or_eq_some (intertwiner (rawSecondIndexed u q (tensorEquiv (sortOrder a0 b0 c0) A))
        (fun t => rawGram hpos.2.1 u q X • rawSecondIndexed u q
          (Problem18TwoIntertwinerRecovery20261001.undoFirst
            (tensorEquiv (sortOrder a0 b0 c0) T) X) t)) with h2 | ⟨Y, h2⟩
    · rw [h2] at hdec3
      simp only [h2]
      have hfl : σ3.vars kflag ≠ 0 :=
        (decoded_none_iff F).mp (Option.map_eq_none_iff.mp hdec3)
      have hf : σ3.vars kflag = 1 := by omega
      have hc3 : (Cond.eq (.var kflag) (.lit 0)).evalB W σ3 = some false := by
        rw [hcond σ3 (by omega), hf]; rfl
      refine ⟨extOf F.e a0 b0 c0, { σ3 with out := σ3.out ++ [0] }, ?_, ?_⟩
      · have hw : Run W (.write (.lit 0)) σ3 { σ3 with out := σ3.out ++ [0] } 2 :=
          Run.write (evalB_lit (by omega))
        have hall := hr1.seq (hr2.seq (Run.ite_true (d := .write (.lit 0)) hc (hr3.seq (Run.ite_false (c := phaseC) hc3 hw))))
        apply hall.mono
        have := hTot
        simp only [Cond.size, Expr.size] at this ⊢
        omega
      · show σ3.out ++ [0] = _
        rw [hout3, hout2, hout1]; rfl
    · rw [h2] at hdec3
      simp only [h2]
      obtain ⟨hf30, -⟩ := decoded_values F hdec3
      have hc3 : (Cond.eq (.var kflag) (.lit 0)).evalB W σ3 = some true := by
        rw [hcond σ3 (by omega), hf30]; rfl
      obtain ⟨σ4, hr4, hout4, hin4⟩ := phaseC_run F _ _ X Y hpos.1 hpos.2.1 hI3 hAs3 hTs3 hX3 hdx3
        hS3 hws3 hdec3 hiN3 hiM3 hpos.2.2 (by rw [hcwd]; exact L1) (hcwd' _ L4)
        (hcwd' _ (Nat.mul_le_mul_left _ caa)) (le_of_eq rfl) hqW (by rw [hsn]; omega)
        (by simp only [workLenOf]; exact Nat.mul_le_mul_left _ cKw) (by rw [hsn]; omega)
        (by rw [hsn]; omega) (by simp only [workLenOf]; exact Nat.mul_le_mul_left _ cFw)
      refine ⟨extOf F.e a0 b0 c0, σ4, ?_, ?_⟩
      · have hall := hr1.seq (hr2.seq (Run.ite_true (d := .write (.lit 0)) hc (hr3.seq (Run.ite_true (d := .write (.lit 0)) hc3 hr4))))
        apply hall.mono
        have := hTot
        simp only [Cond.size, Expr.size] at this ⊢
        omega
      · rw [hout4, hout3, hout2, hout1]; rfl

/-- The P37 large-branch slot: one literal program for every cutoff. -/
def large : ∀ B : Nat, 8 ≤ B → PairProgram B 3 := fun B _ =>
  { program := pairProgram
    wordPolynomial := pairWordPoly
    timePolynomial := pairTimePoly
    run := fun x hb ha => pair_run B x hb ha }

end

end Mathproof.Problem18PairLargeProgram20261004
end

-- Module 1591/1686: Mathproof.Meta.Problem18RootFromBoundary20261004
section
/-! The frozen root from the boundary pair program alone (large slot closed). -/

set_option autoImplicit false

namespace Mathproof.Problem18RootFromBoundary20261004

theorem root_of_boundary
    (boundary : ∀ B : Nat, 8 ≤ B → Mathproof.Problem18P37BranchSlots20261004.PairProgram B 2) :
    Mathproof.Problem18AllFormatRoot20260930.AllFormatRoot :=
  root_of_branchPrograms ⟨boundary, Mathproof.Problem18PairLargeProgram20261004.large⟩

end Mathproof.Problem18RootFromBoundary20261004
end

-- Module 1629/1686: Mathproof.Meta.Problem18PairBoundaryAsmSetup20261004
section
/-!
# Boundary pair assembly: the setup program

From the fresh environment of a P37 query, the P34 loader reads the header,
the modulus and both payloads; the target coordinates are copied into
`targetBank`; the P36 gather configuration installs the sorted gather
registers. Definitions and loader facts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryAsmSetup20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Problem18TensorGatherRefinement20261002
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18P36BoundarySourceRun20261004
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight workBank tensorBank externalState bankSwap)
open Mathproof.Problem18RAMUniformRootRuntime20261001

noncomputable section

abbrev totalReg : String := Problem18IMPTensorGather20261002.total

def abceExpr : Expr :=
  .mul (.mul (.mul (.var "a") (.var "b")) (.var "c")) (.var canonical.e)

def copyT : Com := copyBlock tensorBank targetBank (.var totalReg) (.var totalReg) (.lit 0)

def loader : Com := Problem18P34Input20261002Payload.program

def setupProgram : Com :=
  .seq loader <|
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (.assign totalReg abceExpr) <|
  .seq copyT configureBoundaryInput

/-- Per-query allocation: exact native bank, exact keep bank, exact payload
buffer, every other array the common capacity. -/
def extOf (m k t cap : Nat) : String → Nat := fun x =>
  if x = canonical.mem then m else if x = keepBank then k
  else if x = tensorBank then t else cap

theorem extOf_mem (m k t cap : Nat) : extOf m k t cap canonical.mem = m := by
  simp [extOf]
theorem extOf_keep (m k t cap : Nat) : extOf m k t cap keepBank = k := by
  simp [extOf, keepBank, canonical]
theorem extOf_tensor (m k t cap : Nat) : extOf m k t cap tensorBank = t := by
  simp [extOf, keepBank, canonical, tensorBank, Problem18IMPTensorGather20261002.memory]
theorem extOf_other (m k t cap : Nat) (x : String) (h1 : x ≠ canonical.mem)
    (h2 : x ≠ keepBank) (h3 : x ≠ tensorBank) : extOf m k t cap x = cap := by
  simp [extOf, h1, h2, h3]

/-- The query allocation. -/
def extQ (e a b c cap : Nat) : String → Nat :=
  extOf (memLen (boundaryWidth a b c) e) (a*b*c*e) (2*(a*b*c*e)) cap

def setupCost (e a b c : Nat) : Nat :=
  100*(e+2*(a*b*c*e)+1) + 2 + (1+abceExpr.size) +
    (20*(a*b*c*e)+9+3) +
    ((Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c))+12)+4)

theorem setupCost_le (e a b c : Nat) : setupCost e a b c ≤ 200*(e+2*(a*b*c*e)+1) + 1100 := by
  have := gather_cost_le (sortOrder a b c)
  simp only [setupCost, abceExpr, Expr.size, Expr.mul]
  omega

section loader
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem loader_other (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K)
    (ext : String → Nat) (x : String) (h1 : x ≠ canonical.mem) (h2 : x ≠ tensorBank) :
    (Problem18P34Input20261002Payload.result F u q A T ext).arrs x = List.replicate (ext x) 0 := by
  rw [Problem18P34Input20261002Payload.result, readState_arrs,
    if_neg (by simpa [Problem18IMPRoutedPayloadLoader20261002.loadNames] using h2)]
  simp only [Problem18P34Input20261002Payload.prepared, Problem18P34Input20261002Payload.modLoaded,
    Env.setVar]
  rw [readState_arrs, if_neg (by simpa [Problem18P34Input20261002Payload.modIO] using h1)]
  simp [Problem18P34Input20261002Payload.modPrepared, Env.setVar,
    Problem18P34Input20261002Header.after, readEnv_arrs, initEnv]

theorem result_hdr [Fintype K] (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K)
    (ext : String → Nat) :
    (Problem18P34Input20261002Payload.result F u q A T ext).vars "a" = a ∧
    (Problem18P34Input20261002Payload.result F u q A T ext).vars "b" = b ∧
    (Problem18P34Input20261002Payload.result F u q A T ext).vars "c" = c := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (rw [Problem18P34Input20261002Ready.scalar F u q A T ext _ (by decide)]) <;>
  simp [Problem18P34Input20261002Payload.modPrepared, Problem18P34Input20261002Header.after,
    Problem18RootRetainedValidatorIMP20261001.readEnv, Problem18P34Input20261002Header.headerNames,
    queryWords, header, List.append_assoc] <;>
  intro h <;> exact absurd h (by decide)

theorem coords_append_lt {a b c : Nat} (A T : RectTensor a b c K) (j : Nat) :
    (tensorCoordinates F A ++ tensorCoordinates F T).getD j 0 < F.p := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (tensorCoordinates F A ++ tensorCoordinates F T)[j]? with
  | none => simpa using F.prime.pos
  | some v =>
    have hv := List.mem_of_getElem? h
    rcases List.mem_append.mp hv with hv | hv <;>
    · simp only [tensorCoordinates, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hv
      obtain ⟨k, i, j, t, rfl⟩ := hv
      simpa using (F.coordinate _ t).isLt

theorem append_getD_right {a b c : Nat} (A T : RectTensor a b c K) (k : Nat) :
    (tensorCoordinates F A ++ tensorCoordinates F T).getD (a*b*c*F.e + k) 0 =
      (tensorCoordinates F T).getD k 0 := by
  have hl : (tensorCoordinates F A).length = a*b*c*F.e :=
    Problem18TensorGatherRefinement20261002.tensorCoordinates_length F A
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← hl,
    List.getElem?_append_right (by omega)]
  congr 2
  omega

end loader

end

end Mathproof.Problem18PairBoundaryAsmSetup20261004
end

-- Module 1630/1686: Mathproof.Meta.Problem18PairBoundaryAsmInput20261004
section
/-!
# Boundary pair assembly: `BoundaryInput` and `PairInput` from state facts

Pure layout lemmas: a state with the registers and banks produced by the
setup program, at the routed word size of bit size `N`, satisfies the P36
`BoundaryInput` and PAIR-BOUNDARY's `PairInput`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryAsmInput20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Problem18TensorGatherRefinement20261002 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18P36BoundarySourceRun20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight workBank tensorBank externalState bankSwap)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem bi_of_facts (u : Bool) (q : Nat) {a b c N : Nat} (A : RectTensor a b c K) (σ : Env)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1)
    (heN : F.e ≤ N) (haN : a ≤ N) (hbN : b ≤ N) (hcN : c ≤ N) (habceN : 2*(a*b*c*F.e) ≤ N)
    (hpN : F.p.size + 1 ≤ N) (hqN : q.size + 1 ≤ N)
    (hE : σ.vars canonical.e = F.e) (hP : σ.vars canonical.p = F.p)
    (hU : σ.vars "u" = u.toNat) (hQ : σ.vars "q" = q)
    (hMod : σ.vars canonical.modBase = 0) (hExp : σ.vars canonical.exp = 0)
    (hTot : σ.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e)
    (hWs : σ.vars Problem18IMPBoundaryPhaseState20261002.workspaceName = F.e+1)
    (hLoadedS : (parameters 0 (sortOrder a b c) a b c F.e).loaded σ)
    (hDimCS : σ.vars Problem18P36LargeCovariantController20261003.dimC = boundaryHeight a b c)
    (hMemLen : (σ.arrs canonical.mem).length = F.e+1+
      Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)*F.e)
    (hMemCoef : ∀ j < (σ.arrs canonical.mem).length, (σ.arrs canonical.mem).getD j 0 < F.p)
    (hModVal : ∀ i : Fin F.e, (σ.arrs canonical.mem).getD (0+i.val) 0 = (F.modulus i).val)
    (hScrArr : σ.arrs canonical.scratch = List.replicate (2^(sourceWordPolynomial.eval N+N)) 0)
    (hWorkArr : σ.arrs workBank = List.replicate (2^(sourceWordPolynomial.eval N+N)) 0)
    (hTenLen : (σ.arrs tensorBank).length = 2*(a*b*c*F.e))
    (hTenCoef : ∀ x < (σ.arrs tensorBank).length, (σ.arrs tensorBank).getD x 0 < F.p)
    (hTensorVal : ∀ x < a*b*c*F.e, (σ.arrs tensorBank).getD x 0 =
      (tensorCoordinates F A).getD x 0) :
    BoundaryInput F (2^(sourceWordPolynomial.eval N+N+1)) a b c u q A σ := by
  have hepos := F.degree_pos
  set W := 2^(sourceWordPolynomial.eval N+N+1) with hW
  set cap := 2^(sourceWordPolynomial.eval N+N) with hcap
  have fits : ∀ Q, Q ≤ 10^60*(N+1)^60 → Q < W ∧ Q < cap :=
    fun Q hQ => poly_fits hQ
  obtain ⟨s1,s2,s3⟩ := shape_le (sortOrder a b c) a b c N haN hbN hcN
  obtain ⟨p1,p2,p3⟩ := shape_pos (sortOrder a b c) ha hb hc
  have hprod := shape_prod (sortOrder a b c) a b c
  have hX1 : 1 ≤ N+1 := by omega
  have xn : boundaryWidth a b c ≤ N+1 := by unfold boundaryWidth; omega
  have xh : boundaryHeight a b c ≤ N+1 := by unfold boundaryHeight; omega
  have xe : F.e ≤ N+1 := by omega
  have xa : a ≤ N+1 := by omega
  have xb : b ≤ N+1 := by omega
  have xc : c ≤ N+1 := by omega
  have nN : boundaryWidth a b c ≤ N := by unfold boundaryWidth; omega
  have hpow := prime_power_fits (p:=F.p) (e:=F.e) (N:=N) (by omega) heN
  have hp2 : 2 ≤ F.p := F.prime.two_le
  have harith : (F.p+1)^2 < W := by
    have : (F.p+1)^2 ≤ (F.p+1)^(F.e+1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcapW : cap < W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpPos : 0 < F.p := by omega
  have hCols : σ.vars Problem18IMPTensorGather20261002.cols = boundaryWidth a b c := by
    have := hLoadedS.2.2.2.1
    simpa [Problem18TensorGatherRefinement20261002.parameters,boundaryWidth] using this
  have hTB : ∀ t, t ≠ canonical.mem → t ≠ workBank →
      (externalState σ).arrs t = σ.arrs t := by
    intro t h1 h2
    show σ.arrs (bankSwap.symm t) = σ.arrs t
    rw [Mathproof.Problem18P36BoundaryRoutedController20261003.bankSwap,Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hTBm := hTB tensorBank (by decide) (by decide)
  have hZeroW : 0 < W := by omega
  exact {
    a_pos := ha
    b_pos := hb
    c_pos := hc
    first := hfirst
    width_pos := by unfold boundaryWidth; exact p2
    height_pos := by unfold boundaryHeight; exact p3
    cells_eq := by
      unfold boundaryHeight boundaryWidth
      rw [← hprod,hfirst]
      ring
    nativeValid := {
      degree := hE
      prime := hP
      arithmetic_word := harith
      inverse_word := hpow
      memory_word := by rw [hMemLen]; exact (fits _ (by polyfit)).1
      scratch_word := by rw [hScrArr,List.length_replicate]; exact hcapW
      scratch_fit := by rw [hScrArr,List.length_replicate]; exact (fits _ (by polyfit)).2.le
      modulus_fit := by rw [hMod,hMemLen]; omega
      modulus_value := by
        intro i
        simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff]
        rw [hMod]
        exact hModVal i
      coefficients := hMemCoef }
    nativeSlots := {
      base := {
        names := canonical_valid
        degree := hE
        prime := hP
        arithmetic_word := harith
        inverse_word := hpow
        memory_word := by rw [hMemLen]; exact (fits _ (by polyfit)).1
        scratch_word := by rw [hScrArr,List.length_replicate]; exact hcapW
        scratch_fit := by rw [hScrArr,List.length_replicate]; exact (fits _ (by polyfit)).2.le
        modulus_fit := by rw [hMod,hMemLen]; omega
        modulus_value := by intro i; rw [hMod]; exact hModVal i
        exp_word := by rw [hExp]; exact hZeroW
        priv := by decide }
      ws_reg := by decide
      fit := by rw [hWs,hMemLen]
      modulus_apart := Or.inl (by rw [hMod,hWs]; omega)
      canon := by
        intro s hs i
        unfold Problem18IMPFieldPresentation20261001.slice
        apply hMemCoef
        rw [hMemLen,hWs]
        have hi := i.isLt
        have : (s+1)*F.e ≤ Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)*F.e :=
          Nat.mul_le_mul_right _ hs
        nlinarith
      slots_word := (fits _ (by polyfit)).1 }
    workspace_eq := hWs
    modBase_zero := hMod
    native_length := hMemLen
    unitary_reg := hU
    q_reg := hQ
    exponent_word := by rw [hExp]; exact hZeroW
    q_word := by
      have h1 : q < 2^q.size := Nat.lt_size_self q
      have h2 : 2^q.size ≤ 2^N := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2^N ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    cols_eq := hCols
    dimC_eq := hDimCS
    total_eq := hTot
    gather_loaded := hLoadedS
    gather_bounded := Problem18TensorGatherRefinement20261002.parameters_bounded _ ha hb hc hepos
      (by have := (fits (a*b*c*F.e) (by polyfit)).1; omega)
    tensor_fit := by rw [hTBm,hTenLen]; omega
    tensor_word := by rw [hTBm,hTenLen]; exact (fits _ (by polyfit)).1
    tensor_coefficients := by rw [hTBm]; exact hTenCoef
    tensor_value := by rw [hTBm]; exact hTensorVal
    work_word := by rw [hWorkArr,List.length_replicate]; exact hcapW
    work_fit := by rw [hWorkArr,List.length_replicate]; exact (fits _ (by polyfit)).2.le
    work_coefficients := by
      intro j hj
      rw [hWorkArr] at hj ⊢
      simp [hpPos]
    degree_word := (fits _ (by polyfit)).1
    height_word := (fits _ (by polyfit)).1
    width_word := (fits _ (by polyfit)).1
    height_width_word := (fits _ (by polyfit)).1
    rectangular_word := (fits _ (by polyfit)).1
    plain_word := (fits _ (by polyfit)).1
    powered_word := (fits _ (by polyfit)).1
    gathered_word := (fits _ (by polyfit)).1
    square_word := (fits _ (by polyfit)).1
    square_cells_word := (fits _ (by polyfit)).1
    gram_word := (fits _ (by polyfit)).1
    scratch_word := (fits _ (by polyfit)).1
    source_segment_word := (fits _ (by polyfit)).1
    native_segment_word := (fits _ (by polyfit)).1
    native_base_majorant := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
    boundary_words := {
      initial := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
      basis := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
      annihilator := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
      seed := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
      newFactor := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
      action := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
      product := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel) }
    terminal_word := majorant_fits _ nN heN (by decide +kernel) (by decide +kernel) }

/-- Word facts for the pair banks at bit size `N`. -/
theorem pair_words {N n e : Nat} (hn : n ≤ N) (he : e ≤ N) :
    2*memLen n e ≤ 2^(sourceWordPolynomial.eval N+N) ∧
    majorant memLenSize n e + 2*memLen n e < 2^(sourceWordPolynomial.eval N+N+1) := by
  have hX1 : 1 ≤ N+1 := by omega
  have xn : n ≤ N+1 := by omega
  have xe : e ≤ N+1 := by omega
  have hmaj : majorant memLenSize n e ≤ 10^30*(N+1)^30 := by
    have h := majorant_le memLenSize (n:=n) (e:=e) (X:=N+1) hX1 (by omega) (by omega)
    exact h.trans (Nat.mul_le_mul
      (show majorant memLenSize 0 0 ≤ 10^30 by decide +kernel)
      (Nat.pow_le_pow_right hX1 (show sdeg memLenSize ≤ 30 by decide +kernel)))
  have hml : 2*memLen n e ≤ 10^30*(N+1)^30 := by
    unfold memLen; polyfit
  have h3060 : 10^30*(N+1)^30 + 10^30*(N+1)^30 ≤ 10^60*(N+1)^60 := by
    have : (N+1)^30 ≤ (N+1)^60 := Nat.pow_le_pow_right hX1 (by norm_num)
    have h2 : 2*10^30 ≤ (10:Nat)^60 := by norm_num
    nlinarith
  exact ⟨(poly_fits (le_trans hml (le_trans (Nat.le_add_right _ _) h3060))).2.le,
    (poly_fits (le_trans (Nat.add_le_add hmaj hml) h3060)).1⟩

theorem pi_of_facts (u : Bool) (q : Nat) {a b c N : Nat} (A T : RectTensor a b c K) (σ : Env)
    (hbi : BoundaryInput F (2^(sourceWordPolynomial.eval N+N+1)) a b c u q A σ)
    (hnN : boundaryWidth a b c ≤ N) (heN : F.e ≤ N) (habceN : a*b*c*F.e ≤ N)
    (hTgtLen : (σ.arrs targetBank).length = 2^(sourceWordPolynomial.eval N+N))
    (hTgtVal : ∀ x < a*b*c*F.e, (σ.arrs targetBank).getD x 0 = (tensorCoordinates F T).getD x 0)
    (hTgtCoef : ∀ x, (σ.arrs targetBank).getD x 0 < F.p)
    (hKeepArr : σ.arrs keepBank = List.replicate (a*b*c*F.e) 0)
    (hPair : (σ.arrs pairBank).length = 2^(sourceWordPolynomial.eval N+N)) :
    PairInput F (2^(sourceWordPolynomial.eval N+N+1)) a b c u q A T σ := by
  obtain ⟨hw1, hw2⟩ := pair_words (N:=N) hnN heN
  have hab : a*b*c*F.e < 2^(sourceWordPolynomial.eval N+N) := by
    have : N < 2^N := Nat.lt_two_pow_self
    have : 2^N ≤ 2^(sourceWordPolynomial.eval N+N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact {
    src := hbi
    target_fit := by rw [hTgtLen]; omega
    target_value := hTgtVal
    target_canonical := fun x _ => hTgtCoef x
    keep_fit := by rw [hKeepArr, List.length_replicate]
    keep_len := by rw [hKeepArr, List.length_replicate]
    pair_fit := by rw [hPair]; exact hw1
    len_word := hw2 }

end Mathproof.Problem18PairBoundaryAsmInput20261004
end

-- Module 1631/1686: Mathproof.Meta.Problem18PairBoundaryAsmSetupRun20261004
section
/-!
# Boundary pair assembly: the setup run

`setup_run`: from the fresh environment of a P37 query, `setupProgram`
reaches a state satisfying PAIR-BOUNDARY's `PairInput` at the routed word
size, with empty tapes and every other array zero-filled at the common
capacity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryAsmSetupRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Problem18TensorGatherRefinement20261002
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18P36BoundarySourceRun20261004
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18PairBoundaryAsmSetup20261004
open Mathproof.Problem18PairBoundaryAsmInput20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight workBank tensorBank externalState bankSwap)
open Mathproof.Problem18RAMUniformRootRuntime20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem setup_run (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1) :
    ∃ σ, Run (2^(sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T)) +
          Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T) + 1))
        setupProgram
        (initEnv (extQ F.e a b c (2^(sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T)) +
          Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T))))
          ((queryWords F u q A T).length :: queryWords F u q A T)) σ (setupCost F.e a b c) ∧
      PairInput F (2^(sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T)) +
          Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T) + 1)) a b c u q A T σ ∧
      σ.inp = [] ∧ σ.out = [] ∧
      (∀ x, x ≠ canonical.mem → x ≠ keepBank → x ≠ tensorBank → x ≠ targetBank →
        σ.arrs x = List.replicate (2^(sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T)) +
          Lax51.BinaryWordEncoding.bitSize (queryWords F u q A T))) 0) := by
  obtain ⟨heN, haN, hbN, hcN, habceN, hpN, hqN, -⟩ :=
    Mathproof.Problem18PairLargeBoundWords20261004.queryWords_bounds F u q A T ha hb hc
  generalize hwords : queryWords F u q A T = words at *
  generalize hNdef : Lax51.BinaryWordEncoding.bitSize words = N at *
  have hepos := F.degree_pos
  set W := 2^(sourceWordPolynomial.eval N+N+1) with hW
  set cap := 2^(sourceWordPolynomial.eval N+N) with hcap
  have fits : ∀ Q, Q ≤ 10^60*(N+1)^60 → Q < W ∧ Q < cap :=
    fun Q hQ => poly_fits hQ
  obtain ⟨s1,s2,s3⟩ := shape_le (sortOrder a b c) a b c N haN hbN hcN
  have hX1 : 1 ≤ N+1 := by omega
  have hNN : N ≤ N+1 := by omega
  have xn : boundaryWidth a b c ≤ N+1 := by unfold boundaryWidth; omega
  have xe : F.e ≤ N+1 := by omega
  have xa : a ≤ N+1 := by omega
  have xb : b ≤ N+1 := by omega
  have xc : c ≤ N+1 := by omega
  have nN : boundaryWidth a b c ≤ N := by unfold boundaryWidth; omega
  have hpow := prime_power_fits (p:=F.p) (e:=F.e) (N:=N) (by omega) heN
  have hp2 : 2 ≤ F.p := F.prime.two_le
  have hpW : F.p < W := by
    have : F.p+1 ≤ (F.p+1)^(F.e+1) := Nat.le_self_pow (by omega) _
    omega
  have hNW : N+1 < W := (fits (N+1) (by
    calc N+1 = 1*(N+1)^1 := by ring
      _ ≤ 10^60*(N+1)^60 := Nat.mul_le_mul (by norm_num)
          (Nat.pow_le_pow_right (by omega) (by norm_num)))).1
  have hmemW : memLen (boundaryWidth a b c) F.e < W := by
    unfold memLen; exact (fits _ (by polyfit)).1
  set ext := extQ F.e a b c cap with hext
  have eMem : ext canonical.mem = memLen (boundaryWidth a b c) F.e := extOf_mem _ _ _ _
  have eKeep : ext keepBank = a*b*c*F.e := extOf_keep _ _ _ _
  have eTen : ext tensorBank = 2*(a*b*c*F.e) := extOf_tensor _ _ _ _
  have eOther : ∀ x, x ≠ canonical.mem → x ≠ keepBank → x ≠ tensorBank → ext x = cap :=
    fun x h1 h2 h3 => extOf_other _ _ _ _ x h1 h2 h3
  -- loader
  have hrun0 := Problem18P34Input20261002Payload.run F u q A T ext ha hb hc (B:=W) (by omega) hpW
    (by omega) (by rw [eMem]; unfold memLen; omega) (by rw [eMem]; exact hmemW)
    (by rw [show Problem18IMPTensorGather20261002.memory = tensorBank from rfl, eTen])
    (by rw [show Problem18IMPTensorGather20261002.memory = tensorBank from rfl, eTen]; omega)
  rw [hwords] at hrun0
  set σ0 := Problem18P34Input20261002Payload.result F u q A T ext with hσ0
  obtain ⟨fe, fp, fm, fu, fq⟩ := Problem18P34Input20261002Ready.fields F u q A T ext
  obtain ⟨fa, fb, fc⟩ := result_hdr F u q A T ext
  have hlen0 : ∀ arr, (σ0.arrs arr).length = ext arr :=
    Problem18P34Input20261002PayloadFacts.lengths F u q A T ext
  have hmod0 : ∀ i : Fin F.e, (σ0.arrs canonical.mem).getD i.val 0 = (F.modulus i).val :=
    fun i => Problem18P34Input20261002PayloadFacts.modulus_cells F u q A T ext
      (by rw [eMem]; unfold memLen; omega) i
  have hzt0 : ∀ i, i < ext canonical.mem → F.e ≤ i → (σ0.arrs canonical.mem).getD i 0 = 0 :=
    fun i h1 h2 => Problem18P34Input20261002Ready.zero_tail F u q A T ext i h1 h2
  have hpay0 : ∀ j < 2*(a*b*c*F.e), (σ0.arrs tensorBank).getD j 0 =
      (tensorCoordinates F A ++ tensorCoordinates F T).getD j 0 :=
    fun j hj => Problem18P34Input20261002PayloadFacts.payload_cells F u q A T ext
      (by rw [show Problem18IMPTensorGather20261002.memory = tensorBank from rfl, eTen]) j hj
  have hoth0 : ∀ x, x ≠ canonical.mem → x ≠ tensorBank → σ0.arrs x = List.replicate (ext x) 0 :=
    fun x h1 h2 => loader_other F u q A T ext x h1 h2
  obtain ⟨hin0, hout0⟩ := Problem18P34Input20261002PayloadFacts.tapes F u q A T ext
  -- exp := 0 ; total := abce
  set σa := σ0.setVar canonical.exp 0 with hσa
  have hra : Run W (.assign canonical.exp (.lit 0)) σ0 σa 2 := Run.assign (evalB_lit (by omega))
  have ev : ∀ (σ : Env) (x : String) (v : Nat), σ.vars x = v → v < W →
      (Expr.var x).evalB W σ = some v := by
    intro σ x v h hv; rw [← h]; exact evalB_var (by rw [h]; exact hv)
  have hab : a*b ≤ a*b*c*F.e := by
    have h1 : a*b ≤ a*b*c := Nat.le_mul_of_pos_right _ hc
    have h2 : a*b*c ≤ a*b*c*F.e := Nat.le_mul_of_pos_right _ hepos
    omega
  have habc : a*b*c ≤ a*b*c*F.e := Nat.le_mul_of_pos_right _ hepos
  have hva : σa.vars "a" = a := by rw [hσa, vars_setVar, if_neg (by decide)]; exact fa
  have hvb : σa.vars "b" = b := by rw [hσa, vars_setVar, if_neg (by decide)]; exact fb
  have hvc : σa.vars "c" = c := by rw [hσa, vars_setVar, if_neg (by decide)]; exact fc
  have hve : σa.vars canonical.e = F.e := by rw [hσa, vars_setVar, if_neg (by decide)]; exact fe
  have hevA : abceExpr.evalB W σa = some (a*b*c*F.e) := by
    unfold abceExpr
    exact evalB_bin (op:=.mul)
      (evalB_bin (op:=.mul)
        (evalB_bin (op:=.mul) (ev _ _ _ hva (by omega)) (ev _ _ _ hvb (by omega))
          (by show a*b < W; omega))
        (ev _ _ _ hvc (by omega)) (by show a*b*c < W; omega))
      (ev _ _ _ hve (by omega)) (by show a*b*c*F.e < W; omega)
  set σ1 := σa.setVar totalReg (a*b*c*F.e) with hσ1
  have hr1 : Run W (.assign totalReg abceExpr) σa σ1 (1+abceExpr.size) := Run.assign hevA
  have h1tot : σ1.vars totalReg = a*b*c*F.e := by rw [hσ1, vars_setVar, if_pos rfl]
  have h1v : ∀ x, x ≠ totalReg → x ≠ canonical.exp → σ1.vars x = σ0.vars x := by
    intro x h1 h2; rw [hσ1, vars_setVar, if_neg h1, hσa, vars_setVar, if_neg h2]
  have h1a : ∀ y, σ1.arrs y = σ0.arrs y := fun y => rfl
  have hcapabce : a*b*c*F.e ≤ cap := (fits _ (by polyfit)).2.le
  -- copy target coordinates
  obtain ⟨σ2, hr2, hcp2, hout2, harr2, hlen2, hvars2, hin2, hoo2⟩ :=
    copyBlock_run (src:=tensorBank) (dst:=targetBank) (by decide)
      (cntE:=.var totalReg) (sbE:=.var totalReg) (dbE:=.lit 0) (B:=W)
      (n:=a*b*c*F.e) (sourceBase:=a*b*c*F.e) (targetBase:=0) σ1
      (ev _ _ _ h1tot (by omega))
      (ev _ _ _ (by rw [vars_setVar, if_neg (by decide)]; exact h1tot) (by omega))
      (evalB_lit (by omega)) (by omega) (by omega) (by omega)
      (by rw [h1a, hlen0, eTen]; omega)
      (by rw [h1a, hlen0, eOther _ (by decide) (by decide) (by decide)]; omega)
      (by
        intro k hk
        rw [h1a, hpay0 _ (by omega)]
        have := coords_append_lt F A T (a*b*c*F.e+k)
        omega)
  have hrcp : Run W copyT σ1 σ2 (20*(a*b*c*F.e)+9+3) := by
    simpa [copyT, Expr.size] using hr2
  have h2v : ∀ x, x ∉ copyRegs → x ≠ totalReg → x ≠ canonical.exp → σ2.vars x = σ0.vars x :=
    fun x h0 h1 h2 => (hvars2 x h0).trans (h1v x h1 h2)
  have h2tot : σ2.vars totalReg = a*b*c*F.e := (hvars2 _ (by decide)).trans h1tot
  have h2exp : σ2.vars canonical.exp = 0 := by
    rw [hvars2 _ (by decide), hσ1, vars_setVar, if_neg (by decide), hσa, vars_setVar, if_pos rfl]
  have h2arr : ∀ y, y ≠ targetBank → σ2.arrs y = σ0.arrs y := fun y hy => harr2 y hy
  have h2a : σ2.vars "a" = a := (h2v _ (by decide) (by decide) (by decide)).trans fa
  have h2b : σ2.vars "b" = b := (h2v _ (by decide) (by decide) (by decide)).trans fb
  have h2c : σ2.vars "c" = c := (h2v _ (by decide) (by decide) (by decide)).trans fc
  have h2e : σ2.vars canonical.e = F.e := (h2v _ (by decide) (by decide) (by decide)).trans fe
  -- configure the gather registers
  obtain ⟨d, hd⟩ := sortedBase_eval N W σ2 (by omega) (by omega) (by omega) (by omega)
    (fits _ (by
      apply pb_close hX1
      · pbound
      · decide +kernel
      · decide +kernel)).1
  have hinst := Mathproof.Problem18P36LargeGather20261004.installer_run (B:=W)
    (sortOrder a b c) σ2 h2a h2b h2c h2e ha hb hc hepos (by omega) hd
  have hsort : Run W (sortCom configureGather) σ2
      (Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c) a b c F.e d σ2)
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c))+12) := by
    apply sortCom_run W σ2 _ configureGather _ (by omega) (by omega) (by omega)
    rw [h2a, h2b, h2c]
    exact hinst
  set ρ := Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c) a b c F.e d σ2
    with hρ
  set σ3 := ρ.setVar Problem18IMPBoundaryPhaseState20261002.workspaceName (F.e+1) with hσ3
  have hρe : ρ.vars canonical.e = F.e := by
    rw [hρ, Mathproof.Problem18P36LargeGather20261004.installedState_frame _ _ _
      (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; decide)]
    exact h2e
  have hws : Run W (.assign Problem18IMPBoundaryPhaseState20261002.workspaceName
      (.add (.var canonical.e) (.lit 1))) ρ σ3 (1+(Expr.add (.var canonical.e) (.lit 1)).size) := by
    have h1 := ev ρ canonical.e F.e hρe (by omega)
    exact Run.assign (evalB_bin (op:=.add) h1 (evalB_lit (by omega)) (by simp [Bop.apply]; omega))
  have hcfg : Run W configureBoundaryInput σ2 σ3
      ((Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c))+12)+4) := by
    simpa [configureBoundaryInput, Expr.size] using hsort.seq hws
  have hrun : Run W setupProgram (initEnv ext (words.length :: words)) σ3 (setupCost F.e a b c) := by
    have h := hrun0.seq (hra.seq (hr1.seq (hrcp.seq hcfg)))
    unfold setupProgram loader
    exact h.mono (by unfold setupCost; omega)
  -- registers of σ3
  have hvar : ∀ x, x ≠ Problem18IMPBoundaryPhaseState20261002.workspaceName →
      x ∉ Mathproof.Problem18P36LargeGather20261004.gatherWrites.tail →
      x ∉ copyRegs → x ≠ totalReg → x ≠ canonical.exp → σ3.vars x = σ0.vars x := by
    intro x h0 h1 h2 h3 h4
    rw [hσ3, vars_setVar, if_neg h0, hρ, Mathproof.Problem18P36LargeGather20261004.installedState_frame
      _ _ _ (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; exact h1)]
    exact h2v x h2 h3 h4
  have hE : σ3.vars canonical.e = F.e :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans fe
  have hP : σ3.vars canonical.p = F.p :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans fp
  have hU : σ3.vars "u" = u.toNat :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans fu
  have hQ : σ3.vars "q" = q :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans fq
  have hMod : σ3.vars canonical.modBase = 0 :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans fm
  have hExp : σ3.vars canonical.exp = 0 := by
    rw [hσ3, vars_setVar, if_neg (by decide), hρ,
      Mathproof.Problem18P36LargeGather20261004.installedState_frame _ _ _
        (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; decide)]
    exact h2exp
  have hTot : σ3.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e := by
    rw [hσ3, vars_setVar, if_neg (by decide), hρ,
      Mathproof.Problem18P36LargeGather20261004.installedState_frame _ _ _
        (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; decide)]
    exact h2tot
  have hWs : σ3.vars Problem18IMPBoundaryPhaseState20261002.workspaceName = F.e+1 := by
    rw [hσ3, vars_setVar, if_pos rfl]
  obtain ⟨hLoaded,-,-,-,hDimC⟩ :=
    Mathproof.Problem18P36LargeGather20261004.installedState_loaded (a:=a) (b:=b) (c:=c)
      (e:=F.e) (d:=d) (sortOrder a b c) σ2
  have hLoadedS : (Problem18TensorGatherRefinement20261002.parameters 0 (sortOrder a b c)
      a b c F.e).loaded σ3 := by
    simp only [Problem18IMPTensorGather20261002.Parameters.loaded] at hLoaded ⊢
    obtain ⟨l1,l2,l3,l4,l5,l6,l7⟩ := hLoaded
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      rw [hσ3,vars_setVar,if_neg (by decide)] <;> assumption
  have hDimCS : σ3.vars Problem18P36LargeCovariantController20261003.dimC =
      boundaryHeight a b c := by
    rw [hσ3,vars_setVar,if_neg (by decide)]
    simpa [boundaryHeight] using hDimC
  -- arrays of σ3
  have harr : ∀ y, σ3.arrs y = σ2.arrs y := by
    intro y
    simp [hσ3, hρ, Mathproof.Problem18P36LargeGather20261004.installedState]
  have hMemLen : (σ3.arrs canonical.mem).length = F.e+1+
      Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)*F.e := by
    rw [harr, h2arr _ (by decide), hlen0, eMem]; rfl
  have hpPos : 0 < F.p := by omega
  have hMemCoef : ∀ j < (σ3.arrs canonical.mem).length,
      (σ3.arrs canonical.mem).getD j 0 < F.p := by
    intro j hj
    rw [harr, h2arr _ (by decide)]
    rw [harr, h2arr _ (by decide), hlen0] at hj
    by_cases hje : j < F.e
    · rw [hmod0 ⟨j, hje⟩]; exact (F.modulus _).isLt
    · rw [hzt0 j hj (by omega)]; exact hpPos
  have hModVal : ∀ i : Fin F.e,
      (σ3.arrs canonical.mem).getD (0+i.val) 0 = (F.modulus i).val := by
    intro i; rw [harr, h2arr _ (by decide), Nat.zero_add]; exact hmod0 i
  have hScrArr : σ3.arrs canonical.scratch = List.replicate cap 0 := by
    rw [harr, h2arr _ (by decide), hoth0 _ (by decide) (by decide),
      eOther _ (by decide) (by decide) (by decide)]
  have hWorkArr : σ3.arrs workBank = List.replicate cap 0 := by
    rw [harr, h2arr _ (by decide), hoth0 _ (by decide) (by decide),
      eOther _ (by decide) (by decide) (by decide)]
  have hKeepArr : σ3.arrs keepBank = List.replicate (a*b*c*F.e) 0 := by
    rw [harr, h2arr _ (by decide), hoth0 _ (by decide) (by decide), eKeep]
  have hTenLen : (σ3.arrs tensorBank).length = 2*(a*b*c*F.e) := by
    rw [harr, h2arr _ (by decide), hlen0, eTen]
  have hTenVal : ∀ x < 2*(a*b*c*F.e), (σ3.arrs tensorBank).getD x 0 =
      (tensorCoordinates F A ++ tensorCoordinates F T).getD x 0 := by
    intro x hx; rw [harr, h2arr _ (by decide)]; exact hpay0 x hx
  have hTenCoef : ∀ x < (σ3.arrs tensorBank).length, (σ3.arrs tensorBank).getD x 0 < F.p := by
    intro x hx; rw [hTenLen] at hx; rw [hTenVal x hx]; exact coords_append_lt F A T x
  have hTensorVal : ∀ x < a*b*c*F.e, (σ3.arrs tensorBank).getD x 0 =
      (tensorCoordinates F A).getD x 0 := by
    intro x hx
    rw [hTenVal x (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by
        rw [Problem18TensorGatherRefinement20261002.tensorCoordinates_length]; exact hx)]
  have hTgtLen : (σ3.arrs targetBank).length = cap := by
    rw [harr, hlen2, h1a, hlen0, eOther _ (by decide) (by decide) (by decide)]
  have hTgtVal : ∀ x < a*b*c*F.e, (σ3.arrs targetBank).getD x 0 =
      (tensorCoordinates F T).getD x 0 := by
    intro x hx
    have h := hcp2 x hx
    rw [Nat.zero_add] at h
    rw [harr, h, h1a, hpay0 _ (by omega)]
    exact append_getD_right F A T x
  have hTgtCoef : ∀ x, (σ3.arrs targetBank).getD x 0 < F.p := by
    intro x
    by_cases hx : x < a*b*c*F.e
    · rw [hTgtVal x hx]
      have := coords_append_lt F A T (a*b*c*F.e+x)
      rwa [append_getD_right] at this
    · rw [harr, hout2 x (Or.inr (by omega)), h1a,
        hoth0 _ (by decide) (by decide)]
      simp [hpPos]
  have hPair : (σ3.arrs pairBank).length = cap := by
    rw [harr, h2arr _ (by decide), hoth0 _ (by decide) (by decide),
      eOther _ (by decide) (by decide) (by decide), List.length_replicate]
  have hbi := bi_of_facts F u q A σ3 ha hb hc hfirst heN haN hbN hcN habceN hpN hqN
    hE hP hU hQ hMod hExp hTot hWs hLoadedS hDimCS hMemLen hMemCoef hModVal hScrArr hWorkArr
    hTenLen hTenCoef hTensorVal
  have hpi := pi_of_facts F u q A T σ3 hbi nN heN (by omega) hTgtLen hTgtVal hTgtCoef hKeepArr hPair
  obtain ⟨hin3, hout3⟩ := Mathproof.Problem18PairLargeTape20261004.tape_frame hcfg
    (by decide) (by decide)
  refine ⟨σ3, hrun, hpi, ?_, ?_, ?_⟩
  · rw [hin3, hin2]; exact hin0
  · rw [hout3, hoo2]; exact hout0
  · intro x h1 h2 h3 h4
    rw [harr, h2arr _ h4, hoth0 _ h1 h3, eOther _ h1 h2 h3]

end Mathproof.Problem18PairBoundaryAsmSetupRun20261004
end

-- Module 1635/1686: Mathproof.Meta.Problem18PairBoundaryAsmSemantic20261004
section
/-!
# Boundary pair assembly: semantic bridges

On an accepted route-2 query the sorted source passes `firstCheck`; the exact
pair answer is the three-mode bit `modeAnswer` on the sorted pair, and each
mode bit has the form computed by the corresponding machine tail.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryAsmSemantic20261004

open Matrix
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18TensorSorting20261001
open Mathproof.Problem18PairBoundarySemantics20261004

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The sorted singleton tensor of a route-2 tensor. -/
noncomputable abbrev sorted {a b c : Nat} (A : RectTensor a b c K)
    (h : (shape (sortOrder a b c) a b c).1 = 1) :=
  Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor (sortOrder a b c) A h

theorem first_of_source (cutoff : Nat) (u : Bool) (q : Nat) {a b c : Nat}
    (A : RectTensor a b c K)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 2)
    (hacc : Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A = true) :
    ∃ hfirst : (shape (sortOrder a b c) a b c).1 = 1,
      Problem18BoundaryRawChecks20261001.firstCheck u q (sorted A hfirst) = true := by
  obtain ⟨hfirst, hcheck⟩ :=
    Mathproof.Problem18P36RoutedAssembly20261003.sourceCheck_of_boundary_branch cutoff u q A hbranch
  refine ⟨hfirst, ?_⟩
  rw [sorted, Mathproof.Problem18P36BoundarySourceRun20261004.sortedBoundaryTensor_eq, ← hcheck]
  exact hacc

theorem guarded_of_first (u : Bool) (q : Nat) {a b c : Nat} (A : RectTensor a b c K)
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1)
    (h : Problem18BoundaryRawChecks20261001.firstCheck u q (sorted A hfirst) = true) :
    Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (gramOf u q (sorted A hfirst)) = true := by
  have := Mathproof.Problem18P36RoutedAssembly20261003.boundary_guarded_eq_firstCheck u q A hfirst
  rw [sorted, Mathproof.Problem18P36BoundarySourceRun20261004.sortedBoundaryTensor_eq] at h ⊢
  rw [gramOf, this]
  exact h

theorem squarefree_of_first (u : Bool) (q : Nat) {a b c : Nat} (A : RectTensor a b c K)
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1)
    (h : Problem18BoundaryRawChecks20261001.firstCheck u q (sorted A hfirst) = true) :
    Squarefree (gramOf u q (sorted A hfirst)).charpoly :=
  guarded_squarefree _ (guarded_of_first u q A hfirst h)

theorem gram_false_q {n d : Nat} (q : Nat) (s : RectTensor 1 n d K) :
    Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram false q s =
      Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram false 0 s := rfl

theorem modeAnswer_odd {n d : Nat} (p q : Nat) (hp : p ≠ 2) (sA sT : RectTensor 1 n d K)
    (hsq : Squarefree (gramOf false q sA).charpoly) :
    modeAnswer false p q sA sT =
      ((Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck (gramOf false q sT) &&
        decide ((sweepOf (gramOf false q sA)).2 = (sweepOf (gramOf false q sT)).2)) &&
      (List.range n).all (fun i => Mathproof.Problem18PairBoundaryOddMath20261004.rankTest
        (gramOf false q sA)
        (Mathproof.Problem18PairBoundaryOddMath20261004.formD (gramOf false q sA)
          (gramOf false q sT) (sweepOf (gramOf false q sA)).1 (sweepOf (gramOf false q sT)).1)
        q (i+1))) := by
  simp only [modeAnswer, Bool.false_eq_true, if_false, if_neg hp]
  rw [Mathproof.Problem18PairBoundaryOddMath20261004.passedCheck_eq q _ _ _ _ hsq]
  rfl

end

open Mathproof.Problem18P37DispatchBridge20261004 Mathproof.Problem18P37BranchSlots20261004

/-- `firstCheck` of the sorted source of a query (classical decidable equality). -/
noncomputable def firstOK (x : Query) (h : (shape (sortOrder x.a x.b x.c) x.a x.b x.c).1 = 1) :
    Bool := by
  classical
  exact Problem18BoundaryRawChecks20261001.firstCheck x.unitary x.q (sorted x.source h)

/-- The three-mode bit of the sorted pair of a query (classical decidable equality). -/
noncomputable def modeBit (x : Query) (h : (shape (sortOrder x.a x.b x.c) x.a x.b x.c).1 = 1) :
    Bool := by
  classical
  exact modeAnswer x.unitary x.fieldData.presentation.p x.q (sorted x.source h) (sorted x.target h)

/-- On an accepted route-2 query the exact answer is the three-mode bit of the
sorted pair. -/
theorem pairAnswer_eq_mode {B : Nat} (x : Query)
    (hbranch : Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 2)
    (hacc : accepted B x = true) :
    ∃ hfirst : (shape (sortOrder x.a x.b x.c) x.a x.b x.c).1 = 1,
      firstOK x hfirst = true ∧ pairAnswer x = some (modeBit x hfirst) := by
  classical
  letI : BEq x.fieldData.carrier := instBEqOfDecidableEq
  have h1 : Mathproof.Problem18TypedSourceCheck20261001.sourceCheck B x.unitary x.q
      x.source = true := by
    have := hacc
    unfold accepted at this
    convert this
  obtain ⟨hfirst, hf⟩ := first_of_source B x.unitary x.q x.source hbranch h1
  refine ⟨hfirst, by unfold firstOK; convert hf, ?_⟩
  letI : CharP x.fieldData.carrier x.fieldData.presentation.p :=
    x.fieldData.presentation.characteristic
  have hc := pair_correct x.unitary x.fieldData.presentation.p x.q x.valid x.source x.target
    hfirst hf
  unfold pairAnswer modeBit
  congr 1
  by_cases he : equivalent x.unitary x.q x.source x.target
  · rw [decide_eq_true he]
    have := hc.mpr he
    rw [← this]
  · rw [decide_eq_false he]
    cases h : modeAnswer x.unitary x.fieldData.presentation.p x.q
        (sorted x.source hfirst) (sorted x.target hfirst) with
    | false => rfl
    | true => exact absurd (hc.mp h) he

end Mathproof.Problem18PairBoundaryAsmSemantic20261004
end

-- Module 1636/1686: Mathproof.Meta.Problem18PairBoundaryAsmLegs20261004
section
/-!
# Boundary pair assembly: the unitary leg

From the prefix output with `u = true`, `unitaryMode` followed by writing its
result register prints the three-mode bit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryAsmLegs20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18TensorSorting20261001
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18PairBoundaryModeUnitary20261004
open Mathproof.Problem18PairBoundarySemantics20261004
open Mathproof.Problem18PairBoundaryAsmSemantic20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth boundaryHeight)

/-- Writing a 0/1 register whose value decides `b`. -/
theorem write_bit {W : Nat} {x : String} {σ : Env} {b : Bool} (hW : 1 < W)
    (h01 : σ.vars x = 0 ∨ σ.vars x = 1) (hiff : σ.vars x = 1 ↔ b = true) :
    Run W (.write (.var x)) σ { σ with out := σ.out ++ [if b then 1 else 0] } 2 := by
  have hv : σ.vars x = (if b then 1 else 0) := by
    cases b with
    | true => simp only [if_true]; exact hiff.mpr rfl
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rcases h01 with h | h
      · exact h
      · exact absurd (hiff.mp h) (by simp)
  have hr := Run.write (B:=W) (σ:=σ) (evalB_var (x:=x) (by rcases h01 with h | h <;> omega))
  rw [hv] at hr
  exact hr

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

noncomputable def uLeg : Com := .seq unitaryMode (.write (.var modeResult))

theorem unitary_leg {W a b c : Nat} {q : Nat} {A T : RectTensor a b c K} {σ τ : Env}
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1)
    (hpo : PrefixOut F W a b c true q A T σ τ hfirst)
    (hcols : τ.vars colsReg = boundaryWidth a b c) (he : τ.vars canonical.e = F.e)
    (hlen : 2*memLen (boundaryWidth a b c) F.e ≤ (τ.arrs pairBank).length)
    (hpB : F.p < W) (hB1 : 1 < W)
    (hwc : majorant cntSize (boundaryWidth a b c) F.e < W)
    (hwo : majorant o2Size (boundaryWidth a b c) F.e < W)
    (hwl : 2*memLen (boundaryWidth a b c) F.e < W)
    (hfc : Problem18BoundaryRawChecks20261001.firstCheck true q (sorted A hfirst) = true) :
    ∃ ρ, Run W uLeg τ ρ (unitaryCost (boundaryWidth a b c) F.e + 2) ∧
      ρ.out = τ.out ++ [if modeAnswer true F.p q (sorted A hfirst) (sorted T hfirst) then 1 else 0] ∧
      ρ.inp = τ.inp := by
  have hnd := (sorted_shape a b c).2
  obtain ⟨τ1, hr, hb, hiff, -, -, hin, hout⟩ :=
    unitaryMode_query F (B:=W) (d:=boundaryHeight a b c) F.p q hpo.snapA hpo.snapB hcols he
      hpo.bit hpo.result hlen hpB hB1 hwc hwo hwl hnd hfc
  rw [← modeAnswer_true_eq F.p q _ _ hnd hfc] at hiff
  have hw := write_bit hB1 hb hiff
  refine ⟨_, hr.seq hw, ?_, ?_⟩
  · show τ1.out ++ _ = _
    rw [hout]
  · show τ1.inp = _
    exact hin

end Mathproof.Problem18PairBoundaryAsmLegs20261004
end

-- Module 1648/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Finish20261004
section
/-!
# Pair boundary modes, characteristic two: comparisons, span tests, decision
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeC2Finish20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003 (renameCom renameEnv rename_run
  boundaryWidth boundaryHeight)
open Mathproof.Problem18PairBoundaryModeCompare20261004 (segEq segEq_run)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Side20261004
open Mathproof.Problem18PairBoundaryModeC2Span20261004
open Mathproof.Problem18PairBoundaryModeC2Glue20261004
open Mathproof.Problem18PairBoundaryModeC2Gather20261004
open Mathproof.Problem18PairBoundaryModeC2Core20261004
open Mathproof.Problem18PairBoundaryModeCharTwoMath20261004 (gramOf tvec Mem)

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem cmpArgs_facts (o cnt : Sz) :
    (∀ p ∈ cmpArgs o cnt, p.1 ∉ Sz.reads) ∧ ((cmpArgs o cnt).map Prod.fst).Nodup := by
  refine ⟨?_, by simp only [cmpArgs, List.map_cons, List.map_nil]; decide⟩
  intro p hp; simp only [cmpArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl <;> (dsimp only; decide)

/-- One word comparison of two `m × c` canonical matrices at offset `o` of both sides. -/
theorem cmp_run {B n d m c sbv : Nat} (o cnt : Sz) (flag : String) (ρ : Env) (hv : ValidMemory F B ρ)
    (hn : ρ.vars nR = n) (hd : ρ.vars dR = d) (he : ρ.vars eR = F.e) (hsb : ρ.vars sbR = sbv)
    (hflag : flag ∉ [ci, cc, c1, c2])
    (hB : ∀ s ∈ [cnt, sbA +ₛ Sz.ve *ₛ o, sbB +ₛ Sz.ve *ₛ o], Sz.majorant s n d F.e sbv < B)
    (hcnt : Sz.value cnt n d F.e sbv = F.e*(m*c))
    (h1 : F.e + 1 + F.e*Sz.value o n d F.e sbv + F.e*(m*c) ≤ (ρ.arrs canonical.mem).length)
    (h2 : F.e + 1 + F.e*sideN n d + F.e*Sz.value o n d F.e sbv + F.e*(m*c) ≤
      (ρ.arrs canonical.mem).length) :
    ∃ τ, Run B (cmp o cnt flag) ρ τ (asgCost (cmpArgs o cnt) + (20*(F.e*(m*c))+8)) ∧
      (τ.vars flag = 0 ∨ τ.vars flag = 1) ∧
      (τ.vars flag = 1 ↔
        Problem18IMPMatrixMemory20261001.matrix F ρ (F.e + 1 + F.e*Sz.value o n d F.e sbv) m c =
        Problem18IMPMatrixMemory20261001.matrix F ρ
          (F.e + 1 + F.e*sideN n d + F.e*Sz.value o n d F.e sbv) m c) ∧
      τ.arrs = ρ.arrs ∧ (∀ x, x ∉ scalarWrites (cmp o cnt flag) → τ.vars x = ρ.vars x) ∧
      τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  have hpB : F.p < B := p_lt_of_valid F hv
  have hB1 : 1 < B := by have := F.prime.two_le; omega
  have hmw := hv.memory_word
  obtain ⟨ρ1, r1, vals1, rest1, arr1, i1, o1⟩ := asg_run (cmpArgs o cnt) ρ hn hd he hsb
    (cmpArgs_facts o cnt).1 (cmpArgs_facts o cnt).2
    (by intro x hx; simp only [cmpArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl <;> exact hB _ (by simp))
  have vc : ρ1.vars cc = F.e*(m*c) := (vals1 (cc, cnt) (by simp [cmpArgs])).trans hcnt
  have v1 : ρ1.vars c1 = F.e + 1 + F.e*Sz.value o n d F.e sbv :=
    vals1 (c1, sbA +ₛ Sz.ve *ₛ o) (by simp [cmpArgs])
  have v2 : ρ1.vars c2 = F.e + 1 + F.e*sideN n d + F.e*Sz.value o n d F.e sbv :=
    vals1 (c2, sbB +ₛ Sz.ve *ₛ o) (by simp [cmpArgs])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hflag
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hflag
  obtain ⟨τ, r2, hfl, hiff, harr, hvars, hi, ho⟩ :=
    segEq_run (arr := canonical.mem) (idx := ci) (cnt := cc) (o1 := c1) (o2 := c2) (flag := flag)
      (by decide) (by decide) (by decide) (Ne.symm hf0) (by exact hf1) (by exact hf2) (by exact hf3)
      ρ1 hB1 (by omega) vc v1 v2 (by omega) (by omega) (by rw [arr1]; exact h1) (by rw [arr1]; exact h2)
      (by
        intro k hk; rw [arr1]
        exact ⟨lt_trans (hv.coefficients _ (by omega)) hpB, lt_trans (hv.coefficients _ (by omega)) hpB⟩)
  have hrun : Run B (cmp o cnt flag) ρ τ (asgCost (cmpArgs o cnt) + (20*(F.e*(m*c))+8)) := r1.seq r2
  refine ⟨τ, hrun, hfl, ?_, by rw [harr, arr1], (run_frame hrun).1, by rw [hi, i1], by rw [ho, o1]⟩
  rw [hiff, arr1, matrix_eq_iff_words F hv h1 h2]

theorem spanInner_frame : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR,
    gF, tF, zA, rTReg], x ∉ scalarWrites spanInner := by
  unfold spanInner asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites,
    zArgs, cArgs, qArgs, Mathproof.Problem18PairBoundaryModeC2Zero20261004.zfill,
    Mathproof.Problem18PairBoundaryModeC2Zero20261004.zbody,
    Mathproof.Problem18PairBoundaryCopy20261004.segCopy,
    Mathproof.Problem18PairBoundaryCopy20261004.segBody,
    Problem18IMPSpanMembership20261001.program]
  decide

noncomputable def spansCost (F : FieldPresentation K) (n d : Nat) : Nat :=
  (1 + (Sz.expr sbA).size) + (spanCost F n d + (2 + ((1 + (Sz.expr sbB).size) + spanCost F n d)))

/-- Both span tests. -/
theorem spans_run {B n d : Nat} (XA XT : Matrix (Fin d) (Fin n) K) (ρ : Env)
    (hv : ValidMemory F B ρ)
    (hn : ρ.vars nR = n) (hd : ρ.vars dR = d) (he : ρ.vars eR = F.e)
    (hmod0 : ρ.vars canonical.modBase = 0) (hexp : ρ.vars canonical.exp < B)
    (hscr : 16*(F.e+1) ≤ (ρ.arrs canonical.scratch).length)
    (hPlen : charTwoSpanLen n d F.e ≤ (ρ.arrs spanMem).length)
    (hPB : (ρ.arrs spanMem).length < B)
    (hPmod : ∀ i (hi : i < F.e), (ρ.arrs spanMem).getD i 0 = (F.modulus ⟨i, hi⟩).val)
    (hlen : charTwoMemLen n d F.e ≤ (ρ.arrs canonical.mem).length)
    (hWA : SpanWords B n d F.e (F.e+1)) (hWB : SpanWords B n d F.e (F.e+1+F.e*sideN n d))
    (hsA : Sz.majorant sbA n d F.e 0 < B) (hsB : Sz.majorant sbB n d F.e 0 < B)
    (oA : SideOut F n d (F.e+1) XA ρ) (oT : SideOut F n d (F.e+1+F.e*sideN n d) XT ρ) :
    ∃ τ, Run B spans ρ τ (spansCost F n d) ∧
      τ.vars zA ≤ 1 ∧ (τ.vars zA = 0 ↔ Mem XA) ∧ τ.vars zR ≤ 1 ∧ (τ.vars zR = 0 ↔ Mem XT) ∧
      τ.arrs canonical.mem = ρ.arrs canonical.mem ∧
      (∀ a, a ≠ spanMem → a ≠ canonical.scratch → τ.arrs a = ρ.arrs a) ∧
      (∀ x, x ∉ scalarWrites spans → τ.vars x = ρ.vars x) ∧
      τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  have hE := F.degree_pos
  have hlenS : F.e + 1 + F.e*sideN n d + F.e*sideN n d ≤ (ρ.arrs canonical.mem).length := by
    have := hlen; unfold charTwoMemLen at this; omega
  have Ld : ∀ sb : Nat, sb + F.e*(d + n*d) ≤ sb + F.e*sideN n d := fun sb => by
    have := lay F.e sb 0 (d + n*d) (sideN n d) (by
      simp only [sideN, k2N, tN, gN, utN, k1N, uN, wN, sN, xN]; omega)
    simpa using this
  -- first span
  have ev1 := Sz.expr_eval sbA hn hd he (b := ρ.vars sbR) rfl
    (by rw [show Sz.majorant sbA n d F.e (ρ.vars sbR) = Sz.majorant sbA n d F.e 0 from rfl]; exact hsA)
  let ρ1 := ρ.setVar sbR (F.e+1)
  have r1 : Run B (.assign sbR (Sz.expr sbA)) ρ ρ1 (1 + (Sz.expr sbA).size) := Run.assign ev1
  have vs : ∀ (σ : Env) (x y : String) (v : Nat), x ≠ y → (σ.setVar y v).vars x = σ.vars x :=
    fun σ x y v h => by simp [h]
  have hv1 : ValidMemory F B ρ1 :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F hv sbR _ (by decide) (by decide) (by decide)
  obtain ⟨τ1, s1, hz1, hzi1, hm1, ha1, hp1, hpl1, hsl1, hv1', hi1, ho1⟩ :=
    spanBlock_run F ρ1 XA hv1 hscr (by rw [vs _ _ _ _ (by decide)]; exact hexp)
      ((vs _ _ _ _ (by decide)).trans hn) ((vs _ _ _ _ (by decide)).trans hd)
      ((vs _ _ _ _ (by decide)).trans he) (by simp [ρ1]) (by rw [vs _ _ _ _ (by decide)]; exact hmod0)
      hPlen hPB hPmod hWA (by have := Ld (F.e+1); show _ ≤ (ρ.arrs canonical.mem).length; omega)
      oA.ones oA.xt
  -- save the flag
  let ρ2 := τ1.setVar zA (τ1.vars zR)
  have r2 : Run B (.assign zA (.var zR)) τ1 ρ2 2 :=
    Run.assign (evalB_var (by
      have : τ1.vars zR ≤ 1 := hz1
      have := F.prime.two_le; have := hv.arithmetic_word; nlinarith))
  -- second span
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR,
      gF, tF, zA, rTReg], x ≠ sbR → τ1.vars x = ρ.vars x := by
    intro x hx hx'
    rw [hv1' x (spanInner_frame x hx), vs _ _ _ _ hx']
  have hreg2 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR],
      ρ2.vars x = ρ.vars x := by
    intro x hx
    have hx2 : x ≠ zA := by revert x; decide
    have hx3 : x ≠ sbR := by revert x; decide
    rw [vs _ _ _ _ hx2]; exact hregs x (by revert x; decide) hx3
  have ev2 := Sz.expr_eval sbB (σ := ρ2) ((hreg2 _ (by simp)).trans hn) ((hreg2 _ (by simp)).trans hd)
    ((hreg2 _ (by simp)).trans he) (b := ρ2.vars sbR) rfl
    (by rw [show Sz.majorant sbB n d F.e (ρ2.vars sbR) = Sz.majorant sbB n d F.e 0 from rfl]; exact hsB)
  let ρ3 := ρ2.setVar sbR (F.e+1+F.e*sideN n d)
  have r3 : Run B (.assign sbR (Sz.expr sbB)) ρ2 ρ3 (1 + (Sz.expr sbB).size) := Run.assign ev2
  have hmem3 : ρ3.arrs canonical.mem = ρ.arrs canonical.mem := hm1
  have hv3 : ValidMemory F B ρ3 := by
    refine valid_of_words F hv ?_ ?_ ?_ (by rw [hmem3]) ?_ (fun i _ => by rw [hmem3]) ?_
    · exact (vs _ _ _ _ (by decide)).trans (hreg2 _ (by simp))
    · exact (vs _ _ _ _ (by decide)).trans (hreg2 _ (by simp))
    · exact (vs _ _ _ _ (by decide)).trans (hreg2 _ (by simp))
    · exact hsl1
    · intro j hj; rw [hmem3] at hj ⊢; exact hv.coefficients j hj
  have oT3 : SideOut F n d (F.e+1+F.e*sideN n d) XT ρ3 := by
    refine sideOut_keep F oT (fun j _ _ => ?_)
    show (ρ3.arrs canonical.mem).getD j 0 = _
    rw [hmem3]
  obtain ⟨τ2, s2, hz2, hzi2, hm2, ha2, hp2, hpl2, hsl2, hv2', hi2, ho2⟩ :=
    spanBlock_run F ρ3 XT hv3 (by show 16*(F.e+1) ≤ (τ1.arrs canonical.scratch).length; rw [hsl1]; exact hscr)
      (by rw [(vs _ _ _ _ (by decide)).trans (hreg2 _ (by simp))]; exact hexp)
      ((vs _ _ _ _ (by decide)).trans ((hreg2 _ (by simp)).trans hn))
      ((vs _ _ _ _ (by decide)).trans ((hreg2 _ (by simp)).trans hd))
      ((vs _ _ _ _ (by decide)).trans ((hreg2 _ (by simp)).trans he)) (by simp [ρ3])
      (by rw [(vs _ _ _ _ (by decide)).trans (hreg2 _ (by simp))]; exact hmod0)
      (by show _ ≤ (τ1.arrs spanMem).length; rw [hpl1]; exact hPlen)
      (by show (τ1.arrs spanMem).length < B; rw [hpl1]; exact hPB) hp1 hWB
      (by have := Ld (F.e+1+F.e*sideN n d); rw [hmem3]; omega)
      oT3.ones oT3.xt
  have hrun : Run B spans ρ τ2 (spansCost F n d) := r1.seq (s1.seq (r2.seq (r3.seq s2)))
  have hzA : τ2.vars zA = τ1.vars zR := by
    rw [hv2' zA (spanInner_frame zA (by simp)), vs _ _ _ _ (by decide)]; simp [ρ2]
  refine ⟨τ2, hrun, by rw [hzA]; exact hz1, by rw [hzA]; exact hzi1, hz2, hzi2, ?_, ?_,
    (run_frame hrun).1, ?_, ?_⟩
  · rw [hm2, hmem3]
  · intro a h1 h2
    rw [ha2 a h1 h2]; show τ1.arrs a = _; rw [ha1 a h1 h2]; rfl
  · rw [hi2]; show τ1.inp = _; rw [hi1]; rfl
  · rw [ho2]; show τ1.out = _; rw [ho1]; rfl

/-- All word bounds of the characteristic-two core. -/
structure C2Words (B n d e : Nat) : Prop where
  sideA : SideWords B n d e (e+1)
  sideB : SideWords B n d e (e+1+e*sideN n d)
  spanA : SpanWords B n d e (e+1)
  spanB : SpanWords B n d e (e+1+e*sideN n d)
  wA : Sz.majorant sbA n d e 0 < B
  wB : Sz.majorant sbB n d e 0 < B
  cmpG : ∀ s ∈ [Sz.ve *ₛ (n1 *ₛ n1), sbA +ₛ Sz.ve *ₛ oG, sbB +ₛ Sz.ve *ₛ oG], Sz.majorant s n d e 0 < B
  cmpT : ∀ s ∈ [Sz.ve *ₛ (Cₛ 1 *ₛ n1), sbA +ₛ Sz.ve *ₛ oT, sbB +ₛ Sz.ve *ₛ oT], Sz.majorant s n d e 0 < B

noncomputable def coreCost (F : FieldPresentation K) (n d a b c : Nat) : Nat :=
  (asgCost mcArgs + (20*F.e+6) + (20*F.e+6)) +
  (sidesCost F n d a b c +
  ((asgCost (cmpArgs oG (Sz.ve *ₛ (n1 *ₛ n1))) + (20*(F.e*((n+1)*(n+1)))+8)) +
   (asgCost (cmpArgs oT (Sz.ve *ₛ (Cₛ 1 *ₛ n1))) + (20*(F.e*(1*(n+1)))+8)) +
  (spansCost F n d + 40)))

theorem combine_run {B : Nat} (σ : Env) (hB : 1 < B)
    (hr : σ.vars rTReg = 0 ∨ σ.vars rTReg = 1) (hg : σ.vars gF = 0 ∨ σ.vars gF = 1)
    (ht : σ.vars tF = 0 ∨ σ.vars tF = 1) (ha : σ.vars zA ≤ 1) (hz : σ.vars zR ≤ 1) :
    ∃ τ, Run B combine σ τ 40 ∧ (τ.vars result = 0 ∨ τ.vars result = 1) ∧
      (τ.vars result = 1 ↔ (σ.vars rTReg = 1 ∧ σ.vars gF = 1 ∧ (σ.vars zA = 0 ↔ σ.vars zR = 0) ∧
        (σ.vars zA = 0 → σ.vars tF = 1))) ∧
      (∀ x, x ≠ result → τ.vars x = σ.vars x) ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have ev : ∀ (ρ : Env) (x : String), ρ.vars x ≤ 1 → (Expr.var x).evalB B ρ = some (ρ.vars x) :=
    fun ρ x h => evalB_var (by omega)
  have l0 : ∀ ρ : Env, (Expr.lit 0).evalB B ρ = some 0 := fun ρ => evalB_lit (by omega)
  have l1 : ∀ ρ : Env, (Expr.lit 1).evalB B ρ = some 1 := fun ρ => evalB_lit hB
  let σ0 := σ.setVar result 0
  have r0 : Run B (.assign result (.lit 0)) σ σ0 2 := Run.assign (l0 σ)
  have v0 : ∀ x, x ≠ result → σ0.vars x = σ.vars x := fun x h => by simp [σ0, h]
  have bnd : ∀ x, x ≠ result → σ.vars x ≤ 1 → σ0.vars x ≤ 1 := fun x h h' => by rw [v0 x h]; exact h'
  have hr' : σ0.vars rTReg ≤ 1 := bnd _ (by decide) (by omega)
  have hg' : σ0.vars gF ≤ 1 := bnd _ (by decide) (by omega)
  have ht' : σ0.vars tF ≤ 1 := bnd _ (by decide) (by omega)
  have ha' : σ0.vars zA ≤ 1 := bnd _ (by decide) ha
  have hz' : σ0.vars zR ≤ 1 := bnd _ (by decide) hz
  have c1 := evalB_condEq (ev σ0 rTReg hr') (l1 σ0)
  have c2 := evalB_condEq (ev σ0 gF hg') (l1 σ0)
  have c3 := evalB_condEq (ev σ0 zA ha') (ev σ0 zR hz')
  have c4 := evalB_condEq (ev σ0 zA ha') (l0 σ0)
  rw [v0 _ (by decide)] at c1 c2 c3 c4
  rw [v0 _ (by decide)] at c3
  -- the final environment
  by_cases h1 : σ.vars rTReg = 1
  · by_cases h2 : σ.vars gF = 1
    · by_cases h3 : σ.vars zA = σ.vars zR
      · by_cases h4 : σ.vars zA = 0
        · let τ := σ0.setVar result (σ0.vars tF)
          have rr : Run B combine σ τ 40 := by
            refine (r0.seq (Run.ite_true (c1.trans (by simp [h1])) (Run.ite_true (c2.trans (by simp [h2]))
              (Run.ite_true (c3.trans (by simp [h3])) (Run.ite_true (c4.trans (by simp [h4]))
                (Run.assign (ev σ0 tF ht')))))) ).mono ?_
            simp [Cond.size, Expr.size]
          refine ⟨τ, rr, ?_, ?_, ?_, rfl, rfl, rfl⟩
          · simp only [τ, vars_setVar, ↓reduceIte]; rw [v0 _ (by decide)]; exact ht
          · simp only [τ, vars_setVar, ↓reduceIte]; rw [v0 _ (by decide)]
            constructor
            · intro h; exact ⟨h1, h2, by rw [h3], fun _ => h⟩
            · rintro ⟨-, -, -, h⟩; exact h h4
          · intro x hx; simp only [τ, vars_setVar, if_neg hx]; exact v0 x hx
        · let τ := σ0.setVar result 1
          have rr : Run B combine σ τ 40 := by
            refine (r0.seq (Run.ite_true (c1.trans (by simp [h1])) (Run.ite_true (c2.trans (by simp [h2]))
              (Run.ite_true (c3.trans (by simp [h3])) (Run.ite_false (c4.trans (by simp [h4]))
                (Run.assign (l1 σ0))))))).mono ?_
            simp [Cond.size, Expr.size]
          refine ⟨τ, rr, by simp [τ], ?_, ?_, rfl, rfl, rfl⟩
          · simp only [τ, vars_setVar, ↓reduceIte, true_iff]
            exact ⟨h1, h2, by rw [h3], fun h => absurd h h4⟩
          · intro x hx; simp only [τ, vars_setVar, if_neg hx]; exact v0 x hx
      · have rr : Run B combine σ σ0 40 := by
          refine (r0.seq (Run.ite_true (c1.trans (by simp [h1])) (Run.ite_true (c2.trans (by simp [h2]))
            (Run.ite_false (c3.trans (by simp [h3])) Run.skip)))).mono ?_
          simp [Cond.size, Expr.size]
        refine ⟨σ0, rr, by simp [σ0], ?_, v0, rfl, rfl, rfl⟩
        simp only [σ0, vars_setVar, ↓reduceIte, zero_ne_one, false_iff]
        rintro ⟨-, -, h, -⟩
        apply h3; omega
    · have rr : Run B combine σ σ0 40 := by
        refine (r0.seq (Run.ite_true (c1.trans (by simp [h1]))
          (Run.ite_false (c2.trans (by simp [h2])) Run.skip))).mono ?_
        simp [Cond.size, Expr.size]
      refine ⟨σ0, rr, by simp [σ0], ?_, v0, rfl, rfl, rfl⟩
      simp only [σ0, vars_setVar, ↓reduceIte, zero_ne_one, false_iff]
      rintro ⟨-, h, -⟩; exact h2 h
  · have rr : Run B combine σ σ0 40 := by
      refine (r0.seq (Run.ite_false (c1.trans (by simp [h1])) Run.skip)).mono ?_
      simp [Cond.size, Expr.size]
    refine ⟨σ0, rr, by simp [σ0], ?_, v0, rfl, rfl, rfl⟩
    simp only [σ0, vars_setVar, ↓reduceIte, zero_ne_one, false_iff]
    rintro ⟨h, -⟩; exact h1 h

end Mathproof.Problem18PairBoundaryModeC2Finish20261004
end

-- Module 1649/1686: Mathproof.Meta.Problem18PairBoundaryModeCharTwo20261004
section
/-!
# Pair boundary modes, characteristic two: the core run
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeC2Main20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003 (renameCom renameEnv rename_run
  boundaryWidth boundaryHeight)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Side20261004
open Mathproof.Problem18PairBoundaryModeC2Span20261004
open Mathproof.Problem18PairBoundaryModeC2Glue20261004
open Mathproof.Problem18PairBoundaryModeC2Gather20261004
open Mathproof.Problem18PairBoundaryModeC2Core20261004
open Mathproof.Problem18PairBoundaryModeC2Finish20261004
open Mathproof.Problem18PairBoundaryModeCharTwoMath20261004 (gramOf tvec Mem)

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

theorem setup_frame : ∀ x ∈ [nR, dR, eR, canonical.p, canonical.modBase, canonical.exp, rTReg,
    Problem18IMPTensorGather20261002.base, Problem18IMPTensorGather20261002.degree,
    Problem18IMPTensorGather20261002.rows, Problem18IMPTensorGather20261002.strideK,
    Problem18IMPTensorGather20261002.strideI, Problem18IMPTensorGather20261002.strideJ,
    Problem18IMPTensorGather20261002.total], x ∉ scalarWrites setup := by
  unfold setup asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites, mcArgs,
    Mathproof.Problem18PairBoundaryCopy20261004.segCopy,
    Mathproof.Problem18PairBoundaryCopy20261004.segBody]
  decide

theorem r_one : rTReg ∉ scalarWrites stepOne := by
  unfold stepOne fillCall fillArgs asg; simp [Problem18IMPAssignments20261002.program,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fill,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fillBody, scalarWrites]; decide
theorem r_u0 : rTReg ∉ scalarWrites stepU0 := by
  unfold stepU0 fillCall fillArgs asg; simp [Problem18IMPAssignments20261002.program,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fill,
    Mathproof.Problem18PairBoundaryModeC2Fill20261004.fillBody, scalarWrites]; decide
theorem r_xt : rTReg ∉ scalarWrites stepXT := by
  unfold stepXT trCall trArgs asg; simp [Problem18IMPAssignments20261002.program,
    Problem18IMPMatrixTranspose20261001.routine, Problem18IMPMatrixTranspose20261001.body, scalarWrites]
  decide
theorem r_ut : rTReg ∉ scalarWrites stepUT := by
  unfold stepUT trCall trArgs asg; simp [Problem18IMPAssignments20261002.program,
    Problem18IMPMatrixTranspose20261001.routine, Problem18IMPMatrixTranspose20261001.body, scalarWrites]
  decide
theorem r_prod (a b o w r k c : Sz) : rTReg ∉ scalarWrites (prodCall a b o w r k c) := by
  unfold prodCall prodArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide
theorem r_k : rTReg ∉ scalarWrites stepK := by
  unfold stepK krCall krArgs asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites]
  decide
theorem r_gT : rTReg ∉ scalarWrites gatherT := by
  unfold gatherT gatherCall; simp only [Problem18IMPTensorGatherStore20261002.routine,
    Problem18IMPTensorGatherStore20261002.body, scalarWrites]; decide
theorem r_gA : rTReg ∉ scalarWrites gatherA := by
  unfold gatherA; rw [scalarWrites_rename]; exact r_gT

theorem r_side (g : Com) (hg : rTReg ∉ scalarWrites g) : rTReg ∉ scalarWrites (side g) := by
  unfold side
  simp only [scalarWrites, Finset.mem_union, not_or]
  exact ⟨r_one, r_u0, hg, r_xt, r_prod _ _ _ _ _ _ _, r_prod _ _ _ _ _ _ _, r_k, r_ut,
    r_prod _ _ _ _ _ _ _, r_prod _ _ _ _ _ _ _⟩

theorem sides_frame : rTReg ∉ scalarWrites sides := by
  unfold sides
  simp only [scalarWrites, Finset.mem_union, Finset.mem_singleton, not_or]
  exact ⟨by decide, r_side _ r_gA, by decide, r_side _ r_gT⟩

theorem cmps_frame : ∀ x ∈ [nR, dR, eR, canonical.p, canonical.modBase, canonical.exp, rTReg],
    x ∉ scalarWrites cmps := by
  unfold cmps Problem18PairBoundaryModeC2Core20261004.cmp asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites,
    cmpArgs, Mathproof.Problem18PairBoundaryModeCompare20261004.segEq,
    Mathproof.Problem18PairBoundaryModeCompare20261004.segEqBody]
  decide

theorem cmpT_frame : gF ∉ scalarWrites (Problem18PairBoundaryModeC2Core20261004.cmp oT (Sz.ve *ₛ (Cₛ 1 *ₛ n1)) tF) := by
  unfold Problem18PairBoundaryModeC2Core20261004.cmp asg
  simp only [Problem18IMPAssignments20261002.program, List.map_cons, List.map_nil, scalarWrites,
    cmpArgs, Mathproof.Problem18PairBoundaryModeCompare20261004.segEq,
    Mathproof.Problem18PairBoundaryModeCompare20261004.segEqBody]
  decide

theorem spans_frame : ∀ x ∈ [rTReg, gF, tF], x ∉ scalarWrites spans := by
  intro x hx
  unfold spans spanBlock
  simp only [scalarWrites, scalarWrites_rename, Finset.mem_union, Finset.mem_singleton, not_or]
  refine ⟨by revert x; decide, spanInner_frame x (by revert x; decide), by revert x; decide,
    by revert x; decide, spanInner_frame x (by revert x; decide)⟩

theorem sideRegs_sub : ∀ x ∈ sideRegs, x ≠ sbR → x ∈ [nR, dR, eR, canonical.p, canonical.modBase,
    canonical.exp, rTReg, Problem18IMPTensorGather20261002.base, Problem18IMPTensorGather20261002.degree,
    Problem18IMPTensorGather20261002.rows, Problem18IMPTensorGather20261002.strideK,
    Problem18IMPTensorGather20261002.strideI, Problem18IMPTensorGather20261002.strideJ,
    Problem18IMPTensorGather20261002.total] := by decide

theorem cmps_frame' : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR,
    rTReg], x ∉ scalarWrites cmps := by
  intro x hx; exact cmps_frame x (by revert x; decide)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [BEq K] [LawfulBEq K]
  (F : FieldPresentation K)

theorem sideOut_arrs {n d sb : Nat} {X : Matrix (Fin d) (Fin n) K} {τ τ' : Env}
    (h : SideOut F n d sb X τ) (ha : τ'.arrs canonical.mem = τ.arrs canonical.mem) :
    SideOut F n d sb X τ' :=
  sideOut_keep F h (fun j _ _ => by rw [ha])

/-- The characteristic-two core, in the matrix-bank view. -/
theorem core_run [CharP K 2] {B a b c : Nat} (A T : RectTensor a b c K) (ρ : Env)
    (hs : CoreStart F B (boundaryWidth a b c) (boundaryHeight a b c) ρ)
    (hn0 : 0 < boundaryWidth a b c) (hd0 : 0 < boundaryHeight a b c)
    (hA : GatherInput F B a b c kBank A ρ) (hT : GatherInput F B a b c tBank T ρ)
    (hW : C2Words B (boundaryWidth a b c) (boundaryHeight a b c) F.e)
    (hr : ρ.vars rTReg = 0 ∨ ρ.vars rTReg = 1)
    (hrT : ρ.vars rTReg = 1 ↔ Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck
      (Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) T hA.first)) = true)
    (hsrc : Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck
      (Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A hA.first)) = true) :
    ∃ τ, Run B core ρ τ (coreCost F (boundaryWidth a b c) (boundaryHeight a b c) a b c) ∧
      (τ.vars result = 0 ∨ τ.vars result = 1) ∧
      (τ.vars result = 1 ↔ Problem18CharTwoBooleanQuery20261001.queryCheck
        (Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) A hA.first))
        (Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) T hA.first)) = true) ∧
      (∀ a', a' ≠ canonical.mem → a' ≠ spanMem → a' ≠ canonical.scratch → τ.arrs a' = ρ.arrs a') ∧
      (∀ x, x ∉ scalarWrites core → τ.vars x = ρ.vars x) ∧
      τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  have hE := F.degree_pos
  -- setup
  obtain ⟨ρ1, r1, v1, pm1, ml1, pl1, ar1, vr1, i1, o1⟩ := setup_run F ρ hs (ρ.vars sbR) rfl
  have sf : ∀ x ∈ [nR, dR, eR, canonical.p, canonical.modBase, canonical.exp, rTReg,
      Problem18IMPTensorGather20261002.base, Problem18IMPTensorGather20261002.degree,
      Problem18IMPTensorGather20261002.rows, Problem18IMPTensorGather20261002.strideK,
      Problem18IMPTensorGather20261002.strideI, Problem18IMPTensorGather20261002.strideJ,
      Problem18IMPTensorGather20261002.total], ρ1.vars x = ρ.vars x :=
    fun x hx => vr1 x (setup_frame x hx)
  have hA1 : GatherInput F B a b c kBank A ρ1 :=
    gatherInput_transport F hA (fun x hx hne => sf x (sideRegs_sub x hx hne))
      (ar1 _ (by decide) (by decide))
  have hT1 : GatherInput F B a b c tBank T ρ1 :=
    gatherInput_transport F hT (fun x hx hne => sf x (sideRegs_sub x hx hne))
      (ar1 _ (by decide) (by decide))
  -- sides
  obtain ⟨ρ2, r2, v2, oA2, oT2, rg2, ar2, ml2, vr2, i2, o2⟩ := sides_run F A T ρ1 v1
    ((sf _ (by simp)).trans hs.vn) ((sf _ (by simp)).trans hs.vd) ((sf _ (by simp)).trans hs.ve)
    ((sf _ (by simp)).trans hs.vmod) (by rw [sf _ (by simp)]; exact hs.vexp)
    (by rw [ml1]; exact hs.m_len) hn0 hd0 hA1 hT1 hW.sideA hW.sideB hW.wA hW.wB
  have r2f : ∀ x ∈ sideRegs, x ≠ sbR → ρ2.vars x = ρ.vars x :=
    fun x hx hne => (rg2 x hx hne).trans (sf x (sideRegs_sub x hx hne))
  have hrT2 : ρ2.vars rTReg = ρ.vars rTReg := (vr2 _ sides_frame).trans (sf _ (by simp))
  have hn2 : ρ2.vars nR = boundaryWidth a b c := (r2f _ (by decide) (by decide)).trans hs.vn
  have hd2 : ρ2.vars dR = boundaryHeight a b c := (r2f _ (by decide) (by decide)).trans hs.vd
  have he2 : ρ2.vars eR = F.e := (r2f _ (by decide) (by decide)).trans hs.ve
  have hlen2 : charTwoMemLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤
      (ρ2.arrs canonical.mem).length := by rw [ml2, ml1]; exact hs.m_len
  have hlenS : F.e + 1 + F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c) +
      F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c) ≤ (ρ2.arrs canonical.mem).length := by
    have := hlen2; unfold charTwoMemLen at this; omega
  have LG : ∀ sb : Nat, sb + F.e*gN (boundaryWidth a b c) (boundaryHeight a b c) +
      F.e*((boundaryWidth a b c + 1)*(boundaryWidth a b c + 1)) ≤
      sb + F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c) := fun sb =>
    lay _ _ _ _ _ (by simp only [sideN, k2N, tN]; omega)
  have LT : ∀ sb : Nat, sb + F.e*tN (boundaryWidth a b c) (boundaryHeight a b c) +
      F.e*(1*(boundaryWidth a b c + 1)) ≤ sb + F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c) :=
    fun sb => lay _ _ _ _ _ (by simp only [sideN, k2N]; omega)
  -- compare the Gram matrices
  obtain ⟨ρ3, r3, fl3, if3, ar3, vr3, i3, o3⟩ :=
    cmp_run F (m := boundaryWidth a b c + 1) (c := boundaryWidth a b c + 1) (sbv := ρ2.vars sbR)
      oG (Sz.ve *ₛ (n1 *ₛ n1)) gF ρ2 v2 hn2 hd2 he2 rfl (by decide)
      (fun s hs' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl|rfl|rfl
        · exact hW.cmpG (Sz.ve *ₛ (n1 *ₛ n1)) (by simp)
        · exact hW.cmpG (sbA +ₛ Sz.ve *ₛ oG) (by simp)
        · exact hW.cmpG (sbB +ₛ Sz.ve *ₛ oG) (by simp)) rfl
      (by have := LG (F.e+1)
          show F.e + 1 + F.e*gN (boundaryWidth a b c) (boundaryHeight a b c) + F.e*(((boundaryWidth a b c)+1)*((boundaryWidth a b c)+1)) ≤ _; omega)
      (by have := LG (F.e+1+F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c))
          show F.e + 1 + F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c) + F.e*gN (boundaryWidth a b c) (boundaryHeight a b c) + F.e*(((boundaryWidth a b c)+1)*((boundaryWidth a b c)+1)) ≤ _; omega)
  -- compare the t rows
  have cmpG_frame : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR,
      rTReg], x ∉ scalarWrites (Problem18PairBoundaryModeC2Core20261004.cmp oG (Sz.ve *ₛ (n1 *ₛ n1)) gF) := by
    intro x hx h
    exact cmps_frame' x hx (by simp only [cmps, scalarWrites, Finset.mem_union]; exact Or.inl h)
  have cmpT_frame2 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR,
      rTReg], x ∉ scalarWrites (Problem18PairBoundaryModeC2Core20261004.cmp oT (Sz.ve *ₛ (Cₛ 1 *ₛ n1)) tF) := by
    intro x hx h
    exact cmps_frame' x hx (by simp only [cmps, scalarWrites, Finset.mem_union]; exact Or.inr h)
  have hv3 : ValidMemory F B ρ3 := valid_of_vars F v2 ar3
    (vr3 _ (cmpG_frame _ (by simp))) (vr3 _ (cmpG_frame _ (by simp))) (vr3 _ (cmpG_frame _ (by simp)))
  obtain ⟨ρ4, r4, fl4, if4, ar4, vr4, i4, o4⟩ :=
    cmp_run F (m := 1) (c := boundaryWidth a b c + 1) (sbv := ρ3.vars sbR)
      oT (Sz.ve *ₛ (Cₛ 1 *ₛ n1)) tF ρ3 hv3
      ((vr3 _ (cmpG_frame _ (by simp))).trans hn2) ((vr3 _ (cmpG_frame _ (by simp))).trans hd2)
      ((vr3 _ (cmpG_frame _ (by simp))).trans he2) rfl (by decide)
      (fun s hs' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl|rfl|rfl
        · exact hW.cmpT (Sz.ve *ₛ (Cₛ 1 *ₛ n1)) (by simp)
        · exact hW.cmpT (sbA +ₛ Sz.ve *ₛ oT) (by simp)
        · exact hW.cmpT (sbB +ₛ Sz.ve *ₛ oT) (by simp)) rfl
      (by have := LT (F.e+1); rw [ar3]
          show F.e + 1 + F.e*tN (boundaryWidth a b c) (boundaryHeight a b c) + F.e*(1*((boundaryWidth a b c)+1)) ≤ _; omega)
      (by have := LT (F.e+1+F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c)); rw [ar3]
          show F.e + 1 + F.e*sideN (boundaryWidth a b c) (boundaryHeight a b c) + F.e*tN (boundaryWidth a b c) (boundaryHeight a b c) + F.e*(1*((boundaryWidth a b c)+1)) ≤ _; omega)
  have vr34 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, canonical.exp, nR, dR, eR, rTReg],
      ρ4.vars x = ρ2.vars x := fun x hx =>
    (vr4 x (cmpT_frame2 x hx)).trans (vr3 x (cmpG_frame x hx))
  have hgF4 : ρ4.vars gF = ρ3.vars gF := vr4 _ cmpT_frame
  have hv4 : ValidMemory F B ρ4 := valid_of_vars F v2 (by rw [ar4, ar3])
    (vr34 _ (by simp)) (vr34 _ (by simp)) (vr34 _ (by simp))
  have arr24 : ρ4.arrs = ρ2.arrs := by rw [ar4, ar3]
  have hscr : ρ4.arrs canonical.scratch = ρ2.arrs canonical.scratch := by rw [arr24]
  have hP : ρ4.arrs spanMem = ρ1.arrs spanMem := by rw [arr24, ar2 _ (by decide) (by decide)]
  -- span tests
  obtain ⟨ρ5, r5, za5, zai5, zr5, zri5, mem5, ar5, vr5, i5, o5⟩ :=
    spans_run F _ _ ρ4 hv4 ((vr34 _ (by simp)).trans hn2) ((vr34 _ (by simp)).trans hd2)
      ((vr34 _ (by simp)).trans he2)
      (by rw [vr34 _ (by simp), r2f _ (by decide) (by decide)]; exact hs.vmod)
      (by rw [vr34 _ (by simp), r2f _ (by decide) (by decide)]; exact hs.vexp)
      (by rw [hscr, (run_frame r2).2.2.1, (run_frame r1).2.2.1]; exact hs.scr_fit)
      (by rw [hP, pl1]; exact hs.p_len) (by rw [hP, pl1]; exact hs.p_word)
      (by rw [hP]; exact pm1)
      (by rw [arr24]; exact hlen2) hW.spanA hW.spanB hW.wA hW.wB
      (sideOut_arrs F oA2 (by rw [arr24])) (sideOut_arrs F oT2 (by rw [arr24]))
  -- decision
  have hpre : ∀ x ∈ [rTReg, gF, tF], ρ5.vars x = ρ4.vars x := fun x hx => vr5 x (spans_frame x hx)
  have hB1 : 1 < B := by have := F.prime.two_le; have := v2.arithmetic_word; nlinarith
  have hrT5 : ρ5.vars rTReg = ρ.vars rTReg := by
    rw [hpre _ (by simp), vr34 _ (by simp), hrT2]
  have hgF5 : ρ5.vars gF = ρ3.vars gF := by rw [hpre _ (by simp), hgF4]
  have htF5 : ρ5.vars tF = ρ4.vars tF := hpre _ (by simp)
  obtain ⟨ρ6, r6, rb6, ri6, vr6, ar6, i6, o6⟩ := combine_run ρ5 hB1 (by rw [hrT5]; exact hr)
    (by rw [hgF5]; exact fl3) (by rw [htF5]; exact fl4) za5 zr5
  have hrun : Run B core ρ ρ6 (coreCost F (boundaryWidth a b c) (boundaryHeight a b c) a b c) :=
    (r1.seq (r2.seq ((r3.seq r4).seq (r5.seq r6)))).mono (by unfold coreCost; omega)
  refine ⟨ρ6, hrun, rb6, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · have eG : ρ3.vars gF = 1 ↔ gramOf (Problem18DimensionOneBoundary20260930.matrixOf (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor (sortOrder a b c) A hA.first)) = gramOf (Problem18DimensionOneBoundary20260930.matrixOf (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor (sortOrder a b c) T hA.first)) := by
      rw [if3, show Sz.value oG (boundaryWidth a b c) (boundaryHeight a b c) F.e (ρ2.vars sbR) = gN (boundaryWidth a b c) (boundaryHeight a b c) from rfl, oA2.gram, oT2.gram]
    have eT : ρ4.vars tF = 1 ↔ tvec (Problem18DimensionOneBoundary20260930.matrixOf (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor (sortOrder a b c) A hA.first)) = tvec (Problem18DimensionOneBoundary20260930.matrixOf (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor (sortOrder a b c) T hA.first)) := by
      rw [if4, show Sz.value oT (boundaryWidth a b c) (boundaryHeight a b c) F.e (ρ3.vars sbR) = tN (boundaryWidth a b c) (boundaryHeight a b c) from rfl,
        (sideOut_arrs F oA2 (τ' := ρ3) (by rw [ar3])).trow, (sideOut_arrs F oT2 (τ' := ρ3) (by rw [ar3])).trow]
      constructor
      · intro h; funext k; exact congrFun (congrFun h 0) k
      · intro h; rw [h]
    rw [ri6, hrT5, hgF5, htF5, eG, eT, zai5, zri5,
      Mathproof.Problem18PairBoundaryModeCharTwoMath20261004.queryCheck_iff _ _ hsrc, ← hrT]
  · intro a' h1 h2 h3
    rw [ar6, ar5 a' h2 h3, arr24, ar2 a' h1 h3, ar1 a' h1 h2]
  · rw [i6, i5, i4, i3, i2, i1]
  · rw [o6, o5, o4, o3, o2, o1]

end Mathproof.Problem18PairBoundaryModeC2Main20261004

namespace Mathproof.Problem18PairBoundaryModeCharTwo20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003 (renameCom renameEnv rename_run
  boundaryWidth boundaryHeight)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Glue20261004
open Mathproof.Problem18PairBoundaryModeC2Gather20261004
open Mathproof.Problem18PairBoundaryModeC2Core20261004
open Mathproof.Problem18PairBoundaryModeC2Finish20261004
open Mathproof.Problem18PairBoundaryModeC2Main20261004

def modeSwap : String ≃ String := Equiv.swap canonical.mem modeMem

/-- The characteristic-two mode tail. -/
noncomputable def charTwoMode : Com := renameCom modeSwap core

abbrev modeResult : String := Mathproof.Problem18PairBoundaryModeUnitary20261004.modeResult

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [BEq K] [LawfulBEq K]
  (F : FieldPresentation K)

/-- Concrete facts at the start of the tail (real names). -/
structure CharTwoInput (B a b c : Nat) (σ : Env) : Prop where
  vn : σ.vars nR = boundaryWidth a b c
  vd : σ.vars dR = boundaryHeight a b c
  ve : σ.vars eR = F.e
  vp : σ.vars canonical.p = F.p
  vmod : σ.vars canonical.modBase = 0
  vexp : σ.vars canonical.exp < B
  arith : (F.p+1)^2 < B
  inv : (F.p+1)^(F.e+1) < B
  scr_word : (σ.arrs canonical.scratch).length < B
  scr_fit : 16*(F.e+1) ≤ (σ.arrs canonical.scratch).length
  nat_len : F.e ≤ (σ.arrs canonical.mem).length
  nat_mod : ∀ i (hi : i < F.e), (σ.arrs canonical.mem).getD i 0 = (F.modulus ⟨i, hi⟩).val
  m_len : charTwoMemLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ (σ.arrs modeMem).length
  m_word : (σ.arrs modeMem).length < B
  m_zero : ∀ j, (σ.arrs modeMem).getD j 0 = 0
  p_len : charTwoSpanLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ (σ.arrs spanMem).length
  p_word : (σ.arrs spanMem).length < B
  w_pos : 0 < boundaryWidth a b c
  h_pos : 0 < boundaryHeight a b c
  words : C2Words B (boundaryWidth a b c) (boundaryHeight a b c) F.e

theorem swap_arr_mem (σ : Env) : (renameEnv modeSwap σ).arrs canonical.mem = σ.arrs modeMem := by
  show σ.arrs (modeSwap.symm canonical.mem) = _; simp [modeSwap]
theorem swap_arr_mode (σ : Env) : (renameEnv modeSwap σ).arrs modeMem = σ.arrs canonical.mem := by
  show σ.arrs (modeSwap.symm modeMem) = _; simp [modeSwap]
theorem swap_arr_other (σ : Env) (a : String) (h1 : a ≠ canonical.mem) (h2 : a ≠ modeMem) :
    (renameEnv modeSwap σ).arrs a = σ.arrs a := by
  show σ.arrs (modeSwap.symm a) = _; simp [modeSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The characteristic-two tail decides the frozen characteristic-two query. -/
theorem charTwoMode_run [CharP K 2] {B a b c : Nat} (A T : RectTensor a b c K) (σ : Env)
    (h : CharTwoInput F B a b c σ)
    (hA : GatherInput F B a b c kBank A σ) (hT : GatherInput F B a b c tBank T σ)
    (hr : σ.vars rTReg = 0 ∨ σ.vars rTReg = 1)
    (hrT : σ.vars rTReg = 1 ↔ Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram false 0
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) T hA.first)) = true)
    (hsrc : Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck
      (Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A hA.first)) = true) :
    ∃ τ, Run B charTwoMode σ τ (coreCost F (boundaryWidth a b c) (boundaryHeight a b c) a b c) ∧
      (τ.vars modeResult = 0 ∨ τ.vars modeResult = 1) ∧
      (τ.vars modeResult = 1 ↔ Problem18CharTwoBooleanQuery20261001.queryCheck
        (Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) A hA.first))
        (Problem18DimensionOneBoundary20260930.matrixOf
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) T hA.first)) = true) ∧
      (∀ a', a' ≠ modeMem → a' ≠ spanMem → a' ≠ canonical.scratch → τ.arrs a' = σ.arrs a') ∧
      (∀ x, x ∉ scalarWrites charTwoMode → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let ρ := renameEnv modeSwap σ
  have hs : CoreStart F B (boundaryWidth a b c) (boundaryHeight a b c) ρ := by
    refine ⟨h.vn, h.vd, h.ve, h.vp, h.vmod, h.vexp, h.arith, h.inv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [swap_arr_other σ _ (by decide) (by decide)]; exact h.scr_word
    · rw [swap_arr_other σ _ (by decide) (by decide)]; exact h.scr_fit
    · rw [swap_arr_mode]; exact h.nat_len
    · intro i hi; rw [swap_arr_mode]; exact h.nat_mod i hi
    · rw [swap_arr_mem]; exact h.m_len
    · rw [swap_arr_mem]; exact h.m_word
    · intro j; rw [swap_arr_mem]; exact h.m_zero j
    · rw [swap_arr_other σ _ (by decide) (by decide)]; exact h.p_len
    · rw [swap_arr_other σ _ (by decide) (by decide)]; exact h.p_word
  have hA' : GatherInput F B a b c kBank A ρ :=
    gatherInput_transport F hA (fun _ _ _ => rfl) (swap_arr_other σ _ (by decide) (by decide))
  have hT' : GatherInput F B a b c tBank T ρ :=
    gatherInput_transport F hT (fun _ _ _ => rfl) (swap_arr_other σ _ (by decide) (by decide))
  have hrT' : ρ.vars rTReg = 1 ↔ Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck
      (Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) T hA'.first)) = true := by
    show σ.vars rTReg = 1 ↔ _
    rw [hrT, Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_eq]
    rfl
  obtain ⟨τc, r, hb, hres, harr, hvars, hi, ho⟩ :=
    core_run F A T ρ hs h.w_pos h.h_pos hA' hT' h.words hr hrT' hsrc
  refine ⟨renameEnv modeSwap τc, ?_, hb, hres, ?_, ?_, hi, ho⟩
  · have := rename_run modeSwap r
    rwa [show renameEnv modeSwap ρ = σ from swap_involutive _ _ σ] at this
  · intro a' h1 h2 h3
    by_cases hm : a' = canonical.mem
    · subst hm
      rw [swap_arr_mem, harr _ (by decide) (by decide) (by decide), swap_arr_mode]
    · rw [swap_arr_other _ _ hm h1, harr _ hm h2 h3, swap_arr_other _ _ hm h1]
  · intro x hx
    unfold charTwoMode at hx
    rw [scalarWrites_rename] at hx
    exact hvars x hx

end Mathproof.Problem18PairBoundaryModeCharTwo20261004
end

-- Module 1650/1686: Mathproof.Meta.Problem18PairBoundaryModeCost20261004
section
/-!
# Pair boundary modes: polynomial cost bounds

`unitaryCost` and `coreCost` (the cost of `charTwoMode`) are bounded by
`C * (e + p.size + q.size + a + b + c + 1)^D` with explicit `C`, `D`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeCost20261004

open Problem18AllFormatRoot20260930
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Calls20261004
open Mathproof.Problem18PairBoundaryModeC2Side20261004
open Mathproof.Problem18PairBoundaryModeC2Span20261004
open Mathproof.Problem18PairBoundaryModeC2Core20261004
open Mathproof.Problem18PairBoundaryModeC2Finish20261004

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

theorem side_consts :
    asgCost (fillArgs (atW oOne) (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vd))) +
    asgCost (fillArgs (atW oU) (Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vn))) +
    asgCost (trArgs (atW oX) (atW oXT) Sz.vd Sz.vn) +
    asgCost (prodArgs (atW oXT) (atW oX) (atW oS) (atW oK2) Sz.vn Sz.vd Sz.vn) +
    asgCost (prodArgs (atW oOne) (atW oX) (atW oW) (atW oK2) (Cₛ 1) Sz.vd Sz.vn) +
    asgCost (krArgs (atW oS) (atW oU) (atW oK1)) +
    asgCost (trArgs (atW oU) (atW oUT) n1 Sz.vn) +
    asgCost (prodArgs (atW oU) (atW oUT) (atW oG) (atW oK2) n1 Sz.vn n1) +
    asgCost (prodArgs (atW oW) (atW oUT) (atW oT) (atW oK2) (Cₛ 1) Sz.vn n1) +
    (Sz.expr (atW oX)).size ≤ 2000 := by decide

theorem core_consts :
    asgCost mcArgs + (Sz.expr sbA).size + (Sz.expr sbB).size +
    asgCost (cmpArgs oG (Sz.ve *ₛ (n1 *ₛ n1))) + asgCost (cmpArgs oT (Sz.ve *ₛ (Cₛ 1 *ₛ n1))) +
    asgCost zArgs + asgCost cArgs + asgCost qArgs ≤ 2000 := by decide

theorem pow_mono_M {M : Nat} (hM : 1 ≤ M) {i j : Nat} (h : i ≤ j) : M^i ≤ M^j :=
  Nat.pow_le_pow_right hM h

theorem prod_le {e m q p M : Nat} (he : e+1 ≤ M) (hm : m ≤ M) (hq : q ≤ M) (hp : p ≤ M) :
    Problem18IMPMatrixProductLoop20261001.cost e m q p ≤ 20000*M^5 := by
  unfold Problem18IMPMatrixProductLoop20261001.cost
  have hM : 1 ≤ M := by omega
  calc m*p*((38+10000*(e+1)^2+2000*(e+1))*q+2000*(e+1)+110)+150
      ≤ M*M*((38+10000*M^2+2000*M)*M+2000*M+110)+150 := by gcongr
    _ ≤ 20000*M^5 := by
      have h1 := pow_mono_M hM (show 1 ≤ 5 by omega)
      have h2 := pow_mono_M hM (show 2 ≤ 5 by omega)
      have h3 := pow_mono_M hM (show 3 ≤ 5 by omega)
      have h4 := pow_mono_M hM (show 4 ≤ 5 by omega)
      have h0 := pow_mono_M hM (show 0 ≤ 5 by omega)
      simp only [pow_zero, pow_one] at h0 h1
      ring_nf; ring_nf at h2 h3 h4; nlinarith

theorem loop_le {e n M : Nat} (he : e+1 ≤ M) (hn : n ≤ M) :
    Problem18IMPBoundaryKrylov20261001.loopCost e n n ≤ 30000*M^6 := by
  unfold Problem18IMPBoundaryKrylov20261001.loopCost Problem18IMPBoundaryKrylov20261001.stepCost
  have hM : 1 ≤ M := by omega
  have hp := prod_le he hn hn (show 1 ≤ M by omega)
  have h1 := pow_mono_M hM (show 1 ≤ 6 by omega)
  have h0 := pow_mono_M hM (show 0 ≤ 6 by omega)
  simp only [pow_zero, pow_one] at h0 h1
  calc (Problem18IMPMatrixProductLoop20261001.cost e n n 1 + 40 + 4) * n + 20
      ≤ (20000*M^5 + 44) * M + 20 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) hn) _
    _ = 20000*M^6 + 44*M + 20 := by ring
    _ ≤ 30000*M^6 := by omega

theorem macro_le {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) {M : Nat}
    (he : F.e+1 ≤ M) (hp : F.p.size+1 ≤ M) :
    Problem18IMPConcreteEliminationBounds20261001.macroBudget F ≤ 2100000*M^4 := by
  unfold Problem18IMPConcreteEliminationBounds20261001.macroBudget
  have hM : 1 ≤ M := by omega
  calc 1+2000*(F.e+1)+10000*(F.e+1)^2+1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)
      ≤ 1+2000*M+10000*M^2+1000000*M^2*(M*M+1) := by
        gcongr
        omega
    _ ≤ 2100000*M^4 := by
      have h1 := pow_mono_M hM (show 1 ≤ 4 by omega)
      have h2 := pow_mono_M hM (show 2 ≤ 4 by omega)
      have h0 := pow_mono_M hM (show 0 ≤ 4 by omega)
      simp only [pow_zero, pow_one] at h0 h1
      ring_nf; ring_nf at h2; nlinarith

section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem sideCost_le {n d cg M : Nat} (he : F.e+1 ≤ M) (hn : n+1 ≤ M) (hd : d+1 ≤ M) :
    sideCost F n d cg ≤ 2000 + cg + 200000*M^6 := by
  have hM : 1 ≤ M := by omega
  have hc := side_consts
  have p1 := prod_le (show F.e+1 ≤ M from he) (show n ≤ M by omega) (show d ≤ M by omega) (show n ≤ M by omega)
  have p2 := prod_le (show F.e+1 ≤ M from he) (show 1 ≤ M by omega) (show d ≤ M by omega) (show n ≤ M by omega)
  have p3 := prod_le (show F.e+1 ≤ M from he) (show n+1 ≤ M by omega) (show n ≤ M by omega) (show n+1 ≤ M by omega)
  have p4 := prod_le (show F.e+1 ≤ M from he) (show 1 ≤ M by omega) (show n ≤ M by omega) (show n+1 ≤ M by omega)
  have lk := loop_le (show F.e+1 ≤ M from he) (show n ≤ M by omega)
  have e2 : F.e*(1*d) ≤ M^6 := by
    calc F.e*(1*d) ≤ M*(1*M) := by gcongr <;> omega
      _ = M^2 := by ring
      _ ≤ M^6 := pow_mono_M hM (by omega)
  have e2' : F.e*(1*n) ≤ M^6 := by
    calc F.e*(1*n) ≤ M*(1*M) := by gcongr <;> omega
      _ = M^2 := by ring
      _ ≤ M^6 := pow_mono_M hM (by omega)
  have e3 : F.e*(d*n) ≤ M^6 := by
    calc F.e*(d*n) ≤ M*(M*M) := by gcongr <;> omega
      _ = M^3 := by ring
      _ ≤ M^6 := pow_mono_M hM (by omega)
  have e3' : F.e*((n+1)*n) ≤ M^6 := by
    calc F.e*((n+1)*n) ≤ M*(M*M) := by gcongr <;> omega
      _ = M^3 := by ring
      _ ≤ M^6 := pow_mono_M hM (by omega)
  have m5 : M^5 ≤ M^6 := pow_mono_M hM (by omega)
  have m0 : 1 ≤ M^6 := by have := pow_mono_M hM (show 0 ≤ 6 by omega); simpa using this
  unfold sideCost
  omega

theorem spanCost_le {n d M : Nat} (he : F.e+1 ≤ M) (hp : F.p.size+1 ≤ M) (hn : n+1 ≤ M) (hd : d+1 ≤ M) :
    spanCost F n d ≤ asgCost zArgs + asgCost cArgs + asgCost qArgs + 3000000000*M^7 := by
  have hM : 1 ≤ M := by omega
  have hmem := Problem18IMPConcreteEliminationBounds20261001.membership_cost F q d n
  have hmac := macro_le F he hp
  have hb : 1250*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(d+1)*(n+1)^2 ≤
      2625000000*M^7 := by
    calc 1250*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(d+1)*(n+1)^2
        ≤ 1250*(2100000*M^4)*M*M^2 := by gcongr
      _ = 2625000000*M^7 := by ring
  have e1 : F.e*5 ≤ 5*M^7 := by
    have : M ≤ M^7 := by simpa using pow_mono_M hM (show 1 ≤ 7 by omega)
    omega
  have e2 : F.e*(d+n*d) ≤ 2*M^7 := by
    calc F.e*(d+n*d) ≤ M*(M+M*M) := by gcongr <;> omega
      _ = M^2 + M^3 := by ring
      _ ≤ M^7 + M^7 := Nat.add_le_add (pow_mono_M hM (by omega)) (pow_mono_M hM (by omega))
      _ = 2*M^7 := by ring
  have m0 : 1 ≤ M^7 := by have := pow_mono_M hM (show 0 ≤ 7 by omega); simpa using this
  unfold spanCost
  have := le_trans hmem hb
  omega

theorem coreCost_le {n d a b c M : Nat} (he : F.e+1 ≤ M) (hp : F.p.size+1 ≤ M)
    (hn : n+1 ≤ M) (hd : d+1 ≤ M) (hx : a*b*c*F.e ≤ M^2) :
    coreCost F n d a b c ≤ 10000000000*M^7 := by
  have hM : 1 ≤ M := by omega
  have hc := core_consts
  have hs := sideCost_le F (cg := 1 + (Sz.expr (atW oX)).size + 210*(a*b*c*F.e+1)) he hn hd
  have hsp := spanCost_le F he hp hn hd
  have hsc := side_consts
  have m6 : M^6 ≤ M^7 := pow_mono_M hM (by omega)
  have m2 : M^2 ≤ M^7 := pow_mono_M hM (by omega)
  have m1 : M ≤ M^7 := by simpa using pow_mono_M hM (show 1 ≤ 7 by omega)
  have m0 : 1 ≤ M^7 := by have := pow_mono_M hM (show 0 ≤ 7 by omega); simpa using this
  have g1 : F.e*((n+1)*(n+1)) ≤ M^7 := by
    calc F.e*((n+1)*(n+1)) ≤ M*(M*M) := by gcongr <;> omega
      _ = M^3 := by ring
      _ ≤ M^7 := pow_mono_M hM (by omega)
  have g2 : F.e*(1*(n+1)) ≤ M^7 := by
    calc F.e*(1*(n+1)) ≤ M*(1*M) := by gcongr <;> omega
      _ = M^2 := by ring
      _ ≤ M^7 := pow_mono_M hM (by omega)
  unfold coreCost spansCost sidesCost
  omega

end

/-- The pair-program budget variable. -/
def budgetN (e ps qs a b c : Nat) : Nat := e + ps + qs + a + b + c + 1

theorem cells_le {n d a b c : Nat} (hcells : a*b*c = d*n) (hd : 0 < d) : n ≤ a*b*c := by
  rw [hcells]; exact Nat.le_mul_of_pos_left n hd

theorem abc_le (e ps qs a b c : Nat) : a*b*c ≤ (budgetN e ps qs a b c)^3 := by
  unfold budgetN
  have ha : a ≤ e + ps + qs + a + b + c + 1 := by omega
  have hb : b ≤ e + ps + qs + a + b + c + 1 := by omega
  have hc : c ≤ e + ps + qs + a + b + c + 1 := by omega
  calc a*b*c ≤ (e + ps + qs + a + b + c + 1)*(e + ps + qs + a + b + c + 1)*(e + ps + qs + a + b + c + 1) := by
        gcongr
    _ = _ := by ring

/-- Cost bound of the characteristic-two tail. -/
theorem charTwoCost_bound {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    {n d a b c : Nat} (qs : Nat) (hcells : a*b*c = d*n) (hn : 0 < n) (hd : 0 < d) :
    coreCost F n d a b c ≤ 781250000000000 * (budgetN F.e F.p.size qs a b c)^21 := by
  set N := budgetN F.e F.p.size qs a b c with hN
  have hN1 : 1 ≤ N := by simp [hN, budgetN]
  have hX := abc_le F.e F.p.size qs a b c
  rw [← hN] at hX
  have hnX := cells_le hcells hd
  have hdX := cells_le (n := d) (d := n) (by rw [hcells, Nat.mul_comm]) hn
  have he : F.e ≤ N := by simp only [hN, budgetN]; omega
  have hp : F.p.size ≤ N := by simp only [hN, budgetN]; omega
  set M := F.e + F.p.size + a*b*c + 2 with hM
  have h1 := coreCost_le F (M := M) (n := n) (d := d) (a := a) (b := b) (c := c)
    (by omega) (by omega) (by omega) (by omega)
    (by calc a*b*c*F.e ≤ M*M := Nat.mul_le_mul (by omega) (by omega)
          _ = M^2 := by ring)
  have hN3 : N ≤ N^3 := by simpa using pow_mono_M hN1 (show 1 ≤ 3 by omega)
  have hone : 1 ≤ N^3 := by simpa using pow_mono_M hN1 (show 0 ≤ 3 by omega)
  have hMN : M ≤ 5*N^3 := by omega
  calc coreCost F n d a b c ≤ 10000000000*M^7 := h1
    _ ≤ 10000000000*(5*N^3)^7 := by gcongr
    _ = 781250000000000 * N^21 := by ring

/-- The fixed syntax-size constant of the unitary tail. -/
def unitaryConst : Nat :=
  (Mathproof.Problem18PairBoundaryModeUnitary20261004.ex
      Mathproof.Problem18PairBoundaryModeUnitary20261004.cntSize).size +
    (Mathproof.Problem18PairBoundaryModeUnitary20261004.ex
      Mathproof.Problem18PairBoundaryModeUnitary20261004.o1Size).size +
    (Mathproof.Problem18PairBoundaryModeUnitary20261004.ex
      Mathproof.Problem18PairBoundaryModeUnitary20261004.o2Size).size

/-- Cost bound of the unitary tail. -/
theorem unitaryCost_bound {n d a b c e : Nat} (ps qs : Nat) (hcells : a*b*c = d*n) (hd : 0 < d) :
    Mathproof.Problem18PairBoundaryModeUnitary20261004.unitaryCost n e ≤
      (3000 + unitaryConst) * (budgetN e ps qs a b c)^7 := by
  set N := budgetN e ps qs a b c with hN
  have hN1 : 1 ≤ N := by simp [hN, budgetN]
  have hX := abc_le e ps qs a b c
  rw [← hN] at hX
  have hnX := cells_le hcells hd
  have he : e ≤ N := by simp only [hN, budgetN]; omega
  have hone : 1 ≤ N^3 := by simpa using pow_mono_M hN1 (show 0 ≤ 3 by omega)
  have hcap : Problem18IMPBoundaryCyclicLayout20261002.capacity n * e ≤ 3*N^7 := by
    unfold Problem18IMPBoundaryCyclicLayout20261002.capacity
    calc (n*n+n+1)*e ≤ (N^3*N^3+N^3+N^3)*N := by gcongr <;> omega
      _ = N^7 + 2*N^4 := by ring
      _ ≤ N^7 + 2*N^7 := by gcongr N^7 + 2*?_; exact pow_mono_M hN1 (by omega)
      _ = 3*N^7 := by ring
  have h7 : 1 ≤ N^7 := by simpa using pow_mono_M hN1 (show 0 ≤ 7 by omega)
  unfold Mathproof.Problem18PairBoundaryModeUnitary20261004.unitaryCost
  have hk : unitaryConst ≤ unitaryConst * N^7 := Nat.le_mul_of_pos_right _ h7
  unfold unitaryConst at hk ⊢
  nlinarith

end Mathproof.Problem18PairBoundaryModeCost20261004
end

-- Module 1651/1686: Mathproof.Meta.Problem18PairBoundaryModeBridge20261004
section
/-!
# Pair boundary modes: bridges to the pair semantics

The characteristic-two tail stated against `modeAnswer false 2` and the
`stageGram`/`firstCheck` facts that PAIR-BOUNDARY's prefix provides.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryModeBridge20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth boundaryHeight)
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Gather20261004
open Mathproof.Problem18PairBoundaryModeC2Core20261004
open Mathproof.Problem18PairBoundaryModeC2Finish20261004
open Mathproof.Problem18PairBoundaryModeCharTwo20261004

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [BEq K] [LawfulBEq K]

/-- `firstCheck` in the orthogonal mode is the orthogonal source check of the matrix. -/
theorem firstCheck_false_iff {n d : Nat} (q : Nat) (s : RectTensor 1 n d K) (hnd : n ≤ d) :
    Problem18BoundaryRawChecks20261001.firstCheck false q s =
      Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck
        (Problem18DimensionOneBoundary20260930.matrixOf s) := by
  simp [Problem18BoundaryRawChecks20261001.firstCheck, Problem18BoundaryRawChecks20261001.orientedCheck,
    hnd, Problem18BoundaryRawChecks20261001.rawCheck,
    Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck]

/-- The characteristic-two pair bit is the frozen characteristic-two query. -/
theorem modeAnswer_charTwo {n d : Nat} (q : Nat) (sA sT : RectTensor 1 n d K) :
    Problem18PairBoundarySemantics20261004.modeAnswer false 2 q sA sT =
      Problem18CharTwoBooleanQuery20261001.queryCheck
        (Problem18DimensionOneBoundary20260930.matrixOf sA)
        (Problem18DimensionOneBoundary20260930.matrixOf sT) := by
  simp [Problem18PairBoundarySemantics20261004.modeAnswer]

theorem boundaryGram_false (q q' : Nat) {n d : Nat} (s : RectTensor 1 n d K) :
    Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram false q s =
      Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram false q' s := rfl

/-- The characteristic-two tail in the form consumed by the pair assembly. -/
theorem charTwoMode_answer [CharP K 2] (F : FieldPresentation K) {B a b c : Nat} (q : Nat)
    (A T : RectTensor a b c K) (σ : Env)
    (h : CharTwoInput F B a b c σ)
    (hA : GatherInput F B a b c kBank A σ) (hT : GatherInput F B a b c tBank T σ)
    (hr : σ.vars rTReg = 0 ∨ σ.vars rTReg = 1)
    (hrT : σ.vars rTReg = 1 ↔ Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (Problem18PairBoundaryStage20261004.stageGram false q T hA.first) = true)
    (hfirst : Problem18BoundaryRawChecks20261001.firstCheck false q
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A hA.first) = true) :
    ∃ τ, Run B charTwoMode σ τ (coreCost F (boundaryWidth a b c) (boundaryHeight a b c) a b c) ∧
      (τ.vars modeResult = 0 ∨ τ.vars modeResult = 1) ∧
      (τ.vars modeResult = 1 ↔ Problem18PairBoundarySemantics20261004.modeAnswer false 2 q
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A hA.first)
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) T hA.first) = true) ∧
      (∀ a', a' ≠ modeMem → a' ≠ spanMem → a' ≠ canonical.scratch → τ.arrs a' = σ.arrs a') ∧
      (∀ x, x ∉ scalarWrites charTwoMode → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hnd := (sorted_shape a b c).2
  have hsrc := (firstCheck_false_iff q _ hnd).symm.trans hfirst
  obtain ⟨τ, r, hb, hres, rest⟩ := charTwoMode_run F A T σ h hA hT hr hrT hsrc
  refine ⟨τ, r, hb, ?_, rest⟩
  rw [hres, modeAnswer_charTwo]

end Mathproof.Problem18PairBoundaryModeBridge20261004
end

-- Module 1652/1686: Mathproof.Meta.Problem18PairBoundaryModeWords20261004
section
/-!
# Pair boundary modes: discharging the word bounds

Every size expression is bounded by `(V+6)^(nodes)`, where `V` dominates the
dimensions and the side base. `c2words_of_bound` turns one plain inequality
`(12*(n+d+e+1)^3 + 6)^120 < B` into all characteristic-two word bounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryModeWords20261004

open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Side20261004
open Mathproof.Problem18PairBoundaryModeC2Span20261004
open Mathproof.Problem18PairBoundaryModeC2Core20261004
open Mathproof.Problem18PairBoundaryModeC2Finish20261004

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

def nodes : Sz → Nat
  | .add a b => nodes a + nodes b + 1
  | .mul a b => nodes a + nodes b + 1
  | _ => 1

def litsB : Sz → Bool
  | .lit c => decide (c ≤ 5)
  | .add a b => litsB a && litsB b
  | .mul a b => litsB a && litsB b
  | _ => true

def lits (s : Sz) : Prop := litsB s = true

theorem majorant_le (s : Sz) (hs : lits s) {n d e b V : Nat}
    (hn : n ≤ V) (hd : d ≤ V) (he : e ≤ V) (hb : b ≤ V) :
    Sz.majorant s n d e b ≤ (V+6)^(nodes s) := by
  induction s with
  | lit c => simp only [lits, litsB, decide_eq_true_eq] at hs; simp only [Sz.majorant, nodes, pow_one]; omega
  | vn => simp only [Sz.majorant, nodes, pow_one]; omega
  | vd => simp only [Sz.majorant, nodes, pow_one]; omega
  | ve => simp only [Sz.majorant, nodes, pow_one]; omega
  | vsb => simp only [Sz.majorant, nodes, pow_one]; omega
  | add a c ha hc =>
    simp only [lits, litsB, Bool.and_eq_true] at hs
    have h1 := ha hs.1; have h2 := hc hs.2
    simp only [Sz.majorant, nodes]
    have p1 : (V+6)^(nodes a) ≤ (V+6)^(nodes a + nodes c) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have p2 : (V+6)^(nodes c) ≤ (V+6)^(nodes a + nodes c) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ]
    have : 2 ≤ V + 6 := by omega
    nlinarith
  | mul a c ha hc =>
    simp only [lits, litsB, Bool.and_eq_true] at hs
    have h1 := ha hs.1; have h2 := hc hs.2
    simp only [Sz.majorant, nodes]
    rw [pow_succ, pow_add]
    calc Sz.majorant a n d e b * Sz.majorant c n d e b
        ≤ (V+6)^(nodes a) * (V+6)^(nodes c) := Nat.mul_le_mul h1 h2
      _ ≤ (V+6)^(nodes a) * (V+6)^(nodes c) * (V+6) := Nat.le_mul_of_pos_right _ (by omega)

/-- All size syntax used by the characteristic-two tail. -/
def allSz : List Sz :=
  [atW oOne, atW oXT, atW oX, atW oS, atW oW, atW oU, atW oK1, atW oUT, atW oG, atW oT, atW oK2,
   Sz.vn, Sz.vd, Cₛ 1, n1, Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vd), Sz.ve *ₛ (Cₛ 1 *ₛ Sz.vn),
   Sz.ve *ₛ (Sz.vd *ₛ Sz.vn), Sz.ve *ₛ (n1 *ₛ Sz.vn),
   wsSz, z5, dataSz, dstSz, sbA, sbB,
   Sz.ve *ₛ (n1 *ₛ n1), sbA +ₛ Sz.ve *ₛ oG, sbB +ₛ Sz.ve *ₛ oG,
   Sz.ve *ₛ (Cₛ 1 *ₛ n1), sbA +ₛ Sz.ve *ₛ oT, sbB +ₛ Sz.ve *ₛ oT]

theorem allSz_ok : ∀ s ∈ allSz, litsB s = true ∧ nodes s ≤ 120 := by decide

/-- The dominating value. -/
def domV (n d e : Nat) : Nat := e + 1 + e*sideN n d + n + d

theorem sideN_le (n d : Nat) : sideN n d ≤ 10*(n+d+1)^2 := by
  simp only [sideN, k2N, tN, gN, utN, k1N, uN, wN, sN, xN]
  nlinarith

theorem domV_le (n d e : Nat) : domV n d e ≤ 12*(n+d+e+1)^3 := by
  unfold domV
  have h := sideN_le n d
  have h1 : e*sideN n d ≤ e*(10*(n+d+1)^2) := Nat.mul_le_mul_left _ h
  have h2 : e*(10*(n+d+1)^2) ≤ 10*(n+d+e+1)^3 := by
    have : e ≤ n+d+e+1 := by omega
    have : (n+d+1)^2 ≤ (n+d+e+1)^2 := Nat.pow_le_pow_left (by omega) 2
    calc e*(10*(n+d+1)^2) ≤ (n+d+e+1)*(10*(n+d+e+1)^2) := by gcongr
      _ = 10*(n+d+e+1)^3 := by ring
  have h3 : e + 1 + n + d ≤ 2*(n+d+e+1)^3 := by
    have : n+d+e+1 ≤ (n+d+e+1)^3 := by
      calc n+d+e+1 = (n+d+e+1)^1 := by ring
        _ ≤ (n+d+e+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

theorem maj_of {B n d e b : Nat} (s : Sz) (hs : s ∈ allSz) (hb : b ≤ domV n d e)
    (hB : (12*(n+d+e+1)^3 + 6)^120 < B) : Sz.majorant s n d e b < B := by
  obtain ⟨hl, hk⟩ := allSz_ok s hs
  have hV := domV_le n d e
  have h1 := majorant_le s hl (n := n) (d := d) (e := e) (b := b) (V := domV n d e)
    (by unfold domV; omega) (by unfold domV; omega) (by unfold domV; omega) hb
  calc Sz.majorant s n d e b ≤ (domV n d e + 6)^(nodes s) := h1
    _ ≤ (12*(n+d+e+1)^3 + 6)^(nodes s) := by gcongr
    _ ≤ (12*(n+d+e+1)^3 + 6)^120 := Nat.pow_le_pow_right (by omega) hk
    _ < B := hB

theorem small_of {B W : Nat} (x : Nat) (hx : x ≤ W^4) (hW : 1 ≤ W) (hB : W^120 < B) : x < B := by
  have : W^4 ≤ W^120 := Nat.pow_le_pow_right hW (by omega)
  omega

/-- One plain inequality gives every characteristic-two word bound. -/
theorem c2words_of_bound {B n d e : Nat} (hB : (12*(n+d+e+1)^3 + 6)^120 < B) :
    C2Words B n d e := by
  have hV := domV_le n d e
  have hA : e + 1 ≤ domV n d e := by unfold domV; omega
  have hBb : e + 1 + e*sideN n d ≤ domV n d e := by unfold domV; omega
  have z0 : 0 ≤ domV n d e := Nat.zero_le _
  have M := fun (s : Sz) (hs : s ∈ allSz) (b : Nat) (hb : b ≤ domV n d e) =>
    maj_of (B := B) s hs hb hB
  obtain ⟨W, hWdef⟩ : ∃ W, W = 12*(n+d+e+1)^3 + 6 := ⟨_, rfl⟩
  rw [← hWdef] at hB
  have hVW : domV n d e + 6 ≤ W := by omega
  have hW6 : 6 ≤ W := by omega
  have hnW : n ≤ W := by unfold domV at hVW; omega
  have hdW : d ≤ W := by unfold domV at hVW; omega
  have heW : e ≤ W := by unfold domV at hVW; omega
  have p2 : W*W ≤ W^4 := by
    calc W*W = W^2 := by ring
      _ ≤ W^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have p3 : 6*(W*W*W) ≤ W^4 := by
    calc 6*(W*W*W) ≤ W*(W*W*W) := Nat.mul_le_mul_right _ hW6
      _ = W^4 := by ring
  have q1 : 6*W ≤ W*W := Nat.mul_le_mul_right _ hW6
  have q2 : 6*(W*W) ≤ W*W*W := by
    calc 6*(W*W) ≤ W*(W*W) := Nat.mul_le_mul_right _ hW6
      _ = W*W*W := by ring
  have side : ∀ sb, sb ≤ domV n d e → SideWords B n d e sb := by
    intro sb hsb
    refine ⟨M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb,
      M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb,
      M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb,
      M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb,
      M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, ?_⟩
    apply small_of (W := W) _ _ (by omega) hB
    have : (n+1)*(n+1) ≤ W*W := Nat.mul_le_mul (by unfold domV at hVW; omega) (by unfold domV at hVW; omega)
    omega
  have span : ∀ sb, sb ≤ domV n d e → SpanWords B n d e sb := by
    intro sb hsb
    have hsbW : sb ≤ W := by omega
    refine ⟨M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb,
      M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, M _ (by simp [allSz]) _ hsb, ?_, ?_⟩
    · apply small_of (W := W) _ _ (by omega) hB
      have : n*d ≤ W*W := Nat.mul_le_mul hnW hdW
      have : W*W ≤ W*W*W := Nat.le_mul_of_pos_right _ (by omega)
      unfold spanSlots; omega
    · apply small_of (W := W) _ _ (by omega) hB
      have h1 : e*(d+n*d) ≤ W*(W+W*W) := Nat.mul_le_mul heW (Nat.add_le_add hdW (Nat.mul_le_mul hnW hdW))
      have h2 : W*(W+W*W) = W*W + W*W*W := by ring
      have h3 : e*5 ≤ W*5 := Nat.mul_le_mul_right _ heW
      have : W*W ≤ W*W*W := Nat.le_mul_of_pos_right _ (by omega)
      have : W ≤ W*W := Nat.le_mul_of_pos_right _ (by omega)
      omega
  refine ⟨side _ hA, side _ hBb, span _ hA, span _ hBb, M _ (by simp [allSz]) 0 z0, M _ (by simp [allSz]) 0 z0,
    ?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact M _ (by simp [allSz]) 0 z0
    · exact M _ (by simp [allSz]) 0 z0
    · exact M _ (by simp [allSz]) 0 z0
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact M _ (by simp [allSz]) 0 z0
    · exact M _ (by simp [allSz]) 0 z0
    · exact M _ (by simp [allSz]) 0 z0

end Mathproof.Problem18PairBoundaryModeWords20261004
end

-- Module 1653/1686: Mathproof.Meta.Problem18PairBoundaryAsmLegTwo20261004
section
/-!
# Boundary pair assembly: the characteristic-two leg

From the prefix output with `u = false` and `p = 2`, `charTwoMode` followed by
writing its result register prints the three-mode bit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Mathproof.Problem18PairBoundaryAsmLegTwo20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001
open Problem18TensorSorting20261001 Problem18TensorGatherRefinement20261002
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18PairBoundarySemantics20261004
open Mathproof.Problem18PairBoundaryAsmSemantic20261004
open Mathproof.Problem18PairBoundaryModeC2Base20261004
open Mathproof.Problem18PairBoundaryModeC2Gather20261004
open Mathproof.Problem18PairBoundaryModeCharTwo20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth boundaryHeight tensorBank)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

noncomputable def twoLeg : Com :=
  .seq charTwoMode (.write (.var Mathproof.Problem18PairBoundaryModeUnitary20261004.modeResult))

theorem charP_two (hp2 : F.p = 2) : CharP K 2 := hp2 ▸ F.characteristic

theorem two_finish {W a b c : Nat} {q : Nat} {A T : RectTensor a b c K} {σ τ : Env}
    (hpi : PairInput F W a b c false q A T σ)
    (hpo : PrefixOut F W a b c false q A T σ τ hpi.src.first)
    (hin : CharTwoInput F W a b c τ)
    (hgA : GatherInput F W a b c kBank A τ) (hgT : GatherInput F W a b c tBank T τ)
    (hB1 : 1 < W) (hp2 : F.p = 2)
    (hfc : Problem18BoundaryRawChecks20261001.firstCheck false q (sorted A hpi.src.first) = true) :
    ∃ ρ, Run W twoLeg τ ρ
        (Mathproof.Problem18PairBoundaryModeC2Finish20261004.coreCost F (boundaryWidth a b c)
          (boundaryHeight a b c) a b c + 2) ∧
      ρ.out = τ.out ++ [if modeAnswer false F.p q (sorted A hpi.src.first)
        (sorted T hpi.src.first) then 1 else 0] ∧
      ρ.inp = τ.inp := by
  haveI : CharP K 2 := charP_two F hp2
  obtain ⟨τ1, hr, hb, hiff, -, -, hin1, hout1⟩ :=
    Mathproof.Problem18PairBoundaryModeBridge20261004.charTwoMode_answer F q A T τ hin hgA hgT
      hpo.bit hpo.result hfc
  have hiff' : τ1.vars Mathproof.Problem18PairBoundaryModeUnitary20261004.modeResult = 1 ↔
      modeAnswer false F.p q (sorted A hpi.src.first) (sorted T hpi.src.first) = true := by
    rw [hp2]; exact hiff
  have hw := Mathproof.Problem18PairBoundaryAsmLegs20261004.write_bit hB1 hb hiff'
  have hall : Run W twoLeg τ _ _ := hr.seq hw
  exact ⟨_, hall, by show τ1.out ++ _ = _; rw [hout1], hin1⟩

theorem two_leg {W a b c : Nat} {q : Nat} {A T : RectTensor a b c K} {σ τ : Env}
    (hpi : PairInput F W a b c false q A T σ)
    (hpo : PrefixOut F W a b c false q A T σ τ hpi.src.first)
    (htv : ∀ x < a*b*c*F.e, (τ.arrs tensorBank).getD x 0 = (tensorCoordinates F T).getD x 0)
    (htl : a*b*c*F.e ≤ (τ.arrs tensorBank).length)
    (hmL : charTwoMemLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ (τ.arrs modeMem).length)
    (hmW : (τ.arrs modeMem).length < W) (hmZ : ∀ j, (τ.arrs modeMem).getD j 0 = 0)
    (hsL : charTwoSpanLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ (τ.arrs spanMem).length)
    (hsW : (τ.arrs spanMem).length < W)
    (hwords : (12*(boundaryWidth a b c + boundaryHeight a b c + F.e + 1)^3 + 6)^120 < W)
    (hcw : a*b*c*F.e < W)
    (hp2 : F.p = 2)
    (hfc : Problem18BoundaryRawChecks20261001.firstCheck false q (sorted A hpi.src.first) = true) :
    ∃ ρ, Run W twoLeg τ ρ
        (Mathproof.Problem18PairBoundaryModeC2Finish20261004.coreCost F (boundaryWidth a b c)
          (boundaryHeight a b c) a b c + 2) ∧
      ρ.out = τ.out ++ [if modeAnswer false F.p q (sorted A hpi.src.first)
        (sorted T hpi.src.first) then 1 else 0] ∧
      ρ.inp = τ.inp := by
  have hsrc := hpi.src
  have hB1 : 1 < W := by
    have h1 := hsrc.nativeValid.arithmetic_word
    have h2 : 1 ≤ (F.p+1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hreg : ∀ x ∈ stageProtected, τ.vars x = σ.vars x := hpo.regs
  have hbase := hpo.slots.base
  have hmod : τ.vars canonical.modBase = 0 :=
    (hreg canonical.modBase (by decide)).trans hsrc.modBase_zero
  have hloaded : (parameters 0 (sortOrder a b c) a b c F.e).loaded τ := by
    obtain ⟨l1,l2,l3,l4,l5,l6,l7⟩ := hsrc.gather_loaded
    exact ⟨(hreg Problem18IMPTensorGather20261002.base (by decide)).trans l1,
      (hreg Problem18IMPTensorGather20261002.degree (by decide)).trans l2,
      (hreg Problem18IMPTensorGather20261002.rows (by decide)).trans l3,
      (hreg Problem18IMPTensorGather20261002.cols (by decide)).trans l4,
      (hreg Problem18IMPTensorGather20261002.strideK (by decide)).trans l5,
      (hreg Problem18IMPTensorGather20261002.strideI (by decide)).trans l6,
      (hreg Problem18IMPTensorGather20261002.strideJ (by decide)).trans l7⟩
  have htot : τ.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e :=
    (hreg Problem18IMPTensorGather20261002.total (by decide)).trans hsrc.total_eq
  have hkl : (τ.arrs keepBank).length = a*b*c*F.e := hpo.keep_len.trans hpi.keep_len
  have hgA : GatherInput F W a b c kBank A τ := {
    a_pos := hsrc.a_pos, b_pos := hsrc.b_pos, c_pos := hsrc.c_pos, first := hsrc.first
    loaded := hloaded, bounded := hsrc.gather_bounded, cells_word := hcw, total := htot
    cells := hsrc.cells_eq
    fit := by rw [hkl]
    len_word := hpo.keep_word
    canon := hpo.keep_canon
    value := hpo.keep }
  have hgT : GatherInput F W a b c tBank T τ := {
    a_pos := hsrc.a_pos, b_pos := hsrc.b_pos, c_pos := hsrc.c_pos, first := hsrc.first
    loaded := hloaded, bounded := hsrc.gather_bounded, cells_word := hcw, total := htot
    cells := hsrc.cells_eq
    fit := htl
    len_word := hpo.tensor_word
    canon := hpo.tensor_canon
    value := htv }
  have hin : CharTwoInput F W a b c τ := {
    vn := (hreg Problem18IMPTensorGather20261002.cols (by decide)).trans hsrc.cols_eq
    vd := (hreg Problem18P36LargeCovariantController20261003.dimC (by decide)).trans hsrc.dimC_eq
    ve := hbase.degree
    vp := hbase.prime
    vmod := hmod
    vexp := hbase.exp_word
    arith := hbase.arithmetic_word
    inv := hbase.inverse_word
    scr_word := hbase.scratch_word
    scr_fit := hbase.scratch_fit
    nat_len := by rw [hpo.mem_len]; unfold memLen; omega
    nat_mod := by
      intro i hi
      have := hbase.modulus_value ⟨i, hi⟩
      rw [hmod, Nat.zero_add] at this
      exact this
    m_len := hmL
    m_word := hmW
    m_zero := hmZ
    p_len := hsL
    p_word := hsW
    w_pos := hsrc.width_pos
    h_pos := hsrc.height_pos
    words := Mathproof.Problem18PairBoundaryModeWords20261004.c2words_of_bound hwords }
  exact two_finish F hpi hpo hin hgA hgT hB1 hp2 hfc

end Mathproof.Problem18PairBoundaryAsmLegTwo20261004
end

-- Module 1654/1686: Mathproof.Meta.Problem18PairBoundaryAsmLegOdd20261004
section
/-!
# Boundary pair assembly: the odd-characteristic leg

From the prefix output with `u = false` and `p` odd: the odd tail computes the
rank-test flag, `unitaryMode` computes `rT && (fA = fB)`, and their product is
written. The odd tail's run is taken as an explicit premise `hodd` at the
current state (it is discharged by `Problem18PairBoundaryOddRun20261004.oddTail_run`
in the final assembly).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryAsmLegOdd20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18TensorSorting20261001
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18PairBoundaryModeUnitary20261004
open Mathproof.Problem18PairBoundarySemantics20261004
open Mathproof.Problem18PairBoundaryAsmSemantic20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth boundaryHeight)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

noncomputable def oddLeg (odd : Com) (flag : String) : Com :=
  .seq odd (.seq unitaryMode (.write (.mul (.var modeResult) (.var flag))))

/-- The odd answer as a Boolean in machine form. -/
noncomputable def rankAll {n : Nat} (q : Nat) (SA SB : Matrix (Fin n) (Fin n) K) : Bool :=
  (List.range n).all (fun i => Mathproof.Problem18PairBoundaryOddMath20261004.rankTest SA
    (Mathproof.Problem18PairBoundaryOddMath20261004.formD SA SB (sweepOf SA).1 (sweepOf SB).1)
    q (i+1))

theorem odd_leg {W a b c : Nat} {q : Nat} {A T : RectTensor a b c K} {σ τ : Env}
    (odd : Com) (flag : String) (oc : Nat) (hflag : flag ∉ unitaryRegs)
    (hpi : PairInput F W a b c false q A T σ)
    (hpo : PrefixOut F W a b c false q A T σ τ hpi.src.first)
    (hodd : ∃ τ1 t, Run W odd τ τ1 t ∧ t ≤ oc ∧
      (τ1.vars flag = 0 ∨ τ1.vars flag = 1) ∧
      (τ1.vars flag = 1 ↔ rankAll q (stageGram false q A hpi.src.first)
        (stageGram false q T hpi.src.first) = true) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ1.arrs a = τ.arrs a) ∧
      (∀ x ∈ stageProtected ++ [Problem18P36BoundaryDecision20261002.resultReg, modeResult],
        τ1.vars x = τ.vars x) ∧
      τ1.inp = τ.inp ∧ τ1.out = τ.out)
    (hwc : majorant cntSize (boundaryWidth a b c) F.e < W)
    (hwo : majorant o2Size (boundaryWidth a b c) F.e < W)
    (hwl : 2*memLen (boundaryWidth a b c) F.e < W)
    (hp2 : F.p ≠ 2)
    (hfc : Problem18BoundaryRawChecks20261001.firstCheck false q (sorted A hpi.src.first) = true) :
    ∃ ρ t, Run W (oddLeg odd flag) τ ρ t ∧ t ≤ oc + unitaryCost (boundaryWidth a b c) F.e + 6 ∧
      ρ.out = τ.out ++ [if modeAnswer false F.p q (sorted A hpi.src.first)
        (sorted T hpi.src.first) then 1 else 0] ∧
      ρ.inp = τ.inp := by
  have hsrc := hpi.src
  have hpB : F.p < W := by
    have h1 := hsrc.nativeValid.arithmetic_word
    have h2 : F.p + 1 ≤ (F.p+1)^2 := Nat.le_self_pow (by norm_num) _
    omega
  have hB1 : 1 < W := by have := F.prime.two_le; omega
  obtain ⟨τ1, t1, hr1, ht1, hfb, hfi, harr1, hreg1, hin1, hout1⟩ := hodd
  have hpair1 : τ1.arrs pairBank = τ.arrs pairBank := harr1 _ (by decide) (by decide)
  have hA1 := snap_of_pair F hpo.snapA hpair1
  have hB1' := snap_of_pair F hpo.snapB hpair1
  have hreg : ∀ x ∈ stageProtected, τ.vars x = σ.vars x := hpo.regs
  have hcols : τ1.vars colsReg = boundaryWidth a b c :=
    ((hreg1 colsReg (by decide)).trans (hreg colsReg (by decide))).trans hsrc.cols_eq
  have he : τ1.vars canonical.e = F.e :=
    (hreg1 canonical.e (by decide)).trans hpo.slots.base.degree
  have hrT : τ1.vars rTReg = τ.vars rTReg := hreg1 rTReg (by decide)
  have hlen : 2*memLen (boundaryWidth a b c) F.e ≤ (τ1.arrs pairBank).length := by
    rw [hpair1, hpo.pair_len]; exact hpi.pair_fit
  obtain ⟨τ2, hr2, hb2, hi2, harr2, hvars2, hin2, hout2⟩ :=
    unitaryMode_run F (B:=W) hA1 hB1' hcols he (by rw [hrT]; exact hpo.bit) hlen hpB hB1 hwc hwo hwl
  have hf2 : τ2.vars flag = τ1.vars flag := hvars2 _ hflag
  -- the product bit
  set bU := Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (stageGram false q T hpi.src.first) &&
    decide ((sweepOf (stageGram false q A hpi.src.first)).2 =
      (sweepOf (stageGram false q T hpi.src.first)).2) with hbU
  set bR := rankAll q (stageGram false q A hpi.src.first) (stageGram false q T hpi.src.first)
    with hbR
  have hUi : τ2.vars modeResult = 1 ↔ bU = true := by
    rw [hi2, hrT, hpo.result, hbU, Bool.and_eq_true, decide_eq_true_iff]
  have hRi : τ2.vars flag = 1 ↔ bR = true := by rw [hf2]; exact hfi
  have hRb : τ2.vars flag = 0 ∨ τ2.vars flag = 1 := by rw [hf2]; exact hfb
  have hval : τ2.vars modeResult * τ2.vars flag = (if bU && bR then 1 else 0) := by
    rcases hb2 with h | h <;> rcases hRb with g | g <;> rw [h, g]
    · have : bU = false := by cases hh : bU <;> simp_all
      simp [this]
    · have : bU = false := by cases hh : bU <;> simp_all
      simp [this]
    · have : bR = false := by cases hh : bR <;> simp_all
      simp [this]
    · have h1 : bU = true := hUi.mp h
      have h2 : bR = true := hRi.mp g
      simp [h1, h2]
  have hev : (Expr.mul (.var modeResult) (.var flag)).evalB W τ2 =
      some (τ2.vars modeResult * τ2.vars flag) :=
    evalB_bin (op:=.mul) (evalB_var (by rcases hb2 with h | h <;> omega))
      (evalB_var (by rcases hRb with h | h <;> omega))
      (by show τ2.vars modeResult * τ2.vars flag < W
          rcases hb2 with h | h <;> rcases hRb with g | g <;> rw [h, g] <;> omega)
  have hw := Run.write (B:=W) (σ:=τ2) hev
  rw [hval] at hw
  have hsq := squarefree_of_first false q A hpi.src.first hfc
  have hans : modeAnswer false F.p q (sorted A hpi.src.first) (sorted T hpi.src.first) =
      (bU && bR) := by
    rw [modeAnswer_odd F.p q hp2 _ _ hsq]
    rfl
  refine ⟨_, _, hr1.seq (hr2.seq hw), ?_, ?_, ?_⟩
  · simp only [Expr.size, Expr.mul]; omega
  · show τ2.out ++ _ = _
    rw [hout2, hout1, hans]
  · show τ2.inp = _
    rw [hin2, hin1]

end Mathproof.Problem18PairBoundaryAsmLegOdd20261004
end

-- Module 1655/1686: Mathproof.Meta.Problem18PairBoundaryPrefixCost20261004
section
/-!
# Boundary pair assembly: polynomial bound of the prefix cost
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSectionVars false

namespace Mathproof.Problem18PairBoundaryPrefixCost20261004

open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (boundaryWidth boundaryHeight boundaryControllerCost)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem stageCost_le_ctrl (q a b c : Nat) :
    stageCost F q a b c ≤ boundaryControllerCost F q a b c := by
  unfold stageCost boundaryControllerCost Problem18P35BoundaryCompleteNative20261003.cost
  omega

theorem decision_le_ctrl (q a b c : Nat) :
    Problem18P36BoundaryDecision20261002.cost F (boundaryWidth a b c) ≤
      boundaryControllerCost F q a b c := by
  unfold boundaryControllerCost Problem18P35BoundaryCompleteNative20261003.cost
  omega

theorem memLenExpr_size : memLenExpr.size ≤ 1000000 := by decide +kernel

theorem memLen_le {n e X : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : e ≤ X) :
    memLen n e ≤ 10^60*X^60 := by
  unfold memLen; polyfit

theorem prefixCost_le (q a b c X : Nat)
    (hX : 1 ≤ X) (hn : boundaryWidth a b c ≤ X) (hd : boundaryHeight a b c ≤ X)
    (he : F.e ≤ X) (hp : F.p.size ≤ X) (hq : q.size ≤ X)
    (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) :
    prefixCost F q a b c ≤ 10^62*X^60 := by
  have h1 := boundaryControllerCost_le F q a b c X hX hn hd he hp hq ha hb hc
  have hs := stageCost_le_ctrl F q a b c
  have hdc := decision_le_ctrl F q a b c
  have hm := memLen_le (n:=boundaryWidth a b c) (e:=F.e) hX hn he
  have hz := memLenExpr_size
  have habce : a*b*c*F.e ≤ 1*X^60 := by
    apply pb_close hX (c:=1) (d:=4)
    · have : a*b*c*F.e ≤ X*X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he
      calc a*b*c*F.e ≤ X*X*X*X := this
        _ = 1*X^4 := by ring
    · norm_num
    · norm_num
  have h20 : X^20 ≤ X^60 := Nat.pow_le_pow_right hX (by norm_num)
  have h0 : 1 ≤ X^60 := Nat.one_le_pow _ _ hX
  unfold prefixCost
  omega

end Mathproof.Problem18PairBoundaryPrefixCost20261004
end

