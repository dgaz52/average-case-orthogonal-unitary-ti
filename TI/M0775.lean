/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0688

@[expose] public section
set_option linter.all false

-- Module 845/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCodeCongruenceLoaders20261002
section
/-! # Presentation-independent code and polynomial costs of the bank and equation loaders

Part A: the bank loader `loadCom`, the normalized banks `banksCom`/`normBanksCom` and the
intertwiner equation loader `eqCom` produce literally the same `Com` for any two macro packages
with the same code (`CodeEq`), hence for `fieldMacros F₁` and `fieldMacros F₂`.

Part B: with the concrete package their costs are bounded by `macroBudget F` times a polynomial
in the format sizes. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCodeCongruenceLoaders20261002
open Lax13Proofs.Imp
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPBankLoad20261001
open Mathproof.Problem18ClaudeIMPNormalizedBanks20261001
open Mathproof.Problem18ClaudeIMPIntertwinerEquations20261002
open Mathproof.Problem18ClaudeCodeCongruence20261001
open Mathproof.Problem18IMPConcreteEliminationBounds20261001 (macroBudget concrete_costBound)

variable {K₁ K₂ : Type} [Field K₁] [Fintype K₁] [DecidableEq K₁] [Field K₂] [Fintype K₂]
  [DecidableEq K₂] {F₁ : FieldPresentation K₁} {F₂ : FieldPresentation K₂} {r : FieldNames}

/-! ## Part A: code congruence -/

section Congr
variable {M₁ : FieldMacros F₁ r} {M₂ : FieldMacros F₂ r} (hc : CodeEq M₁ M₂)
include hc

end Congr

section Uniform
variable (F₁ : FieldPresentation K₁) (F₂ : FieldPresentation K₂)

end Uniform

/-! ## Part B: format-polynomial costs -/

section Costs
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem costPoint_le : (fieldMacros F).costPoint ≤ macroBudget F := (concrete_costBound F).point

theorem e_succ_le : F.e + 1 ≤ macroBudget F := by unfold macroBudget; omega

theorem one_le_budget : 1 ≤ macroBudget F := (concrete_costBound F).one

/-- **The bank loader is quadratic in `n + m`.** -/
theorem loadCost_le (n m : ℕ) :
    loadCost (fieldMacros F).costPoint F.e n m ≤ 400 * macroBudget F * (n + m + 1) ^ 2 := by
  have hcp := costPoint_le F
  have he := e_succ_le F
  have hW := one_le_budget F
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨cp, hcpd⟩ : ∃ cp, (fieldMacros F).costPoint = cp := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e, F.e = e := ⟨_, rfl⟩
  rw [hWd, hcpd] at hcp; rw [hWd, hed] at he; rw [hWd] at hW
  rw [hcpd, hed, hWd]
  set P := n + m + 1 with hP
  have hP1 : 1 ≤ P := by omega
  have hPP : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hWP : W ≤ W * P := Nat.le_mul_of_pos_right _ hP1
  have hX : W * P ≤ W * (P * P) := Nat.mul_le_mul_left _ hPP
  have hLv : rowStart (n + m) m ≤ 7 * (P * P) := by
    unfold rowStart
    have : m * (n + m) ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
    omega
  have T1 : (4 + (19 * e + 19)) * rowStart (n + m) m ≤ (23 * W) * (7 * (P * P)) :=
    Nat.mul_le_mul (by omega) hLv
  have T2 : (39 + cp) * n ≤ (40 * W) * (P * P) := Nat.mul_le_mul (by omega) (by omega)
  have T3 : (37 + cp) * n ≤ (38 * W) * P := Nat.mul_le_mul (by omega) (by omega)
  have h4 : 4 + rowStep cp e n ≤ 106 * (W * P) := by
    unfold rowStep
    have : (38 * W) * P = 38 * (W * P) := by ring
    omega
  have T4 : (4 + rowStep cp e n) * m ≤ (106 * (W * P)) * P := Nat.mul_le_mul h4 (by omega)
  have r1 : (23 * W) * (7 * (P * P)) = 161 * (W * (P * P)) := by ring
  have r2 : (40 * W) * (P * P) = 40 * (W * (P * P)) := by ring
  have r3 : (106 * (W * P)) * P = 106 * (W * (P * P)) := by ring
  have r4 : 400 * W * P ^ 2 = 400 * (W * (P * P)) := by ring
  have h1 : 1 ≤ W * (P * P) := le_trans hW (le_trans hWP hX)
  rw [r4]
  unfold loadCost fillCost fillStep rowCost
  omega

end Costs

end Mathproof.Problem18ClaudeCodeCongruenceLoaders20261002
end

-- Module 859/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCertBuild20261001
section
/-!
# Building the augmented system of a span certificate

Registers of the certificate routine: `ANames`.  `fillLoop` writes `[a = b]` (as `1`/`0`) into
the slots `base + b`, `b < m`; `buildLoop` writes, for every source row `u < m` (stride `c` from
slot `sB`), the augmented work row `[row u | e_u]` at `rowStart Nw u`, `Nw = c + m`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPCertBuild20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPConst20261001

/-- Registers of the certificate routine. -/
structure ANames where
  Nw : String
  sB : String
  xB : String
  oB : String
  c : String
  m : String
  a : String
  b : String
  z : String
  k : String

def ANames.list (an : ANames) : List String :=
  [an.Nw, an.sB, an.xB, an.oB, an.c, an.m, an.a, an.b, an.z, an.k]

structure ANames.Valid (r : FieldNames) (q : RNames) (an : ANames) : Prop where
  nodup : (q.list ++ an.list).Nodup
  avoid : ∀ x ∈ an.list, x ∉ regNames r

theorem ANames.Valid.ne_of {r : FieldNames} {q : RNames} {an : ANames} (h : an.Valid r q)
    {x y : String} (hxy : x = y → ¬ (q.list ++ an.list).Nodup) : x ≠ y := fun e => hxy e h.1

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- One identity entry. -/
def fillBody (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) : Com :=
  .seq (.ite (.eq (.var an.a) (.var an.b))
      (constLoad r q an.k (plus base (.var an.b)) 1)
      (constLoad r q an.k (plus base (.var an.b)) 0))
    (.assign an.b (plus (.var an.b) (.lit 1)))

/-- `base + b := [a = b]` for `b < m`. -/
def fillLoop (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) : Com :=
  .seq (.assign an.b (.lit 0)) (.while (.lt (.var an.b) (.var an.m)) (fillBody r q an base))

def fillStep (base : Expr) (e : ℕ) : ℕ := 4 + constCost (plus base (.var "")) e + 4

def fillCost (base : Expr) (e mv : ℕ) : ℕ := 2 + (4 + fillStep base e) * mv + 4

theorem constCost_plus (base : Expr) (x y : String) (e : ℕ) :
    constCost (plus base (.var x)) e = constCost (plus base (.var y)) e := rfl

/-- **The identity fill.** -/
theorem fill_run (q : RNames) (an : ANames) (hab : an.a ≠ an.b) (hak : an.a ≠ an.k)
    (hmb : an.m ≠ an.b) (hmk : an.m ≠ an.k) (hbk : an.b ≠ an.k)
    (hbS : an.b ∉ regNames r) (hbW : an.b ≠ q.WS) (hkS : an.k ∉ regNames r)
    (hkW : an.k ≠ q.WS) (base : Expr) (l : List String) (hl : ∀ x ∈ l, x ≠ an.b ∧ x ≠ an.k)
    (hbase : VarsIn l base) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {bv av mv : ℕ}
    (hbv : base.evalB B σ = some bv) (hav : σ.vars an.a = av) (hmv : σ.vars an.m = mv)
    (hfit : bv + mv ≤ Sn) (haB : av < B) (hmB : mv < B) :
    ∃ τ, Run B (fillLoop r q an base) σ τ (fillCost base F.e mv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ b' < mv, val F r q.WS τ (bv + b') = if av = b' then (1 : K) else 0) ∧
      (∀ s < Sn, (s < bv ∨ bv + mv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ≠ an.b → x ≠ an.k → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  classical
  have hSB := hS.slots_word
  have hp2 := F.prime.two_le
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars an.b ≤ mv ∧
    (∀ x, x ≠ an.b → x ≠ an.k → τ.vars x = σ.vars x) ∧
    (∀ b' < τ.vars an.b, val F r q.WS τ (bv + b') = if av = b' then (1 : K) else 0) ∧
    (∀ s < Sn, (s < bv ∨ bv + τ.vars an.b ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar an.b 0) := by
    refine ⟨Slots.setVar F r hS hbS hbW 0, by simp, ?_, ?_, ?_, fun _ _ => rfl, rfl, rfl⟩
    · intro x hx _; simp only [vars_setVar, if_neg hx]
    · intro b' hb'; simp at hb'
    · intro s _ _; exact val_setVar F r hbW σ 0 s
  have hmτ : ∀ τ, I τ → τ.vars an.m = mv := fun τ hτ => by rw [hτ.2.2.1 an.m hmb hmk, hmv]
  have haτ : ∀ τ, I τ → τ.vars an.a = av := fun τ hτ => by rw [hτ.2.2.1 an.a hab hak, hav]
  have hbaseτ : ∀ τ, I τ → base.evalB B τ = some bv := fun τ hτ => by
    rw [evalB_congr_varsIn (fun x hx => hτ.2.2.1 x (hl x hx).1 (hl x hx).2) base hbase]; exact hbv
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var an.b) (.var an.m)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hmτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var an.b) (.var an.m)).evalB B τ = some true →
      ∃ τ', Run B (fillBody r q an base) τ τ' (fillStep base F.e) ∧ I τ' ∧
        mv - τ'.vars an.b < mv - τ.vars an.b := by
    intro τ hτ hc
    have hm' := hmτ τ hτ
    have ha'' := haτ τ hτ
    have hbase' := hbaseτ τ hτ
    obtain ⟨hSτ, hble, hregs, hdone, hrest, harr, hinp, hout⟩ := hτ
    have hblt : τ.vars an.b < mv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hm']; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hm'] at hc; exact hc
    have hS' : (plus base (.var an.b)).evalB B τ = some (bv + τ.vars an.b) :=
      evalB_plus_var hbase' rfl (by omega)
    have hl' : ∀ x ∈ an.b :: l, x ≠ an.k := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hbk
      · exact (hl x hx).2
    have hV' : VarsIn (an.b :: l) (plus base (.var an.b)) :=
      ⟨varsIn_mono (fun x hx => List.mem_cons_of_mem _ hx) base hbase, by simp [VarsIn]⟩
    have hcond : (Cond.eq (.var an.a) (.var an.b)).evalB B τ = some (av == τ.vars an.b) := by
      rw [← ha'']; exact evalB_condEq (evalB_var (by rw [ha'']; exact haB)) (evalB_var (by omega))
    have hcont : ∀ τc, Run B (.ite (.eq (.var an.a) (.var an.b))
          (constLoad r q an.k (plus base (.var an.b)) 1)
          (constLoad r q an.k (plus base (.var an.b)) 0)) τ τc
          (4 + constCost (plus base (.var an.b)) F.e) →
        Slots F r q.WS Sn B τc →
        val F r q.WS τc (bv + τ.vars an.b) = (if av = τ.vars an.b then (1 : K) else 0) →
        (∀ s < Sn, s ≠ bv + τ.vars an.b → val F r q.WS τc s = val F r q.WS τ s) →
        (∀ x, x ≠ an.k → τc.vars x = τ.vars x) → (∀ a, a ≠ r.mem → τc.arrs a = τ.arrs a) →
        τc.inp = τ.inp → τc.out = τ.out →
        ∃ τ', Run B (fillBody r q an base) τ τ' (fillStep base F.e) ∧ I τ' ∧
          mv - τ'.vars an.b < mv - τ.vars an.b := by
      intro τc hrc hSc hvc hoc hrgc harc hinc hotc
      have hbc : τc.vars an.b = τ.vars an.b := hrgc an.b hbk
      have hinc' : (plus (.var an.b) (.lit 1)).evalB B τc = some (τ.vars an.b + 1) := by
        unfold plus
        rw [← hbc]
        exact evalB_bin (evalB_var (by rw [hbc]; omega)) (evalB_lit (by omega))
          (by change τc.vars an.b + 1 < B; rw [hbc]; omega)
      refine ⟨τc.setVar an.b (τ.vars an.b + 1), ?_, ⟨Slots.setVar F r hSc hbS hbW _, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩, ?_⟩
      · refine (hrc.seq (Run.assign hinc')).mono ?_
        unfold fillStep
        rw [constCost_plus base "" an.b]
        simp only [plus, Expr.size]; omega
      · simp only [vars_setVar, if_true]; omega
      · intro x hx hk
        simp only [vars_setVar, if_neg hx]
        rw [hrgc x hk]; exact hregs x hx hk
      · intro b' hb'
        simp only [vars_setVar, if_true] at hb'
        rw [val_setVar F r hbW]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | hb'
        · rw [hoc _ (by omega) (by omega)]; exact hdone b' hb'
        · rw [hb']; exact hvc
      · intro s hs hs'
        simp only [vars_setVar, if_true] at hs'
        rw [val_setVar F r hbW, hoc s hs (by omega)]
        exact hrest s hs (by omega)
      · intro a ha; simp only [arrs_setVar]; rw [harc a ha]; exact harr a ha
      · simp only [inp_setVar]; rw [hinc]; exact hinp
      · simp only [out_setVar]; rw [hotc]; exact hout
      · simp only [vars_setVar, if_true]; omega
    by_cases hab' : av = τ.vars an.b
    · obtain ⟨τc, hrc, hSc, hvc, hoc, hrgc, harc, hinc, hotc⟩ :=
        const_run (F := F) q an.k hkS hkW (an.b :: l) hl' (plus base (.var an.b)) hV' hSτ hS'
          (v := 1) (by omega) (by omega)
      refine hcont τc ((Run.ite_true (by rw [hcond, hab']; simp) hrc).mono ?_) hSc ?_ hoc hrgc
        harc hinc hotc
      · simp only [Expr.size, Cond.size]; omega
      · rw [hvc, if_pos hab', Nat.cast_one]
    · obtain ⟨τc, hrc, hSc, hvc, hoc, hrgc, harc, hinc, hotc⟩ :=
        const_run (F := F) q an.k hkS hkW (an.b :: l) hl' (plus base (.var an.b)) hV' hSτ hS'
          (v := 0) (by omega) (by omega)
      refine hcont τc ((Run.ite_false (by rw [hcond]; simpa using hab') hrc).mono ?_) hSc ?_ hoc
        hrgc harc hinc hotc
      · simp only [Expr.size, Cond.size]; omega
      · rw [hvc, if_neg hab', Nat.cast_zero]
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => mv - τ.vars an.b) (fillStep base F.e)
    hdef hstep hI0
  have hmw := hmτ τw hIw
  obtain ⟨hSw, hble, hregs, hdone, hrest, harr, hinp, hout⟩ := hIw
  have hbeq : τw.vars an.b = mv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hmw]; omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [hmw] at hcw; omega
  refine ⟨τw, ?_, hSw, fun b' hb' => hdone b' (by omega), fun s hs h => hrest s hs (by omega),
    fun x hx hk => hregs x hx hk, harr, hinp, hout⟩
  refine ((Run.assign (x := an.b) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq hrw).mono ?_
  simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
  have e2 : (Cond.lt (Expr.var an.b) (Expr.var an.m)).size = 3 := rfl
  rw [e2]; simp only [Expr.size]; unfold fillCost; ring_nf; try omega

/-! ### A unary macro over a row -/

def mapBody (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) : Com :=
  .seq (mcall r q c (plus S (.var q.j)) (plus S (.var q.j)) (plus D (.var q.j)))
    (.assign q.j (plus (.var q.j) (.lit 1)))

def mapLoop (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (mapBody r q c D S))

def mapStep (D S : Expr) (cost : ℕ) : ℕ := 30 + D.size + 2 * S.size + cost

def mapCost (D S : Expr) (cost N : ℕ) : ℕ := 2 + (4 + mapStep D S cost) * N + 4

/-- **A unary macro mapped over a row.** -/
theorem map_run {c : Com} {f : K → K} {cost : ℕ} (hspec : BinarySpec F r c (fun x _ => f x) cost) (q : RNames) (hq : q.Valid r) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j) (D S : Expr) (hDp : VarsIn l D)
    (hSp : VarsIn l S) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    {dv sv Nv : ℕ} (hDv : D.evalB B σ = some dv) (hSv : S.evalB B σ = some sv)
    (hN : σ.vars q.N = Nv) (hdfit : dv + Nv ≤ Sn) (hsfit : sv + Nv ≤ Sn)
    (hds : dv + Nv ≤ sv ∨ sv + Nv ≤ dv) :
    ∃ τ, Run B (mapLoop r q c D S) σ τ (mapCost D S cost Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < Nv, val F r q.WS τ (dv + k) = f (val F r q.WS σ (sv + k))) ∧
      (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧ τ.vars q.j = Nv ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hjS : q.j ∉ regNames r := hq.2 _ q.j_mem
  have hjW : q.j ≠ q.WS := fun h => hq.WS_ne_j h.symm
  have hjA : q.j ≠ r.aBase := (hq.reg_ok q.j_mem).2.1
  have hjB : q.j ≠ r.bBase := (hq.reg_ok q.j_mem).2.2.1
  have hNB : Nv < B := by omega
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have toL : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) →
      ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx => h x (hl x hx).1 (hl x hx).2
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.j ≤ Nv ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧
    (∀ k < Nv, val F r q.WS τ (dv + k) =
      if k < τ.vars q.j then f (val F r q.WS σ (sv + k)) else val F r q.WS σ (dv + k)) ∧
    (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar q.j 0) := by
    refine ⟨Slots.setVar F r hS hjS hjW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hxj; simp only [vars_setVar, if_neg hxj]
    · intro k _
      simp only [vars_setVar, if_true, Nat.not_lt_zero, if_false]
      exact val_setVar F r hjW σ 0 _
    · intro s _ _; exact val_setVar F r hjW σ 0 s
  have hNτ : ∀ τ, I τ → τ.vars q.N = Nv := fun τ hτ => by rw [hτ.2.2.1 q.N hNS hNj, hN]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hNτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (mapBody r q c D S) τ τ' (mapStep D S cost) ∧ I τ' ∧
        Nv - τ'.vars q.j < Nv - τ.vars q.j := by
    intro τ hτ hc
    have hN' := hNτ τ hτ
    obtain ⟨hSτ, hjle, hfix, hdst, hfr, harr, hinp, hout⟩ := hτ
    have hkN : τ.vars q.j < Nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hN']; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hN'] at hc; exact hc
    have hDτ : D.evalB B τ = some dv := by
      rw [evalB_congr_varsIn (toL τ hfix) D hDp]; exact hDv
    have hSτv : S.evalB B τ = some sv := by
      rw [evalB_congr_varsIn (toL τ hfix) S hSp]; exact hSv
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r hspec hSτ (plus S (.var q.j))
      (plus S (.var q.j)) (plus D (.var q.j)) (evalB_plus_var hSτv rfl (by omega))
      (evalB_plus_var hSτv rfl (by omega)) (evalB_plus_var hDτ rfl (by omega))
      ⟨hlA S hSp, hjA⟩ ⟨hlA D hDp, hjA⟩ ⟨hlB D hDp, hjB⟩ (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hj1 : τ1.vars q.j = τ.vars q.j := call_regs_all hc1 q.j hjS
    have hinc : (plus (.var q.j) (.lit 1)).evalB B τ1 = some (τ.vars q.j + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hj1]; exact evalB_var (by rw [hj1]; omega)) (evalB_lit (by omega))
        (by change τ.vars q.j + 1 < B; omega)
    refine ⟨τ1.setVar q.j (τ.vars q.j + 1), ?_, ⟨Slots.setVar F r hc1.slots hjS hjW _, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono ?_
      have e1 : (plus S (Expr.var q.j)).size = S.size + 2 := rfl
      have e2 : (plus D (Expr.var q.j)).size = D.size + 2 := rfl
      have e3 : (plus (Expr.var q.j) (Expr.lit 1)).size = 3 := rfl
      rw [e1, e2, e3]; unfold mapStep; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxj
      simp only [vars_setVar, if_neg hxj]
      rw [call_regs_all hc1 x hx]; exact hfix x hx hxj
    · intro m hm
      rw [val_setVar F r hjW]
      simp only [vars_setVar, if_true]
      by_cases hmk : m = τ.vars q.j
      · rw [hmk, if_pos (Nat.lt_succ_self _), hv1, hfr _ (by omega) (by omega)]
      · rw [call_val hc1 (by omega) (by omega : dv + m ≠ dv + τ.vars q.j), hdst m hm]
        by_cases hlt : m < τ.vars q.j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro s hs hout'
      rw [val_setVar F r hjW, call_val hc1 hs (by omega)]
      exact hfr s hs hout'
    · intro a h1 h2
      simp only [arrs_setVar]; rw [hc1.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars q.j) (mapStep D S cost)
    hdef hstep hI0
  have hNf := hNτ τf hIf
  obtain ⟨hSf, hjf, hfixf, hdstf, hfrf, harrf, hinpf, houtf⟩ := hIf
  have hjeq : τf.vars q.j = Nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hNf] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, hfrf, hfixf, hjeq, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := q.j) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.j) (Expr.var q.N)).size = 3 := rfl
    rw [e1, e2]; unfold mapCost; ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]

end Mathproof.Problem18ClaudeIMPCertBuild20261001
end

-- Module 860/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCertRows20261001
section
/-!
# The augmented work rows of a span certificate

`buildLoop` writes, for every source row `u < m` (stride `c` from slot `sB`), the augmented work
row `[row u | e_u]` at `rowStart Nw u`, where `Nw = c + m`; `q.N` holds `c` (the copy length).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPCertRows20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Mathproof.Problem18ClaudeIMPCertBuild20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- Slot of work row `a`. -/
def rowW (an : ANames) (ae : Expr) : Expr :=
  plus (plus (.lit 5) (.var an.Nw)) (.bin .mul ae (.var an.Nw))

/-- Slot of source row `a`. -/
def srcRow (an : ANames) : Expr := plus (.var an.sB) (.bin .mul (.var an.a) (.var an.c))

theorem evalB_rowW {B : ℕ} {σ : Env} (an : ANames) {ue : Expr} {uv Nv : ℕ}
    (hu : ue.evalB B σ = some uv) (hN : σ.vars an.Nw = Nv) (hlt : rowStart Nv uv < B) :
    (rowW an ue).evalB B σ = some (rowStart Nv uv) := by
  unfold rowW plus rowStart at *
  have hNv : (Expr.var an.Nw).evalB B σ = some Nv := by
    rw [← hN]; exact evalB_var (by rw [hN]; omega)
  have h1 : (Expr.bin .add (.lit 5) (.var an.Nw)).evalB B σ = some (5 + Nv) :=
    evalB_bin (evalB_lit (by omega)) hNv (by change 5 + Nv < B; omega)
  have h2 : (Expr.bin .mul ue (.var an.Nw)).evalB B σ = some (uv * Nv) :=
    evalB_bin hu hNv (by change uv * Nv < B; omega)
  exact evalB_bin h1 h2 (by change 5 + Nv + uv * Nv < B; omega)

theorem evalB_srcRow {B : ℕ} {σ : Env} (an : ANames) {sv av cv : ℕ}
    (hs : σ.vars an.sB = sv) (ha : σ.vars an.a = av) (hc : σ.vars an.c = cv)
    (haB : av < B) (hcB : cv < B) (hlt : sv + av * cv < B) :
    (srcRow an).evalB B σ = some (sv + av * cv) := by
  unfold srcRow plus
  have h1 : (Expr.var an.sB).evalB B σ = some sv := by rw [← hs]; exact evalB_var (by omega)
  have h2 : (Expr.var an.a).evalB B σ = some av := by rw [← ha]; exact evalB_var (by omega)
  have h3 : (Expr.var an.c).evalB B σ = some cv := by rw [← hc]; exact evalB_var (by omega)
  have h4 : (Expr.bin .mul (.var an.a) (.var an.c)).evalB B σ = some (av * cv) :=
    evalB_bin h2 h3 (by change av * cv < B; omega)
  exact evalB_bin h1 h4 (by change sv + av * cv < B; exact hlt)

/-- One augmented row. -/
def buildBody (M : FieldMacros F r) (q : RNames) (an : ANames) : Com :=
  .seq (copyLoop M q (rowW an (.var an.a)) (srcRow an))
    (.seq (fillLoop r q an (plus (rowW an (.var an.a)) (.var an.c)))
      (.assign an.a (plus (.var an.a) (.lit 1))))

/-- All augmented rows. -/
def buildLoop (M : FieldMacros F r) (q : RNames) (an : ANames) : Com :=
  .seq (.assign an.a (.lit 0)) (.while (.lt (.var an.a) (.var an.m)) (buildBody M q an))

def buildStep (M : FieldMacros F r) (an : ANames) (e cv mv : ℕ) : ℕ :=
  copyCost M (rowW an (.var an.a)) (srcRow an) cv +
    (fillCost (plus (rowW an (.var an.a)) (.var an.c)) e mv + 4)

def buildCost (M : FieldMacros F r) (an : ANames) (e cv mv : ℕ) : ℕ :=
  2 + (4 + buildStep M an e cv mv) * mv + 4

/-- **The augmented rows.** -/
theorem build_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (an : ANames)
    (ha : an.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {cv mv sv : ℕ}
    (hNw : σ.vars an.Nw = cv + mv) (hc : σ.vars an.c = cv) (hm : σ.vars an.m = mv)
    (hsB : σ.vars an.sB = sv) (hN : σ.vars q.N = cv) (hlay : rowStart (cv + mv) mv ≤ sv)
    (hfit : sv + mv * cv ≤ Sn) (hmB : mv < B) :
    ∃ τ, Run B (buildLoop M q an) σ τ (buildCost M an F.e cv mv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ u < mv, ∀ k < cv,
        val F r q.WS τ (rowStart (cv + mv) u + k) = val F r q.WS σ (sv + u * cv + k)) ∧
      (∀ u < mv, ∀ b < mv,
        val F r q.WS τ (rowStart (cv + mv) u + cv + b) = if u = b then (1 : K) else 0) ∧
      (∀ s < Sn, (s < rowStart (cv + mv) 0 ∨ rowStart (cv + mv) mv ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ an.a → x ≠ an.b → x ≠ an.k →
        τ.vars x = σ.vars x) ∧ τ.vars an.a = mv ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  set Nw := cv + mv with hNwdef
  -- names
  have dab : an.a ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dak : an.a ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dmb : an.m ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dmk : an.m ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dbk : an.b ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dbW : an.b ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dkW : an.k ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have daW : an.a ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have daj : an.a ≠ q.j := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dma : an.m ≠ an.a := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dmj : an.m ≠ q.j := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNwa : an.Nw ≠ an.a := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNwb : an.Nw ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNwk : an.Nw ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNwj : an.Nw ≠ q.j := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dca : an.c ≠ an.a := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dcb : an.c ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dck : an.c ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dcj : an.c ≠ q.j := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dsa : an.sB ≠ an.a := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dsb : an.sB ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dsk : an.sB ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dsj : an.sB ≠ q.j := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNa : q.N ≠ an.a := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNb : q.N ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNk : q.N ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have dNj : q.N ≠ q.j := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have raS : an.a ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rbS : an.b ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rkS : an.k ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rmS : an.m ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rNwS : an.Nw ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rcS : an.c ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rsS : an.sB ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have rNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hlc : ∀ x ∈ [an.Nw, an.a, an.sB, an.c], x ∉ regNames r ∧ x ≠ q.j := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨rNwS, dNwj⟩
    · exact ⟨raS, daj⟩
    · exact ⟨rsS, dsj⟩
    · exact ⟨rcS, dcj⟩
  have hlf : ∀ x ∈ [an.Nw, an.a, an.c], x ≠ an.b ∧ x ≠ an.k := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨dNwb, dNwk⟩
    · exact ⟨dab, dak⟩
    · exact ⟨dcb, dck⟩
  have hVD : VarsIn [an.Nw, an.a, an.sB, an.c] (rowW an (.var an.a)) := by simp [VarsIn, rowW, plus]
  have hVS : VarsIn [an.Nw, an.a, an.sB, an.c] (srcRow an) := by simp [VarsIn, srcRow, plus]
  have hVF : VarsIn [an.Nw, an.a, an.c] (plus (rowW an (.var an.a)) (.var an.c)) := by
    simp [VarsIn, rowW, plus]
  have hsv_le : sv ≤ Sn := by omega
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars an.a ≤ mv ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ an.a → x ≠ an.b → x ≠ an.k → τ.vars x = σ.vars x) ∧
    (∀ u < τ.vars an.a, ∀ k < cv,
      val F r q.WS τ (rowStart Nw u + k) = val F r q.WS σ (sv + u * cv + k)) ∧
    (∀ u < τ.vars an.a, ∀ b < mv,
      val F r q.WS τ (rowStart Nw u + cv + b) = if u = b then (1 : K) else 0) ∧
    (∀ s < Sn, (s < rowStart Nw 0 ∨ rowStart Nw (τ.vars an.a) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar an.a 0) := by
    refine ⟨Slots.setVar F r hS raS daW 0, by simp, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ _ hx _ _; simp only [vars_setVar, if_neg hx]
    · intro u hu; simp at hu
    · intro u hu; simp at hu
    · intro s _ _; exact val_setVar F r daW σ 0 s
  have hfix : ∀ τ, I τ → ∀ x, x ∉ regNames r → x ≠ q.j → x ≠ an.a → x ≠ an.b → x ≠ an.k →
      τ.vars x = σ.vars x := fun τ hτ => hτ.2.2.1
  have hmτ : ∀ τ, I τ → τ.vars an.m = mv := fun τ hτ => by
    rw [hfix τ hτ an.m rmS dmj dma dmb dmk, hm]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var an.a) (.var an.m)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hmτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var an.a) (.var an.m)).evalB B τ = some true →
      ∃ τ', Run B (buildBody M q an) τ τ' (buildStep M an F.e cv mv) ∧ I τ' ∧
        mv - τ'.vars an.a < mv - τ.vars an.a := by
    intro τ hτ hcnd
    have hm' := hmτ τ hτ
    have hNw' : τ.vars an.Nw = Nw := by rw [hfix τ hτ an.Nw rNwS dNwj dNwa dNwb dNwk, hNw]
    have hc' : τ.vars an.c = cv := by rw [hfix τ hτ an.c rcS dcj dca dcb dck, hc]
    have hs' : τ.vars an.sB = sv := by rw [hfix τ hτ an.sB rsS dsj dsa dsb dsk, hsB]
    have hN' : τ.vars q.N = cv := by rw [hfix τ hτ q.N rNS dNj dNa dNb dNk, hN]
    obtain ⟨hSτ, hale, hregs, hrows, hids, hrest, harr, hinp, hout⟩ := hτ
    obtain ⟨av, hav⟩ : ∃ av, τ.vars an.a = av := ⟨_, rfl⟩
    rw [hav] at hale hrows hids hrest
    have halt : av < mv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hm']; omega))] at hcnd
      simp only [Option.some.injEq, decide_eq_true_eq] at hcnd
      rw [hm', hav] at hcnd; exact hcnd
    have hr1 : rowStart Nw av + Nw ≤ rowStart Nw mv := rowStart_lt halt
    have hr0 : rowStart Nw 0 ≤ rowStart Nw av := rowStart_mono (Nat.zero_le _)
    have hrs : rowStart Nw (av + 1) = rowStart Nw av + Nw := rowStart_succ Nw av
    have hsrc : sv + av * cv + cv ≤ sv + mv * cv := by
      have := Nat.mul_le_mul_right cv (Nat.succ_le_of_lt halt)
      rw [Nat.succ_mul] at this; omega
    have hav' : (Expr.var an.a).evalB B τ = some av := by
      rw [← hav]; exact evalB_var (by rw [hav]; omega)
    have hD := evalB_rowW (B := B) an hav' hNw' (by omega)
    have hSr := evalB_srcRow (B := B) an hs' hav hc' (by omega) (by omega) (by omega)
    -- copy the source row
    obtain ⟨τ1, hrc, hS1, hv1, hfr1, hreg1, _, harr1, hinp1, hout1⟩ :=
      copy_run M q hq [an.Nw, an.a, an.sB, an.c] hlc (rowW an (.var an.a)) (srcRow an) hVD hVS hSτ hD hSr hN'
        (by omega) (by omega) (by omega)
    have hreg1' : ∀ x ∈ [an.Nw, an.a, an.c], τ1.vars x = τ.vars x := by
      intro x hx
      have hx' : x ∈ [an.Nw, an.a, an.sB, an.c] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
      exact hreg1 x (hlc x hx').1 (hlc x hx').2
    have hF1 : (plus (rowW an (.var an.a)) (.var an.c)).evalB B τ1 =
        some (rowStart Nw av + cv) := by
      rw [evalB_congr_varsIn hreg1' _ hVF]
      exact evalB_plus_var hD hc' (by omega)
    have ha1 : τ1.vars an.a = av := by rw [hreg1 an.a raS daj, hav]
    have hm1 : τ1.vars an.m = mv := by rw [hreg1 an.m rmS dmj, hm']
    -- fill the identity block
    obtain ⟨τ2, hrf, hS2, hv2, hfr2, hreg2, harr2, hinp2, hout2⟩ :=
      fill_run (F := F) q an dab dak dmb dmk dbk rbS dbW rkS dkW
        (plus (rowW an (.var an.a)) (.var an.c)) [an.Nw, an.a, an.c] hlf hVF hS1 hF1 ha1 hm1 (by omega)
        (by omega) hmB
    have ha2 : τ2.vars an.a = av := by rw [hreg2 an.a dab dak, ha1]
    have hinc : (plus (.var an.a) (.lit 1)).evalB B τ2 = some (av + 1) := by
      unfold plus
      rw [← ha2]
      exact evalB_bin (evalB_var (by rw [ha2]; omega)) (evalB_lit (by omega))
        (by change τ2.vars an.a + 1 < B; rw [ha2]; omega)
    have hvτ : ∀ s, val F r q.WS (τ2.setVar an.a (av + 1)) s = val F r q.WS τ2 s :=
      fun s => val_setVar F r daW τ2 _ s
    refine ⟨τ2.setVar an.a (av + 1), ?_, ⟨Slots.setVar F r hS2 raS daW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_⟩
    · refine (hrc.seq (hrf.seq (Run.assign hinc))).mono ?_
      unfold buildStep
      simp only [plus, Expr.size]; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hj ha' hb hk
      simp only [vars_setVar, if_neg ha']
      rw [hreg2 x hb hk, hreg1 x hx hj]; exact hregs x hx hj ha' hb hk
    · intro u hu k hk
      simp only [vars_setVar, if_true] at hu
      rw [hvτ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
      · have hlt : rowStart Nw u + Nw ≤ rowStart Nw av := rowStart_lt hu
        rw [hfr2 _ (by omega) (Or.inl (by omega)), hfr1 _ (by omega) (Or.inl (by omega))]
        exact hrows u hu k hk
      · subst hu
        rw [hfr2 _ (by omega) (Or.inl (by omega)), hv1 k hk]
        exact hrest _ (by omega) (Or.inr (by omega))
    · intro u hu b hb
      simp only [vars_setVar, if_true] at hu
      rw [hvτ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
      · have hlt : rowStart Nw u + Nw ≤ rowStart Nw av := rowStart_lt hu
        rw [hfr2 _ (by omega) (Or.inl (by omega)), hfr1 _ (by omega) (Or.inl (by omega))]
        exact hids u hu b hb
      · subst hu
        exact hv2 b hb
    · intro s hs hout'
      simp only [vars_setVar, if_true] at hout'
      rw [hvτ, hfr2 s hs (by omega), hfr1 s hs (by omega)]
      exact hrest s hs (by omega)
    · intro a h1 h2
      simp only [arrs_setVar]; rw [harr2 a h1, harr1 a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinp2, hinp1]; exact hinp
    · simp only [out_setVar]; rw [hout2, hout1]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => mv - τ.vars an.a)
    (buildStep M an F.e cv mv) hdef hstep hI0
  have hmw := hmτ τw hIw
  obtain ⟨hSw, hale, hregs, hrows, hids, hrest, harr, hinp, hout⟩ := hIw
  have haeq : τw.vars an.a = mv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hmw]; omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [hmw] at hcw; omega
  rw [haeq] at hrows hids hrest
  refine ⟨τw, ?_, hSw, hrows, hids, hrest, hregs, haeq, harr, hinp, hout⟩
  refine ((Run.assign (x := an.a) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq hrw).mono ?_
  simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
  have e2 : (Cond.lt (Expr.var an.a) (Expr.var an.m)).size = 3 := rfl
  rw [e2]; simp only [Expr.size]; unfold buildCost; ring_nf; try omega

end Mathproof.Problem18ClaudeIMPCertRows20261001
end

-- Module 861/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCertMath20261001
section
/-!
# The arithmetic behind the certificate routine

* `reduce_natural`: elimination commutes with a linear map through which the observation factors.
* `spanCheck_fst_eq`: the span test of `arrayCertificate` is the vanishing of the first `c`
  coordinates of the augmented residual, so one reduction serves both outputs.
* `restRows_augmented`, `rowVec_query`: slot valuations holding the augmented rows and query.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPCertMath20261001

open Problem18Elimination20260929 Problem18ArrayElimination20260929
  Problem18EliminationCoordinates20260929
open Mathproof.Problem18EffectiveEliminationBackend20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPReduce20261001

section natural

variable {K M M' ι : Type*} [Field K] [DecidableEq K] [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M']

theorem eliminate_natural (p' : M' →ₗ[K] (ι → K)) (π : M →ₗ[K] M') (i : ι) (v y : M) :
    π (eliminate (p'.comp π) i v y) = eliminate p' i (π v) (π y) := by
  simp only [eliminate_apply, map_sub, map_smul, LinearMap.comp_apply]

theorem pivot_natural (coords : List ι) (p' : M' →ₗ[K] (ι → K)) (π : M →ₗ[K] M') (v : M) :
    pivot coords (p'.comp π) v = pivot coords p' (π v) := rfl

/-- **Naturality of elimination.** -/
theorem reduce_natural (coords : List ι) (p' : M' →ₗ[K] (ι → K)) (π : M →ₗ[K] M') :
    ∀ (vs : List M) (x : M),
      π (reduce coords (p'.comp π) vs x) = reduce coords p' (vs.map π) (π x)
  | [], x => by simp [reduce]
  | v :: vs, x => by
    cases h : pivot coords p' (π v) with
    | none =>
      have h' : pivot coords (p'.comp π) v = none := (pivot_natural coords p' π v).trans h
      simp only [reduce, h, h', List.map_cons]
      exact reduce_natural coords p' π vs x
    | some i =>
      have h' : pivot coords (p'.comp π) v = some i := (pivot_natural coords p' π v).trans h
      simp only [reduce, h, h', List.map_cons, LinearMap.comp_apply]
      have hl : (vs.map (eliminate (p'.comp π) i v)).map π = (vs.map π).map (eliminate p' i (π v)) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left (fun w _ => eliminate_natural p' π i v w)
      rw [reduce_natural coords p' π (vs.map (eliminate (p'.comp π) i v)), hl, eliminate_natural]
termination_by vs => vs.length

end natural

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem map_finRange_getElem {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun j => f l[j.val]) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp

/-- **One reduction serves both outputs.** -/
theorem spanCheck_fst_eq {c : ℕ} (rs : List (Vector K c)) (x : Vector K c) :
    (spanCheck rs x).1 = decide (observe (Fin.castAdd rs.length)
      (read (reduceArray (List.finRange c) (Fin.castAdd rs.length) (rows (rowFamily rs))
        (query (read x))).1) = 0) := by
  have ho : (observe (K := K) (Fin.castAdd rs.length) :
      (Fin (c + rs.length) → K) →ₗ[K] (Fin c → K)) =
      (observe (K := K) (id : Fin c → Fin c)).comp (observe (Fin.castAdd rs.length)) := by
    ext; rfl
  have hid : (observe (K := K) (id : Fin c → Fin c)) = LinearMap.id := by ext; rfl
  have hrows : ((rows (rowFamily rs)).map read).map (observe (K := K) (Fin.castAdd rs.length)) =
      rs.map read := by
    simp only [rows, List.map_map, Function.comp_def, augmented_prefix]
    exact map_finRange_getElem rs read
  have key := reduce_natural (List.finRange c) (observe (K := K) (id : Fin c → Fin c))
    (observe (Fin.castAdd rs.length)) ((rows (rowFamily rs)).map read) (read (query (read x)))
  rw [← ho] at key
  simp only [spanCheck, reduceArray_read]
  congr 2
  rw [key, hrows, query_prefix]

/-- The work rows hold the augmented rows. -/
theorem restRows_augmented {c : ℕ} (g : ℕ → K) (rs : List (Vector K c))
    (hrow : ∀ u (hu : u < rs.length) (k : Fin c),
      g (rowStart (c + rs.length) u + k.val) = read rs[u] k)
    (hid : ∀ u < rs.length, ∀ b < rs.length,
      g (rowStart (c + rs.length) u + c + b) = if u = b then (1 : K) else 0) :
    restRows g (c + rs.length) rs.length 0 = (rows (rowFamily rs)).map read := by
  rw [restRows_zero]
  apply List.ext_getElem
  · simp [rows]
  · intro t h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, rows, List.getElem_finRange]
    funext j
    refine Fin.addCases (fun i => ?_) (fun b => ?_) j
    · simp only [rowVec, augmented, read_ofFn, Fin.addCases_left, Fin.coe_castAdd, rowFamily]
      rw [hrow t h1 i]
      rfl
    · simp only [rowVec, augmented, read_ofFn, Fin.addCases_right, Fin.coe_natAdd]
      rw [← Nat.add_assoc, hid t h1 b.val b.isLt, Pi.single_apply]
      by_cases htb : t = b.val
      · rw [if_pos htb, if_pos (Fin.ext (by simp [htb]))]
      · rw [if_neg htb, if_neg (fun h => htb (by rw [h]; rfl))]

/-- The work vector holds the query. -/
theorem rowVec_query {c m : ℕ} (g : ℕ → K) (x : Vector K c)
    (hx : ∀ k : Fin c, g (5 + k.val) = read x k) (hz : ∀ b < m, g (5 + c + b) = 0) :
    rowVec g 5 (c + m) = read (query (m := m) (read x)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun b => ?_) j
  · simp only [rowVec, query, read_ofFn, Fin.addCases_left, Fin.coe_castAdd]
    exact hx i
  · simp only [rowVec, query, read_ofFn, Fin.addCases_right, Fin.coe_natAdd, Pi.zero_apply]
    rw [← Nat.add_assoc]; exact hz b.val b.isLt

theorem castLE_eq_castAdd (c m : ℕ) (h : c ≤ c + m) :
    (Fin.castLE h : Fin c → Fin (c + m)) = Fin.castAdd m := by
  funext i; rfl

/-- The coefficients of `arrayCertificate` read off the augmented residual. -/
theorem arrayCertificate_coefficients_read {c : ℕ} (rs : List (Vector K c)) (x : Vector K c)
    (j : Fin rs.length) :
    read (arrayCertificate rs x).coefficients j =
      -(reduce (List.finRange c) (observe (Fin.castAdd rs.length)) ((rows (rowFamily rs)).map read)
        (read (query (m := rs.length) (read x)))) (j.natAdd c) := by
  simp only [arrayCertificate, read_ofFn, reduceArray_read]

theorem arrayCertificate_member_eq {c : ℕ} (rs : List (Vector K c)) (x : Vector K c) :
    (arrayCertificate rs x).member = decide (observe (Fin.castAdd rs.length)
      (reduce (List.finRange c) (observe (Fin.castAdd rs.length)) ((rows (rowFamily rs)).map read)
        (read (query (m := rs.length) (read x)))) = 0) := by
  simp only [arrayCertificate]
  rw [spanCheck_fst_eq, reduceArray_read]

end Mathproof.Problem18ClaudeIMPCertMath20261001
end

-- Module 862/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCert20261001
section
/-!
# The span certificate as a program

`certCom` reads `m` source rows of length `c` (stride `c` from slot `sB`) and a query (slot `xB`),
builds the augmented system `[rows | I]`, `[x | 0]` at `rowStart (c + m)`, runs one reduction with
pivots in the first `c` columns, tests the first `c` residual coordinates for zero (register `z`),
and writes the negated last `m` residual coordinates to slots `oB, …, oB + m - 1`.

`cert_run`: `z = 0` exactly when `(arrayCertificate rs x).member`, the output slots hold
`(arrayCertificate rs x).coefficients`, within `certCost`, which is linear in the macro costs.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Mathproof.Problem18ClaudeIMPCert20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudeIMPZero20261001
open Mathproof.Problem18ClaudeIMPCertBuild20261001
open Mathproof.Problem18ClaudeIMPCertRows20261001
open Mathproof.Problem18ClaudeIMPCertMath20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929
  Problem18EliminationCoordinates20260929
open Mathproof.Problem18EffectiveEliminationBackend20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-- The certificate routine. -/
def certCom (M : FieldMacros F r) (q : RNames) (an : ANames) : Com :=
  .seq (.assign an.Nw (plus (.var an.c) (.var an.m)))
  (.seq (.assign q.N (.var an.c))
  (.seq (buildLoop M q an)
  (.seq (copyLoop M q (.lit 5) (.var an.xB))
  (.seq (.assign an.a (.var an.m))
  (.seq (fillLoop r q an (plus (.lit 5) (.var an.c)))
  (.seq (.assign q.N (.var an.Nw))
  (.seq (.assign q.n (.var an.c))
  (.seq (.assign q.c (.var an.m))
  (.seq (reduceLoop M q)
  (.seq (.assign q.N (.var an.c))
  (.seq (zeroTest M q an.z an.k)
  (.seq (.assign q.N (.var an.m))
    (mapLoop r q M.neg (.var an.oB) (plus (.lit 5) (.var an.c)))))))))))))))

/-- Its cost: linear in the macro costs. -/
def certCost (M : FieldMacros F r) (q : RNames) (an : ANames) (e cv mv : ℕ) : ℕ :=
  4 + 2 + buildCost M an e cv mv + copyCost M (.lit 5) (.var an.xB) cv + 2 +
    fillCost (plus (.lit 5) (.var an.c)) e mv + 2 + 2 + 2 + reduceCost M q (cv + mv) cv mv + 2 +
    zeroCost M cv + 2 + mapCost (.var an.oB) (plus (.lit 5) (.var an.c)) M.costPoint mv

/-- The registers the routine changes. -/
def certMoving (q : RNames) (an : ANames) : List String :=
  [q.N, q.n, q.c, q.u, q.w, q.j, q.i, q.pv, q.f, an.Nw, an.a, an.b, an.z, an.k]

/-- **The span certificate.** -/
theorem cert_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (an : ANames)
    (ha : an.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    (hz0 : val F r q.WS σ 0 = 0) {c : ℕ} (rs : List (Vector K c)) (x : Vector K c)
    {sv xv ov : ℕ} (hc : σ.vars an.c = c) (hm : σ.vars an.m = rs.length)
    (hsB : σ.vars an.sB = sv) (hxB : σ.vars an.xB = xv) (hoB : σ.vars an.oB = ov)
    (hlay : rowStart (c + rs.length) rs.length ≤ sv) (hsx : sv + rs.length * c ≤ xv)
    (hxo : xv + c ≤ ov) (hoS : ov + rs.length ≤ Sn)
    (hrs : ∀ u (hu : u < rs.length) (k : Fin c), val F r q.WS σ (sv + u * c + k.val) = read rs[u] k)
    (hx : ∀ k : Fin c, val F r q.WS σ (xv + k.val) = read x k) :
    ∃ τ, Run B (certCom M q an) σ τ (certCost M q an F.e c rs.length) ∧
      Slots F r q.WS Sn B τ ∧
      (τ.vars an.z = 0 ↔ (arrayCertificate rs x).member = true) ∧ τ.vars an.z ≤ 1 ∧
      (∀ j : Fin rs.length,
        val F r q.WS τ (ov + j.val) = read (arrayCertificate rs x).coefficients j) ∧
      (∀ s < Sn, (s = 0 ∨ sv ≤ s) → (s < ov ∨ ov + rs.length ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ∉ certMoving q an → τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  set m := rs.length with hmdef
  have hSB := hS.slots_word
  have hr0 : rowStart (c + m) 0 = 5 + (c + m) := by unfold rowStart; omega
  have hrm : rowStart (c + m) 0 ≤ rowStart (c + m) m := rowStart_mono (Nat.zero_le _)
  have hmc : m * c ≤ sv + m * c := Nat.le_add_left _ _
  have hmB : m < B := by omega
  have hcB : c < B := by omega
  -- names
  have rNS : q.N ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have rnS : q.n ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have rcS : q.c ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have aNw : an.Nw ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have aa : an.a ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have ac : an.c ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have am : an.m ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have asB : an.sB ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have axB : an.xB ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have aoB : an.oB ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have az : an.z ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have ak : an.k ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  have nNwW : an.Nw ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nNW : q.N ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nnW : q.n ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have ncW : q.c ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have naW : an.a ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nzk : an.z ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nzW : an.z ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nkW : an.k ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nzN : an.z ≠ q.N := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nkN : an.k ≠ q.N := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nab : an.a ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nak : an.a ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nmb : an.m ≠ an.b := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nmk : an.m ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nbk : an.b ≠ an.k := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have nbW : an.b ≠ q.WS := ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  have ab : an.b ∉ regNames r := ha.avoid _ (by simp [ANames.list])
  -- the moving set
  have hmov : ∀ y, y ∉ certMoving q an → y ≠ q.N ∧ y ≠ q.n ∧ y ≠ q.c ∧ y ≠ q.u ∧ y ≠ q.w ∧
      y ≠ q.j ∧ y ≠ q.i ∧ y ≠ q.pv ∧ y ≠ q.f ∧ y ≠ an.Nw ∧ y ≠ an.a ∧ y ≠ an.b ∧ y ≠ an.z ∧
      y ≠ an.k := by
    intro y hy
    simp only [certMoving, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    exact hy
  have hqmov : ∀ y, y ∉ certMoving q an → y ∉ q.moving := by
    intro y hy hy'
    obtain ⟨_, _, _, h4, h5, h6, h7, h8, h9, _⟩ := hmov y hy
    simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with h | h | h | h | h | h <;> contradiction
  have stab : ∀ y ∈ [an.c, an.m, an.sB, an.xB, an.oB], y ∉ certMoving q an := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [certMoving, List.mem_cons, List.not_mem_nil, or_false, not_or]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])
  -- Stable: what every phase keeps
  let Stab : Env → Prop := fun τ => ∀ y, y ∉ regNames r → y ∉ certMoving q an →
    τ.vars y = σ.vars y
  have stc : ∀ τ, Stab τ → τ.vars an.c = c := fun τ h => by
    rw [h _ ac (stab _ (by simp)), hc]
  have stm : ∀ τ, Stab τ → τ.vars an.m = m := fun τ h => by
    rw [h _ am (stab _ (by simp)), hm]
  have sts : ∀ τ, Stab τ → τ.vars an.sB = sv := fun τ h => by
    rw [h _ asB (stab _ (by simp)), hsB]
  have stx : ∀ τ, Stab τ → τ.vars an.xB = xv := fun τ h => by
    rw [h _ axB (stab _ (by simp)), hxB]
  have sto : ∀ τ, Stab τ → τ.vars an.oB = ov := fun τ h => by
    rw [h _ aoB (stab _ (by simp)), hoB]
  have setStab : ∀ τ, Stab τ → ∀ y₀ ∈ certMoving q an, ∀ v, Stab (τ.setVar y₀ v) := by
    intro τ h y₀ hy₀ v y hy hym
    have : y ≠ y₀ := fun e => hym (e ▸ hy₀)
    simp only [vars_setVar, if_neg this]; exact h y hy hym
  have hσ : Stab σ := fun _ _ _ => rfl
  have hc' := hc
  have hm' := hm
  -- phase 1: Nw := c + m; N := c
  have e1 : (plus (.var an.c) (.var an.m)).evalB B σ = some (c + m) := by
    unfold plus
    have := evalB_bin (op := .add) (evalB_var (σ := σ) (x := an.c) (B := B) (by omega))
      (evalB_var (σ := σ) (x := an.m) (B := B) (by omega))
      (by change σ.vars an.c + σ.vars an.m < B; omega)
    rw [hc, hm] at this; exact this
  set σ1 := σ.setVar an.Nw (c + m) with hσ1
  have hS1 : Slots F r q.WS Sn B σ1 := Slots.setVar F r hS aNw nNwW _
  have st1 : Stab σ1 := setStab σ hσ _ (by simp [certMoving]) _
  have e2 : (Expr.var an.c).evalB B σ1 = some c := by
    rw [← stc σ1 st1]; exact evalB_var (by rw [stc σ1 st1]; omega)
  set σ2 := σ1.setVar q.N c with hσ2
  have hS2 : Slots F r q.WS Sn B σ2 := Slots.setVar F r hS1 rNS nNW _
  have st2 : Stab σ2 := setStab σ1 st1 _ (by simp [certMoving]) _
  have hv2 : ∀ s, val F r q.WS σ2 s = val F r q.WS σ s := fun s => by
    rw [hσ2, val_setVar F r nNW, hσ1, val_setVar F r nNwW]
  have hNw2 : σ2.vars an.Nw = c + m := by
    rw [hσ2, vars_setVar, if_neg (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))]
    simp [hσ1]
  -- phase 2: the augmented rows
  obtain ⟨τ3, hr3, hS3, hrows3, hids3, hfr3, hreg3, _, harr3, hinp3, hout3⟩ :=
    build_run M q hq an ha hS2 hNw2 (stc σ2 st2) (stm σ2 st2) (sts σ2 st2)
      (by simp [hσ2]) hlay (by omega) hmB
  have st3 : Stab τ3 := fun y hy hym => by
    obtain ⟨_, _, _, _, _, h6, _, _, _, _, h11, h12, _, h14⟩ := hmov y hym
    rw [hreg3 y hy h6 h11 h12 h14]; exact st2 y hy hym
  have hN3 : τ3.vars q.N = c := by
    rw [hreg3 q.N rNS (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
      (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
      (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
      (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))]
    simp [hσ2]
  -- phase 3: the query
  have hlx : ∀ y ∈ [an.xB], y ∉ regNames r ∧ y ≠ q.j := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact ⟨axB, ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])⟩
  have ex3 : (Expr.var an.xB).evalB B τ3 = some xv := by
    rw [← stx τ3 st3]; exact evalB_var (by rw [stx τ3 st3]; omega)
  obtain ⟨τ4, hr4, hS4, hv4, hfr4, hreg4, _, harr4, hinp4, hout4⟩ :=
    copy_run M q hq [an.xB] hlx (.lit 5) (.var an.xB) trivial (by simp [VarsIn]) hS3
      (evalB_lit (by omega)) ex3 hN3 (by omega) (by omega) (by omega)
  have st4 : Stab τ4 := fun y hy hym => by
    rw [hreg4 y hy (hmov y hym).2.2.2.2.2.1]; exact st3 y hy hym
  -- phase 4: zero suffix of the query
  have em4 : (Expr.var an.m).evalB B τ4 = some m := by
    rw [← stm τ4 st4]; exact evalB_var (by rw [stm τ4 st4]; omega)
  set σ5 := τ4.setVar an.a m with hσ5
  have hS5 : Slots F r q.WS Sn B σ5 := Slots.setVar F r hS4 aa naW _
  have st5 : Stab σ5 := setStab τ4 st4 _ (by simp [certMoving]) _
  have hlf : ∀ y ∈ [an.c], y ≠ an.b ∧ y ≠ an.k := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact ⟨ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]),
      ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])⟩
  have eb5 : (plus (.lit 5) (.var an.c)).evalB B σ5 = some (5 + c) := by
    unfold plus
    rw [← stc σ5 st5]
    exact evalB_bin (evalB_lit (by omega)) (evalB_var (by rw [stc σ5 st5]; omega))
      (by change 5 + σ5.vars an.c < B; rw [stc σ5 st5]; omega)
  obtain ⟨τ6, hr6, hS6, hv6, hfr6, hreg6, harr6, hinp6, hout6⟩ :=
    fill_run (F := F) q an nab nak nmb nmk nbk ab nbW ak nkW (plus (.lit 5) (.var an.c)) [an.c]
      hlf (by simp [VarsIn, plus]) hS5 eb5 (by simp [hσ5]) (stm σ5 st5) (by omega) hmB hmB
  have hv6x : ∀ s < Sn, (s < 5 + c ∨ 5 + c + m ≤ s) → val F r q.WS τ6 s = val F r q.WS τ4 s :=
    fun s hs h => by rw [hfr6 s hs h, hσ5, val_setVar F r naW]
  have st6 : Stab τ6 := fun y hy hym => by
    rw [hreg6 y (hmov y hym).2.2.2.2.2.2.2.2.2.2.2.1 (hmov y hym).2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact st5 y hy hym
  -- phase 5: reduction registers
  have eN6 : (Expr.var an.Nw).evalB B τ6 = some (c + m) := by
    have h1 : τ6.vars an.Nw = c + m := by
      rw [hreg6 an.Nw (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
        (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])), hσ5, vars_setVar,
        if_neg (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])),
        hreg4 an.Nw aNw (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])),
        hreg3 an.Nw aNw (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
          (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
          (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h]))
          (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])), hNw2]
    rw [← h1]; exact evalB_var (by rw [h1]; omega)
  set σ7a := τ6.setVar q.N (c + m) with hσ7a
  have st7a : Stab σ7a := setStab τ6 st6 _ (by simp [certMoving]) _
  have ec7 : (Expr.var an.c).evalB B σ7a = some c := by
    rw [← stc σ7a st7a]; exact evalB_var (by rw [stc σ7a st7a]; omega)
  set σ7b := σ7a.setVar q.n c with hσ7b
  have st7b : Stab σ7b := setStab σ7a st7a _ (by simp [certMoving]) _
  have em7 : (Expr.var an.m).evalB B σ7b = some m := by
    rw [← stm σ7b st7b]; exact evalB_var (by rw [stm σ7b st7b]; omega)
  set σ7 := σ7b.setVar q.c m with hσ7
  have st7 : Stab σ7 := setStab σ7b st7b _ (by simp [certMoving]) _
  have hS7 : Slots F r q.WS Sn B σ7 :=
    Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS6 rNS nNW _) rnS nnW _) rcS ncW _
  have hv7 : ∀ s, val F r q.WS σ7 s = val F r q.WS τ6 s := fun s => by
    rw [hσ7, val_setVar F r ncW, hσ7b, val_setVar F r nnW, hσ7a, val_setVar F r nNW]
  have nNc : q.N ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have nNn : q.N ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  have nnc : q.n ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have hN7 : σ7.vars q.N = c + m := by
    rw [hσ7, vars_setVar, if_neg nNc, hσ7b, vars_setVar, if_neg nNn, hσ7a, vars_setVar, if_pos rfl]
  have hn7 : σ7.vars q.n = c := by
    rw [hσ7, vars_setVar, if_neg nnc, hσ7b, vars_setVar, if_pos rfl]
  have hc7 : σ7.vars q.c = m := by simp [hσ7]
  -- the slot contents before the reduction
  have hval7 : ∀ s < Sn, val F r q.WS σ7 s =
      if s < 5 + c then (if 5 ≤ s then val F r q.WS σ (xv + (s - 5)) else val F r q.WS τ3 s)
      else val F r q.WS τ6 s := by
    intro s hs
    rw [hv7]
    by_cases h1 : s < 5 + c
    · rw [if_pos h1, hv6x s hs (Or.inl h1)]
      by_cases h2 : 5 ≤ s
      · rw [if_pos h2]
        have := hv4 (s - 5) (by omega)
        rw [show 5 + (s - 5) = s by omega] at this
        rw [this, hfr3 _ (by omega) (Or.inr (by omega)), hv2]
      · rw [if_neg h2, hfr4 s hs (Or.inl (by omega))]
    · rw [if_neg h1]
  have hrestR : restRows (val F r q.WS σ7) (c + m) m 0 = (rows (rowFamily rs)).map read := by
    apply restRows_augmented
    · intro u hu k
      have hlt : rowStart (c + m) u + (c + m) ≤ rowStart (c + m) m := rowStart_lt hu
      have hrr : rowStart (c + rs.length) u = rowStart (c + m) u := rfl
      have hge := rowStart_ge (c + m) u
      rw [hval7 _ (by omega), if_neg (by omega), hv6x _ (by omega) (Or.inr (by omega)),
        hfr4 _ (by omega) (Or.inr (by omega)), hrows3 u hu k.val k.isLt, hv2]
      exact hrs u hu k
    · intro u hu b hb
      have hlt : rowStart (c + m) u + (c + m) ≤ rowStart (c + m) m := rowStart_lt hu
      have hrr : rowStart (c + rs.length) u = rowStart (c + m) u := rfl
      have hge := rowStart_ge (c + m) u
      rw [hval7 _ (by omega), if_neg (by omega), hv6x _ (by omega) (Or.inr (by omega)),
        hfr4 _ (by omega) (Or.inr (by omega))]
      exact hids3 u hu b hb
  have hquery : rowVec (val F r q.WS σ7) 5 (c + m) = read (query (m := m) (read x)) := by
    apply rowVec_query
    · intro k
      rw [hval7 _ (by omega), if_pos (by omega), if_pos (by omega),
        show 5 + k.val - 5 = k.val by omega]
      exact hx k
    · intro b hb
      rw [hval7 _ (by omega), if_neg (by omega), hv6 b hb, if_neg (by omega)]
  -- phase 6: the reduction
  have hz7 : val F r q.WS σ7 0 = 0 := by
    rw [hval7 0 (by omega), if_pos (by omega), if_neg (by omega), hfr3 0 (by omega)
      (Or.inl (by omega)), hv2]; exact hz0
  obtain ⟨τ8, hr8, hS8, hred8, hfr8, hreg8, harr8, hinp8, hout8⟩ :=
    reduce_run M q hq hS7 hN7 hn7 hc7 (Nat.le_add_right c m) (by omega) hz7 hmB
  have st8 : Stab τ8 := fun y hy hym => by
    rw [hreg8 y hy (hqmov y hym)]; exact st7 y hy hym
  have hres : rowVec (val F r q.WS τ8) 5 (c + m) =
      reduce (List.finRange c) (observe (Fin.castAdd m)) ((rows (rowFamily rs)).map read)
        (read (query (m := m) (read x))) := by
    rw [hred8, hrestR, hquery, castLE_eq_castAdd]
  have hNmov : q.N ∉ q.moving := by
    simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hq.ne_of (by intro h; simp [RNames.list, h])
  have hN8 : τ8.vars q.N = c + m := by
    rw [hreg8 q.N rNS hNmov, hN7]
  -- phase 7: the zero test
  have ec8 : (Expr.var an.c).evalB B τ8 = some c := by
    rw [← stc τ8 st8]; exact evalB_var (by rw [stc τ8 st8]; omega)
  set σ9 := τ8.setVar q.N c with hσ9
  have st9 : Stab σ9 := setStab τ8 st8 _ (by simp [certMoving]) _
  have hS9 : Slots F r q.WS Sn B σ9 := Slots.setVar F r hS8 rNS nNW _
  have hv9 : ∀ s, val F r q.WS σ9 s = val F r q.WS τ8 s := fun s => val_setVar F r nNW τ8 _ s
  have hz9 : val F r q.WS σ9 0 = 0 := by
    rw [hv9, hfr8 0 (by omega) (Or.inl rfl)]; exact hz7
  obtain ⟨τ10, hr10, hS10, hv10, hreg10, hzt10, hzle10, harr10, hinp10, hout10⟩ :=
    zero_run M q hq an.z an.k az ak nzk nzW nkW nzN nkN hS9 (show σ9.vars q.N = c by simp [hσ9]) (by omega) hz9
  have st10 : Stab τ10 := fun y hy hym => by
    rw [hreg10 y hy (hmov y hym).2.2.2.2.2.2.2.2.2.2.2.2.1
      (hmov y hym).2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact st9 y hy hym
  -- phase 8: the coefficients
  have em10 : (Expr.var an.m).evalB B τ10 = some m := by
    rw [← stm τ10 st10]; exact evalB_var (by rw [stm τ10 st10]; omega)
  set σ11 := τ10.setVar q.N m with hσ11
  have st11 : Stab σ11 := setStab τ10 st10 _ (by simp [certMoving]) _
  have hS11 : Slots F r q.WS Sn B σ11 := Slots.setVar F r hS10 rNS nNW _
  have hv11 : ∀ s, val F r q.WS σ11 s = val F r q.WS τ8 s := fun s => by
    rw [hσ11, val_setVar F r nNW, hv10, hv9]
  have hlo : ∀ y ∈ [an.oB, an.c], y ∉ regNames r ∧ y ≠ q.j := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨aoB, ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])⟩
    · exact ⟨ac, ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])⟩
  have eo11 : (Expr.var an.oB).evalB B σ11 = some ov := by
    rw [← sto σ11 st11]; exact evalB_var (by rw [sto σ11 st11]; omega)
  have es11 : (plus (.lit 5) (.var an.c)).evalB B σ11 = some (5 + c) := by
    unfold plus
    rw [← stc σ11 st11]
    exact evalB_bin (evalB_lit (by omega)) (evalB_var (by rw [stc σ11 st11]; omega))
      (by change 5 + σ11.vars an.c < B; rw [stc σ11 st11]; omega)
  obtain ⟨τ12, hr12, hS12, hv12, hfr12, hreg12, _, harr12, hinp12, hout12⟩ :=
    map_run (F := F) M.neg_spec q hq [an.oB, an.c] hlo (.var an.oB) (plus (.lit 5) (.var an.c))
      (by simp [VarsIn]) (by simp [VarsIn, plus]) hS11 eo11 es11 (show σ11.vars q.N = m by simp [hσ11]) (by omega)
      (by omega) (by omega)
  have st12 : Stab τ12 := fun y hy hym => by
    rw [hreg12 y hy (hmov y hym).2.2.2.2.2.1]; exact st11 y hy hym
  have hz12 : τ12.vars an.z = τ10.vars an.z := by
    rw [hreg12 an.z az (ha.ne_of (by intro h; simp [RNames.list, ANames.list, h])), hσ11,
      vars_setVar, if_neg nzN]
  refine ⟨τ12, ?_, hS12, ?_, by rw [hz12]; exact hzle10, ?_, ?_, st12, ?_, ?_, ?_⟩
  · -- cost
    have h1 : Run B (.assign an.Nw (plus (.var an.c) (.var an.m))) σ σ1 4 := Run.assign e1
    have h2 : Run B (.assign q.N (.var an.c)) σ1 σ2 2 := by
      have := Run.assign (x := q.N) e2; exact this
    have h5 : Run B (.assign an.a (.var an.m)) τ4 σ5 2 := Run.assign em4
    have h7a : Run B (.assign q.N (.var an.Nw)) τ6 σ7a 2 := Run.assign eN6
    have h7b : Run B (.assign q.n (.var an.c)) σ7a σ7b 2 := Run.assign ec7
    have h7c : Run B (.assign q.c (.var an.m)) σ7b σ7 2 := Run.assign em7
    have h9 : Run B (.assign q.N (.var an.c)) τ8 σ9 2 := Run.assign ec8
    have h11 : Run B (.assign q.N (.var an.m)) τ10 σ11 2 := Run.assign em10
    refine (h1.seq (h2.seq (hr3.seq (hr4.seq (h5.seq (hr6.seq (h7a.seq (h7b.seq (h7c.seq
      (hr8.seq (h9.seq (hr10.seq (h11.seq hr12))))))))))))).mono ?_
    change _ ≤ certCost M q an F.e c m
    unfold certCost; omega
  · -- membership
    rw [hz12, arrayCertificate_member_eq, decide_eq_true_iff, ← hres]
    constructor
    · intro hz
      funext i
      by_contra hne
      have : τ10.vars an.z = 1 := hzt10.mpr ⟨i.val, i.isLt, by
        rw [hv9]; intro h0; apply hne; simp only [observe_apply, Pi.zero_apply, rowVec]
        exact h0⟩
      omega
    · intro h0
      by_contra hz
      have h1 : τ10.vars an.z = 1 := by omega
      obtain ⟨k, hk, hne⟩ := hzt10.mp h1
      apply hne
      rw [hv9]
      have := congrFun h0 ⟨k, hk⟩
      simpa only [observe_apply, Pi.zero_apply, rowVec, Fin.coe_castAdd] using this
  · -- coefficients
    intro j
    rw [hv12 j.val j.isLt, hv11, arrayCertificate_coefficients_read, ← hres]
    simp only [rowVec, Fin.coe_natAdd]
    rw [Nat.add_assoc]
  · -- slots kept
    intro s hs hs1 hs2
    have hs3 : s = 0 ∨ rowStart (c + m) m ≤ s := by omega
    rw [hfr12 s hs hs2, hv11, hfr8 s hs (by
      rcases hs3 with h | h
      · exact Or.inl h
      · exact Or.inr h)]
    rw [hval7 s hs]
    rcases hs1 with h | h
    · subst h
      rw [if_pos (by omega), if_neg (by omega), hfr3 0 (by omega) (Or.inl (by omega)), hv2]
    · rw [if_neg (by omega), hv6x s hs (Or.inr (by omega)), hfr4 s hs (Or.inr (by omega)),
        hfr3 s hs (Or.inr (by omega)), hv2]
  · intro a h1 h2
    rw [harr12 a h1 h2]
    simp only [hσ11, arrs_setVar]
    rw [harr10 a h1 h2, hσ9, arrs_setVar, harr8 a h1 h2, hσ7, hσ7b, hσ7a]
    simp only [arrs_setVar]
    rw [harr6 a h1, hσ5, arrs_setVar, harr4 a h1 h2, harr3 a h1 h2, hσ2, hσ1]
    simp only [arrs_setVar]
  · rw [hinp12, hσ11, inp_setVar, hinp10, hσ9, inp_setVar, hinp8, hσ7, hσ7b, hσ7a]
    simp only [inp_setVar]
    rw [hinp6, hσ5, inp_setVar, hinp4, hinp3, hσ2, hσ1]
    simp only [inp_setVar]
  · rw [hout12, hσ11, out_setVar, hout10, hσ9, out_setVar, hout8, hσ7, hσ7b, hσ7a]
    simp only [out_setVar]
    rw [hout6, hσ5, out_setVar, hout4, hout3, hσ2, hσ1]
    simp only [out_setVar]

end Mathproof.Problem18ClaudeIMPCert20261001
end

-- Module 863/1686: Mathproof.Meta.Problem18Claude.Problem18PointExtraction20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 11, part 3: extracting the unique rational point of a dense system

For a dense system whose geometric zero set is a single rational point `y₀`, the
Frobenius-closed system of item 9 contains `X_t - y₀_t` for every coordinate (a finite-field
argument: `X_t^q - X_t` is in the ideal and every other value `c` of `X_t` is excluded by a
Nullstellensatz certificate).  One Gaussian elimination per coordinate, against the bounded
Macaulay rows plus the constant row, therefore returns `y₀_t` as the coefficient of the constant
row (`extractPoint_eq`).  The work is counted, and bounded by a format constant times
`Nat.size q + 1` (`extractPoint_cost`).
-/

namespace Mathproof.Problem18PointExtraction20261001

set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18MacaulayCorrectness20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18FiniteLocusRecognition20260930
open Mathproof.Problem18EffectiveEliminationBackend20261001
open Mathproof.Problem18UniformMembershipCertificate20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Mathproof.Problem18FiniteParameterDecision20261001
open Problem18ArrayElimination20260929 Problem18Elimination20260929

variable {k : Type*} [Field k] [DecidableEq k] {M : ℕ}

/-! ### One coordinate -/

section Coordinate

/-- Rows of the coordinate certificate: the Macaulay rows, then the constant row. -/
abbrev coordRows (B : ℕ) (sys : List (DenseInput M B k)) :
    List (Vector k (boundedExponents M (B + certificateDegree M B 1)).length) :=
  macaulayRows B (certificateDegree M B 1) sys ++
    [targetRow 0 (B + certificateDegree M B 1) (unitTarget M)]

/-- Gaussian elimination for `X_t` against the coordinate rows. -/
def coordCertificate (B : ℕ) (sys : List (DenseInput M B k)) (t : Fin M) :
    CertificateResult k (coordRows B sys).length :=
  arrayCertificate (coordRows B sys) (powerRow (B + certificateDegree M B 1) t 1)

/-- The extracted value: the coefficient of the constant row. -/
def coordValue (B : ℕ) (sys : List (DenseInput M B k)) (t : Fin M) : k :=
  vget (coordCertificate B sys t).coefficients
    (macaulayRows B (certificateDegree M B 1) sys).length

noncomputable def coordRowPoly (B : ℕ) (sys : List (DenseInput M B k))
    (gs : List (MvPolynomial (Fin M) k)) (j : ℕ) : MvPolynomial (Fin M) k :=
  if j < (macaulayRows B (certificateDegree M B 1) sys).length then
    (polynomialRows (certificateDegree M B 1) gs).getD j 0
  else 1

theorem coordRow_read (B : ℕ) (sys : List (DenseInput M B k))
    (gs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput B) sys gs)
    (j : Fin (coordRows B sys).length) :
    rowFamily (coordRows B sys) j =
      observePolynomial (B + certificateDegree M B 1) (coordRowPoly B sys gs j.val) := by
  unfold coordRowPoly
  by_cases h : j.val < (macaulayRows B (certificateDegree M B 1) sys).length
  · rw [if_pos h]
    refine Eq.trans ?_ (polynomialRows_observation B (certificateDegree M B 1) sys gs hv ⟨j.val, h⟩)
    simp only [rowFamily, coordRows, List.getElem_append_left h]
  · rw [if_neg h]
    simp only [rowFamily, coordRows, List.getElem_append_right (Nat.le_of_not_lt h),
      List.getElem_singleton]
    exact targetRow_correct 0 _ (unitTarget M) 1 (unitTarget_valid M)

theorem coordRows_length (B : ℕ) (sys : List (DenseInput M B k)) :
    (coordRows B sys).length = (macaulayRows B (certificateDegree M B 1) sys).length + 1 := by
  simp only [coordRows, List.length_append, List.length_singleton]

/-- **Soundness.** A passed certificate puts `X_t - value` in the ideal. -/
theorem coordValue_sound (B : ℕ) (sys : List (DenseInput M B k))
    (gs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput B) sys gs)
    (t : Fin M) (h : (coordCertificate B sys t).member = true) :
    X t - C (coordValue B sys t) ∈ generatedIdeal (gs.toFinset : Set (MvPolynomial (Fin M) k)) := by
  have hF := valid_family_degrees B sys gs hv
  have hc := arrayCertificate_coefficients (coordRows B sys)
    (powerRow (B + certificateDegree M B 1) t 1) h
  rw [powerRow_read, pow_one] at hc
  have hsum : observePolynomial (B + certificateDegree M B 1)
      (∑ j ∈ Finset.range ((macaulayRows B (certificateDegree M B 1) sys).length + 1),
        vget (coordCertificate B sys t).coefficients j • coordRowPoly B sys gs j) =
      observePolynomial (B + certificateDegree M B 1) (X t) := by
    rw [← hc, map_sum, ← coordRows_length, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, coordRow_read B sys gs hv j]
    congr 1
    unfold vget
    exact dif_pos j.isLt
  have hlast : coordRowPoly B sys gs (macaulayRows B (certificateDegree M B 1) sys).length = 1 := by
    rw [coordRowPoly, if_neg (lt_irrefl _)]
  rw [Finset.sum_range_succ, hlast] at hsum
  have hsplit : ∑ j ∈ Finset.range (macaulayRows B (certificateDegree M B 1) sys).length,
      vget (coordCertificate B sys t).coefficients j • coordRowPoly B sys gs j =
      ∑ j ∈ Finset.range (macaulayRows B (certificateDegree M B 1) sys).length,
        vget (coordCertificate B sys t).coefficients j •
          (polynomialRows (certificateDegree M B 1) gs).getD j 0 := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [coordRowPoly, if_pos (Finset.mem_range.mp hj)]
  rw [hsplit] at hsum
  have hP1 : ∑ j ∈ Finset.range (macaulayRows B (certificateDegree M B 1) sys).length,
      vget (coordCertificate B sys t).coefficients j •
        (polynomialRows (certificateDegree M B 1) gs).getD j 0 ∈
      macaulaySpan (gs.toFinset : Set (MvPolynomial (Fin M) k)) (certificateDegree M B 1) :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (polynomialRow_mem _ gs j))
  have hone : vget (coordCertificate B sys t).coefficients
      (macaulayRows B (certificateDegree M B 1) sys).length • (1 : MvPolynomial (Fin M) k) =
      C (coordValue B sys t) := by
    rw [smul_eq_C_mul, mul_one]
    rfl
  rw [hone] at hsum
  have heq := observePolynomial_injective_bounded (B + certificateDegree M B 1) _ _
    ((totalDegree_add _ _).trans (max_le
      (macaulay_span_degree B (certificateDegree M B 1) _ hF hP1)
      (by rw [totalDegree_C]; exact Nat.zero_le _)))
    (by rw [totalDegree_X]; dsimp [certificateDegree]; omega) hsum
  rw [← heq, add_sub_cancel_right]
  exact macaulaySpan_le_ideal (N := M) (K := k) _ _ hP1

/-- **Completeness.** If `X_t - c` is in the ideal, the certificate passes. -/
theorem coordCertificate_member (B : ℕ) (sys : List (DenseInput M B k))
    (gs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput B) sys gs)
    (t : Fin M) (c : k)
    (hc : X t - C c ∈ generatedIdeal (gs.toFinset : Set (MvPolynomial (Fin M) k))) :
    (coordCertificate B sys t).member = true := by
  classical
  have hF := valid_family_degrees B sys gs hv
  rw [coordCertificate, arrayCertificate_member, powerRow_read, pow_one]
  have hdeg : (X t - C c : MvPolynomial (Fin M) k).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega))
  have hmac := (mem_ideal_iff_uniform_macaulay gs.toFinset B hF _).mp hc
  have hmac' : X t - C c ∈ macaulaySpan (gs.toFinset : Set (MvPolynomial (Fin M) k))
      (certificateDegree M B 1) :=
    macaulaySpan_mono (by dsimp [certificateDegree, completionDepth]; omega) hmac
  have hspan : rowSpan (K := k) ((macaulayRows B (certificateDegree M B 1) sys).map read) =
      (macaulaySpan (gs.toFinset : Set _) (certificateDegree M B 1)).map
        (observePolynomial (B + certificateDegree M B 1)) := by
    rw [macaulayRows_read B _ sys gs hv, ← polynomialRows_span _ gs]
    simp only [rowSpan, Submodule.map_span]
    congr 1
    ext x
    simp
  have hsub : rowSpan (K := k) ((macaulayRows B (certificateDegree M B 1) sys).map read) ≤
      rowSpan (K := k) ((coordRows B sys).map read) := by
    apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_setOf_eq, coordRows, List.map_append, List.mem_append] at hx ⊢
    exact Or.inl hx
  have h1 : observePolynomial (B + certificateDegree M B 1) (X t - C c) ∈
      rowSpan (K := k) ((coordRows B sys).map read) :=
    hsub (by rw [hspan]; exact ⟨_, hmac', rfl⟩)
  have h2 : observePolynomial (B + certificateDegree M B 1) (C c : MvPolynomial (Fin M) k) ∈
      rowSpan (K := k) ((coordRows B sys).map read) := by
    have hC : (C c : MvPolynomial (Fin M) k) = c • 1 := by rw [smul_eq_C_mul, mul_one]
    rw [hC, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Set.mem_setOf_eq, coordRows, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_singleton]
    right
    exact (targetRow_correct 0 _ (unitTarget M) 1 (unitTarget_valid M)).symm
  have hX : observePolynomial (B + certificateDegree M B 1) (X t : MvPolynomial (Fin M) k) =
      observePolynomial (B + certificateDegree M B 1) (X t - C c) +
        observePolynomial (B + certificateDegree M B 1) (C c) := by
    rw [← map_add, sub_add_cancel]
  rw [hX]
  exact Submodule.add_mem _ h1 h2

end Coordinate

/-! ### The finite-field step -/

section FiniteField

variable [Fintype k]

theorem prod_X_sub_C_eq : ∏ c : k, (Polynomial.X - Polynomial.C c) =
    (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k) := by
  classical
  have hm : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k).Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hr := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq
      Fintype.one_lt_card]
    rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at hr
  rw [← hr, Finset.prod_eq_multiset_prod]

/-- If `X_t^q - X_t ∈ J` and every value `c ≠ u` of `X_t` is excluded, then `X_t - u ∈ J`. -/
theorem sub_mem_of_excluded (J : Ideal (MvPolynomial (Fin M) k)) (t : Fin M) (u : k)
    (hQ : X t ^ Fintype.card k - X t ∈ J)
    (hex : ∀ c, c ≠ u → (1 : MvPolynomial (Fin M) k) ∈ J ⊔ Ideal.span {X t - C c}) :
    X t - C u ∈ J := by
  classical
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  set f : k → MvPolynomial (Fin M) k ⧸ J := fun c => Ideal.Quotient.mk J (X t - C c) with hf
  have hunit : ∀ c ∈ Finset.univ.erase u, IsUnit (f c) := by
    intro c hc
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hex c (Finset.ne_of_mem_erase hc))
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk J e) ?_
    have h1 := congrArg (Ideal.Quotient.mk J) hab
    rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul] at h1
    rw [hf, mul_comm]
    exact h1
  have hprod : ∏ c, f c = 0 := by
    have h := congrArg (fun p => Ideal.Quotient.mk J (Polynomial.aeval (X t : MvPolynomial (Fin M) k) p))
      (prod_X_sub_C_eq (k := k))
    simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_pow,
      MvPolynomial.algebraMap_eq] at h
    rw [hf]
    simp only [map_sub]
    have h2 : Ideal.Quotient.mk J (X t ^ Fintype.card k - X t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hQ
    rw [map_sub, map_pow] at h2
    rw [← h2]
    convert h using 2
    all_goals simp [MvPolynomial.algebraMap_eq]
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u)] at hprod
  have hu : IsUnit (∏ c ∈ Finset.univ.erase u, f c) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one hunit
  exact (hu.mul_left_eq_zero).mp hprod

end FiniteField

/-! ### The point -/

section Point

/-- Extract the point: Frobenius closure, then one certificate per coordinate. -/
def extractPoint (Q d : ℕ) (vs : List (DenseInput M d k)) : (Fin M → k) × ℕ :=
  let steps := coordinateSteps Q d vs
  let sys := frobeniusSystem Q d vs
  (fun t => coordValue (frobeniusDegree M d) sys t,
    (steps.map fun s => s.2.2).sum +
      ((List.finRange M).map fun t => (coordCertificate (frobeniusDegree M d) sys t).fieldOps).sum)

variable [Fintype k]

theorem aeval_self (y : Fin M → k) (f : MvPolynomial (Fin M) k) : aeval y f = eval y f := rfl

theorem eval_eq_aeval_self (y : Fin M → k) (f : MvPolynomial (Fin M) k) :
    eval y f = aeval y f := rfl

theorem frobenius_sub_mem (Q d : ℕ) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hpass : ∀ i, (eliminantCertificate d vs i).member = true) (t : Fin M) :
    X t ^ Q - X t ∈ generatedIdeal ((frobeniusPolys Q d vs fs).toFinset :
      Set (MvPolynomial (Fin M) k)) := by
  classical
  have hfsJ : generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k)) ≤
      generatedIdeal ((frobeniusPolys Q d vs fs).toFinset : Set (MvPolynomial (Fin M) k)) := by
    unfold generatedIdeal
    apply Ideal.span_mono
    intro f hf
    simp only [Finset.mem_coe, List.mem_toFinset] at hf ⊢
    exact List.mem_append_left _ hf
  have hmod := hfsJ (eliminant_mem d vs fs hv t (hpass t))
  have hrow : frobeniusPoly t (frobeniusResidue (eliminantCoefficients d vs t) Q).1 ∈
      generatedIdeal ((frobeniusPolys Q d vs fs).toFinset : Set (MvPolynomial (Fin M) k)) := by
    apply Ideal.subset_span
    simp only [Finset.mem_coe, List.mem_toFinset, frobeniusPolys, List.mem_append, List.mem_map,
      List.mem_finRange, true_and]
    exact Or.inr ⟨t, rfl⟩
  have h := frobeniusResidue_spec (eliminantDegree_pos M d) (eliminantCoefficients d vs t) Q
  rw [← map_pow] at h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have h2 := congrArg (Polynomial.aeval (X t : MvPolynomial (Fin M) k)) hg
  rw [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h2
  have hdecomp : (X t : MvPolynomial (Fin M) k) ^ Q - X t =
      frobeniusPoly t (frobeniusResidue (eliminantCoefficients d vs t) Q).1 -
        Polynomial.aeval (X t : MvPolynomial (Fin M) k)
            (modulus (eliminantCoefficients d vs t)) *
          Polynomial.aeval (X t : MvPolynomial (Fin M) k) g := by
    rw [frobeniusPoly, ← h2]
    ring
  rw [hdecomp]
  exact Ideal.sub_mem _ hrow (Ideal.mul_mem_right _ _ hmod)

theorem rational_root_frobenius (Q d : ℕ) (hQ : Q = Fintype.card k) (vs : List (DenseInput M d k))
    (fs : List (MvPolynomial (Fin M) k)) (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (hpass : ∀ i, (eliminantCertificate d vs i).member = true)
    (y : Fin M → k) (hy : ∀ f ∈ fs, eval y f = 0) :
    ∀ f ∈ frobeniusPolys Q d vs fs, eval y f = 0 := by
  intro f hf
  simp only [frobeniusPolys, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hf
  rcases hf with hf | ⟨i, rfl⟩
  · exact hy f hf
  · have hm : Polynomial.aeval (y i) (modulus (eliminantCoefficients d vs i)) = 0 := by
      have h0 := aeval_generatedIdeal (L := k) y fs (fun f hf => by
        rw [aeval_self]; exact hy f hf) _ (eliminant_mem d vs fs hv i (hpass i))
      rw [aeval_aeval_X] at h0
      exact h0
    have hfe := frobenius_eval (eliminantDegree_pos M d) (eliminantCoefficients d vs i) Q (y i) hm
    rw [frobeniusPoly, map_sub]
    simp only [eval_eq_aeval_self]
    rw [aeval_aeval_X, hfe, hQ, FiniteField.pow_card,
      aeval_X, sub_self]

/-- **Extraction.** If the system has the single geometric root `y₀`, rational, the extracted
point is `y₀`. -/
theorem extractPoint_eq {L : Type*} [Field L] [Algebra k L] [IsAlgClosed L]
    [Algebra.IsAlgebraic k L] (Q d : ℕ) (hQ : Q = Fintype.card k)
    (vs : List (DenseInput M d k)) (fs : List (MvPolynomial (Fin M) k))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs) (y0 : Fin M → k)
    (hy0 : ∀ f ∈ fs, eval y0 f = 0)
    (huniq : ∀ x : Fin M → L, (∀ f ∈ fs, aeval x f = 0) → x = fun i => algebraMap k L (y0 i)) :
    (extractPoint Q d vs).1 = y0 := by
  classical
  have hfin : (zeroLocus L (generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin M) k)))).Finite := by
    refine (Set.finite_singleton (fun i => algebraMap k L (y0 i))).subset ?_
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    exact huniq x (fun f hf => hx f (Ideal.subset_span (by simpa using hf)))
  have hpass := gate_of_finite d vs fs hv hfin
  have hv' := frobeniusSystem_valid Q d vs fs hv
  have hroot := rational_root_frobenius Q d hQ vs fs hv hpass y0 hy0
  funext t
  have hJ : X t - C (y0 t) ∈ generatedIdeal ((frobeniusPolys Q d vs fs).toFinset :
      Set (MvPolynomial (Fin M) k)) := by
    apply sub_mem_of_excluded _ t (y0 t) (hQ ▸ frobenius_sub_mem Q d vs fs hv hpass t)
    intro c hc
    have h1 : (1 : MvPolynomial (Fin M) k) ∈ generatedIdeal
        ((frobeniusPolys Q d vs fs ++ [X t - C c]).toFinset : Set (MvPolynomial (Fin M) k)) := by
      rw [one_mem_ideal_iff_no_geometric_root (L := L)]
      rintro ⟨x, hx⟩
      have hxfs : ∀ f ∈ fs, aeval x f = 0 := fun f hf =>
        hx f (List.mem_append_left _ (List.mem_append_left _ hf))
      have hxt := hx (X t - C c) (List.mem_append_right _ (List.mem_singleton_self _))
      rw [huniq x hxfs, map_sub, aeval_X, aeval_C, sub_eq_zero] at hxt
      exact hc (FaithfulSMul.algebraMap_injective k L hxt).symm
    refine (Ideal.span_le.mpr ?_) h1
    intro f hf
    simp only [Finset.coe_insert, Finset.mem_coe, List.mem_toFinset, List.mem_append,
      List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact Ideal.mem_sup_left (Ideal.subset_span (by simpa using hf))
    · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hmem := coordCertificate_member (frobeniusDegree M d) (frobeniusSystem Q d vs)
    (frobeniusPolys Q d vs fs) hv' t (y0 t) hJ
  have hsound := coordValue_sound (frobeniusDegree M d) (frobeniusSystem Q d vs)
    (frobeniusPolys Q d vs fs) hv' t hmem
  have h0 := aeval_generatedIdeal (L := k) y0 _ (fun f hf => by
    rw [aeval_self]; exact hroot f hf) _ hsound
  rw [aeval_self, map_sub, eval_X, eval_C, sub_eq_zero] at h0
  exact h0.symm

end Point

/-! ### Cost -/

section Cost

/-- Rows of the coordinate certificate, bounded by the format. -/
def coordRowBound (M d s : ℕ) : ℕ :=
  (s + M) * (certificateDegree M (frobeniusDegree M d) 1 + 1) ^ M + 1

def coordColumns (M d : ℕ) : ℕ :=
  (frobeniusDegree M d + certificateDegree M (frobeniusDegree M d) 1 + 1) ^ M

def coordBound (M d s : ℕ) : ℕ :=
  2 * coordRowBound M d s * coordColumns M d +
    (4 * coordColumns M d + 2 * coordRowBound M d s + 2) * coordRowBound M d s ^ 2 +
    coordColumns M d + coordRowBound M d s

/-- The format constant of extraction. -/
def extractConst (M d s : ℕ) : ℕ :=
  M * coordinateFixedCost M d s + M * coordinateSlopeCost M d + M * coordBound M d s

theorem coordCertificate_cost (d : ℕ) (vs : List (DenseInput M d k)) (Q s : ℕ)
    (hs : vs.length ≤ s) (t : Fin M) :
    (coordCertificate (frobeniusDegree M d) (frobeniusSystem Q d vs) t).fieldOps ≤
      coordBound M d s := by
  have h := arrayCertificate_cost (coordRows (frobeniusDegree M d) (frobeniusSystem Q d vs))
    (powerRow (frobeniusDegree M d + certificateDegree M (frobeniusDegree M d) 1) t 1)
  have hlen : (frobeniusSystem Q d vs).length = vs.length + M := by
    simp [frobeniusSystem, coordinateSteps]
  have hr : (coordRows (frobeniusDegree M d) (frobeniusSystem Q d vs)).length ≤
      coordRowBound M d s := by
    rw [coordRows_length, macaulayRows_length, hlen, coordRowBound]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hs _)
      (multiplierExponents_length_le _)) _
  have hc : (boundedExponents M (frobeniusDegree M d +
      certificateDegree M (frobeniusDegree M d) 1)).length = coordColumns M d := by
    rw [boundedExponents_length, coordColumns]
  refine h.trans ?_
  generalize (coordRows (frobeniusDegree M d) (frobeniusSystem Q d vs)).length = R at hr ⊢
  rw [hc]
  unfold coordBound
  gcongr

theorem extractPoint_cost (Q d : ℕ) (vs : List (DenseInput M d k)) (s : ℕ)
    (hs : vs.length ≤ s) :
    (extractPoint Q d vs).2 ≤ extractConst M d s * (Nat.size Q + 1) := by
  have hops : ((coordinateSteps Q d vs).map fun t => t.2.2).sum ≤
      M * coordinateFixedCost M d s + M * coordinateSlopeCost M d * Nat.size Q := by
    have h := List.sum_le_card_nsmul ((coordinateSteps Q d vs).map fun t => t.2.2)
      (coordinateFixedCost M d s + coordinateSlopeCost M d * Nat.size Q) (by
        intro x hx
        simp only [coordinateSteps, List.map_map, List.mem_map, List.mem_finRange, true_and,
          Function.comp_apply] at hx
        obtain ⟨i, rfl⟩ := hx
        exact coordinateStep_cost Q d vs s hs i)
    simp only [coordinateSteps, List.map_map, List.length_map, List.length_finRange,
      smul_eq_mul] at h
    simp only [coordinateSteps, List.map_map]
    nlinarith [h]
  have hcert : ((List.finRange M).map fun t =>
      (coordCertificate (frobeniusDegree M d) (frobeniusSystem Q d vs) t).fieldOps).sum ≤
      M * coordBound M d s := by
    have h := List.sum_le_card_nsmul ((List.finRange M).map fun t =>
      (coordCertificate (frobeniusDegree M d) (frobeniusSystem Q d vs) t).fieldOps)
      (coordBound M d s) (by
        intro x hx
        simp only [List.mem_map, List.mem_finRange, true_and] at hx
        obtain ⟨t, rfl⟩ := hx
        exact coordCertificate_cost d vs Q s hs t)
    simpa only [List.length_map, List.length_finRange, smul_eq_mul] using h
  show ((coordinateSteps Q d vs).map fun s => s.2.2).sum +
      ((List.finRange M).map fun t =>
        (coordCertificate (frobeniusDegree M d) (frobeniusSystem Q d vs) t).fieldOps).sum ≤ _
  unfold extractConst
  nlinarith [hops, hcert, Nat.zero_le (Nat.size Q), Nat.zero_le (M * coordinateFixedCost M d s),
    Nat.zero_le (M * coordBound M d s)]

end Cost

end Mathproof.Problem18PointExtraction20261001
end

-- Module 899/1686: Mathproof.Meta.Problem18EliminationKernelFamily20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual Gaussian kernel generators. No basis choice or field enumeration occurs in the algorithm. -/
namespace Mathproof.Problem18EliminationKernelFamily20261001
open scoped BigOperators
open Problem18Elimination20260929 Problem18ArrayElimination20260929
  Problem18EliminationCoordinates20260929
variable {K : Type*} [Field K] [DecidableEq K] {n m : Nat}

/-- Proof-side linear map for the actual augmented input array. -/
def queryLinear : (Fin n→K)→ₗ[K](Fin (n+m)→K) :=
  LinearMap.pi (Fin.addCases (fun i=>LinearMap.proj i) (fun _=>0))

theorem queryLinear_apply (x : Fin n→K) :
    queryLinear (m:=m) x=read (query x) := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [queryLinear,query]

/-- The executable coordinate algorithm is linear in its query, even for dependent rows. -/
def coordinatesLinear (v : Fin m→Fin n→K) : (Fin n→K)→ₗ[K](Fin m→K) :=
  -((observe (Fin.natAdd n)).comp
    ((reduce (List.finRange n) (observe (Fin.castAdd m)) ((rows v).map read)).comp
      queryLinear))

theorem coordinatesLinear_apply (v : Fin m→Fin n→K) (x : Fin n→K) :
    coordinatesLinear v x=read (coordinates v x) := by
  ext j
  simp only [coordinatesLinear,LinearMap.neg_apply,LinearMap.comp_apply,
    queryLinear_apply,Pi.neg_apply,observe_apply,coordinates,read_ofFn,reduceArray_read]

/-- The residual projection on the coefficient space. -/
def kernelProjection (v : Fin m→Fin n→K) : (Fin m→K)→ₗ[K](Fin m→K) :=
  LinearMap.id-(coordinatesLinear v).comp (synthesis v)

def kernelArray (v : Fin m→Fin n→K) (j : Fin m) : Vector K m :=
  let c:=coordinates v (v j)
  Vector.ofFn (fun i=>(if i=j then 1 else 0)-read c i)

def kernelFamily (v : Fin m→Fin n→K) (j : Fin m) : Fin m→K :=
  read (kernelArray v j)

theorem synthesis_single (v : Fin m→Fin n→K) (j : Fin m) :
    synthesis v (Pi.single j 1)=v j := by simp [synthesis_apply]

theorem kernelFamily_eq (v : Fin m→Fin n→K) (j : Fin m) :
    kernelFamily v j=kernelProjection v (Pi.single j 1) := by
  ext i
  simp [kernelFamily,kernelArray,kernelProjection,coordinatesLinear_apply,synthesis_single,
    Pi.single_apply,eq_comm]

theorem synthesis_kernelProjection (v : Fin m→Fin n→K) (x : Fin m→K) :
    synthesis v (kernelProjection v x)=0 := by
  have hx : synthesis v x∈Submodule.span K (Set.range v) := by
    rw [synthesis_apply]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  have h:=coordinates_solution v (synthesis v x) hx
  simpa only [kernelProjection,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    map_sub,coordinatesLinear_apply,synthesis_apply,sub_eq_zero] using h.symm

theorem kernelProjection_fixed (v : Fin m→Fin n→K) (x : Fin m→K)
    (hx : synthesis v x=0) : kernelProjection v x=x := by
  simp [kernelProjection,hx]

/-- Complete kernel spanning, uniformly over every rank and the zero-dimensional cases. -/
theorem kernelFamily_span (v : Fin m→Fin n→K) :
    Submodule.span K (Set.range (kernelFamily v))=LinearMap.ker (synthesis v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (kernelFamily_eq v j) ▸ synthesis_kernelProjection v (Pi.single j 1)
  · intro x hx
    have he : x=∑j,x j • kernelFamily v j := by
      have hsum : (∑j,x j • Pi.single j (1:K))=x := by
        ext i
        simp [Pi.single_apply]
      calc
        x=kernelProjection v x := (kernelProjection_fixed v x hx).symm
        _=kernelProjection v (∑j,x j • Pi.single j (1:K)) := congrArg _ hsum.symm
        _=∑j,x j • kernelFamily v j := by simp only [map_sum,map_smul,←kernelFamily_eq]
    rw [he]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))

/-- The same constructor applied directly to the columns of an arbitrary matrix. -/
def matrixKernelFamily (A : Matrix (Fin n) (Fin m) K) : Fin m→Fin m→K :=
  kernelFamily (fun j i=>A i j)

theorem matrixKernelFamily_span (A : Matrix (Fin n) (Fin m) K) :
    Submodule.span K (Set.range (matrixKernelFamily A))=LinearMap.ker A.toLin' := by
  have he : synthesis (fun j i=>A i j)=A.toLin' := by
    ext x i
    simp [synthesis_apply,Matrix.mulVec,dotProduct,mul_comm]
  exact (kernelFamily_span (fun j i=>A i j)).trans (congrArg LinearMap.ker he)

end Mathproof.Problem18EliminationKernelFamily20261001
end

-- Module 900/1686: Mathproof.Meta.Problem18BoundedEncodingMatrixCorrectness20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930

open Matrix
open Mathproof.Problem18BoundedEncoding20260930

variable {K : Type*}

def pMatrix {a b : ℕ} (x : OuterVar a b → K) : Matrix (Fin a) (Fin a) K :=
  fun i j => x (.inl (i,j))

def rMatrix {a b : ℕ} (x : OuterVar a b → K) : Matrix (Fin b) (Fin b) K :=
  fun i j => x (.inr (i,j))

theorem eval_sumFin_eq_finset_sum [Semiring K] {σ : Type*}
    (x : σ → K) (n : ℕ) (f : Fin n → PolyExpr σ K) :
    (PolyExpr.sumFin n f).eval x = ∑ i, (f i).eval x := by
  rw [eval_sumFin]
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  simp

theorem eval_transformedEntry_eq_matrix [Semiring K] {a b c : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (s : Fin c) (ij : Fin a × Fin b) :
    (transformedEntry F s ij).eval x =
      (F * (Matrix.kronecker (pMatrix x) (rMatrix x)).transpose) s ij := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (transformedEntry F s ij).eval x =
    ∑ u, ∑ v, F s (u,v) *
      (x (.inl (ij.1,u)) * x (.inr (ij.2,v)))
  simp only [transformedEntry]
  rw [eval_sumFin_eq_finset_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [eval_sumFin_eq_finset_sum]
  apply Finset.sum_congr rfl
  intro v _
  rfl

end Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930
end

-- Module 901/1686: Mathproof.Meta.Problem18BoundedEquationSemantics20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BoundedEquationSemantics20260930

open Matrix
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930

variable {K : Type*}

theorem eval_preservesPEntry_eq_matrix [CommRing K] {a b : ℕ}
    (x : OuterVar a b → K) (J : Matrix (Fin a) (Fin a) K) (i j : Fin a) :
    (preservesPEntry (b := b) J i j).eval x =
      ((pMatrix x).transpose * (J * pMatrix x)) i j - J i j := by
  simp only [preservesPEntry, PolyExpr.sub, PolyExpr.neg, PolyExpr.eval,
    eval_sumFin_eq_finset_sum, pEntry, pMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, mul_neg, one_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  ring

theorem eval_preservesREntry_eq_matrix [CommRing K] {a b : ℕ}
    (x : OuterVar a b → K) (J : Matrix (Fin b) (Fin b) K) (i j : Fin b) :
    (preservesREntry (a := a) J i j).eval x =
      ((rMatrix x).transpose * (J * rMatrix x)) i j - J i j := by
  simp only [preservesREntry, PolyExpr.sub, PolyExpr.neg, PolyExpr.eval,
    eval_sumFin_eq_finset_sum, rEntry, rMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, mul_neg, one_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  ring

theorem preservesP_zero_iff [CommRing K] {a b : ℕ}
    (x : OuterVar a b → K) (J : Matrix (Fin a) (Fin a) K) :
    (∀ i j, (preservesPEntry (b := b) J i j).eval x = 0) ↔
      (pMatrix x).transpose * (J * pMatrix x) = J := by
  constructor
  · intro h
    ext i j
    exact sub_eq_zero.mp ((eval_preservesPEntry_eq_matrix x J i j).symm.trans (h i j))
  · intro h i j
    rw [eval_preservesPEntry_eq_matrix, h, sub_self]

theorem preservesR_zero_iff [CommRing K] {a b : ℕ}
    (x : OuterVar a b → K) (J : Matrix (Fin b) (Fin b) K) :
    (∀ i j, (preservesREntry (a := a) J i j).eval x = 0) ↔
      (rMatrix x).transpose * (J * rMatrix x) = J := by
  constructor
  · intro h
    ext i j
    exact sub_eq_zero.mp ((eval_preservesREntry_eq_matrix x J i j).symm.trans (h i j))
  · intro h i j
    rw [eval_preservesREntry_eq_matrix, h, sub_self]

end Mathproof.Problem18BoundedEquationSemantics20260930
end

-- Module 902/1686: Mathproof.Meta.Problem18BoundedKernelGramBridge20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BoundedKernelGramBridge20260930

open Matrix
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930

variable {K : Type*}

def transformedMatrix [Semiring K] {a b c : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K) :
    Matrix (Fin c) (Fin a × Fin b) K :=
  F * (Matrix.kronecker (pMatrix x) (rMatrix x)).transpose

theorem eval_kernelEntry_eq_mulVec [CommRing K] {a b c k : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (ker : Fin k → (Fin a × Fin b → K)) (s : Fin c) (t : Fin k) :
    (kernelEntry F ker s t).eval x = (transformedMatrix x F).mulVec (ker t) s := by
  simp only [kernelEntry, eval_sumFin_eq_finset_sum, PolyExpr.eval,
    eval_transformedEntry_eq_matrix, transformedMatrix, Matrix.mulVec,
    dotProduct]
  rw [Fintype.sum_prod_type]

theorem kernel_equations_iff_range_subset [Field K] {a b c k : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (ker : Fin k → (Fin a × Fin b → K)) :
    (∀ s t, (kernelEntry F ker s t).eval x = 0) ↔
      Set.range ker ⊆ LinearMap.ker (transformedMatrix x F).toLin' := by
  constructor
  · intro h y hy
    obtain ⟨t, rfl⟩ := hy
    change (transformedMatrix x F).mulVec (ker t) = 0
    funext s
    exact (eval_kernelEntry_eq_mulVec x F ker s t).symm.trans (h s t)
  · intro h s t
    rw [eval_kernelEntry_eq_mulVec]
    have ht : ker t ∈ LinearMap.ker (transformedMatrix x F).toLin' :=
      h ⟨t, rfl⟩
    exact congrFun ht s

theorem kernel_equations_iff_kernel_eq [Field K] {a b c k : ℕ}
    (x : OuterVar a b → K) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (ker : Fin k → (Fin a × Fin b → K))
    (hspan : Submodule.span K (Set.range ker) = LinearMap.ker G.toLin')
    (hrank : Module.finrank K (LinearMap.range (transformedMatrix x F).toLin') =
      Module.finrank K (LinearMap.range G.toLin')) :
    (∀ s t, (kernelEntry F ker s t).eval x = 0) ↔
      LinearMap.ker (transformedMatrix x F).toLin' = LinearMap.ker G.toLin' := by
  constructor
  · intro h
    have hrange := (kernel_equations_iff_range_subset x F ker).mp h
    have hle : LinearMap.ker G.toLin' ≤
        LinearMap.ker (transformedMatrix x F).toLin' := by
      rw [← hspan]
      exact Submodule.span_le.mpr hrange
    exact (ker_eq_of_le_of_finrank_range_eq _ _ hle hrank).symm
  · intro h
    apply (kernel_equations_iff_range_subset x F ker).mpr
    intro y hy
    rw [h]
    rw [← hspan]
    exact Submodule.subset_span hy

def augmentedTransformedMatrix [Semiring K] {a b c : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) : Matrix (Fin c) (AugmentedColumn a b) K
  | s, .inl ij => transformedMatrix x F s ij
  | s, .inr _ => e s

def augmentedConstantMatrix [Zero K] {a b c : ℕ}
    (G : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K) :
    Matrix (Fin c) (AugmentedColumn a b) K :=
  fun s j => augmentedScalar G e s j

def augmentedDomainEquiv [Semiring K] {a b : ℕ} :
    (AugmentedColumn a b → K) ≃ₗ[K] ((Fin a × Fin b → K) × K) where
  toFun z := (fun ij => z (.inl ij), z (.inr ()))
  invFun z j := match j with
    | .inl ij => z.1 ij
    | .inr _ => z.2
  left_inv z := by
    funext j
    rcases j with (j | j) <;> rfl
  right_inv z := by
    rcases z with ⟨z, w⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem augmentedTransformed_comp_domainEquiv [Field K] {a b c : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) :
    (augmentedTransformedMatrix x F e).toLin'.comp
      (augmentedDomainEquiv (K := K)).symm.toLinearMap =
      Problem18MarkedRecovery20260929.augment (transformedMatrix x F).toLin' e := by
  apply LinearMap.ext
  rintro ⟨z, r⟩
  funext s
  simp [augmentedDomainEquiv, augmentedTransformedMatrix,
    Problem18MarkedRecovery20260929.augment_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  ring

theorem augmentedConstant_comp_domainEquiv [Field K] {a b c : ℕ}
    (G : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K) :
    (augmentedConstantMatrix G e).toLin'.comp
      (augmentedDomainEquiv (K := K)).symm.toLinearMap =
      Problem18MarkedRecovery20260929.augment G.toLin' e := by
  apply LinearMap.ext
  rintro ⟨z, r⟩
  funext s
  simp [augmentedDomainEquiv, augmentedConstantMatrix, augmentedScalar,
    Problem18MarkedRecovery20260929.augment_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  ring

theorem augmentedMatrix_kernel_eq_iff_augment [Field K] {a b c : ℕ}
    (x : OuterVar a b → K) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) :
    LinearMap.ker (augmentedTransformedMatrix x F e).toLin' =
        LinearMap.ker (augmentedConstantMatrix G e).toLin' ↔
      LinearMap.ker (Problem18MarkedRecovery20260929.augment
        (transformedMatrix x F).toLin' e) =
      LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' e) := by
  let E := augmentedDomainEquiv (K := K) (a := a) (b := b)
  have hF := augmentedTransformed_comp_domainEquiv x F e
  have hG := augmentedConstant_comp_domainEquiv (a := a) (b := b) G e
  constructor
  · intro h
    ext z
    change Problem18MarkedRecovery20260929.augment
        (transformedMatrix x F).toLin' e z = 0 ↔
      Problem18MarkedRecovery20260929.augment G.toLin' e z = 0
    rw [← hF, ← hG]
    change E.symm z ∈ LinearMap.ker (augmentedTransformedMatrix x F e).toLin' ↔
      E.symm z ∈ LinearMap.ker (augmentedConstantMatrix G e).toLin'
    rw [h]
  · intro h
    ext z
    have hz : E z ∈ LinearMap.ker (Problem18MarkedRecovery20260929.augment
          (transformedMatrix x F).toLin' e) ↔
        E z ∈ LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' e) := by
      rw [h]
    rw [← hF, ← hG] at hz
    simpa [E] using hz

theorem eval_augmentedKernelEntry_eq_mulVec [CommRing K] {a b c k : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) (ker : Fin k → (AugmentedColumn a b → K))
    (s : Fin c) (t : Fin k) :
    (augmentedKernelEntry F e ker s t).eval x =
      (augmentedTransformedMatrix x F e).mulVec (ker t) s := by
  simp only [augmentedKernelEntry, PolyExpr.add, PolyExpr.mul, PolyExpr.eval,
    eval_sumFin_eq_finset_sum, eval_transformedEntry_eq_matrix,
    augmentedTransformedMatrix, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  simp [transformedMatrix]

theorem augmentedKernel_equations_iff_range_subset [Field K] {a b c k : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) (ker : Fin k → (AugmentedColumn a b → K)) :
    (∀ s t, (augmentedKernelEntry F e ker s t).eval x = 0) ↔
      Set.range ker ⊆ LinearMap.ker (augmentedTransformedMatrix x F e).toLin' := by
  constructor
  · intro h y hy
    obtain ⟨t, rfl⟩ := hy
    change (augmentedTransformedMatrix x F e).mulVec (ker t) = 0
    funext s
    exact (eval_augmentedKernelEntry_eq_mulVec x F e ker s t).symm.trans (h s t)
  · intro h s t
    rw [eval_augmentedKernelEntry_eq_mulVec]
    have ht : ker t ∈ LinearMap.ker (augmentedTransformedMatrix x F e).toLin' :=
      h ⟨t, rfl⟩
    exact congrFun ht s

theorem augmentedKernel_equations_iff_kernel_eq [Field K] {a b c k : ℕ}
    (x : OuterVar a b → K) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) (ker : Fin k → (AugmentedColumn a b → K))
    (hspan : Submodule.span K (Set.range ker) =
      LinearMap.ker (augmentedConstantMatrix G e).toLin')
    (hrank : Module.finrank K
        (LinearMap.range (augmentedTransformedMatrix x F e).toLin') =
      Module.finrank K (LinearMap.range (augmentedConstantMatrix G e).toLin')) :
    (∀ s t, (augmentedKernelEntry F e ker s t).eval x = 0) ↔
      LinearMap.ker (augmentedTransformedMatrix x F e).toLin' =
        LinearMap.ker (augmentedConstantMatrix G e).toLin' := by
  constructor
  · intro h
    have hrange := (augmentedKernel_equations_iff_range_subset x F e ker).mp h
    have hle : LinearMap.ker (augmentedConstantMatrix G e).toLin' ≤
        LinearMap.ker (augmentedTransformedMatrix x F e).toLin' := by
      rw [← hspan]
      exact Submodule.span_le.mpr hrange
    exact (ker_eq_of_le_of_finrank_range_eq _ _ hle hrank).symm
  · intro h
    apply (augmentedKernel_equations_iff_range_subset x F e ker).mpr
    intro y hy
    rw [h, ← hspan]
    exact Submodule.subset_span hy

theorem eval_pulledBackEntry_eq_matrix [CommRing K] {a b c : ℕ}
    (x : OuterVar a b → K) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (J : Matrix (Fin c) (Fin c) K) (i j : Fin a × Fin b) :
    (pulledBackEntry F G J i j).eval x =
      ((transformedMatrix x F).transpose * (J * transformedMatrix x F)) i j -
        (G.transpose * (J * G)) i j := by
  have hneg : (∑ s, ∑ t, -(G s i * J s t * G t j)) =
      -(∑ s, ∑ t, G s i * J s t * G t j) := by
    simp only [Finset.sum_neg_distrib]
  simp only [pulledBackEntry, PolyExpr.sub, PolyExpr.neg, PolyExpr.eval,
    eval_sumFin_eq_finset_sum, eval_transformedEntry_eq_matrix,
    transformedMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [neg_one_mul]
  rw [hneg]
  ring

theorem pulledBack_equations_iff [Field K] {a b c : ℕ}
    (x : OuterVar a b → K) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (J : Matrix (Fin c) (Fin c) K) :
    (∀ i j, (pulledBackEntry F G J i j).eval x = 0) ↔
      (transformedMatrix x F).transpose * (J * transformedMatrix x F) =
        G.transpose * (J * G) := by
  constructor
  · intro h
    ext i j
    exact sub_eq_zero.mp ((eval_pulledBackEntry_eq_matrix x F G J i j).symm.trans (h i j))
  · intro h i j
    rw [eval_pulledBackEntry_eq_matrix, h, sub_self]

end Mathproof.Problem18BoundedKernelGramBridge20260930
end

-- Module 903/1686: Mathproof.Meta.Problem18BoundedSolverBridge20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
The solver-facing finite polynomial system for the standard bilinear fixed-median branch.

Target hypothesis eliminated: the informal assertion that the encoded degree-four
equations have the same zero set as the outer-isometry plus final kernel/Gram test.
Contribution: one finite family, its degree and variable bounds, and an exact zero-set iff.
Falsifier: an assignment satisfying the family while failing one matrix condition (or the
reverse) would refute `bilinearSystem_zero_iff`.

This file does not assume or claim the still-unformalized Kayal decision algorithm.
-/
namespace Mathproof.Problem18BoundedSolverBridge20260930

open Matrix MvPolynomial
open Mathproof.Problem18BoundedEncoding20260930

open Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930
open Mathproof.Problem18BoundedEquationSemantics20260930
open Mathproof.Problem18BoundedKernelGramBridge20260930

variable {K : Type*}

/-- Indices for outer-form, kernel, and pulled-back-form equations. -/
abbrev BilinearEquationIndex (a b c k : ℕ) :=
  ((Fin a × Fin a) ⊕ (Fin b × Fin b)) ⊕
    ((Fin c × Fin k) ⊕ ((Fin a × Fin b) × (Fin a × Fin b)))

def bilinearEquation [Ring K] {a b c k : ℕ}
    (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (JA : Matrix (Fin a) (Fin a) K) (JB : Matrix (Fin b) (Fin b) K)
    (JM : Matrix (Fin c) (Fin c) K) (e : Fin c → K)
    (ker : Fin k → (AugmentedColumn a b → K)) :
    BilinearEquationIndex a b c k → PolyExpr (OuterVar a b) K
  | .inl (.inl (i, j)) => preservesPEntry (b := b) JA i j
  | .inl (.inr (i, j)) => preservesREntry (a := a) JB i j
  | .inr (.inl (s, t)) => augmentedKernelEntry F e ker s t
  | .inr (.inr (i, j)) => pulledBackEntry F G JM i j

def BilinearSystemZero [Ring K] {a b c k : ℕ}
    (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (JA : Matrix (Fin a) (Fin a) K) (JB : Matrix (Fin b) (Fin b) K)
    (JM : Matrix (Fin c) (Fin c) K) (e : Fin c → K)
    (ker : Fin k → (AugmentedColumn a b → K))
    (x : OuterVar a b → K) : Prop :=
  ∀ i, (bilinearEquation F G JA JB JM e ker i).eval x = 0

theorem bilinearSystem_zero_iff [Field K] {a b c k : ℕ}
    (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (JA : Matrix (Fin a) (Fin a) K) (JB : Matrix (Fin b) (Fin b) K)
    (JM : Matrix (Fin c) (Fin c) K) (e : Fin c → K)
    (ker : Fin k → (AugmentedColumn a b → K))
    (hspan : Submodule.span K (Set.range ker) =
      LinearMap.ker (augmentedConstantMatrix G e).toLin')
    (x : OuterVar a b → K)
    (hrank : Module.finrank K
        (LinearMap.range (augmentedTransformedMatrix x F e).toLin') =
      Module.finrank K (LinearMap.range (augmentedConstantMatrix G e).toLin')) :
    BilinearSystemZero F G JA JB JM e ker x ↔
      (pMatrix x).transpose * (JA * pMatrix x) = JA ∧
      (rMatrix x).transpose * (JB * rMatrix x) = JB ∧
      LinearMap.ker (augmentedTransformedMatrix x F e).toLin' =
        LinearMap.ker (augmentedConstantMatrix G e).toLin' ∧
      (transformedMatrix x F).transpose * (JM * transformedMatrix x F) =
        G.transpose * (JM * G) := by
  constructor
  · intro h
    refine ⟨(preservesP_zero_iff x JA).mp (fun i j => h (.inl (.inl (i, j)))),
      (preservesR_zero_iff x JB).mp (fun i j => h (.inl (.inr (i, j)))), ?_, ?_⟩
    · exact (augmentedKernel_equations_iff_kernel_eq x F G e ker hspan hrank).mp
        (fun s t => h (.inr (.inl (s, t))))
    · exact (pulledBack_equations_iff x F G JM).mp
        (fun i j => h (.inr (.inr (i, j))))
  · rintro ⟨hP, hR, hker, hgram⟩ i
    rcases i with (i | i)
    · rcases i with (ij | ij)
      · exact (preservesP_zero_iff x JA).mpr hP ij.1 ij.2
      · exact (preservesR_zero_iff x JB).mpr hR ij.1 ij.2
    · rcases i with (st | ij)
      · exact (augmentedKernel_equations_iff_kernel_eq x F G e ker hspan hrank).mpr hker st.1 st.2
      · exact (pulledBack_equations_iff x F G JM).mpr hgram ij.1 ij.2

theorem bilinearSystem_zero_iff_root_augment [Field K] {a b c k : ℕ}
    (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (JA : Matrix (Fin a) (Fin a) K) (JB : Matrix (Fin b) (Fin b) K)
    (JM : Matrix (Fin c) (Fin c) K) (e : Fin c → K)
    (ker : Fin k → (AugmentedColumn a b → K))
    (hspan : Submodule.span K (Set.range ker) =
      LinearMap.ker (augmentedConstantMatrix G e).toLin')
    (x : OuterVar a b → K)
    (hrank : Module.finrank K
        (LinearMap.range (augmentedTransformedMatrix x F e).toLin') =
      Module.finrank K (LinearMap.range (augmentedConstantMatrix G e).toLin')) :
    BilinearSystemZero F G JA JB JM e ker x ↔
      (pMatrix x).transpose * (JA * pMatrix x) = JA ∧
      (rMatrix x).transpose * (JB * rMatrix x) = JB ∧
      LinearMap.ker (Problem18MarkedRecovery20260929.augment
        (transformedMatrix x F).toLin' e) =
        LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' e) ∧
      (transformedMatrix x F).transpose * (JM * transformedMatrix x F) =
        G.transpose * (JM * G) := by
  rw [bilinearSystem_zero_iff F G JA JB JM e ker hspan x hrank]
  constructor
  · rintro ⟨hP, hR, hker, hgram⟩
    exact ⟨hP, hR, (augmentedMatrix_kernel_eq_iff_augment x F G e).mp hker, hgram⟩
  · rintro ⟨hP, hR, hker, hgram⟩
    exact ⟨hP, hR, (augmentedMatrix_kernel_eq_iff_augment x F G e).mpr hker, hgram⟩

end Mathproof.Problem18BoundedSolverBridge20260930
end

-- Module 904/1686: Mathproof.Meta.Problem18BoundedRankRecovery20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
Full-row-rank recovery for the marker-indexed bounded solver.

Target hypothesis eliminated: `bilinearSystem_zero_iff_root_augment` no longer
needs an assignment-dependent equality of augmented range dimensions on the
recognizable full-row-rank format.
Contribution: encoded outer orthogonality makes the Kronecker right factor
invertible, so the transformed source remains onto; adjoining the common
marker preserves surjectivity for both source and target.
Falsifier: a full-row-rank `F` and orthogonal encoded outer pair for which the
augmented transformed map has range dimension below `c`.
-/
namespace Mathproof.Problem18BoundedRankRecovery20260930

open Matrix
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930
open Mathproof.Problem18BoundedEquationSemantics20260930
open Mathproof.Problem18BoundedKernelGramBridge20260930
open Mathproof.Problem18BoundedSolverBridge20260930

variable {K : Type*}

private theorem kronecker_transpose_mul_self_m0903 [Field K] {a b : ℕ}
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (hP : P.transpose * P = 1) (hQ : Q.transpose * Q = 1) :
    (Matrix.kronecker P Q).transpose * Matrix.kronecker P Q = 1 := by
  unfold Matrix.kronecker
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    hP, hQ, Matrix.one_kronecker_one]

end Mathproof.Problem18BoundedRankRecovery20260930
end

-- Module 905/1686: Mathproof.Meta.Problem18BoundedAllRankRecovery20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# All-rank recovery for the marker-indexed bounded solver

Target hypothesis eliminated: the bounded solver no longer requires full row
rank of either flattening.  Contribution: the augmented transformed matrix is
the fixed augmented source multiplied by an explicit invertible block factor,
so equality of the two fixed augmented ranks supplies the kernel-recovery
rank equality for every encoded outer isometry.  Falsifier: an encoded
orthogonal outer pair for which this block identity or rank preservation fails.
-/

namespace Mathproof.Problem18BoundedAllRankRecovery20260930

open Matrix
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18BoundedEncodingMatrixCorrectness20260930
open Mathproof.Problem18BoundedEquationSemantics20260930
open Mathproof.Problem18BoundedKernelGramBridge20260930
open Mathproof.Problem18BoundedSolverBridge20260930

variable {K : Type*}

/-- The block diagonal factor `diag((P ⊗ Q)ᵀ, 1)` acting on the
marker-augmented column space. -/
def augmentedRightFactor [Semiring K] {a b : ℕ} (x : OuterVar a b → K) :
    Matrix (AugmentedColumn a b) (AugmentedColumn a b) K
  | .inl i, .inl j => (Matrix.kronecker (pMatrix x) (rMatrix x)).transpose i j
  | .inr _, .inr _ => 1
  | _, _ => 0

/-- Its candidate inverse is `diag(P ⊗ Q, 1)`. -/
def augmentedRightInverse [Semiring K] {a b : ℕ} (x : OuterVar a b → K) :
    Matrix (AugmentedColumn a b) (AugmentedColumn a b) K
  | .inl i, .inl j => Matrix.kronecker (pMatrix x) (rMatrix x) i j
  | .inr _, .inr _ => 1
  | _, _ => 0

/-- The exact all-rank identity `[F(P⊗Q)ᵀ | e] = [F | e] diag((P⊗Q)ᵀ,1)`. -/
theorem augmentedTransformed_eq_mul_factor [CommSemiring K] {a b c : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) :
    augmentedTransformedMatrix x F e =
      augmentedConstantMatrix F e * augmentedRightFactor x := by
  ext s j
  rcases j with (j | j)
  · simp [augmentedTransformedMatrix, augmentedConstantMatrix, augmentedRightFactor,
      transformedMatrix, augmentedScalar, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [augmentedTransformedMatrix, augmentedConstantMatrix, augmentedRightFactor,
      augmentedScalar, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem kronecker_transpose_mul_self_m0904 [Field K] {a b : ℕ}
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (hP : P.transpose * P = 1) (hQ : Q.transpose * Q = 1) :
    (Matrix.kronecker P Q).transpose * Matrix.kronecker P Q = 1 := by
  unfold Matrix.kronecker
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    hP, hQ, Matrix.one_kronecker_one]

/-- The explicit augmented factor has a right inverse under the encoded
outer orthogonality equations. -/
theorem augmentedRightFactor_mul_inverse [Field K] {a b : ℕ}
    (x : OuterVar a b → K)
    (hP : (pMatrix x).transpose * pMatrix x = 1)
    (hQ : (rMatrix x).transpose * rMatrix x = 1) :
    augmentedRightFactor x * augmentedRightInverse x = 1 := by
  have hW := kronecker_transpose_mul_self_m0904 (pMatrix x) (rMatrix x) hP hQ
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j)
  · simpa [augmentedRightFactor, augmentedRightInverse, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply] using congrFun (congrFun hW i) j
  · simp [augmentedRightFactor, augmentedRightInverse, Matrix.mul_apply,
      Fintype.sum_sum_type]
  · simp [augmentedRightFactor, augmentedRightInverse, Matrix.mul_apply,
      Fintype.sum_sum_type]
  · simp [augmentedRightFactor, augmentedRightInverse, Matrix.mul_apply,
      Fintype.sum_sum_type]

/-- Augmentation rank is preserved for every rank of the source flattening. -/
theorem augmentedTransformed_rank_eq [Field K] {a b c : ℕ}
    (x : OuterVar a b → K) (F : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K)
    (hP : (pMatrix x).transpose * pMatrix x = 1)
    (hQ : (rMatrix x).transpose * rMatrix x = 1) :
    (augmentedTransformedMatrix x F e).rank =
      (augmentedConstantMatrix F e).rank := by
  rw [augmentedTransformed_eq_mul_factor]
  have hdet : IsUnit (augmentedRightFactor x).det :=
    Matrix.isUnit_det_of_right_inverse
      (augmentedRightFactor_mul_inverse x hP hQ)
  exact Matrix.rank_mul_eq_left_of_isUnit_det
    (augmentedRightFactor x) (augmentedConstantMatrix F e) hdet

/-- Fixed augmented source/target rank equality gives the range-dimension
equality required by the existing kernel bridge. -/
theorem augmented_range_finrank_eq_of_fixed_ranks [Field K] {a b c : ℕ}
    (x : OuterVar a b → K) (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K)
    (hfixed : (augmentedConstantMatrix F e).rank =
      (augmentedConstantMatrix G e).rank)
    (hP : (pMatrix x).transpose * pMatrix x = 1)
    (hQ : (rMatrix x).transpose * rMatrix x = 1) :
    Module.finrank K (LinearMap.range (augmentedTransformedMatrix x F e).toLin') =
      Module.finrank K (LinearMap.range (augmentedConstantMatrix G e).toLin') := by
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply']
  exact (augmentedTransformed_rank_eq x F e hP hQ).trans hfixed

/-- All-rank zero-set equivalence: only the upfront, assignment-independent
augmented rank comparison is required. -/
theorem bilinearSystem_zero_iff_root_augment_of_fixed_augmented_ranks [Field K]
    {a b c k : ℕ} (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (e : Fin c → K) (ker : Fin k → (AugmentedColumn a b → K))
    (hspan : Submodule.span K (Set.range ker) =
      LinearMap.ker (augmentedConstantMatrix G e).toLin')
    (hfixed : (augmentedConstantMatrix F e).rank =
      (augmentedConstantMatrix G e).rank)
    (x : OuterVar a b → K) :
    BilinearSystemZero F G 1 1 1 e ker x ↔
      (pMatrix x).transpose * pMatrix x = 1 ∧
      (rMatrix x).transpose * rMatrix x = 1 ∧
      LinearMap.ker (Problem18MarkedRecovery20260929.augment
        (transformedMatrix x F).toLin' e) =
        LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' e) ∧
      (transformedMatrix x F).transpose * transformedMatrix x F =
        G.transpose * G := by
  constructor
  · intro h
    have hP : (pMatrix x).transpose * pMatrix x = 1 := by
      simpa using (preservesP_zero_iff x (1 : Matrix (Fin a) (Fin a) K)).mp
        (fun i j => h (.inl (.inl (i, j))))
    have hQ : (rMatrix x).transpose * rMatrix x = 1 := by
      simpa using (preservesR_zero_iff x (1 : Matrix (Fin b) (Fin b) K)).mp
        (fun i j => h (.inl (.inr (i, j))))
    have hrank := augmented_range_finrank_eq_of_fixed_ranks
      x F G e hfixed hP hQ
    simpa using (bilinearSystem_zero_iff_root_augment F G 1 1 1 e ker
      hspan x hrank).mp h
  · rintro ⟨hP, hQ, hker, hgram⟩
    have hrank := augmented_range_finrank_eq_of_fixed_ranks
      x F G e hfixed hP hQ
    apply (bilinearSystem_zero_iff_root_augment F G 1 1 1 e ker
      hspan x hrank).mpr
    simpa using And.intro hP (And.intro hQ (And.intro hker hgram))

end Mathproof.Problem18BoundedAllRankRecovery20260930
end

-- Module 906/1686: Mathproof.Meta.Problem18BoundedComputedPreprocessing20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-! Computed preprocessing for the bounded-median reduction, at every rank. -/
namespace Mathproof.Problem18BoundedComputedPreprocessing20261001
open scoped BigOperators
open Matrix Problem18EliminationKernelFamily20261001 Problem18PolynomialCompression20261001
  Problem18ArrayElimination20260929 Problem18BoundedEncoding20260930
  Problem18BoundedEncodingMatrixCorrectness20260930 Problem18BoundedKernelGramBridge20260930
  Problem18BoundedAllRankRecovery20260930 Problem18BoundedSolverBridge20260930
  Problem18FinalFactor20260930 Problem18OrthogonalAssembly
variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
variable {m c a b : Nat}

def unencode (e : Fin m≃ι) : (Fin m→K)≃ₗ[K](ι→K) where
  toFun x:=x ∘ e.symm
  invFun x:=x ∘ e
  left_inv x:=by ext j; simp
  right_inv x:=by ext j; simp
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def computedKernel (e : Fin m≃ι) (A : Matrix (Fin c) ι K) : Fin m→ι→K :=
  fun j=>unencode e (matrixKernelFamily (A.submatrix id e) j)

theorem computedKernel_span (e : Fin m≃ι) (A : Matrix (Fin c) ι K) :
    Submodule.span K (Set.range (computedKernel e A))=LinearMap.ker A.toLin' := by
  have hr:Set.range (computedKernel e A)=unencode e '' Set.range (matrixKernelFamily (A.submatrix id e)) := by
    ext x
    simp [computedKernel]
  have hs : Submodule.span K (unencode e '' Set.range (matrixKernelFamily (A.submatrix id e)))=
      (Submodule.span K (Set.range (matrixKernelFamily (A.submatrix id e)))).map (unencode e).toLinearMap :=
    (Submodule.map_span (unencode (K:=K) e).toLinearMap _).symm
  rw [hr,hs,matrixKernelFamily_span]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (A.submatrix id e)*ᵥy=0 at hy
    change A*ᵥ(y ∘ e.symm)=0
    simpa only [Matrix.submatrix_mulVec_equiv,Function.comp_def,id_eq] using hy
  · intro hx
    change A*ᵥx=0 at hx
    refine ⟨x ∘ e,?_,?_⟩
    · change (A.submatrix id e)*ᵥ(x ∘ e)=0
      simpa only [Matrix.submatrix_mulVec_equiv,Function.comp_def,id_eq,Equiv.apply_symm_apply] using hx
    · ext j; simp [unencode,Function.comp_def]

def computedRank (e : Fin m≃ι) (A : Matrix (Fin c) ι K) : Nat :=
  matrixRank (A.submatrix id e)

theorem computedRank_correct (e : Fin m≃ι) (A : Matrix (Fin c) ι K) : computedRank e A=A.rank := by
  rw [computedRank,matrixRank_correct]
  exact Matrix.rank_submatrix A (Equiv.refl _) e

def augmentedIndex (a b : Nat) : Fin (a*b+1)≃AugmentedColumn a b :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finOneEquiv)

def marker (c : Nat) : Fin c→K := fun _=>if (2:K)=0 then 1 else 0

theorem marker_correct [Fintype K] (c : Nat) : marker (K:=K) c=standardMarker c := by
  by_cases h:(2:K)=0
  · letI : CharP K 2:=(CharP.charP_iff_prime_eq_zero (R:=K) Nat.prime_two).mpr h
    rw [Problem18CharTwoOrthogonalColumn20260930.standardMarker_eq_one]
    change (fun _ : Fin c=>if (2:K)=0 then 1 else 0)=(fun _=>1)
    simp [h]
  · simp only [standardMarker,Problem18FiniteSymmetricRecovery20260929.recoveryMarker,dif_neg h]
    change (fun _ : Fin c=>if (2:K)=0 then 1 else 0)=0
    ext i
    simp [h]

def augmentedKernel (G : RectTensor a b c K) : Fin (a*b+1)→AugmentedColumn a b→K :=
  computedKernel (augmentedIndex a b) (augmentedConstantMatrix G (marker c))

theorem augmentedKernel_span (G : RectTensor a b c K) :
    Submodule.span K (Set.range (augmentedKernel G))=
      LinearMap.ker (augmentedConstantMatrix G (marker c)).toLin' :=
  computedKernel_span _ _

def ranksMatch (F G : RectTensor a b c K) : Bool :=
  decide (computedRank (augmentedIndex a b) (augmentedConstantMatrix F (marker c))=
    computedRank (augmentedIndex a b) (augmentedConstantMatrix G (marker c)))

theorem ranksMatch_correct (F G : RectTensor a b c K) : ranksMatch F G=true ↔
    (augmentedConstantMatrix F (marker c)).rank=(augmentedConstantMatrix G (marker c)).rank := by
  simp only [ranksMatch,decide_eq_true_eq,computedRank_correct]

/-- Keep a separate constant equation so the empty-format index case is total as well. -/
def orthogonalEquations (F G : RectTensor a b c K) : List (PolyExpr (OuterVar a b) K) :=
  if ranksMatch F G then
    ((List.finRange a).flatMap fun i=>(List.finRange a).map fun j=>
      bilinearEquation F G 1 1 1 (marker c) (augmentedKernel G) (.inl (.inl (i,j)))) ++
    ((List.finRange b).flatMap fun i=>(List.finRange b).map fun j=>
      bilinearEquation F G 1 1 1 (marker c) (augmentedKernel G) (.inl (.inr (i,j)))) ++
    ((List.finRange c).flatMap fun i=>(List.finRange (a*b+1)).map fun j=>
      bilinearEquation F G 1 1 1 (marker c) (augmentedKernel G) (.inr (.inl (i,j)))) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>
      bilinearEquation F G 1 1 1 (marker c) (augmentedKernel G)
        (.inr (.inr (finProdFinEquiv.symm i,finProdFinEquiv.symm j))))
  else [.const 1]

theorem orthogonalEquations_zero (F G : RectTensor a b c K) (x : OuterVar a b→K) :
    (∀p∈orthogonalEquations F G,p.eval x=0) ↔ ranksMatch F G=true ∧
      BilinearSystemZero F G 1 1 1 (marker c) (augmentedKernel G) x := by
  by_cases h:ranksMatch F G=true
  · simp only [orthogonalEquations,h,ite_true,List.forall_mem_append,List.forall_mem_flatMap,
      List.forall_mem_map,List.mem_finRange,forall_true_left,true_and]
    constructor
    · rintro ⟨⟨⟨hP,hQ⟩,hk⟩,hg⟩ i
      rcases i with ((ij|ij)|(ij|ij))
      · exact hP ij.1 ij.2
      · exact hQ ij.1 ij.2
      · exact hk ij.1 ij.2
      · simpa only [Equiv.symm_apply_apply] using hg (finProdFinEquiv ij.1) (finProdFinEquiv ij.2)
    · intro h
      exact ⟨⟨⟨fun i j=>h (.inl (.inl (i,j))),fun i j=>h (.inl (.inr (i,j)))⟩,
        fun i j=>h (.inr (.inl (i,j)))⟩,fun i j=>h (.inr (.inr (_,_)))⟩
  · simp [orthogonalEquations,h,PolyExpr.eval]

theorem rank_eq_of_kernel_eq (A B : Matrix (Fin c) ι K)
    (h : LinearMap.ker A.toLin'=LinearMap.ker B.toLin') : A.rank=B.rank := by
  have hA:=LinearMap.finrank_range_add_finrank_ker A.toLin'
  have hB:=LinearMap.finrank_range_add_finrank_ker B.toLin'
  rw [h] at hA
  simp only [Matrix.toLin'_apply'] at hA hB
  exact Nat.add_right_cancel (hA.trans hB.symm)

theorem fixed_ranks_of_encoded_recovery (F G : RectTensor a b c K) (x : OuterVar a b→K)
    (hP:(pMatrix x).transpose*pMatrix x=1) (hQ:(rMatrix x).transpose*rMatrix x=1)
    (hk:LinearMap.ker (Problem18MarkedRecovery20260929.augment (transformedMatrix x F).toLin' (marker c))=
      LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' (marker c))) :
    ranksMatch F G=true := by
  apply ranksMatch_correct F G |>.mpr
  have h:=rank_eq_of_kernel_eq _ _ ((augmentedMatrix_kernel_eq_iff_augment x F G (marker c)).mpr hk)
  rw [augmentedTransformed_rank_eq x F (marker c) hP hQ] at h
  exact h

/-- Unrestricted orthogonal tensor equivalence is the rational zero set of the computed system.
Singular flattenings and zero tensors need no separate promise or chosen basis. -/
theorem orthogonalEquations_iff [Fintype K] (F G : RectTensor a b c K) :
    (∃x:OuterVar a b→K,∀p∈orthogonalEquations F G,p.eval x=0) ↔ RectOrthogonalEquivalent F G := by
  rw [rect_orthogonal_marked_gram_criterion]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hr,hz⟩:=(orthogonalEquations_zero F G x).mp hx
    have hh:=(bilinearSystem_zero_iff_root_augment_of_fixed_augmented_ranks F G (marker c)
      (augmentedKernel G) (augmentedKernel_span G) ((ranksMatch_correct F G).mp hr) x).mp hz
    refine ⟨pMatrix x,rMatrix x,hh.1,hh.2.1,?_,hh.2.2.2⟩
    simpa only [marker_correct,transformedMatrix] using hh.2.2.1
  · rintro ⟨P,Q,hP,hQ,hk,hg⟩
    let x:OuterVar a b→K:=Sum.elim (fun ij=>P ij.1 ij.2) (fun ij=>Q ij.1 ij.2)
    have hxP:pMatrix x=P:=rfl
    have hxQ:rMatrix x=Q:=rfl
    have hxk:LinearMap.ker (Problem18MarkedRecovery20260929.augment (transformedMatrix x F).toLin' (marker c))=
        LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' (marker c)) := by
      simpa only [marker_correct,transformedMatrix,hxP,hxQ] using hk
    have hr:=fixed_ranks_of_encoded_recovery F G x hP hQ hxk
    refine ⟨x,(orthogonalEquations_zero F G x).mpr ⟨hr,?_⟩⟩
    apply (bilinearSystem_zero_iff_root_augment_of_fixed_augmented_ranks F G (marker c)
      (augmentedKernel G) (augmentedKernel_span G) ((ranksMatch_correct F G).mp hr) x).mpr
    exact ⟨hP,hQ,hxk,hg⟩

end Mathproof.Problem18BoundedComputedPreprocessing20261001
end

-- Module 907/1686: Mathproof.Meta.Problem18BoundedUnitarySystem20261001
section
/-! A degree-four, all-rank unitary system before quadratic coordinate compilation. -/
namespace Mathproof.Problem18BoundedUnitarySystem20261001
open scoped BigOperators
open Matrix Problem18QuadraticExpressionCompiler20261001 Problem18BoundedComputedPreprocessing20261001
  Problem18UnitaryRootField20260930 Problem18BoundedEncoding20260930
  Problem18BoundedEncodingMatrixCorrectness20260930 Problem18BoundedKernelGramBridge20260930
  Problem18BoundedEquationSemantics20260930 Problem18BoundedSolverBridge20260930
open Problem18OrthogonalAssembly (RectTensor)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {σ : Type*} {q a b c : Nat}

def sxNeg (p : StarExpr σ K) : StarExpr σ K:=.mul (.const (-1)) p
def sxSub (p r : StarExpr σ K) : StarExpr σ K:=.add p (sxNeg r)
def sxSum : List (StarExpr σ K)→StarExpr σ K
  | []=>.const 0
  | p::ps=>.add p (sxSum ps)
def sxSumFin (n : Nat) (f : Fin n→StarExpr σ K) := sxSum ((List.finRange n).map f)
def sxSumPair (a b : Nat) (f : Fin a×Fin b→StarExpr σ K) :=
  sxSumFin a (fun i=>sxSumFin b (fun j=>f (i,j)))

theorem sxNeg_eval (d : UnitaryFieldData (K:=K) q) (x : σ→K) (p : StarExpr σ K) :
    (sxNeg p).eval d x= -(p.eval d x) := by simp [sxNeg,StarExpr.eval]
theorem sxSub_eval (d : UnitaryFieldData (K:=K) q) (x : σ→K) (p r : StarExpr σ K) :
    (sxSub p r).eval d x=p.eval d x-r.eval d x := by simp [sxSub,StarExpr.eval,sxNeg_eval,sub_eq_add_neg]
theorem sxSum_eval (d : UnitaryFieldData (K:=K) q) (x : σ→K) (ps : List (StarExpr σ K)) :
    (sxSum ps).eval d x=(ps.map (StarExpr.eval d x)).sum := by
  induction ps <;> simp_all [sxSum,StarExpr.eval]
theorem sxSumFin_eval (d : UnitaryFieldData (K:=K) q) (x : σ→K) (n : Nat)
    (f : Fin n→StarExpr σ K) : (sxSumFin n f).eval d x=∑i,(f i).eval d x := by
  rw [sxSumFin,sxSum_eval,List.map_map,←List.sum_toFinset _ (List.nodup_finRange n)]
  simp

theorem sxSumPair_eval (d : UnitaryFieldData (K:=K) q) (x : σ→K) (a b : Nat)
    (f : Fin a×Fin b→StarExpr σ K) : (sxSumPair a b f).eval d x=∑i,(f i).eval d x := by
  simp only [sxSumPair,sxSumFin_eval,Fintype.sum_prod_type]

theorem sxSum_degree (ps : List (StarExpr σ K)) (D : Nat) (h : ∀p∈ps,p.degree≤D) :
    (sxSum ps).degree≤D := by
  induction ps with
  | nil=>simp [sxSum,StarExpr.degree]
  | cons p ps ih=>
    simp only [sxSum,StarExpr.degree,max_le_iff]
    exact ⟨h p (by simp),ih (fun r hr=>h r (by simp [hr]))⟩
theorem sxSumFin_degree (n D : Nat) (f : Fin n→StarExpr σ K) (h : ∀i,(f i).degree≤D) :
    (sxSumFin n f).degree≤D := by
  apply sxSum_degree
  intro p hp
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
  exact h i
theorem sxSumPair_degree (a b D : Nat) (f : Fin a×Fin b→StarExpr σ K) (h : ∀i,(f i).degree≤D) :
    (sxSumPair a b f).degree≤D :=
  sxSumFin_degree a D _ (fun i=>sxSumFin_degree b D _ (fun j=>h (i,j)))

def tensorExpr (ij uv : Fin a×Fin b) : StarExpr (OuterVar a b) K :=
  .mul (.var (.inl (ij.1,uv.1))) (.var (.inr (ij.2,uv.2)))
def transformedExpr (F : RectTensor a b c K) (s : Fin c) (ij : Fin a×Fin b) : StarExpr (OuterVar a b) K :=
  sxSumPair a b (fun uv=>.mul (.const (F s uv)) (tensorExpr ij uv))
def preserveP (i j : Fin a) : StarExpr (OuterVar a b) K :=
  sxSub (sxSumFin a (fun u=>.mul (.conj (.var (.inl (u,i)))) (.var (.inl (u,j)))))
    (.const (if i=j then 1 else 0))
def preserveQ (i j : Fin b) : StarExpr (OuterVar a b) K :=
  sxSub (sxSumFin b (fun u=>.mul (.conj (.var (.inr (u,i)))) (.var (.inr (u,j)))))
    (.const (if i=j then 1 else 0))
def kernelFamily (G : RectTensor a b c K) : Fin (a*b)→(Fin a×Fin b)→K :=
  computedKernel finProdFinEquiv.symm G
def kernelExpr (F G : RectTensor a b c K) (s : Fin c) (t : Fin (a*b)) : StarExpr (OuterVar a b) K :=
  sxSumPair a b (fun ij=>.mul (transformedExpr F s ij) (.const (kernelFamily G t ij)))

/-- All dependence on the long dimension has already been computed into two small Gram matrices. -/
def gramExpr (S T : Matrix (Fin a×Fin b) (Fin a×Fin b) K)
    (ij kl : Fin a×Fin b) : StarExpr (OuterVar a b) K :=
  sxSub (sxSumPair a b fun u=>sxSumPair a b fun v=>
    .mul (.mul (.conj (tensorExpr ij u)) (.const (S u v))) (tensorExpr kl v)) (.const (T ij kl))

theorem transformedExpr_eval (d : UnitaryFieldData (K:=K) q) (x : OuterVar a b→K)
    (F : RectTensor a b c K) (s : Fin c) (ij : Fin a×Fin b) :
    (transformedExpr F s ij).eval d x=transformedMatrix x F s ij := by
  simp only [transformedExpr,sxSumPair_eval,StarExpr.eval,tensorExpr,transformedMatrix,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,pMatrix,rMatrix]

theorem kernelExpr_eval (d : UnitaryFieldData (K:=K) q) (x : OuterVar a b→K)
    (F G : RectTensor a b c K) (s : Fin c) (t : Fin (a*b)) :
    (kernelExpr F G s t).eval d x=(transformedMatrix x F*ᵥkernelFamily G t) s := by
  simp only [kernelExpr,sxSumPair_eval,StarExpr.eval,transformedExpr_eval,Matrix.mulVec,dotProduct]

theorem preserveP_eval (d : UnitaryFieldData (K:=K) q) (x : OuterVar a b→K) (i j : Fin a) :
    letI : StarRing K:=d.starRing
    (preserveP (b:=b) i j).eval d x=((pMatrix x)ᴴ*pMatrix x-1) i j := by
  letI : StarRing K:=d.starRing
  simp only [preserveP,sxSub_eval,sxSumFin_eval,StarExpr.eval,Matrix.sub_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,pMatrix]
  rfl

theorem preserveQ_eval (d : UnitaryFieldData (K:=K) q) (x : OuterVar a b→K) (i j : Fin b) :
    letI : StarRing K:=d.starRing
    (preserveQ (a:=a) i j).eval d x=((rMatrix x)ᴴ*rMatrix x-1) i j := by
  letI : StarRing K:=d.starRing
  simp only [preserveQ,sxSub_eval,sxSumFin_eval,StarExpr.eval,Matrix.sub_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,rMatrix]
  rfl

theorem gramExpr_eval (d : UnitaryFieldData (K:=K) q) (x : OuterVar a b→K)
    (S T : Matrix (Fin a×Fin b) (Fin a×Fin b) K) (ij kl : Fin a×Fin b) :
    letI : StarRing K:=d.starRing
    (gramExpr S T ij kl).eval d x=
      (((Matrix.kronecker (pMatrix x) (rMatrix x)).transpose)ᴴ*S*
        (Matrix.kronecker (pMatrix x) (rMatrix x)).transpose-T) ij kl := by
  letI : StarRing K:=d.starRing
  simp only [gramExpr,sxSub_eval,sxSumPair_eval,StarExpr.eval,tensorExpr,Matrix.sub_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.kronecker,
    Matrix.kroneckerMap_apply,pMatrix,rMatrix,Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem transformedExpr_degree (F : RectTensor a b c K) (s : Fin c) (ij : Fin a×Fin b) :
    (transformedExpr F s ij).degree≤2 :=
  sxSumPair_degree a b 2 _ (fun _=>by simp [StarExpr.degree,tensorExpr])
theorem kernelExpr_degree (F G : RectTensor a b c K) (s : Fin c) (t : Fin (a*b)) :
    (kernelExpr F G s t).degree≤2 :=
  sxSumPair_degree a b 2 _ (fun ij=>by simpa [StarExpr.degree] using transformedExpr_degree F s ij)
theorem preserveP_degree (i j : Fin a) : (preserveP (K:=K) (b:=b) i j).degree≤2 := by
  simp only [preserveP,sxSub,sxNeg,StarExpr.degree,max_le_iff]
  exact ⟨sxSumFin_degree a 2 _ (fun _=>by simp [StarExpr.degree]),by decide⟩
theorem preserveQ_degree (i j : Fin b) : (preserveQ (K:=K) (a:=a) i j).degree≤2 := by
  simp only [preserveQ,sxSub,sxNeg,StarExpr.degree,max_le_iff]
  exact ⟨sxSumFin_degree b 2 _ (fun _=>by simp [StarExpr.degree]),by decide⟩
theorem gramExpr_degree (S T : Matrix (Fin a×Fin b) (Fin a×Fin b) K) (ij kl : Fin a×Fin b) :
    (gramExpr S T ij kl).degree≤4 := by
  simp only [gramExpr,sxSub,sxNeg,StarExpr.degree,max_le_iff]
  exact ⟨sxSumPair_degree a b 4 _ (fun _=>sxSumPair_degree a b 4 _
    (fun _=>by simp [StarExpr.degree,tensorExpr])),by decide⟩

def gram (d : UnitaryFieldData (K:=K) q) (F : RectTensor a b c K) :
    Matrix (Fin a×Fin b) (Fin a×Fin b) K := (F.map d.automorphism).transpose*F

def ranksMatch (F G : RectTensor a b c K) : Bool :=
  decide (computedRank finProdFinEquiv.symm F=computedRank finProdFinEquiv.symm G)

def equations (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    List (StarExpr (OuterVar a b) K) :=
  if ranksMatch F G then
    ((List.finRange a).flatMap fun i=>(List.finRange a).map fun j=>preserveP i j) ++
    ((List.finRange b).flatMap fun i=>(List.finRange b).map fun j=>preserveQ i j) ++
    ((List.finRange c).flatMap fun i=>(List.finRange (a*b)).map fun j=>kernelExpr F G i j) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>
      gramExpr (gram d F) (gram d G) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
  else [.const 1]

theorem equations_degree (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    ∀p∈equations d F G,p.degree≤4 := by
  intro p hp
  unfold equations at hp
  split_ifs at hp with h
  · simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hp
    rcases hp with (((⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)
    · exact (preserveP_degree i j).trans (by decide)
    · exact (preserveQ_degree i j).trans (by decide)
    · exact (kernelExpr_degree F G i j).trans (by decide)
    · exact gramExpr_degree _ _ _ _
  · simp only [List.mem_singleton] at hp
    subst p
    exact Nat.zero_le _

theorem transformed_unitary_rank (d : UnitaryFieldData (K:=K) q) (F : RectTensor a b c K)
    (x : OuterVar a b→K) :
    letI : StarRing K:=d.starRing
    (pMatrix x)ᴴ*pMatrix x=1 → (rMatrix x)ᴴ*rMatrix x=1 → (transformedMatrix x F).rank=F.rank := by
  letI : StarRing K:=d.starRing
  intro hP hQ
  have hW:(Matrix.kronecker (pMatrix x) (rMatrix x))ᴴ*Matrix.kronecker (pMatrix x) (rMatrix x)=1 := by
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,hP,hQ,Matrix.one_kronecker_one]
  have hu:=Matrix.isUnit_det_of_right_inverse (mul_eq_one_comm.mp hW)
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ F (by simpa only [Matrix.det_transpose] using hu)

theorem kernelEquations_iff (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K)
    (x : OuterVar a b→K) :
    letI : StarRing K:=d.starRing
    (pMatrix x)ᴴ*pMatrix x=1 → (rMatrix x)ᴴ*rMatrix x=1 → F.rank=G.rank →
      ((∀s t,(kernelExpr F G s t).eval d x=0) ↔
        LinearMap.ker (transformedMatrix x F).toLin'=LinearMap.ker G.toLin') := by
  letI : StarRing K:=d.starRing
  intro hP hQ hr
  have hspan:Submodule.span K (Set.range (kernelFamily G))=LinearMap.ker G.toLin':=computedKernel_span _ _
  have hRank:Module.finrank K (LinearMap.range (transformedMatrix x F).toLin')=
      Module.finrank K (LinearMap.range G.toLin') := by
    simp only [Matrix.toLin'_apply']
    exact (transformed_unitary_rank d F x hP hQ).trans hr
  have h:=kernel_equations_iff_kernel_eq x F G (kernelFamily G) hspan hRank
  simpa only [eval_kernelEntry_eq_mulVec,kernelExpr_eval] using h

theorem equations_zero_iff (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K)
    (x : OuterVar a b→K) :
    letI : StarRing K:=d.starRing
    (∀p∈equations d F G,p.eval d x=0) ↔
      (pMatrix x)ᴴ*pMatrix x=1 ∧ (rMatrix x)ᴴ*rMatrix x=1 ∧
      LinearMap.ker (transformedMatrix x F).toLin'=LinearMap.ker G.toLin' ∧
      (transformedMatrix x F)ᴴ*transformedMatrix x F=Gᴴ*G := by
  letI : StarRing K:=d.starRing
  have hPiff:(∀i j,(preserveP (b:=b) i j).eval d x=0) ↔ (pMatrix x)ᴴ*pMatrix x=1 := by
    simp_rw [preserveP_eval]
    exact ⟨fun h=>sub_eq_zero.mp (Matrix.ext h),fun h=>by simp [h]⟩
  have hQiff:(∀i j,(preserveQ (a:=a) i j).eval d x=0) ↔ (rMatrix x)ᴴ*rMatrix x=1 := by
    simp_rw [preserveQ_eval]
    exact ⟨fun h=>sub_eq_zero.mp (Matrix.ext h),fun h=>by simp [h]⟩
  have hGiff:(∀i j,(gramExpr (gram d F) (gram d G) i j).eval d x=0) ↔
      (transformedMatrix x F)ᴴ*transformedMatrix x F=Gᴴ*G := by
    simp_rw [gramExpr_eval]
    have he:(Matrix.kronecker (pMatrix x) (rMatrix x)).transposeᴴ*gram d F*
        (Matrix.kronecker (pMatrix x) (rMatrix x)).transpose-gram d G=
        (transformedMatrix x F)ᴴ*transformedMatrix x F-Gᴴ*G := by
      simp only [transformedMatrix,Matrix.conjTranspose_mul,Matrix.mul_assoc,gram]
      rfl
    rw [he]
    exact ⟨fun h=>sub_eq_zero.mp (Matrix.ext h),fun h=>by simp [h]⟩
  have hlist:(∀p∈equations d F G,p.eval d x=0) ↔ ranksMatch F G=true ∧
      (∀i j,(preserveP (b:=b) i j).eval d x=0) ∧
      (∀i j,(preserveQ (a:=a) i j).eval d x=0) ∧
      (∀s t,(kernelExpr F G s t).eval d x=0) ∧
      (∀i j,(gramExpr (gram d F) (gram d G) i j).eval d x=0) := by
    by_cases h:ranksMatch F G=true
    · simp only [equations,h,ite_true,List.forall_mem_append,List.forall_mem_flatMap,
        List.forall_mem_map,List.mem_finRange,forall_true_left,true_and]
      have hg : (∀i j:Fin (a*b),(gramExpr (gram d F) (gram d G)
          (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)).eval d x=0) ↔
          ∀i j,(gramExpr (gram d F) (gram d G) i j).eval d x=0 := by
        constructor
        · intro h i j
          simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv i) (finProdFinEquiv j)
        · intro h i j; exact h _ _
      rw [hg]
      tauto
    · simp [equations,h,StarExpr.eval]
  rw [hlist,hPiff,hQiff,hGiff]
  simp only [ranksMatch,decide_eq_true_eq,computedRank_correct]
  constructor
  · rintro ⟨hr,hP,hQ,hk,hg⟩
    exact ⟨hP,hQ,(kernelEquations_iff d F G x hP hQ hr).mp hk,hg⟩
  · rintro ⟨hP,hQ,hk,hg⟩
    have hr:F.rank=G.rank := by
      have h:=rank_eq_of_kernel_eq _ _ hk
      rw [transformed_unitary_rank d F x hP hQ] at h
      exact h
    exact ⟨hr,hP,hQ,(kernelEquations_iff d F G x hP hQ hr).mpr hk,hg⟩

theorem equations_equivalence (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    letI : StarRing K:=d.starRing
    (∃x:OuterVar a b→K,∀p∈equations d F G,p.eval d x=0) ↔
      Problem18Assembly.RectUnitaryEquivalent F G := by
  classical
  letI : StarRing K:=d.starRing
  letI : Fintype (Problem18InvolutionNorm20260930.fixedField d.automorphism):=Fintype.ofFinite _
  have hf:=Problem18UnitaryFinalFactor20260930.final_unitary_factor_iff
    (K:=K) (F:=Problem18InvolutionNorm20260930.fixedField d.automorphism)
    (n:=c) (ι:=Fin a×Fin b) d.quadratic_card d.star_eq_fixed_card
  simp_rw [equations_zero_iff]
  constructor
  · rintro ⟨x,hP,hQ,hk,hg⟩
    obtain ⟨R,hR,hRG⟩:=(hf (transformedMatrix x F) G).mpr ⟨hk,hg⟩
    refine ⟨pMatrix x,rMatrix x,R,hP,hQ,hR,?_⟩
    simpa only [Problem18Assembly.rectAction,transformedMatrix,Matrix.mul_assoc] using hRG
  · rintro ⟨P,Q,R,hP,hQ,hR,hact⟩
    let x:OuterVar a b→K:=Sum.elim (fun ij=>P ij.1 ij.2) (fun ij=>Q ij.1 ij.2)
    have hxP:pMatrix x=P:=rfl
    have hxQ:rMatrix x=Q:=rfl
    have hFG:R*transformedMatrix x F=G := by
      simpa only [Problem18Assembly.rectAction,transformedMatrix,hxP,hxQ,Matrix.mul_assoc] using hact
    obtain ⟨hk,hg⟩:=(hf (transformedMatrix x F) G).mp ⟨R,hR,hFG⟩
    exact ⟨x,hP,hQ,hk,hg⟩

def groundEquations (P : Problem18AllFormatRoot20260930.FieldPresentation K)
    (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    List (PolyExpr (OuterCoordVar a b) (Problem18InvolutionNorm20260930.fixedField d.automorphism)) :=
  (equations d F G).flatMap fun p=>[(compile P d p).1,(compile P d p).2]

theorem groundEquations_degree (P : Problem18AllFormatRoot20260930.FieldPresentation K)
    (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    ∀p∈groundEquations P d F G,p.degree≤4 := by
  intro r hr
  obtain ⟨p,hp,hr⟩:=List.mem_flatMap.mp hr
  have hd:=equations_degree d F G p hp
  have hc:=compile_degree P d p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact hc.1.trans hd
  · exact hc.2.trans hd

end Mathproof.Problem18BoundedUnitarySystem20261001
end

-- Module 908/1686: Mathproof.Meta.Problem18BoundedEquationWork20261001
section
/-! Parameter-only polynomial bounds for the literal small-median equation constructors. -/
namespace Mathproof.Problem18BoundedEquationWork20261001
open Problem18ExpressionCoefficientBackend20261001 Problem18BoundedEncoding20260930
  Problem18BoundedUnitarySystem20261001 Problem18QuadraticExpressionCompiler20261001
  Problem18CountedQuadraticCompiler20261001 Problem18BoundedComputedPreprocessing20261001
  Problem18BoundedSolverBridge20260930 Problem18UnitaryRootField20260930
  Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {σ : Type*} {a b c q : Nat}

def starMass : StarExpr σ K→Nat
  | .const _=>1
  | .var _=>1
  | .add a b=>starMass a+starMass b
  | .mul a b=>8*starMass a*starMass b
  | .conj a=>3*starMass a

theorem starMass_pos (p : StarExpr σ K) : 1 ≤ starMass p := by
  induction p <;> simp_all only [starMass] <;> nlinarith

theorem constants_le_mass (p : StarExpr σ K) : constantLeaves p ≤ starMass p := by
  induction p with
  | const _=>rfl
  | var _=>exact Nat.zero_le _
  | add a b iha ihb=>exact Nat.add_le_add iha ihb
  | mul a b iha ihb=>
    have ha:=starMass_pos a
    have hb:=starMass_pos b
    simp only [constantLeaves,starMass]
    nlinarith
  | conj a ih=>simp only [constantLeaves,starMass]; omega

theorem compile_mass (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (p : StarExpr σ K) :
    expansionMass (compile F d p).1 ≤ starMass p ∧ expansionMass (compile F d p).2 ≤ starMass p := by
  induction p with
  | const _=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | var _=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | add a b iha ihb=>exact ⟨Nat.add_le_add iha.1 ihb.1,Nat.add_le_add iha.2 ihb.2⟩
  | mul a b iha ihb=>
    have h11:=Nat.mul_le_mul iha.1 ihb.1
    have h12:=Nat.mul_le_mul iha.1 ihb.2
    have h21:=Nat.mul_le_mul iha.2 ihb.1
    have h22:=Nat.mul_le_mul iha.2 ihb.2
    simp only [compile,expansionMass,starMass]
    constructor <;> nlinarith
  | conj a ih=>
    simp only [compile,expansionMass,starMass,PolyExpr.neg]
    constructor <;> omega

theorem sxSum_mass (ps : List (StarExpr σ K)) (M : Nat) (h : ∀p∈ps,starMass p ≤ M) :
    starMass (sxSum ps) ≤ ps.length*M+1 := by
  induction ps with
  | nil=>simp [sxSum,starMass]
  | cons p ps ih=>
    have hp:=h p List.mem_cons_self
    have ht:=ih (fun t ht=>h t (List.mem_cons_of_mem p ht))
    simp only [sxSum,starMass,List.length_cons]
    nlinarith

theorem sxSumFin_mass (n M : Nat) (f : Fin n→StarExpr σ K) (h : ∀i,starMass (f i) ≤ M) :
    starMass (sxSumFin n f) ≤ n*M+1 := by
  have hh:=sxSum_mass ((List.finRange n).map f) M (by
    intro p hp
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
    exact h i)
  simpa only [sxSumFin,List.length_map,List.length_finRange] using hh

theorem sxSumPair_mass (a b M : Nat) (f : Fin a×Fin b→StarExpr σ K) (h : ∀i,starMass (f i) ≤ M) :
    starMass (sxSumPair a b f) ≤ a*(b*M+1)+1 :=
  sxSumFin_mass a _ _ (fun i=>sxSumFin_mass b M _ (fun j=>h (i,j)))

def transformedMass (a b : Nat) := a*(b*64+1)+1

def unitaryMass (a b : Nat) :=
  (24*a+9)+(24*b+9)+(a*(b*(8*transformedMass a b)+1)+1)+
    (a*(b*(a*(b*12288+1)+1)+1)+9)+1

theorem transformedExpr_mass (F : RectTensor a b c K) (s : Fin c) (ij : Fin a×Fin b) :
    starMass (transformedExpr F s ij) ≤ transformedMass a b := by
  apply sxSumPair_mass
  intro uv
  simp [starMass,tensorExpr]

theorem preserveP_mass (i j : Fin a) : starMass (preserveP (K:=K) (b:=b) i j) ≤ 24*a+9 := by
  have h:=sxSumFin_mass a 24 (fun u=>StarExpr.mul (StarExpr.conj (.var (.inl (u,i)))) (.var (.inl (u,j))))
    (σ:=OuterVar a b) (K:=K) (by intro u; norm_num [starMass])
  change _+8 ≤ _
  nlinarith

theorem preserveQ_mass (i j : Fin b) : starMass (preserveQ (K:=K) (a:=a) i j) ≤ 24*b+9 := by
  have h:=sxSumFin_mass b 24 (fun u=>StarExpr.mul (StarExpr.conj (.var (.inr (u,i)))) (.var (.inr (u,j))))
    (σ:=OuterVar a b) (K:=K) (by intro u; norm_num [starMass])
  change _+8 ≤ _
  nlinarith

theorem kernelExpr_mass (F G : RectTensor a b c K) (s : Fin c) (t : Fin (a*b)) :
    starMass (kernelExpr F G s t) ≤ a*(b*(8*transformedMass a b)+1)+1 := by
  apply sxSumPair_mass
  intro ij
  simp only [starMass,mul_one]
  exact Nat.mul_le_mul_left 8 (transformedExpr_mass F s ij)

theorem gramExpr_mass (S T : Matrix (Fin a×Fin b) (Fin a×Fin b) K) (ij kl : Fin a×Fin b) :
    starMass (gramExpr S T ij kl) ≤ a*(b*(a*(b*12288+1)+1)+1)+9 := by
  have h:=sxSumPair_mass a b (a*(b*12288+1)+1)
    (fun u=>sxSumPair a b fun v=>StarExpr.mul (.mul (.conj (tensorExpr ij u)) (.const (S u v))) (tensorExpr kl v))
    (by intro u; apply sxSumPair_mass; intro v; norm_num [starMass,tensorExpr])
  change _+8 ≤ _
  omega

theorem equations_mass (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    ∀p∈equations d F G,starMass p ≤ unitaryMass a b := by
  intro p hp
  unfold equations at hp
  split_ifs at hp with h
  · simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hp
    rcases hp with (((⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)
    · have hh:=preserveP_mass (K:=K) (b:=b) i j; unfold unitaryMass; omega
    · have hh:=preserveQ_mass (K:=K) (a:=a) i j; unfold unitaryMass; omega
    · have hh:=kernelExpr_mass F G i j; unfold unitaryMass; omega
    · have hh:=gramExpr_mass (gram d F) (gram d G) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
      unfold unitaryMass; omega
  · simp only [List.mem_singleton] at hp
    subst p
    simp only [starMass,unitaryMass]
    omega

theorem equations_length (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    (equations d F G).length ≤ a*a+b*b+c*(a*b)+(a*b)*(a*b)+1 := by
  unfold equations
  split_ifs <;> simp [List.length_flatMap]
  omega

theorem groundEquations_mass (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (F G : RectTensor a b c K) :
    ∀p∈groundEquations P d F G,expansionMass p ≤ unitaryMass a b := by
  intro p hp
  obtain ⟨r,hr,hp⟩:=List.mem_flatMap.mp hp
  have h:=equations_mass d F G r hr
  have hc:=compile_mass P d r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact hc.1.trans h
  · exact hc.2.trans h

end Mathproof.Problem18BoundedEquationWork20261001
end

-- Module 909/1686: Mathproof.Meta.Problem18BoundedDenseReduction20261001
section
/-! The actual bounded-median output consists of compressed formal coefficient rows. -/
namespace Mathproof.Problem18BoundedDenseReduction20261001
open Problem18BoundedEncoding20260930 Problem18ExpressionCoefficientBackend20261001
  Problem18QuantifiedFormulaElimination20261001 Problem18QuantifierElimination20261001
  Problem18SpecializationSafeElimination20261001 Problem18PolynomialCompression20261001
  Problem18DenseMonomialEnumeration20260930 Problem18MacaulayAlgorithm20260930
  Problem18ArrayElimination20260929 Problem18BoundedComputedPreprocessing20261001
  Problem18BoundedUnitarySystem20261001 Problem18BoundedEquationWork20261001
  Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18OrthogonalAssembly (RectTensor RectOrthogonalEquivalent)
variable {K σ τ : Type*} [Field K] [DecidableEq K] {n d a b c : Nat}

theorem reindex_degree (u : σ→τ) (p : PolyExpr σ K) : (reindex u p).degree=p.degree := by
  induction p <;> simp_all [reindex,PolyExpr.degree]

theorem reindex_mass (u : σ→τ) (p : PolyExpr σ K) : expansionMass (reindex u p)=expansionMass p := by
  induction p <;> simp_all [reindex,expansionMass]

theorem interpret_identity (x : σ→K) (p : PolyExpr σ K) : interpret (RingHom.id K) x p=p.eval x := by
  induction p <;> simp_all [interpret,PolyExpr.eval]

def expressionRow (e : σ≃Fin n) (p : PolyExpr σ K) (d : Nat) : DenseInput n d K×Nat :=
  evaluateTemplate (RingHom.id K) Empty.elim (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)) p) d

def compileSystem (e : σ≃Fin n) (ps : List (PolyExpr σ K)) (d : Nat) : List (DenseInput n d K)×Nat :=
  compressTemplates (RingHom.id K) Empty.elim (ps.map (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)))) d

theorem expressionRow_valid (e : σ≃Fin n) (p : PolyExpr σ K) (d : Nat) (hd : p.degree ≤ d) :
    ValidDenseInput d (expressionRow e p d).1
      (sparsePolynomial (RingHom.id K) Empty.elim (expand id (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)) p))) :=
  evaluateTemplate_valid _ _ _ _ (fun a ha=>(expand_bound id _ a ha).trans
    ((reindex_degree _ p).trans_le hd))

theorem compileSystem_correct (e : σ≃Fin n) (ps : List (PolyExpr σ K)) (d M : Nat)
    (hd : ∀p∈ps,p.degree ≤ d) (hm : ∀p∈ps,expansionMass p ≤ M) :
    (compileSystem e ps d).1.length ≤ (d+1)^n ∧
    (compileSystem e ps d).2 ≤ ps.length*((d+1)^n*M+testBudget ((d+1)^n)) ∧
    (∀v∈(compileSystem e ps d).1,∃p,ValidDenseInput d v p) ∧
    ((∃y:Fin n→K,∀v∈(compileSystem e ps d).1,denseEval y (read v)=0) ↔
      ∃x:σ→K,∀p∈ps,p.eval x=0) := by
  have hdeg : ∀p∈ps.map (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n))),p.degree ≤ d := by
    intro p hp
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
    simpa only [reindex_degree] using hd r hr
  have hh:=compressTemplates_correct (RingHom.id K) Empty.elim
    (ps.map (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)))) d hdeg
  refine ⟨hh.1,?_,?_,?_⟩
  · have hs : ((ps.map (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)))).map (fun p=>templateCost p d)).sum ≤
        ps.length*((d+1)^n*M) := by
      rw [List.map_map]
      calc
        _ ≤ (ps.map (fun _=>(d+1)^n*M)).sum := List.sum_le_sum (by
          intro p hp
          exact (templateCost_bound _ d).trans (Nat.mul_le_mul_left _
            ((reindex_mass _ p).trans_le (hm p hp))))
        _=ps.length*((d+1)^n*M) := by simp
    have hb:=hh.2.1
    simp only [List.length_map] at hb
    exact hb.trans (by rw [Nat.mul_add]; exact Nat.add_le_add_right hs _)
  · intro v hv
    have hv':v∈(((ps.map (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)))).map
        (fun p=>evaluateTemplate (RingHom.id K) Empty.elim p d)).map Prod.fst) :=
      compress_sublist_values _ v hv
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hv'
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hz
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
    exact ⟨_,expressionRow_valid e p d (hd p hp)⟩
  · have he (y : Fin n→K) :
        (∀v∈(compileSystem e ps d).1,denseEval y (read v)=0) ↔ ∀p∈ps,p.eval (y∘e)=0 := by
      rw [show (compileSystem e ps d).1=(compressTemplates (RingHom.id K) Empty.elim
        (ps.map (reindex (fun i=>(Sum.inr (e i):Empty⊕Fin n)))) d).1 from rfl,hh.2.2 y]
      simp only [List.forall_mem_map]
      simp_rw [interpret_reindex]
      simp only [Function.comp_def,Sum.elim_inr,interpret_identity]
    simp_rw [he]
    constructor
    · rintro ⟨y,hy⟩; exact ⟨y∘e,hy⟩
    · rintro ⟨x,hx⟩
      refine ⟨x∘e.symm,?_⟩
      simpa only [Function.comp_def,Equiv.symm_apply_apply] using hx

def outerIndex (a b : Nat) : OuterVar a b≃Fin (a*a+b*b) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def outerCoordinateIndex (a b : Nat) : OuterCoordVar a b≃Fin (2*(a*a+b*b)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (outerIndex a b)).trans finProdFinEquiv

section Tensor
variable {K : Type} [Field K] [DecidableEq K]

section Unitary
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {q : Nat}

end Unitary
end Tensor

end Mathproof.Problem18BoundedDenseReduction20261001
end

-- Module 911/1686: Mathproof.Meta.Problem18CountedSmallPreprocessing20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Shared materialized kernel/rank preprocessing for the small-median systems. -/
namespace Mathproof.Problem18CountedSmallPreprocessing20261001
open Problem18EliminationKernelFamily20261001 Problem18PolynomialCompression20261001
  Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K] {n m : Nat}

def kernelColumn (v : Fin m→Fin n→K) (j : Fin m) : Vector K m×Nat :=
  let r:=reduceArray (List.finRange n) (Fin.castAdd m) (rows v) (query (v j))
  (Vector.ofFn (fun i=>(if i=j then 1 else 0)-(-read r.1 (i.natAdd n))),r.2+2*m)

theorem kernelColumn_correct (v : Fin m→Fin n→K) (j : Fin m) :
    (kernelColumn v j).1=kernelArray v j := by
  ext i hi
  simp only [kernelColumn,kernelArray,coordinates,Vector.getElem_ofFn,read_ofFn]

theorem kernelColumn_cost (v : Fin m→Fin n→K) (j : Fin m) :
    (kernelColumn v j).2 ≤ m*n+(2*(n+m)+1)*m^2+2*m := by
  have h:=reduceArray_cost_le (List.finRange n) (Fin.castAdd m) (rows v) (query (v j))
  simp only [rows,List.length_map,List.length_finRange] at h
  exact Nat.add_le_add_right h _

/-- Each reduction and its counter are produced once, before any entry is read. -/
def kernel (A : Matrix (Fin n) (Fin m) K) : Matrix (Fin m) (Fin m) K×Nat :=
  let entries:=Vector.ofFn (fun j=>kernelColumn (fun j i=>A i j) j)
  ((fun j i=>read entries[j.val].1 i),∑j:Fin m,entries[j.val].2)

theorem kernel_correct (A : Matrix (Fin n) (Fin m) K) : (kernel A).1=matrixKernelFamily A := by
  ext j i
  simp only [kernel,Vector.getElem_ofFn,kernelColumn_correct,matrixKernelFamily,kernelFamily]

theorem kernel_cost (A : Matrix (Fin n) (Fin m) K) :
    (kernel A).2 ≤ m*(m*n+(2*(n+m)+1)*m^2+2*m) := by
  change (∑j:Fin m,(Vector.ofFn (fun j=>kernelColumn (fun j i=>A i j) j))[j.val].2) ≤ _
  simp only [Vector.getElem_ofFn,Fin.eta]
  calc
    _ ≤ ∑_j:Fin m,(m*n+(2*(n+m)+1)*m^2+2*m) := by
      apply Finset.sum_le_sum
      intro j hj
      exact kernelColumn_cost (fun j i=>A i j) j
    _=_:=by simp

def rank (A : Matrix (Fin n) (Fin m) K) : Nat×Nat :=
  let r:=compress ((List.finRange m).map (fun j=>Vector.ofFn (fun i=>A i j)))
  (r.1.length,r.2)

theorem rank_cost (A : Matrix (Fin n) (Fin m) K) : (rank A).2 ≤ m*testBudget n := by
  simpa only [rank,List.length_map,List.length_finRange] using
    compress_cost ((List.finRange m).map (fun j=>Vector.ofFn (fun i=>A i j)))

end Mathproof.Problem18CountedSmallPreprocessing20261001
end

-- Module 912/1686: Mathproof.Meta.Problem18BoundedPreparedSystems20261001
section
set_option backward.isDefEq.respectTransparency false

/-! Actual field-operation traces for preparing the bounded tensor equation systems. -/
namespace Mathproof.Problem18BoundedPreparedSystems20261001
open Matrix Problem18BoundedEncoding20260930 Problem18BoundedComputedPreprocessing20261001
  Problem18BoundedUnitarySystem20261001 Problem18QuadraticExpressionCompiler20261001
  Problem18UnitaryRootField20260930 Problem18BoundedKernelGramBridge20260930
open Problem18OrthogonalAssembly (RectTensor)
open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

local notation "CM" => Problem18CountedMatrixProducts20261001.gram
local notation "CK" => Problem18CountedSmallPreprocessing20261001.kernel
local notation "CR" => Problem18CountedSmallPreprocessing20261001.rank

def gramRect (u : Bool) (q : Nat) (A : RectTensor a b c K) :
    Matrix (Fin a×Fin b) (Fin a×Fin b) K×Nat :=
  let r:=CM u q (A.submatrix id finProdFinEquiv.symm)
  (r.1.submatrix finProdFinEquiv finProdFinEquiv,r.2)

theorem gramRect_correct (u : Bool) (q : Nat) (A : RectTensor a b c K) :
    (gramRect u q A).1=(if u then (A.map (·^q)).transpose*A else A.transpose*A) := by
  ext i j
  cases u <;> simp [gramRect,Problem18CountedMatrixProducts20261001.gram_correct,
    Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply,Matrix.map_apply]

theorem gramRect_cost (u : Bool) (q : Nat) (A : RectTensor a b c K) :
    (gramRect u q A).2 ≤ 2*c*(a*b)*(a*b)+2*c*(a*b)*q.size :=
  Problem18CountedMatrixProducts20261001.gram_cost _ _ _

def unitaryPrepared (q : Nat) (F G : RectTensor a b c K) : List (StarExpr (OuterVar a b) K)×Nat :=
  let rF:=CR (F.submatrix id finProdFinEquiv.symm)
  let rG:=CR (G.submatrix id finProdFinEquiv.symm)
  let k:=CK (G.submatrix id finProdFinEquiv.symm)
  let S:=gramRect true q F
  let T:=gramRect true q G
  let ps:=if rF.1=rG.1 then
    ((List.finRange a).flatMap fun i=>(List.finRange a).map fun j=>preserveP i j) ++
    ((List.finRange b).flatMap fun i=>(List.finRange b).map fun j=>preserveQ i j) ++
    ((List.finRange c).flatMap fun i=>(List.finRange (a*b)).map fun t=>
      sxSumPair a b fun ij=>StarExpr.mul (transformedExpr F i ij) (.const (k.1 t (finProdFinEquiv ij)))) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>
      gramExpr S.1 T.1 (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
    else [.const 1]
  (ps,rF.2+rG.2+k.2+S.2+T.2)

theorem unitaryPrepared_correct (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    (unitaryPrepared q F G).1=equations d F G := by
  have hk : (fun t ij=>(CK (G.submatrix id finProdFinEquiv.symm)).1 t (finProdFinEquiv ij))=
      kernelFamily G := by
    rw [Problem18CountedSmallPreprocessing20261001.kernel_correct]
    rfl
  have hg (A : RectTensor a b c K) : (gramRect true q A).1=gram d A := by
    rw [gramRect_correct]
    ext i j
    simp [Problem18BoundedUnitarySystem20261001.gram,Matrix.mul_apply,d.frobenius]
  simp only [unitaryPrepared,equations,Problem18BoundedUnitarySystem20261001.ranksMatch,computedRank,
    Problem18CountedSmallPreprocessing20261001.rank,Problem18PolynomialCompression20261001.matrixRank,
    Bool.decide_iff,hg]
  simp only [←hk,kernelExpr]

def unitaryPreprocessBudget (a b c q : Nat) :=
  2*(a*b)*Problem18PolynomialCompression20261001.testBudget c+
    (a*b)*((a*b)*c+(2*(c+a*b)+1)*(a*b)^2+2*(a*b))+
    2*(2*c*(a*b)*(a*b)+2*c*(a*b)*q.size)

theorem unitaryPrepared_cost (q : Nat) (F G : RectTensor a b c K) :
    (unitaryPrepared q F G).2 ≤ unitaryPreprocessBudget a b c q := by
  have hF:=Problem18CountedSmallPreprocessing20261001.rank_cost (F.submatrix id finProdFinEquiv.symm)
  have hG:=Problem18CountedSmallPreprocessing20261001.rank_cost (G.submatrix id finProdFinEquiv.symm)
  have hk:=Problem18CountedSmallPreprocessing20261001.kernel_cost (G.submatrix id finProdFinEquiv.symm)
  have hS:=gramRect_cost true q F
  have hT:=gramRect_cost true q G
  simp only [unitaryPrepared,unitaryPreprocessBudget]
  nlinarith

def orthogonalGramExpr (F : RectTensor a b c K) (T : Matrix (Fin a×Fin b) (Fin a×Fin b) K)
    (ij kl : Fin a×Fin b) : PolyExpr (OuterVar a b) K :=
  PolyExpr.sub (PolyExpr.sumFin c fun s=>PolyExpr.sumFin c fun t=>
    PolyExpr.mul (.mul (transformedEntry F s ij) (.const ((1:Matrix (Fin c) (Fin c) K) s t)))
      (transformedEntry F t kl)) (.const (T ij kl))

def orthogonalPrepared (F G : RectTensor a b c K) : List (PolyExpr (OuterVar a b) K)×Nat :=
  let AF:=(augmentedConstantMatrix F (marker c)).submatrix id (augmentedIndex a b)
  let AG:=(augmentedConstantMatrix G (marker c)).submatrix id (augmentedIndex a b)
  let rF:=CR AF
  let rG:=CR AG
  let k:=CK AG
  let T:=gramRect false 0 G
  let ker:=fun t j=>k.1 t ((augmentedIndex a b).symm j)
  let ps:=if rF.1=rG.1 then
    ((List.finRange a).flatMap fun i=>(List.finRange a).map fun j=>preservesPEntry (b:=b) (1 : Matrix (Fin a) (Fin a) K) i j) ++
    ((List.finRange b).flatMap fun i=>(List.finRange b).map fun j=>preservesREntry (a:=a) (1 : Matrix (Fin b) (Fin b) K) i j) ++
    ((List.finRange c).flatMap fun i=>(List.finRange (a*b+1)).map fun j=>augmentedKernelEntry F (marker c) ker i j) ++
    ((List.finRange (a*b)).flatMap fun i=>(List.finRange (a*b)).map fun j=>
      orthogonalGramExpr F T.1 (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
    else [.const 1]
  (ps,rF.2+rG.2+k.2+T.2)

end Mathproof.Problem18BoundedPreparedSystems20261001
end

-- Module 913/1686: Mathproof.Meta.Problem18BoundedMedianReduction20261001
section
set_option backward.isDefEq.respectTransparency false

/-! Full counted preprocessing into bounded formal coefficient systems.
The returned counter counts primitive field operations. Structural data bounds are
provided by the equation-count, expression-mass, and dense-row bounds; tensor
sorting and concrete control/bit execution are supplied by the sorting and machine
compilation modules, not asserted by this arithmetic counter. -/
namespace Mathproof.Problem18BoundedMedianReduction20261001
open Problem18BoundedDenseReduction20261001 Problem18BoundedPreparedSystems20261001
  Problem18BoundedEquationWork20261001 Problem18BoundedEncoding20260930
  Problem18BoundedComputedPreprocessing20261001 Problem18BoundedUnitarySystem20261001
  Problem18CountedQuadraticCompiler20261001 Problem18QuadraticExpressionCompiler20261001
  Problem18ExpressionCoefficientBackend20261001 Problem18PolynomialCompression20261001
  Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
  Problem18MacaulayAlgorithm20260930 Problem18ArrayElimination20260929
open Problem18OrthogonalAssembly (RectTensor RectOrthogonalEquivalent)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {q a b c : Nat}

def compileList (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) :
    List (StarExpr (OuterVar a b) K)→
      List (PolyExpr (OuterCoordVar a b) (Problem18InvolutionNorm20260930.fixedField d.automorphism))×Nat
  | []=>([],0)
  | p::ps=>let r:=compileCounted P d p; let t:=compileList P d ps
      (r.1.1::r.1.2::t.1,r.2+t.2)

theorem compileList_correct (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (ps : List (StarExpr (OuterVar a b) K)) :
    (compileList P d ps).1=ps.flatMap (fun p=>[(compile P d p).1,(compile P d p).2]) := by
  induction ps <;> simp_all only [compileList,List.flatMap_nil,List.flatMap_cons,List.cons_append,
    List.nil_append,compileCounted_correct]

theorem compileList_cost (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (ps : List (StarExpr (OuterVar a b) K)) (M : Nat) (hm : ∀p∈ps,starMass p ≤ M) :
    (compileList P d ps).2 ≤ ps.length*(2*q.size+3+M*(4*q.size+5)) := by
  induction ps with
  | nil=>simp [compileList]
  | cons p ps ih=>
    have hh:constantLeaves p ≤ M:=(constants_le_mass p).trans (hm p List.mem_cons_self)
    have hp:=(compileCounted_cost P d p).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _)
    have ht:=ih (fun r hr=>hm r (List.mem_cons_of_mem p hr))
    simp only [compileList,List.length_cons]
    nlinarith

def orthogonal (F G : RectTensor a b c K) :=
  let p:=orthogonalPrepared F G
  let r:=compileSystem (outerIndex a b) p.1 4
  (r.1,p.2+r.2)

def unitary (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :=
  let p:=unitaryPrepared q F G
  let s:=compileList P d p.1
  let r:=compileSystem (outerCoordinateIndex a b) s.1 4
  (r.1,p.2+s.2+r.2)

def unitaryEquationCount (a b c : Nat) := a*a+b*b+c*(a*b)+(a*b)*(a*b)+1

theorem groundEquationCount_bound (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (F G : RectTensor a b c K) :
    (groundEquations P d F G).length ≤ 2*unitaryEquationCount a b c := by
  have h:=equations_length d F G
  simp only [groundEquations,List.length_flatMap]
  simpa [unitaryEquationCount,Nat.mul_comm] using Nat.mul_le_mul_left 2 h

def unitaryBudget (a b c q : Nat) := unitaryPreprocessBudget a b c q+
  unitaryEquationCount a b c*(2*q.size+3+unitaryMass a b*(4*q.size+5))+
  2*unitaryEquationCount a b c*(5^(2*(a*a+b*b))*unitaryMass a b+testBudget (5^(2*(a*a+b*b))))

theorem unitary_cost (P : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (F G : RectTensor a b c K) :
    (unitary P d F G).2 ≤ unitaryBudget a b c q := by
  have hp:=unitaryPrepared_cost q F G
  have hc:=compileList_cost P d (equations d F G) (unitaryMass a b) (equations_mass d F G)
  have he: (compileList P d (equations d F G)).1=groundEquations P d F G :=compileList_correct _ _ _
  have hlen:=equations_length d F G
  have hc':(compileList P d (equations d F G)).2 ≤
      unitaryEquationCount a b c*(2*q.size+3+unitaryMass a b*(4*q.size+5)) :=
    hc.trans (Nat.mul_le_mul_right _ hlen)
  have hh:=(compileSystem_correct (outerCoordinateIndex a b) (groundEquations P d F G) 4 (unitaryMass a b)
    (groundEquations_degree P d F G) (groundEquations_mass P d F G)).2.1
  have hg:=groundEquationCount_bound P d F G
  have hh':(compileSystem (outerCoordinateIndex a b) (groundEquations P d F G) 4).2 ≤
      2*unitaryEquationCount a b c*(5^(2*(a*a+b*b))*unitaryMass a b+testBudget (5^(2*(a*a+b*b)))) :=
    hh.trans (Nat.mul_le_mul_right _ hg)
  simpa only [unitary,unitaryPrepared_correct d,he,unitaryBudget] using
    Nat.add_le_add (Nat.add_le_add hp hc') hh'

/-- Natural-coefficient expression bounds retain computable constants. -/
theorem nat_expression_bound {σ : Type*} (p : PolyExpr σ Nat) (x : σ→Nat) (L : Nat)
    (hL : 1 ≤ L) (hx : ∀i,x i ≤ L) : p.eval x ≤ p.eval (fun _=>1)*L^p.degree := by
  induction p with
  | const c=>simp [PolyExpr.eval,PolyExpr.degree]
  | var i=>simpa [PolyExpr.eval,PolyExpr.degree] using hx i
  | add a b iha ihb=>
    have ha:=Nat.pow_le_pow_right hL (Nat.le_max_left a.degree b.degree)
    have hb:=Nat.pow_le_pow_right hL (Nat.le_max_right a.degree b.degree)
    have h1:=iha.trans (Nat.mul_le_mul_left _ ha)
    have h2:=ihb.trans (Nat.mul_le_mul_left _ hb)
    simpa only [PolyExpr.eval,PolyExpr.degree,add_mul] using Nat.add_le_add h1 h2
  | mul a b iha ihb=>
    have hh:=Nat.mul_le_mul iha ihb
    simpa only [PolyExpr.eval,PolyExpr.degree,pow_add,mul_mul_mul_comm] using hh

local infixl:65 " +ₚ " => PolyExpr.add
local infixl:70 " *ₚ " => PolyExpr.mul
local notation "Cₚ" => (PolyExpr.const (σ:=Fin 2) (K:=Nat))

open Problem18TensorSorting20261001

end Mathproof.Problem18BoundedMedianReduction20261001
end

-- Module 920/1686: Mathproof.Meta.Problem18CountedBoundaryMatrices20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedBoundaryMatrices20261001
open Matrix Polynomial CompPoly
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18BinaryPower20260930
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Materialize each counted entry once; summing its counter never repeats its computation. -/
def store (n : ℕ) (f : Fin n → Fin n → K×ℕ) : Array K×ℕ :=
  let es := Array.ofFn fun ij:Fin (n*n) => f ij.divNat ij.modNat
  (es.map Prod.fst,∑ij:Fin (n*n),(es[ij.val]'(by simpa [es] using ij.isLt)).2)

theorem store_value (n : ℕ) (f : Fin n → Fin n → K×ℕ) :
    (store n f).1=arrayOf (fun i j => (f i j).1) := by
  simp only [store,Array.map_ofFn,arrayOf]
  rfl

def multiply (n : ℕ) (A B : Array K) : Array K×ℕ :=
  let r := Mathproof.Problem18CountedMatrixProducts20261001.mul (matrix n A) (matrix n B)
  (arrayOf r.1,r.2)

theorem multiply_value (n : ℕ) (A B : Array K) :
    (multiply n A B).1=arrayOf (matrix n A*matrix n B) := by
  exact congrArg arrayOf (Mathproof.Problem18CountedMatrixProducts20261001.mulValue_correct _ _)

def powerBits (n : ℕ) (A : Array K) : List Bool → Array K×ℕ
  | [] => (arrayOf (1 : Matrix (Fin n) (Fin n) K),0)
  | b::bs =>
    let r := powerBits n A bs
    let s := multiply n r.1 r.1
    if b then
      let t := multiply n s.1 A
      (t.1,r.2+s.2+t.2)
    else (s.1,r.2+s.2)

theorem powerBits_value (n : ℕ) (A : Array K) (bs : List Bool) :
    (powerBits n A bs).1=(Mathproof.Problem18ArrayMatrixPower20260930.powerBits n A bs).1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [powerBits,Mathproof.Problem18ArrayMatrixPower20260930.powerBits,
      Bool.false_eq_true,Bool.true_eq,↓reduceIte,multiply_value,ih]

def power (n : ℕ) (A : Array K) (e : ℕ) : Array K×ℕ := powerBits n A e.bits

theorem power_value (n : ℕ) (A : Array K) (e : ℕ) :
    (power n A e).1=(Mathproof.Problem18ArrayMatrixPower20260930.power n A e).1 :=
  powerBits_value n A e.bits

def addScalar (n : ℕ) (A : Array K) (a : K) : Array K×ℕ :=
  store n fun i j => (matrix n A i j+(algebraMap K (Matrix (Fin n) (Fin n) K) a) i j,1)

theorem addScalar_value (n : ℕ) (A : Array K) (a : K) :
    (addScalar n A a).1=arrayOf (matrix n A+algebraMap K (Matrix (Fin n) (Fin n) K) a) :=
  store_value _ _

def horner (n : ℕ) (A : Array K) : List K → Array K×ℕ
  | [] => (arrayOf (0 : Matrix (Fin n) (Fin n) K),0)
  | a::as =>
    let r := horner n A as
    let m := multiply n r.1 A
    let s := addScalar n m.1 a
    (s.1,r.2+m.2+s.2)

theorem horner_value (n : ℕ) (A : Array K) (xs : List K) :
    (horner n A xs).1=evalList n A xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [horner,evalList,addScalar_value,multiply_value,matrix_arrayOf,ih]

def evaluate (n : ℕ) (A : Array K) (p : CPolynomial K) : Array K×ℕ :=
  horner n A p.val.toList

theorem evaluate_value (n : ℕ) (A : Array K) (p : CPolynomial K) :
    (evaluate n A p).1=Mathproof.Problem18ArrayPolynomialEval20260930.evaluate n A p :=
  horner_value _ _ _

def inverse (n : ℕ) (A : Array K) : Array K×ℕ :=
  let d := Mathproof.Problem18CountedBirdArithmetic20261001.determinant n A
  let di := d.1⁻¹
  let es := store n fun i j =>
    let m := Mathproof.Problem18CountedBirdArithmetic20261001.determinant n (arrayOf ((matrix n A).updateRow j (Pi.single i 1)))
    (di*m.1,m.2+1)
  (es.1,d.2+1+es.2)

def detBudget (n : ℕ) : ℕ := n*(n*n*(3*n+3))+n+1

end Mathproof.Problem18CountedBoundaryMatrices20261001
end

-- Module 922/1686: Mathproof.Meta.Problem18CountedPolynomialArithmetic20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedPolynomialArithmetic20261001
open CompPoly Polynomial
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Shared dense coefficient results. Canonical trimming performs comparisons, but no field arithmetic. -/
def tabulate (n : ℕ) (f : Fin n → K×ℕ) : CPolynomial K×ℕ :=
  let es := Array.ofFn f
  (CPolynomial.ofArray (es.map Prod.fst),∑i:Fin n,(es[i.val]'(by simpa [es] using i.isLt)).2)

theorem tabulate_coeff (n : ℕ) (f : Fin n → K×ℕ) (i : ℕ) :
    (tabulate n f).1.coeff i=if h:i<n then (f ⟨i,h⟩).1 else 0 := by
  simp only [tabulate,CPolynomial.coeff_ofArray,Array.map_ofFn]
  by_cases h:i<n
  · simp [Array.getD,h]
  · simp [Array.getD,h]

theorem tabulate_value (n : ℕ) (f : Fin n → K×ℕ) (p : CPolynomial K)
    (hd : p.toPoly.natDegree<n) (hf : ∀ i,(f i).1=p.coeff i.val) :
    (tabulate n f).1=p := by
  apply CPolynomial.toPolyLinearEquiv.injective
  ext i
  change (tabulate n f).1.toPoly.coeff i=p.toPoly.coeff i
  rw [← CPolynomial.coeff_toPoly,tabulate_coeff]
  split_ifs with hi
  · exact (hf ⟨i,hi⟩).trans (CPolynomial.coeff_toPoly p i)
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd (Nat.le_of_not_lt hi))).symm

def add (p q : CPolynomial K) : CPolynomial K×ℕ :=
  tabulate (max p.natDegree q.natDegree+1) fun i => (p.coeff i.val+q.coeff i.val,1)

theorem add_value (p q : CPolynomial K) : (add p q).1=p+q := by
  apply tabulate_value
  · simpa only [CPolynomial.toPoly_add,CPolynomial.natDegree_toPoly] using
      Nat.lt_succ_of_le (Polynomial.natDegree_add_le p.toPoly q.toPoly)
  · intro i
    simp only [CPolynomial.coeff_toPoly,CPolynomial.toPoly_add,Polynomial.coeff_add]

def neg (p : CPolynomial K) : CPolynomial K×ℕ :=
  tabulate (p.natDegree+1) fun i => (-p.coeff i.val,1)

theorem neg_value (p : CPolynomial K) : (neg p).1= -p := by
  apply tabulate_value
  · simp [CPolynomial.toPoly_neg,CPolynomial.natDegree_toPoly]
  · intro i
    simp only [CPolynomial.coeff_toPoly,CPolynomial.toPoly_neg,Polynomial.coeff_neg]

def sub (p q : CPolynomial K) : CPolynomial K×ℕ :=
  let nq := neg q
  let a := add p nq.1
  (a.1,nq.2+a.2)

theorem sub_value (p q : CPolynomial K) : (sub p q).1=p-q := by
  simp only [sub,add_value,neg_value,sub_eq_add_neg]

def convolutionEntry (p q : CPolynomial K) (i : ℕ) : K×ℕ :=
  Mathproof.Problem18CountedMatrixProducts20261001.dot
    (fun j:Fin (i+1) => p.coeff j.val) (fun j => q.coeff (i-j.val))

theorem convolutionEntry_value (p q : CPolynomial K) (i : ℕ) :
    (convolutionEntry p q i).1=(p*q).coeff i := by
  rw [convolutionEntry,Mathproof.Problem18CountedMatrixProducts20261001.dot_correct]
  simp only [CPolynomial.coeff_toPoly,CPolynomial.toPoly_mul,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Fin.sum_univ_eq_sum_range (fun j => p.toPoly.coeff j*q.toPoly.coeff (i-j)) (i+1)

def mul (p q : CPolynomial K) : CPolynomial K×ℕ :=
  tabulate (p.natDegree+q.natDegree+1) fun i => convolutionEntry p q i.val

theorem mul_value (p q : CPolynomial K) : (mul p q).1=p*q := by
  apply tabulate_value
  · simpa only [CPolynomial.toPoly_mul,CPolynomial.natDegree_toPoly] using
      Nat.lt_succ_of_le (Polynomial.natDegree_mul_le (p:=p.toPoly) (q:=q.toPoly))
  · intro i
    exact convolutionEntry_value p q i.val

end Mathproof.Problem18CountedPolynomialArithmetic20261001
end

-- Module 924/1686: Mathproof.Meta.Problem18CountedPolynomialLoops20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedPolynomialLoops20261001
open CompPoly Polynomial

open Mathproof.Problem18CountedPolynomialArithmetic20261001
open Mathproof.Problem18CountedPolynomialRemainder20261001
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def remainderBudget (D : ℕ) := D+2+2*(D+1)*(D+1)

def gcdLoop : ℕ  →  CPolynomial K  →  CPolynomial K  →  CPolynomial K×ℕ
  | 0,_,q => (q,0)
  | fuel+1,p,q =>
    if p==0 then (q,0)
    else
      let r := remainder q p
      let g := gcdLoop fuel r.1 p
      (g.1,r.2+g.2)

theorem gcdLoop_value (fuel : ℕ) (p q : CPolynomial K) :
    (gcdLoop fuel p q).1=(Mathproof.Problem18CompPolyProjectedGcd20261001.gcdLoop fuel p q).1 := by
  induction fuel generalizing p q with
  | zero => rfl
  | succ fuel ih =>
    simp only [gcdLoop,Mathproof.Problem18CompPolyProjectedGcd20261001.gcdLoop]
    split_ifs
    · rfl
    · rw [ih,remainder_value]
      unfold Mathproof.Problem18CompPolySolver20260930.remainder
      rw [mul_comm p]

def gcd (p q : CPolynomial K) : CPolynomial K×ℕ := gcdLoop p.val.size p q

theorem gcd_value (p q : CPolynomial K) : (gcd p q).1=(CPolynomial.xgcd p q).1 :=
  (gcdLoop_value _ _ _).trans (Mathproof.Problem18CompPolyProjectedGcd20261001.gcd_eq_xgcd p q)

def modBits (f x : CPolynomial K) : List Bool  →  CPolynomial K×ℕ
  | [] => remainder 1 f
  | b::bs =>
    let r := modBits f x bs
    let m := mul r.1 r.1
    let s := remainder m.1 f
    if b then
      let y := remainder x f
      let z := mul s.1 y.1
      let t := remainder z.1 f
      (t.1,r.2+m.2+s.2+y.2+z.2+t.2)
    else (s.1,r.2+m.2+s.2)

def modularBudget (D : ℕ) : ℕ := 100*(D+2)*(D+2)

def modularPower (f x : CPolynomial K) (e : ℕ) : CPolynomial K×ℕ := modBits f x e.bits

end Mathproof.Problem18CountedPolynomialLoops20261001
end

-- Module 925/1686: Mathproof.Meta.Problem18CountedPolynomialDivision20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedPolynomialDivision20261001
open CompPoly Polynomial
open Mathproof.Problem18CountedPolynomialArithmetic20261001
open Mathproof.Problem18CountedPolynomialRemainder20261001

variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

theorem monomial_value (n : ℕ) (c : K) :
    (CPolynomial.monomial n c).toPoly=Polynomial.monomial n c := by
  change (CPolynomial.Raw.monomial n c).toPoly=Polynomial.monomial n c
  ext i
  rw [CPolynomial.Raw.coeff_toPoly,CPolynomial.Raw.coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]

theorem raw_empty_value : CPolynomial.Raw.toPoly (#[] : CPolynomial.Raw K)=0 := by
  simp [CPolynomial.Raw.toPoly,CPolynomial.Raw.eval₂]

def quotientLoop : ℕ → CPolynomial.Raw K → CPolynomial.Raw K → CPolynomial K×ℕ
  | 0,_,_ => (0,0)
  | fuel+1,p,q =>
    if p.size<q.size then (0,0)
    else
      let s := scaledShift p q p.leadingCoeff (p.size-q.size)
      let r := quotientLoop fuel s.1 q
      let a := add r.1 (CPolynomial.monomial (p.size-q.size) p.leadingCoeff)
      (a.1,s.2+r.2+a.2)

theorem quotientLoop_value (fuel : ℕ) (p q : CPolynomial.Raw K) :
    (quotientLoop fuel p q).1.toPoly=(CPolynomial.Raw.divModByMonicAux.go fuel p q).1.toPoly := by
  induction fuel generalizing p with
  | zero => simp [quotientLoop,CPolynomial.Raw.divModByMonicAux.go,CPolynomial.toPoly_zero,CPolynomial.Raw.toPoly_zero,raw_empty_value]
  | succ fuel ih =>
    simp only [quotientLoop,CPolynomial.Raw.divModByMonicAux.go]
    split_ifs with h
    · simp [CPolynomial.toPoly_zero,CPolynomial.Raw.toPoly_zero,raw_empty_value]
    · rw [add_value,CPolynomial.toPoly_add,ih,scaledShift_value,
        CPolynomial.Raw.subScaledShift_eq_sub_C_mul_X_pow _ _ _ _ (by omega)]
      rw [CPolynomial.Raw.toPoly_add,CPolynomial.Raw.toPoly_mul,CPolynomial.Raw.toPoly_C,
        CPolynomial.Raw.toPoly_pow,CPolynomial.Raw.toPoly_X,monomial_value]
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      rfl

def monicQuotient (p q : CPolynomial K) : CPolynomial K×ℕ := quotientLoop p.val.size p.val q.val

theorem monicQuotient_value (p q : CPolynomial K) :
    (monicQuotient p q).1=CPolynomial.divByMonic p q := by
  apply CPolynomial.toPolyLinearEquiv.injective
  change (monicQuotient p q).1.toPoly=(CPolynomial.divByMonic p q).toPoly
  exact quotientLoop_value p.val.size p.val q.val

def divide (p q : CPolynomial K) : CPolynomial K×ℕ :=
  if q==0 then (0,0)
  else
    let a := q.leadingCoeff⁻¹
    let s := scale a q
    let r := monicQuotient p s.1
    let t := scale a r.1
    (t.1,1+s.2+r.2+t.2)

theorem divide_value (p q : CPolynomial K) : (divide p q).1=CPolynomial.div p q := by
  apply CPolynomial.toPolyLinearEquiv.injective
  change (divide p q).1.toPoly=(CPolynomial.div p q).toPoly
  rw [CPolynomial.div_toPoly_eq_div]
  unfold divide
  split_ifs with hq
  · have hz:q=0 := by simpa only [beq_iff_eq] using hq
    simp [hz,CPolynomial.toPoly_zero]
  · have hn:q≠0 := by simpa only [beq_iff_eq] using hq
    rw [scale_value,monicQuotient_value,scale_value,CPolynomial.toPoly_smul,
      CPolynomial.divByMonic_toPoly_eq_divByMonic _ _ (CPolynomial.leadingCoeff_inv_smul_monic q hn),
      CPolynomial.toPoly_smul,CPolynomial.leadingCoeff_toPoly,Polynomial.div_def]
    simp only [Polynomial.smul_eq_C_mul,mul_comm q.toPoly]

end Mathproof.Problem18CountedPolynomialDivision20261001
end

-- Module 926/1686: Mathproof.Meta.Problem18CountedCyclicSweep20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedCyclicSweep20261001
open CompPoly Polynomial Matrix
open scoped BigOperators
open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open Problem18ArrayBirdCharpoly20260930 Problem18ArrayPolynomialEval20260930
variable {K : Type*} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Every dot-product output and counter is materialized once. -/
def matvec {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) : Vector K n×ℕ :=
  let es:=Vector.ofFn (fun i=>Problem18CountedMatrixProducts20261001.dot (A i) z)
  (Vector.ofFn (fun i=>es[i.val].1),∑i:Fin n,es[i.val].2)

theorem matvec_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) :
    (matvec A z).1=Vector.ofFn (A.mulVec z) := by
  ext i hi
  simp only [matvec,Vector.getElem_ofFn,Problem18CountedMatrixProducts20261001.dot_correct,
    Matrix.mulVec,dotProduct,Fin.eta]

def orbit {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) (i:ℕ) : Vector K n×ℕ :=
  let r:=Problem18CountedBoundaryMatrices20261001.power n (arrayOf A) i
  let v:=matvec (matrix n r.1) z
  (v.1,r.2+v.2)

theorem orbit_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) (i:ℕ) :
    (orbit A z i).1=Vector.ofFn (Problem18VectorAnnihilator20261001.orbit A.toLin' z i) := by
  simp only [orbit,matvec_value,Problem18CountedBoundaryMatrices20261001.power_value,
    Problem18ArrayMatrixPower20260930.power_correct,matrix_arrayOf,
    Problem18VectorAnnihilator20261001.orbit,←Matrix.toLin'_pow]
  rfl

def family {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) (d:ℕ) :
    Vector (Vector K n×ℕ) (d+1) := Vector.ofFn (fun i=>orbit A z i.val)

def test {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) (d:ℕ) : Bool×ℕ :=
  let es:=family A z d
  let r:=spanCheck ((List.finRange d).map (fun j=>es[j.val].1)) es[d].1
  (r.1,(∑j:Fin (d+1),es[j.val].2)+r.2)

theorem test_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) (d:ℕ) :
    (test A z d).1=Problem18VectorAnnihilator20261001.dependence A.toLin' z d := by
  simp only [test,family,Vector.getElem_ofFn,orbit_value,
    Problem18VectorAnnihilator20261001.dependence]

def testBudget (n d:ℕ) : ℕ :=
  (d+1)*(d.size*(4*n*n*n)+2*n*n)+d*n+(2*n+1)*d^2+n

/-- An actual short-circuiting search, accumulating the cost of every executed query. -/
def scan {α:Type*} (f:α→Bool×ℕ) : List α→Option α×ℕ
  | []=>(none,0)
  | a::as=>let h:=f a
           if h.1 then (some a,h.2)
           else let r:=scan f as; (r.1,h.2+r.2)

theorem scan_value {α:Type*} (f:α→Bool×ℕ) (xs:List α) :
    (scan f xs).1=xs.find? (fun a=>(f a).1) := by
  induction xs with
  | nil=>rfl
  | cons a as ih=>simp only [scan,List.find?_cons]; split_ifs <;> simp_all

def firstDegree {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) : Fin (n+1)×ℕ :=
  let r:=scan (fun j:Fin (n+1)=>test A z j.val) (List.ofFn id)
  (r.1.getD (Fin.last n),r.2)

theorem firstDegree_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) :
    (firstDegree A z).1=Problem18VectorAnnihilator20261001.firstDegree A.toLin' z := by
  simp only [firstDegree,scan_value,test_value,Problem18VectorAnnihilator20261001.firstDegree] <;> rfl

/-- Gaussian coordinates with the executed reduction and negations shared with the output. -/
def coordinatesCounted {n m:ℕ} (v:Fin m→Fin n→K) (x:Fin n→K) : Vector K m×ℕ :=
  let r:=reduceArray (List.finRange n) (Fin.castAdd m) (rows v) (query x)
  (Vector.ofFn (fun j=> -read r.1 (j.natAdd n)),r.2+m)

theorem coordinatesCounted_value {n m:ℕ} (v:Fin m→Fin n→K) (x:Fin n→K) :
    (coordinatesCounted v x).1=coordinates v x := rfl

/-- Literal dense coefficients, with no polynomial coefficient search. -/
def coefficientPolynomial {d:ℕ} (c:Fin d→K) : CPolynomial K :=
  (Problem18CountedPolynomialArithmetic20261001.tabulate d (fun j=>(c j,0))).1

theorem coefficientPolynomial_toPoly {d:ℕ} (c:Fin d→K) :
    (coefficientPolynomial c).toPoly=∑j:Fin d,C (c j)*X^j.val := by
  ext i
  rw [←CPolynomial.coeff_toPoly,coefficientPolynomial,
    Problem18CountedPolynomialArithmetic20261001.tabulate_coeff,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi:i < d
  · rw [dif_pos hi]
    symm
    rw [Finset.sum_eq_single (⟨i,hi⟩:Fin d)]
    · simp
    · intro j hj hji
      have hne:i≠j.val:=by intro he; apply hji; exact Fin.ext he.symm
      simp [hne]
    · simp
  · rw [dif_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne:i≠j.val:=by intro he; subst i; exact hi j.isLt
    simp [hne]

def annihilator {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) : CPolynomial K×ℕ :=
  let d:=firstDegree A z
  let es:=family A z d.1.val
  let c:=coordinatesCounted (fun j:Fin d.1.val=>read es[j.val].1) (read es[d.1.val].1)
  let p:=Problem18CountedPolynomialArithmetic20261001.sub
    (CPolynomial.monomial d.1.val 1) (coefficientPolynomial (read c.1))
  (p.1,d.2+(∑j:Fin (d.1.val+1),es[j.val].2)+c.2+p.2)

theorem annihilator_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K) :
    (annihilator A z).1.toPoly=Problem18VectorAnnihilator20261001.vectorAnnihilator A.toLin' z := by
  let output (d:ℕ) : CPolynomial K :=
    (Problem18CountedPolynomialArithmetic20261001.sub (CPolynomial.monomial d 1)
      (coefficientPolynomial (read (coordinatesCounted
        (fun j:Fin d=>read (family A z d)[j.val].1) (read (family A z d)[d].1)).1))).1
  have hout (d:ℕ) : (output d).toPoly=Problem18VectorAnnihilator20261001.relation A.toLin' z d := by
    simp only [output,Problem18CountedPolynomialArithmetic20261001.sub_value,
      CPolynomial.toPoly_sub,Problem18CountedPolynomialDivision20261001.monomial_value,
      coefficientPolynomial_toPoly,coordinatesCounted_value,family,Vector.getElem_ofFn,
      orbit_value,read_ofFn,Problem18VectorAnnihilator20261001.relation,
      Problem18VectorAnnihilator20261001.coefficients,← C_mul_X_pow_eq_monomial,map_one,one_mul]
  change (output (firstDegree A z).1.val).toPoly=_
  rw [hout,firstDegree_value]
  rfl

/-- Euclid's actual remainder loop followed by one inverse and coefficient scaling. -/
def monicGcd (p q:CPolynomial K) : CPolynomial K×ℕ :=
  let g:=Problem18CountedPolynomialLoops20261001.gcd p q
  let r:=Problem18CountedPolynomialRemainder20261001.scale g.1.leadingCoeff⁻¹ g.1
  (r.1,g.2+1+r.2)

theorem monicGcd_value (p q:CPolynomial K) :
    (monicGcd p q).1.toPoly=Problem18DeterministicCyclicSweep20261001.monicGcd p.toPoly q.toPoly := by
  simp only [monicGcd,Problem18CountedPolynomialRemainder20261001.scale_value,
    Problem18CountedPolynomialLoops20261001.gcd_value,CPolynomial.toPoly_smul,
    CPolynomial.leadingCoeff_toPoly,CPolynomial.xgcd_toPoly_eq_gcd,
    Problem18DeterministicCyclicSweep20261001.monicGcd]
  set G:=EuclideanDomain.gcd p.toPoly q.toPoly
  by_cases h:G=0
  · simp [h]
  · rw [Polynomial.smul_eq_C_mul,normalize_apply,Polynomial.coe_normUnit_of_ne_zero h,mul_comm]

def action {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (p:CPolynomial K) (z:Fin n→K) : Vector K n×ℕ :=
  let t:=Problem18CountedBoundaryMatrices20261001.evaluate n (arrayOf A) p
  let r:=matvec (matrix n t.1) z
  (r.1,t.2+r.2)

theorem action_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (p:CPolynomial K) (z:Fin n→K) :
    (action A p z).1=Vector.ofFn ((aeval A.toLin' p.toPoly) z) := by
  simp only [action,matvec_value,Problem18CountedBoundaryMatrices20261001.evaluate_value,
    Problem18ArrayPolynomialEval20260930.evaluate_correct,matrix_arrayOf]
  congr 1
  exact congrArg (fun f:Module.End K (Fin n→K)=>f z)
    (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv' A p.toPoly).symm

/-- The represented state is one materialized vector and one dense polynomial. -/
def update {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K)
    (s:Vector K n×CPolynomial K) : (Vector K n×CPolynomial K)×ℕ :=
  let g:=annihilator A z
  let d:=monicGcd s.2 g.1
  let h:=Problem18CountedPolynomialDivision20261001.divide g.1 d.1
  let f:=Problem18CountedPolynomialArithmetic20261001.mul s.2 h.1
  let w:=action A s.2 z
  let v:=Vector.ofFn (fun i=>s.1[i.val]+w.1[i.val])
  ((v,f.1),g.2+d.2+h.2+f.2+w.2+n)

theorem update_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (z:Fin n→K)
    (s:Vector K n×CPolynomial K) :
    (read (update A z s).1.1,(update A z s).1.2.toPoly)=
      Problem18DeterministicCyclicSweep20261001.update A.toLin' z (read s.1,s.2.toPoly) := by
  simp only [update,action_value,Problem18CountedPolynomialArithmetic20261001.mul_value,
    CPolynomial.toPoly_mul,Problem18CountedPolynomialDivision20261001.divide_value,
    CPolynomial.div_toPoly_eq_div,monicGcd_value,annihilator_value,
    Problem18DeterministicCyclicSweep20261001.update,
    Problem18DeterministicCyclicSweep20261001.newFactor,read_ofFn,Vector.getElem_ofFn]
  rfl

def sweep {n:ℕ} (A:Matrix (Fin n) (Fin n) K) : ℕ→(Vector K n×CPolynomial K)×ℕ
  | 0=>((Vector.replicate n 0,1),0)
  | i+1=>let s:=sweep A i
         if hi:i < n then
           let r:=update A (Pi.single ⟨i,hi⟩ 1) s.1
           (r.1,s.2+r.2)
         else s

theorem sweep_value {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (i:ℕ) :
    (read (sweep A i).1.1,(sweep A i).1.2.toPoly)=
      Problem18DeterministicCyclicSweep20261001.sweep A.toLin' i := by
  induction i with
  | zero=>
    simp only [sweep,Problem18DeterministicCyclicSweep20261001.sweep,CPolynomial.toPoly_one,Prod.mk.injEq,and_true]
    funext j
    change (Vector.replicate n (0:K))[j.val]=0
    simp
  | succ i ih=>
    simp only [sweep,Problem18DeterministicCyclicSweep20261001.sweep]
    split_ifs
    · rw [update_value,ih]
    · exact ih

def cyclicVector {n:ℕ} (A:Matrix (Fin n) (Fin n) K) : Vector K n×ℕ :=
  let s:=sweep A n
  (s.1.1,s.2)

theorem cyclicVector_correct {n:ℕ} (A:Matrix (Fin n) (Fin n) K) (hs:Squarefree A.charpoly) :
    Problem18CyclicPrimaryVectors20260930.PolynomiallyCyclic A.toLin' (read (cyclicVector A).1) := by
  have hv:=congrArg Prod.fst (sweep_value A n)
  change read (cyclicVector A).1=Problem18DeterministicCyclicSweep20261001.cyclicVector A.toLin' at hv
  rw [hv]
  apply Problem18DeterministicCyclicSweep20261001.cyclicVector_correct
  simpa only [Matrix.charpoly_toLin'] using hs

end Mathproof.Problem18CountedCyclicSweep20261001
end

-- Module 927/1686: Mathproof.Meta.Problem18IMPBoundaryProductLayout20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18IMPBoundaryProductLayout20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductExecution20261001
open Problem18IMPMatrixProductInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Consecutive regions used by a Krylov step: modulus, square matrix,
current vector, next vector, then three scratch field elements. Gaps are allowed. -/
structure Packed (B n : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  rows_eq : σ.vars rows=n
  inner_eq : σ.vars count=n
  cols_eq : σ.vars columns=1
  n_word : n<B
  exponent : σ.vars canonical.exp<B
  modulus_before : σ.vars canonical.modBase+F.e≤σ.vars canonical.aBase
  matrix_before : σ.vars canonical.aBase+F.e*(n*n)≤σ.vars canonical.bBase
  vector_before : σ.vars canonical.bBase+F.e*n≤σ.vars canonical.outBase
  output_before : σ.vars canonical.outBase+F.e*n≤σ.vars workBase
  work_fit : σ.vars workBase+3*F.e≤(σ.arrs canonical.mem).length

theorem row_entry_bound {n i j : Nat} (hi : i<n) (hj : j<n) : i*n+j+1≤n*n := by
  have hh:=Nat.mul_le_mul_right n (show i+1≤n by omega)
  nlinarith

theorem scaled_entry_bound (a e n i j : Nat) (hi : i<n) (hj : j<n) :
    a+e*(i*n+j)+e≤a+e*(n*n) := by
  have h:=Nat.mul_le_mul_left e (row_entry_bound hi hj)
  nlinarith

theorem valid_initialized {B n : Nat} {σ : Env} (h : Packed F B n σ) :
    ValidMemory F B (initialized F σ) := by
  unfold initialized
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact h.valid | decide

theorem valid_prepared {B n : Nat} {σ : Env} (h : Packed F B n σ) (t : Nat) :
    ValidMemory F B (prepared F ((initialized F σ).setVar outputIndex t) t) := by
  unfold prepared
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact valid_initialized F h | exact h.valid | decide

/-- Direct numeric allocation checks imply every low-level product precondition.
There is no assumed field operation or execution certificate among the premises. -/
theorem packed_loopInput {B n : Nat} {σ : Env} (h : Packed F B n σ) :
    LoopInput F B (initialized F σ) := by
  have he:=F.degree_pos
  have hmem:=h.valid.memory_word
  have hm:=h.modulus_before
  have ha:=h.matrix_before
  have hb:=h.vector_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hn:=h.n_word
  have hdeg:=h.valid.degree
  have hrows:=h.rows_eq
  have hinner:=h.inner_eq
  have hcols:=h.cols_eq
  have hex:=h.exponent
  have h1 : 1<B := by have hh:=h.valid.arithmetic_word; have hp:=F.prime.two_le; nlinarith
  have work_bounds (i : Nat) (hi : i≤2) :
      σ.vars workBase+i*F.e+F.e≤(σ.arrs canonical.mem).length := by nlinarith
  have mat_bounds (i j : Nat) (hi : i<n) (hj : j<n) :
      σ.vars canonical.aBase+F.e*(i*n+j)+F.e≤σ.vars canonical.bBase :=
    (scaled_entry_bound _ _ _ _ _ hi hj).trans ha
  have vec_bounds (i : Nat) (hi : i<n) :
      σ.vars canonical.bBase+F.e*i+F.e≤σ.vars canonical.outBase := by
    have hh:=Nat.mul_le_mul_left F.e (show i+1≤n by omega)
    nlinarith
  have out_bounds (i : Nat) (hi : i<n) :
      σ.vars canonical.outBase+F.e*i+F.e≤σ.vars workBase := by
    have hh:=Nat.mul_le_mul_left F.e (show i+1≤n by omega)
    nlinarith
  simp only [canonical,workBase,rows,count,columns] at hmem hm ha hb ho hw hdeg hrows hinner hcols hex work_bounds mat_bounds vec_bounds out_bounds
  refine ⟨valid_initialized F h,?_,?_,?_,?_,?_⟩
  · simp [initialized,outputIndex]
  · simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using hn
  · intro t ht
    have ht' : t<n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hmt : σ.vars "P18.aBase"+F.e*(t*n)<B := by
      have ht0:=mat_bounds t 0 ht' (by omega)
      nlinarith
    have hbt : σ.vars "P18.bBase"<B := by omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Problem18IMPMatrixDot20261001.validMemory_setVar F (valid_initialized F h)
      all_goals decide
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · refine ⟨valid_prepared F h t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=mat_bounds t i ht' hi'
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i hi'
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=mat_bounds t i ht' hi'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i hi'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · have hot:=out_bounds t ht'; (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · intro x hx
      have hot:=out_bounds t ht'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t<n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hk' : k<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds t k ht' hk'
    have hvi:=vec_bounds k hk'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t<n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hk' : k<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds t k ht' hk'
    have hvi:=vec_bounds k hk'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl
    all_goals constructor
    all_goals first
    | (intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega)))
    | (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))

/-- A concrete one-step Krylov update, including its actual polynomial work
and exact frame on every earlier orbit-table cell. -/
theorem packed_mulVec_run {B n : Nat} {σ : Env} (h : Packed F B n σ) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (cost F.e n n 1) ∧
      ValidMemory F B τ ∧
      (∀i:Fin n,Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) n 1 i 0=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) n n).mulVec
          (fun j=>Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n 1 j 0) i) ∧
      (∀j<(σ.arrs canonical.mem).length,j<σ.vars canonical.outBase →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) := by
  have he:=F.degree_pos
  have hm:=h.valid.memory_word
  have ha:=h.matrix_before
  have hb:=h.vector_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hA : σ.vars canonical.aBase<B := by nlinarith
  have hB : σ.vars canonical.bBase<B := by nlinarith
  have hO : σ.vars canonical.outBase<B := by nlinarith
  have hW : σ.vars workBase+2*F.e<B := by nlinarith
  have hrows : σ.vars rows<B := by rw [h.rows_eq]; exact h.n_word
  have hcols : σ.vars columns<B := by rw [h.cols_eq]; nlinarith
  have htotal : σ.vars rows*σ.vars columns<B := by simpa [h.rows_eq,h.cols_eq] using h.n_word
  have hi:=packed_loopInput F h
  obtain ⟨τ,hr,hτ,_,_,_,hv⟩:=Problem18IMPMatrixProduct20261001.routine_run F
    h.valid.degree hA hB hO hW hrows hcols htotal hi
  refine ⟨τ,?_,hτ,?_,?_,(run_frame hr).1⟩
  · simpa [h.rows_eq,h.inner_eq,h.cols_eq] using hr
  · intro i
    rw [h.rows_eq,h.inner_eq,h.cols_eq] at hv
    have hh:=congrFun (congrFun hv i) (0:Fin 1)
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct] using hh
  · intro j hj hjout
    exact Problem18IMPMatrixProductFrame20261001.routine_memory_frame F
      h.valid.degree hA hB hO hW hrows hcols htotal hi hr j hj (Or.inl hjout)
      (Or.inl (by omega))

end Mathproof.Problem18IMPBoundaryProductLayout20261001
end

-- Module 928/1686: Mathproof.Meta.Problem18IMPBoundaryKrylov20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryKrylov20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPBoundaryProductLayout20261001

/-- All control registers are outside matrix/field scratch namespaces. -/
def sizeReg : String := "P18.boundary.krylov.n"
def indexReg : String := "P18.boundary.krylov.i"
def limitReg : String := "P18.boundary.krylov.steps"
def matrixReg : String := "P18.boundary.krylov.matrix"
def tableReg : String := "P18.boundary.krylov.table"

def vectorExpr (succ : Bool) : Expr :=
  .add (.var tableReg) (.mul (.var canonical.e)
    (.mul (if succ then .add (.var indexReg) (.lit 1) else .var indexReg) (.var sizeReg)))

def body : Com := .seq
  (call canonical (.var matrixReg) (vectorExpr false) (vectorExpr true)
    Problem18IMPMatrixProductLoop20261001.routine)
  (.assign indexReg (.add (.var indexReg) (.lit 1)))

def routine : Com := .seq (.assign rows (.var sizeReg))
  (.seq (.assign Problem18IMPMatrixDot20261001.count (.var sizeReg))
    (.seq (.assign columns (.lit 1))
      (.seq (.assign indexReg (.lit 0))
        (.while (.lt (.var indexReg) (.var limitReg)) body))))

def stepCost (e n : Nat) : Nat := cost e n n 1+40

def loopCost (e n d : Nat) : Nat := (stepCost e n+4)*d+20

variable {K : Type} [Field K] (F : FieldPresentation K)

def vectorBase (σ : Env) (i : Nat) : Nat :=
  σ.vars tableReg+F.e*(i*σ.vars sizeReg)

def value (σ : Env) (base : Nat) (n i j : Nat) : K :=
  decode F (slice F σ canonical (base+F.e*(j*n+i)))

@[simp] theorem matrix_setVar (σ : Env) (x : String) (v base m n : Nat) :
    Problem18IMPMatrixMemory20261001.matrix F (σ.setVar x v) base m n=
      Problem18IMPMatrixMemory20261001.matrix F σ base m n := rfl

@[simp] theorem slice_setVar (σ : Env) (r : FieldNames) (x : String) (v base : Nat) :
    slice F (σ.setVar x v) r base=slice F σ r base := rfl

/-- The supplied first row is the candidate z. Every later row is computed.
The number of orbit steps is at most n; storage is quadratic in n. -/
structure Input (B : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  n_word : σ.vars sizeReg<B
  limit_le : σ.vars limitReg≤σ.vars sizeReg
  exponent : σ.vars canonical.exp<B
  matrix_after_modulus : σ.vars canonical.modBase+F.e≤σ.vars matrixReg
  table_after_matrix : σ.vars matrixReg+F.e*(σ.vars sizeReg*σ.vars sizeReg)≤σ.vars tableReg
  work_after_table : σ.vars tableReg+F.e*((σ.vars limitReg+1)*σ.vars sizeReg)≤σ.vars workBase
  work_fit : σ.vars workBase+3*F.e≤(σ.arrs canonical.mem).length

def configured (σ : Env) : Env :=
  (((σ.setVar rows (σ.vars sizeReg)).setVar Problem18IMPMatrixDot20261001.count
    (σ.vars sizeReg)).setVar columns 1).setVar indexReg 0

/-- Logical invariant for the literal finite loop; no implementation is a field.
Its orbit values use the original square matrix and original first vector. -/
structure Invariant (B : Nat) (σ τ : Env) : Prop where
  valid : ValidMemory F B τ
  controls : ∀x∈[sizeReg,limitReg,matrixReg,tableReg,workBase,canonical.modBase,canonical.exp],
    τ.vars x=σ.vars x
  rows_eq : τ.vars rows=σ.vars sizeReg
  inner_eq : τ.vars Problem18IMPMatrixDot20261001.count=σ.vars sizeReg
  cols_eq : τ.vars columns=1
  index_le : τ.vars indexReg≤σ.vars limitReg
  lengths : ∀a,(τ.arrs a).length=(σ.arrs a).length
  memory_prefix : ∀j<σ.vars tableReg+F.e*σ.vars sizeReg,
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0
  orbits : ∀j≤τ.vars indexReg,∀i:Fin (σ.vars sizeReg),
    value F τ (σ.vars tableReg) (σ.vars sizeReg) i.val j=
      ((Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars matrixReg)
        (σ.vars sizeReg) (σ.vars sizeReg))^j).mulVec
        (fun k=>value F σ (σ.vars tableReg) (σ.vars sizeReg) k.val 0) i
  input_tape : τ.inp=σ.inp
  output_tape : τ.out=σ.out

theorem configured_invariant {B : Nat} {σ : Env} (h : Input F B σ) :
    Invariant F B σ (configured σ) := by
  have hv : ValidMemory F B (configured σ) := by
    unfold configured
    repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
    all_goals first | exact h.valid | decide
  refine ⟨hv,?_,?_,?_,?_,?_,fun _=>rfl,fun _ _=>rfl,?_,rfl,rfl⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [configured,sizeReg,limitReg,matrixReg,tableReg,workBase,canonical,
        indexReg,rows,columns,Problem18IMPMatrixDot20261001.count]
  · simp [configured,indexReg,columns,Problem18IMPMatrixDot20261001.count,rows]
  · simp [configured,indexReg,columns,Problem18IMPMatrixDot20261001.count]
  · simp [configured,indexReg,columns]
  · simp [configured,indexReg]
  · intro j hj i
    have hj0 : j=0 := by simpa [configured,indexReg] using hj
    subst j
    simp [value,configured,pow_zero,Matrix.one_mulVec]

def stepState (σ : Env) : Env := arguments canonical σ (σ.vars matrixReg)
  (vectorBase F σ (σ.vars indexReg)) (vectorBase F σ (σ.vars indexReg+1))

/-- The full low-level memory layout is proved from the immutable packed table
and the current bounded loop index, before calling the actual product code. -/
theorem step_packed {B : Nat} {σ : Env} (h : Input F B σ)
    (hr : σ.vars rows=σ.vars sizeReg)
    (hn : σ.vars Problem18IMPMatrixDot20261001.count=σ.vars sizeReg)
    (hc : σ.vars columns=1) (hi : σ.vars indexReg<σ.vars limitReg) :
    Packed F B (σ.vars sizeReg) (stepState F σ) := by
  have hp : σ.vars indexReg+2≤σ.vars limitReg+1 := by omega
  have hmul := Nat.mul_le_mul_left F.e (Nat.mul_le_mul_right (σ.vars sizeReg) hp)
  have hmat:=h.table_after_matrix
  have hwork:=h.work_after_table
  have haddr : σ.vars tableReg+F.e*((σ.vars indexReg+1)*σ.vars sizeReg)+F.e*σ.vars sizeReg≤σ.vars workBase := by nlinarith
  refine ⟨validMemory_arguments h.valid _ _ _,?_,?_,?_,h.n_word,?_,?_,?_,?_,?_,h.work_fit⟩
  · simpa [stepState,arguments,canonical,rows] using hr
  · simpa [stepState,arguments,canonical,Problem18IMPMatrixDot20261001.count] using hn
  · simpa [stepState,arguments,canonical,columns] using hc
  · simpa [stepState,arguments,canonical] using h.exponent
  · simpa [stepState,arguments,canonical,matrixReg] using h.matrix_after_modulus
  · simp [stepState,arguments,canonical,vectorBase]
    exact hmat.trans (Nat.le_add_right _ _)
  · simp [stepState,arguments,canonical,vectorBase]
    nlinarith
  · simpa [stepState,arguments,canonical,vectorBase,workBase] using haddr

theorem vectorExpr_eval {B : Nat} {σ : Env} (h : Input F B σ)
    (hi : σ.vars indexReg<σ.vars limitReg) (succ : Bool) :
    (vectorExpr succ).evalB B σ=some (vectorBase F σ (σ.vars indexReg+succ.toNat)) := by
  have he:=F.degree_pos
  have hmem:=h.valid.memory_word
  have hw:=h.work_fit
  have htable:=h.work_after_table
  have hn:=h.n_word
  have hd:=h.limit_le
  have hE:=h.valid.degree_word
  have hidx : σ.vars indexReg<B := by omega
  have hnext : σ.vars indexReg+1<B := by omega
  have hb : σ.vars tableReg<B := by omega
  have hmul := Nat.mul_le_mul_left F.e
    (Nat.mul_le_mul_right (σ.vars sizeReg) (show σ.vars indexReg+1≤σ.vars limitReg+1 by omega))
  have hmax : σ.vars tableReg+F.e*((σ.vars indexReg+1)*σ.vars sizeReg)<B := by nlinarith
  have hlow : σ.vars tableReg+F.e*(σ.vars indexReg*σ.vars sizeReg)<B := by nlinarith
  cases succ
  all_goals
    simp only [vectorExpr,Bool.false_eq_true,ite_false,ite_true,
      Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    simp only [vectorBase,evalB_bin_iff,evalB_var_iff,evalB_lit_iff,Bop.apply,h.valid.degree]
    refine ⟨_,_,⟨rfl,hb⟩,?_,rfl,?_⟩
    · refine ⟨_,_,⟨rfl,hE⟩,?_,rfl,?_⟩
      · first
        | exact ⟨_,_,⟨rfl,hidx⟩,⟨rfl,hn⟩,rfl,by nlinarith⟩
        | exact ⟨_,_,⟨_,_,⟨rfl,hidx⟩,⟨rfl,by omega⟩,rfl,hnext⟩,⟨rfl,hn⟩,rfl,by nlinarith⟩
      · nlinarith
    · first | exact hlow | exact hmax

/-- The body calls the real product routine once and advances the actual loop
register; earlier orbit rows and all unrelated control registers are retained. -/
theorem step_run {B : Nat} {σ : Env} (h : Input F B σ)
    (hr : σ.vars rows=σ.vars sizeReg)
    (hn : σ.vars Problem18IMPMatrixDot20261001.count=σ.vars sizeReg)
    (hc : σ.vars columns=1) (hi : σ.vars indexReg<σ.vars limitReg) :
    ∃τ,Run B body σ τ (stepCost F.e (σ.vars sizeReg)) ∧
      ValidMemory F B τ ∧ τ.vars indexReg=σ.vars indexReg+1 ∧
      (∀i:Fin (σ.vars sizeReg),value F τ (σ.vars tableReg) (σ.vars sizeReg) i.val (σ.vars indexReg+1)=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars matrixReg)
          (σ.vars sizeReg) (σ.vars sizeReg)).mulVec
          (fun j=>value F σ (σ.vars tableReg) (σ.vars sizeReg) j.val (σ.vars indexReg)) i) ∧
      (∀j<vectorBase F σ (σ.vars indexReg+1),
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x∉scalarWrites body → τ.vars x=σ.vars x) := by
  have hp:=step_packed F h hr hn hc hi
  obtain ⟨ρ,hρ,hvalid,hvalue,hprefix,hvars⟩:=packed_mulVec_run F hp
  have he:=F.degree_pos
  have hmem:=h.valid.memory_word
  have hm:=h.table_after_matrix
  have hw:=h.work_fit
  have ht:=h.work_after_table
  have hmat : σ.vars matrixReg<B := by omega
  have ea : (Expr.var matrixReg).evalB B σ=some (σ.vars matrixReg) := evalB_var hmat
  have eb : (vectorExpr false).evalB B (σ.setVar canonical.aBase (σ.vars matrixReg))=
      some (vectorBase F σ (σ.vars indexReg)) := by
    simpa [vectorExpr,Expr.evalB,canonical,matrixReg,tableReg,sizeReg,indexReg] using vectorExpr_eval F h hi false
  have eo : (vectorExpr true).evalB B
      ((σ.setVar canonical.aBase (σ.vars matrixReg)).setVar canonical.bBase
        (vectorBase F σ (σ.vars indexReg)))=some (vectorBase F σ (σ.vars indexReg+1)) := by
    simpa [vectorExpr,Expr.evalB,canonical,matrixReg,tableReg,sizeReg,indexReg] using vectorExpr_eval F h hi true
  have hcall:=call_run canonical (.var matrixReg) (vectorExpr false) (vectorExpr true)
    Problem18IMPMatrixProductLoop20261001.routine ea eb eo hρ
  have hidx : ρ.vars indexReg=σ.vars indexReg := by
    have hh:=hvars indexReg (by decide)
    simpa [stepState,arguments,canonical,indexReg] using hh
  have hnB:=h.n_word
  have hd:=h.limit_le
  have hnext : σ.vars indexReg+1<B := by omega
  have einc : (Expr.add (.var indexReg) (.lit 1)).evalB B ρ=some (σ.vars indexReg+1) := by
    simp only [evalB_bin_iff,evalB_var_iff,evalB_lit_iff,Bop.apply]
    exact ⟨_,_,⟨hidx.symm,by omega⟩,⟨rfl,by omega⟩,rfl,hnext⟩
  have hall:=hcall.seq (Run.assign (x:=indexReg) einc)
  refine ⟨ρ.setVar indexReg (σ.vars indexReg+1),?_,?_,by simp,?_,?_,(run_frame hall).1⟩
  · exact hall.mono (by simp [stepCost,Expr.size,vectorExpr]; omega)
  · exact Problem18IMPMatrixDot20261001.validMemory_setVar F hvalid indexReg _ (by decide) (by decide) (by decide)
  · intro i
    have hh:=hvalue i
    simpa [value,Problem18IMPMatrixMemory20261001.matrix,Problem18IMPMatrixMemory20261001.address,
      stepState,arguments,canonical,vectorBase,Nat.mul_add,Nat.add_mul,Nat.add_assoc,
      matrix_setVar,slice_setVar] using hh
  · intro j hj
    have hb : j<(σ.arrs canonical.mem).length := by
      have hm' := Nat.mul_le_mul_left F.e
        (Nat.mul_le_mul_right (σ.vars sizeReg) (show σ.vars indexReg+1≤σ.vars limitReg+1 by omega))
      unfold vectorBase at hj
      nlinarith
    simpa [stepState,arguments,canonical] using hprefix j hb (by simpa [stepState,arguments,canonical] using hj)

theorem value_prefix {σ τ : Env} {cut base n i j : Nat}
    (h : ∀k<cut,(τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0)
    (hb : base+F.e*(j*n+i)+F.e≤ cut) : value F τ base n i j=value F σ base n i j := by
  unfold value
  apply congrArg (decode F)
  funext k
  exact h _ (by have hk:=k.isLt; omega)

def controls : List String :=
  [sizeReg,limitReg,matrixReg,tableReg,workBase,canonical.modBase,canonical.exp]

theorem controls_safe : ∀x∈controls,x∉scalarWrites body := by decide

theorem input_transport {B : Nat} {σ τ : Env} (h : Input F B σ) (hI : Invariant F B σ τ) :
    Input F B τ := by
  have he := hI.controls
  refine ⟨hI.valid,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [he sizeReg (by simp)] using h.n_word
  · simpa only [he limitReg (by simp),he sizeReg (by simp)] using h.limit_le
  · simpa only [he canonical.exp (by simp)] using h.exponent
  · simpa only [he canonical.modBase (by simp),he matrixReg (by simp)] using h.matrix_after_modulus
  · simpa only [he matrixReg (by simp),he tableReg (by simp),he sizeReg (by simp)] using h.table_after_matrix
  · simpa only [he tableReg (by simp),he limitReg (by simp),he sizeReg (by simp),he workBase (by simp)] using h.work_after_table
  · simpa only [he workBase (by simp),hI.lengths canonical.mem] using h.work_fit

theorem matrix_preserved {B : Nat} {σ τ : Env} (h : Input F B σ) (hI : Invariant F B σ τ) :
    Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars matrixReg) (σ.vars sizeReg) (σ.vars sizeReg)=
      Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars matrixReg) (σ.vars sizeReg) (σ.vars sizeReg) := by
  ext i j
  unfold Problem18IMPMatrixMemory20261001.matrix
  apply congrArg (decode F)
  funext k
  apply hI.memory_prefix
  have hb:=scaled_entry_bound (σ.vars matrixReg) F.e (σ.vars sizeReg) i.val j.val i.isLt j.isLt
  have hm:=h.table_after_matrix
  have hk:=k.isLt
  unfold Problem18IMPMatrixMemory20261001.address
  nlinarith

/-- Exact invariant preservation for one real orbit-table update. -/
theorem step_invariant {B : Nat} {σ τ : Env} (h : Input F B σ)
    (hI : Invariant F B σ τ) (hi : τ.vars indexReg<σ.vars limitReg) :
    ∃ρ,Run B body τ ρ (stepCost F.e (σ.vars sizeReg)) ∧
      Invariant F B σ ρ ∧ ρ.vars indexReg=τ.vars indexReg+1 := by
  have heq:=hI.controls
  have ht:=input_transport F h hI
  obtain ⟨ρ,hr,hv,hidx,hval,hpref,hvars⟩:=step_run F ht
    (by rw [heq sizeReg (by simp)]; exact hI.rows_eq)
    (by rw [heq sizeReg (by simp)]; exact hI.inner_eq)
    hI.cols_eq (by rw [heq limitReg (by simp)]; exact hi)
  have hr' : Run B body τ ρ (stepCost F.e (σ.vars sizeReg)) := by
    simpa only [heq sizeReg (by simp)] using hr
  have hregs (x : String) (hx : x∈controls) : ρ.vars x=τ.vars x:=
    hvars x (controls_safe x hx)
  have hfr:=run_frame hr
  have hmem (k : Nat) (hk : k<vectorBase F τ (τ.vars indexReg+1)) := hpref k hk
  refine ⟨ρ,hr',?_,hidx⟩
  refine ⟨hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (hregs x hx).trans (heq x hx)
  · exact (hvars rows (by decide)).trans hI.rows_eq
  · exact (hvars Problem18IMPMatrixDot20261001.count (by decide)).trans hI.inner_eq
  · exact (hvars columns (by decide)).trans hI.cols_eq
  · rw [hidx]; omega
  · intro a; exact (hfr.2.2.1 a).trans (hI.lengths a)
  · intro k hk
    apply (hmem k ?_).trans (hI.memory_prefix k hk)
    unfold vectorBase
    rw [heq tableReg (by simp),heq sizeReg (by simp)]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
  · intro j hj i
    rw [hidx] at hj
    by_cases he : j=τ.vars indexReg+1
    · subst j
      have hall : ∀k:Fin (σ.vars sizeReg),
          value F ρ (σ.vars tableReg) (σ.vars sizeReg) k.val (τ.vars indexReg+1)=
            (Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars matrixReg)
              (σ.vars sizeReg) (σ.vars sizeReg)).mulVec
              (fun j=>value F τ (σ.vars tableReg) (σ.vars sizeReg) j.val (τ.vars indexReg)) k := by
        have hdim:=heq sizeReg (by simp)
        have hh:=hval
        simp only [heq tableReg (by simp),heq matrixReg (by simp)] at hh
        generalize hleft : τ.vars sizeReg=nt at hh hdim
        generalize hright : σ.vars sizeReg=ns at hdim ⊢
        clear hleft hright
        subst nt
        exact hh
      have hvalue:=hall i
      rw [matrix_preserved F h hI] at hvalue
      have hvec : (fun k:Fin (σ.vars sizeReg)=>value F τ (σ.vars tableReg) (σ.vars sizeReg) k.val (τ.vars indexReg))=
          ((Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars matrixReg) (σ.vars sizeReg) (σ.vars sizeReg))^(τ.vars indexReg)).mulVec
            (fun k=>value F σ (σ.vars tableReg) (σ.vars sizeReg) k.val 0) :=
        funext (fun k=>hI.orbits _ (by omega) k)
      rw [hvec] at hvalue
      simpa only [pow_succ',Matrix.mulVec_mulVec] using hvalue
    · have hj' : j≤τ.vars indexReg := by omega
      apply (value_prefix F hpref ?_).trans (hI.orbits j hj' i)
      unfold vectorBase
      rw [heq tableReg (by simp),heq sizeReg (by simp)]
      have hn:=i.isLt
      have hh:=Nat.mul_le_mul_right (σ.vars sizeReg) hj'
      have hh':j*σ.vars sizeReg+i.val+1≤(τ.vars indexReg+1)*σ.vars sizeReg := by nlinarith
      have hmul:=Nat.mul_le_mul_left F.e hh'
      nlinarith
  · exact (hfr.2.2.2.1 (by repeat constructor)).trans hI.input_tape
  · exact (hfr.2.2.2.2 (by repeat constructor)).trans hI.output_tape

/-- The complete literal Krylov controller computes every orbit row in one
bounded loop. Its counter bound is a fixed polynomial in e,n and the step count. -/
theorem routine_run {B : Nat} {σ : Env} (h : Input F B σ) :
    ∃τ,Run B routine σ τ (loopCost F.e (σ.vars sizeReg) (σ.vars limitReg)) ∧
      Invariant F B σ τ ∧ τ.vars indexReg=σ.vars limitReg := by
  let I:=Invariant F B σ
  let V:=fun τ : Env=>σ.vars limitReg-τ.vars indexReg
  have hd : σ.vars limitReg<B := h.limit_le.trans_lt h.n_word
  have hdef : ∀τ,I τ→∃v,(Cond.lt (.var indexReg) (.var limitReg)).evalB B τ=some v := by
    intro τ ht
    apply evalB_condLt_vars (ht.index_le.trans_lt hd)
    rw [ht.controls limitReg (by simp)]
    exact hd
  have hstep : ∀τ,I τ→(Cond.lt (.var indexReg) (.var limitReg)).evalB B τ=some true→
      ∃ρ,Run B body τ ρ (stepCost F.e (σ.vars sizeReg)) ∧ I ρ ∧ V ρ<V τ := by
    intro τ ht hb
    have he:=evalB_condLt (evalB_var (ht.index_le.trans_lt hd))
      (evalB_var (show τ.vars limitReg<B by rw [ht.controls limitReg (by simp)]; exact hd))
    rw [hb,ht.controls limitReg (by simp)] at he
    have hi : τ.vars indexReg<σ.vars limitReg := by simpa using he.symm
    obtain ⟨ρ,hr,hρ,hidx⟩:=step_invariant F h ht hi
    exact ⟨ρ,hr,hρ,by dsimp [V]; rw [hidx]; omega⟩
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (stepCost F.e (σ.vars sizeReg)) hdef hstep
    (configured_invariant F h)
  have he:=evalB_condLt (evalB_var (hτ.index_le.trans_lt hd))
    (evalB_var (show τ.vars limitReg<B by rw [hτ.controls limitReg (by simp)]; exact hd))
  rw [hfalse,hτ.controls limitReg (by simp)] at he
  have hi : ¬τ.vars indexReg<σ.vars limitReg := by simpa using he.symm
  have hend : τ.vars indexReg=σ.vars limitReg := by have hh:=hτ.index_le; omega
  let s1:=σ.setVar rows (σ.vars sizeReg)
  let s2:=s1.setVar Problem18IMPMatrixDot20261001.count (σ.vars sizeReg)
  let s3:=s2.setVar columns 1
  have h1:=Run.assign (x:=rows) (evalB_var h.n_word)
  have h2:=Run.assign (x:=Problem18IMPMatrixDot20261001.count) (σ:=s1)
    (evalB_var (x:=sizeReg) (by simpa [s1,rows,sizeReg] using h.n_word))
  have hB : 1<B := by have hh:=h.valid.arithmetic_word; have hp:=F.prime.two_le; nlinarith
  have h3:=Run.assign (x:=columns) (σ:=s2) (evalB_lit hB)
  have h4:=Run.assign (x:=indexReg) (σ:=s3) (evalB_lit (by omega : 0<B))
  have hall:=h1.seq (h2.seq (h3.seq (h4.seq hr)))
  refine ⟨τ,hall.mono ?_,hτ,hend⟩
  simp [loopCost,V,configured,Cond.size,Expr.size]
  nlinarith

end Mathproof.Problem18IMPBoundaryKrylov20261001
end

-- Module 929/1686: Mathproof.Meta.Problem18IMPIntertwinerController20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPIntertwinerController20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930 Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001 Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001 Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudeIMPPivot20261001 Mathproof.Problem18ClaudeIMPZero20261001
open Mathproof.Problem18IMPConcreteElimination20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def trialProgram (q : RNames) (z k : String) : Com :=
  .seq (reduceProgram q) (.seq (.assign q.N (.var q.n))
    (.seq (Mathproof.Problem18IMPSpanMembership20261001.zeroProgram q z k)
      (.assign q.N (.bin .add (.var q.n) (.var q.c)))))

theorem augmented_trial_run (q : RNames) (hq : q.Valid canonical) (z k : String)
    (hzS : z ∉ regNames canonical) (hkS : k ∉ regNames canonical)
    (hzq : z ∉ q.list) (hkq : k ∉ q.list) (hzk : z ≠ k)
    {B Sn n m : ℕ} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (v : Fin m → Fin n → K) (x : Fin n → K)
    (hN : σ.vars q.N = n+m) (hn : σ.vars q.n = n) (hc : σ.vars q.c = m)
    (hfit : rowStart (n+m) m ≤ Sn) (hz : val F canonical q.WS σ 0 = 0)
    (hmB : m < B)
    (hrows : restRows (val F canonical q.WS σ) (n+m) m 0 = (rows v).map read)
    (hx : rowVec (val F canonical q.WS σ) 5 (n+m) = read (query (m:=m) x)) :
    ∃ τ, Run B (trialProgram q z k) σ τ
        (reduceCost (fieldMacros F) q (n+m) n m + zeroCost (fieldMacros F) n + 6) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars q.N = n+m ∧ τ.vars z ≤ 1 ∧
      (τ.vars z = 0 ↔ x ∈ Submodule.span K (Set.range v)) ∧
      (∀ j : Fin m, val F canonical q.WS τ (5+(n+j.val)) = -read (coordinates v x) j) ∧
      (∀ s < Sn, (s=0 ∨ rowStart (n+m) m ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ a, a ∉ regNames canonical → a ∉ q.moving → a ≠ q.N → a ≠ z → a ≠ k →
        τ.vars a = σ.vars a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hNS : q.N ∉ regNames canonical := hq.avoid _ (by simp [RNames.list])
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list,h])
  have hnN : q.n ≠ q.N := hq.ne_of (by intro h; simp [RNames.list,h])
  have hcN : q.c ≠ q.N := hq.ne_of (by intro h; simp [RNames.list,h])
  have hzW : z ≠ q.WS := fun h => hzq (h ▸ q.WS_mem)
  have hkW : k ≠ q.WS := fun h => hkq (h ▸ q.WS_mem)
  have hzN : z ≠ q.N := fun h => hzq (h ▸ q.N_mem)
  have hkN : k ≠ q.N := fun h => hkq (h ▸ q.N_mem)
  have hnmB : n+m < B := by
    have := hS.slots_word
    unfold rowStart at hfit
    omega
  have hnmoving : q.n ∉ q.moving := by
    have hh := hq.nodup
    simp only [RNames.list,List.nodup_cons] at hh
    simpa only [RNames.moving] using hh.2.2.2.1
  have hcmoving : q.c ∉ q.moving := by
    have hh := hq.nodup
    simp only [RNames.list,List.nodup_cons] at hh
    intro hh'
    exact hh.2.2.1 (by simpa only [RNames.moving,List.mem_cons] using Or.inr hh')
  obtain ⟨ρ,hr,hs,hv,hmem,hregs,harr,hi,ho⟩ :=
    reduce_run_concrete F q hq hS hN hn hc (Nat.le_add_right n m) hfit hz hmB
  have hnρ : ρ.vars q.n = n := (hregs _ (hq.avoid _ (by simp [RNames.list])) hnmoving).trans hn
  have hcρ : ρ.vars q.c = m := (hregs _ (hq.avoid _ (by simp [RNames.list])) hcmoving).trans hc
  let ξ := ρ.setVar q.N n
  have hsξ : Slots F canonical q.WS Sn B ξ := Slots.setVar F canonical hs hNS hNW n
  have hzρ : val F canonical q.WS ρ 0 = 0 := by
    rw [hmem 0 (by unfold rowStart at hfit; omega) (Or.inl rfl),hz]
  have hzξ : val F canonical q.WS ξ 0 = 0 := by
    rw [val_setVar F canonical hNW]; exact hzρ
  obtain ⟨τ,hrz,hsτ,hvalτ,hregsτ,hflag,hbound,harrτ,hiτ,hoτ⟩ :=
    zero_run (fieldMacros F) q hq z k hzS hkS hzk hzW hkW hzN hkN hsξ
      (show ξ.vars q.N=n by simp [ξ]) (by unfold rowStart at hfit; omega) hzξ
  have hnτ : τ.vars q.n=n := by
    rw [hregsτ _ (hq.avoid _ (by simp [RNames.list]))
      (fun h => hzq (h.symm ▸ (by simp [RNames.list])))
      (fun h => hkq (h.symm ▸ (by simp [RNames.list])))]
    simpa only [ξ,vars_setVar,if_neg hnN] using hnρ
  have hcτ : τ.vars q.c=m := by
    rw [hregsτ _ (hq.avoid _ (by simp [RNames.list]))
      (fun h => hzq (h.symm ▸ (by simp [RNames.list])))
      (fun h => hkq (h.symm ▸ (by simp [RNames.list])))]
    simpa only [ξ,vars_setVar,if_neg hcN] using hcρ
  have he : (Expr.bin .add (.var q.n) (.var q.c)).evalB B τ=some (n+m) := by
    apply evalB_bin
    · rw [←hnτ]; exact evalB_var (by rw [hnτ]; omega)
    · rw [←hcτ]; exact evalB_var (by rw [hcτ]; omega)
    · exact hnmB
  have hinit : Run B (.assign q.N (.var q.n)) ρ ξ 2 := by
    apply Run.assign
    rw [←hnρ]; exact evalB_var (by rw [hnρ]; omega)
  have hrestore := Run.assign (x:=q.N) he
  have hzero : τ.vars z=0 ↔ (fun i : Fin n => val F canonical q.WS ρ (5+i.val))=0 := by
    constructor
    · intro hh
      funext i
      by_contra hne
      have hh' := hflag.mpr ⟨i.val,i.isLt,by
        rw [val_setVar F canonical hNW]; exact hne⟩
      omega
    · intro hh
      by_contra hnz
      have ht : τ.vars z=1 := by omega
      obtain ⟨i,hi',hne⟩ := hflag.mp ht
      apply hne
      rw [val_setVar F canonical hNW]
      exact congrFun hh ⟨i,hi'⟩
  have hp : observe (Fin.castLE (Nat.le_add_right n m))=
      (observe (Fin.castAdd m) : (Fin (n+m)→K)→ₗ[K](Fin n→K)) := by ext y i; rfl
  rw [hrows,hx,hp] at hv
  have hcrit := reduce_eq_zero_iff (List.finRange n) (by intro i; simp)
    (observe (Fin.castAdd m)) ((rows v).map read) (read (query (m:=m) x))
  have hcrit' : (fun i : Fin n => val F canonical q.WS ρ (5+i.val))=0 ↔
      x∈Submodule.span K (Set.range v) := by
    have hv' := congrArg (observe (Fin.castAdd m)) hv
    change (fun i : Fin n => val F canonical q.WS ρ (5+i.val))=_ at hv'
    rw [hv']
    simpa only [query_prefix,observed_rowSpan] using hcrit
  refine ⟨τ.setVar q.N (n+m),?_,Slots.setVar F canonical hsτ hNS hNW _,?_,?_,?_,?_,?_,?_,hiτ.trans hi,hoτ.trans ho⟩
  · have hh := hr.seq (hinit.seq (hrz.seq hrestore))
    rw [trialProgram,Problem18IMPSpanMembership20261001.zeroProgram_eq F]
    convert hh using 1 <;> simp only [Expr.size] <;> omega
  · simp
  · simpa only [vars_setVar,if_neg hzN] using hbound
  · simpa only [vars_setVar,if_neg hzN] using hzero.trans hcrit'
  · intro j
    rw [val_setVar F canonical hNW,hvalτ,val_setVar F canonical hNW]
    have hh := congrFun hv (Fin.natAdd n j)
    simpa only [coordinates,read_ofFn,reduceArray_read,neg_neg,rowVec,Fin.coe_natAdd] using hh
  · intro s hs' hsel
    rw [val_setVar F canonical hNW,hvalτ,val_setVar F canonical hNW]
    exact hmem s hs' hsel
  · intro a ha ham haN haz hak
    rw [vars_setVar,if_neg haN,hregsτ a ha haz hak]
    change (ρ.setVar q.N n).vars a=σ.vars a
    rw [vars_setVar,if_neg haN,hregs a ha ham]

end Mathproof.Problem18IMPIntertwinerController20261001
end

-- Module 930/1686: Mathproof.Meta.Problem18IMPIntertwinerTrialBank20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPIntertwinerTrialBank20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPConcreteElimination20261001
open Problem18IMPIntertwinerController20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
noncomputable section
def anchor_m0929 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def program (q : RNames) (z k bank : String) : Com :=
  .seq (.assign q.N (rowBase q (.var q.c)))
    (.seq (copyLoop (fieldMacros anchor_m0929) q (.lit 0) (.var bank))
      (.seq (.assign q.N (.bin .add (.var q.n) (.var q.c))) (trialProgram q z k)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem bank_trial_run (q : RNames) (hq : q.Valid canonical) (z k bank : String)
    (hzS : z ∉ regNames canonical) (hkS : k ∉ regNames canonical)
    (hbS : bank ∉ regNames canonical) (hzq : z ∉ q.list) (hkq : k ∉ q.list)
    (hbq : bank ∉ q.list) (hzk : z ≠ k) (hbz : bank ≠ z) (hbk : bank ≠ k)
    {B Sn n m : ℕ} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (v : Fin m → Fin n → K) (x : Fin n → K)
    (hN : σ.vars q.N = n+m) (hn : σ.vars q.n = n) (hc : σ.vars q.c = m)
    (hfit : σ.vars bank + rowStart (n+m) m ≤ Sn)
    (hsep : rowStart (n+m) m ≤ σ.vars bank)
    (hz : val F canonical q.WS σ (σ.vars bank) = 0)
    (hrows : restRows (fun s=>val F canonical q.WS σ (σ.vars bank+s)) (n+m) m 0 =
      (rows v).map read)
    (hx : rowVec (fun s=>val F canonical q.WS σ (σ.vars bank+s)) 5 (n+m) =
      read (query (m:=m) x)) :
    ∃ τ, Run B (program q z k bank) σ τ
        (copyCost (fieldMacros F) (.lit 0) (.var bank) (rowStart (n+m) m) +
          reduceCost (fieldMacros F) q (n+m) n m + zeroCost (fieldMacros F) n + 18) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars q.N = n+m ∧ τ.vars z ≤ 1 ∧
      (τ.vars z = 0 ↔ x ∈ Submodule.span K (Set.range v)) ∧
      (∀ j : Fin m, val F canonical q.WS τ (5+(n+j.val)) = -read (coordinates v x) j) ∧
      (∀ s < Sn, rowStart (n+m) m ≤ s →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ a, a ∉ regNames canonical → a ∉ q.moving → a ≠ q.N → a ≠ z → a ≠ k →
        τ.vars a = σ.vars a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hNS : q.N ∉ regNames canonical := hq.avoid _ (by simp [RNames.list])
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list,h])
  have hnN : q.n ≠ q.N := hq.ne_of (by intro h; simp [RNames.list,h])
  have hcN : q.c ≠ q.N := hq.ne_of (by intro h; simp [RNames.list,h])
  have hbj : bank ≠ q.j := fun h=>hbq (h ▸ q.j_mem)
  have hbN : bank ≠ q.N := fun h=>hbq (h ▸ q.N_mem)
  have hnJ : q.n ≠ q.j := hq.ne_of (by intro h; simp [RNames.list,h])
  have hcJ : q.c ≠ q.j := hq.ne_of (by intro h; simp [RNames.list,h])
  have hLB : rowStart (n+m) m < B := by have := hS.slots_word; omega
  have hnmB : n+m < B := by unfold rowStart at hLB; omega
  let ξ := σ.setVar q.N (rowStart (n+m) m)
  have hξ : Slots F canonical q.WS Sn B ξ := Slots.setVar F canonical hS hNS hNW _
  have hL : (rowBase q (.var q.c)).evalB B σ=some (rowStart (n+m) m) :=
    evalB_rowBase q (by rw [←hc]; exact evalB_var (by rw [hc]; omega)) hN hLB
  obtain ⟨ρ,hr,hs,hvals,hmem,hregs,hj,harr,hi,ho⟩ :=
    copy_run (fieldMacros F) q hq [bank] (by
      intro a ha; simp only [List.mem_singleton] at ha; subst a; exact ⟨hbS,hbj⟩)
      (.lit 0) (.var bank) (by trivial) (by simp [VarsIn]) hξ
      (evalB_lit (by omega))
      (by
        have he : ξ.vars bank=σ.vars bank := by simp [ξ,vars_setVar,hbN]
        rw [←he]
        exact evalB_var (by rw [he]; have := hS.slots_word; omega))
      (by simp [ξ]) (by omega) hfit (Or.inl (by simpa using hsep))
  have hnρ : ρ.vars q.n=n := by
    rw [hregs _ (hq.avoid _ (by simp [RNames.list])) hnJ]
    simpa only [ξ,vars_setVar,if_neg hnN] using hn
  have hcρ : ρ.vars q.c=m := by
    rw [hregs _ (hq.avoid _ (by simp [RNames.list])) hcJ]
    simpa only [ξ,vars_setVar,if_neg hcN] using hc
  have hsum : (Expr.bin .add (.var q.n) (.var q.c)).evalB B ρ=some (n+m) := by
    apply evalB_bin
    · rw [←hnρ]; exact evalB_var (by rw [hnρ]; omega)
    · rw [←hcρ]; exact evalB_var (by rw [hcρ]; omega)
    · exact hnmB
  let η := ρ.setVar q.N (n+m)
  have hη : Slots F canonical q.WS Sn B η := Slots.setVar F canonical hs hNS hNW _
  have hcopy (s : ℕ) (hs' : s < rowStart (n+m) m) :
      val F canonical q.WS η s=val F canonical q.WS σ (σ.vars bank+s) := by
    rw [val_setVar F canonical hNW]
    have hh := hvals s hs'
    simpa only [Nat.zero_add,ξ,val_setVar F canonical hNW] using hh
  have hzη : val F canonical q.WS η 0=0 := by
    rw [hcopy 0 (by unfold rowStart; omega),Nat.add_zero,hz]
  have hrowsη : restRows (val F canonical q.WS η) (n+m) m 0=(rows v).map read := by
    rw [←hrows]
    unfold restRows
    apply List.map_congr_left
    intro u hu
    simp only [List.mem_range] at hu
    funext i
    apply hcopy
    have := i.isLt
    unfold rowStart
    have hh := Nat.mul_le_mul_right (n+m) (show u+1≤ m by omega)
    nlinarith
  have hxη : rowVec (val F canonical q.WS η) 5 (n+m)=read (query (m:=m) x) := by
    rw [←hx]
    funext i
    apply hcopy
    have := i.isLt
    unfold rowStart
    omega
  obtain ⟨τ,hrt,hst,hNt,hzt,hiff,hcoord,hmemt,hregst,hit,hot⟩ :=
    augmented_trial_run F q hq z k hzS hkS hzq hkq hzk hη v x
      (by simp [η]) (by simpa only [η,vars_setVar,if_neg hnN] using hnρ)
      (by simpa only [η,vars_setVar,if_neg hcN] using hcρ)
      (by omega) hzη (by omega) hrowsη hxη
  refine ⟨τ,?_,hst,hNt,hzt,hiff,hcoord,?_,?_,hit.trans hi,hot.trans ho⟩
  · have hh := (Run.assign (x:=q.N) hL).seq (hr.seq ((Run.assign (x:=q.N) hsum).seq hrt))
    change Run B (.seq (.assign q.N (rowBase q (.var q.c)))
      (.seq (copyLoop (fieldMacros F) q (.lit 0) (.var bank))
      (.seq (.assign q.N (.bin .add (.var q.n) (.var q.c))) (trialProgram q z k)))) σ τ _
    convert hh using 1 <;> simp only [rowBase,plus,Expr.size] <;> omega
  · intro s hs' hge
    rw [hmemt s hs' (Or.inr hge),val_setVar F canonical hNW,
      hmem s hs' (Or.inr (by simpa using hge)),val_setVar F canonical hNW]
  · intro a ha ham haN haz hak
    rw [hregst a ha ham haN haz hak]
    change (ρ.setVar q.N (n+m)).vars a=σ.vars a
    rw [vars_setVar,if_neg haN,hregs a ha (by
      intro he; apply ham; rw [he]; simp [RNames.moving])]
    simp only [ξ,vars_setVar,if_neg haN]

end
end Mathproof.Problem18IMPIntertwinerTrialBank20261001
end

-- Module 931/1686: Mathproof.Meta.Problem18IMPBoundaryDependence20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryDependence20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPConcreteElimination20261001
open Problem18IMPConcreteEliminationBounds20261001 Problem18ClaudeIMPCostBounds20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open Problem18VectorAnnihilator20261001
noncomputable section

def gauss : RNames := ⟨"P18.boundary.dep.WS","P18.boundary.dep.N",
  "P18.boundary.dep.c","P18.boundary.dep.n","P18.boundary.dep.u","P18.boundary.dep.w",
  "P18.boundary.dep.j","P18.boundary.dep.i","P18.boundary.dep.pv","P18.boundary.dep.f"⟩
def indexReg := "P18.boundary.dep.index"
def flagReg := "P18.boundary.dep.flag"
def scanReg := "P18.boundary.dep.scan"
def bankReg := "P18.boundary.dep.bank"
def strideReg := "P18.boundary.dep.stride"
def answerReg := "P18.boundary.dep.answer"

theorem gauss_valid : gauss.Valid canonical := by constructor <;> decide

def maxLength (n : Nat) := rowStart (2*n) n
def bankStart (n d : Nat) := (d+1)*maxLength n

def body : Com := .seq (.assign gauss.N (.add (.var gauss.n) (.var indexReg)))
  (.seq (.assign gauss.c (.var indexReg))
    (.seq (.assign bankReg (.mul (.add (.var indexReg) (.lit 1)) (.var strideReg)))
      (.seq (Problem18IMPIntertwinerTrialBank20261001.program gauss flagReg scanReg bankReg)
        (.assign indexReg (.add (.var indexReg) (.lit 1))))))

def routine : Com := .seq (.assign indexReg (.lit 0))
  (.seq (.assign flagReg (.lit 1))
    (.seq (.while (.eq (.var flagReg) (.lit 1)) body)
      (.assign answerReg (.bin .sub (.var indexReg) (.lit 1)))))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def bodyBudget (n : Nat) :=
  200*macroBudget F*(maxLength n+1)+
  1200*macroBudget F*(2*n+1)*(n+1)^2+50*macroBudget F*(n+1)+50

def scanBudget (n : Nat) := (bodyBudget F n+4)*(n+1)+20

/-- The actual, fully encoded bank for one prefix. No execution or decision
oracle is assumed: these are equalities of the supplied finite memory cells. -/
def Bank {n : Nat} (S : Module.End K (Fin n→K)) (z : Fin n→K) (σ : Env) (d : Nat) : Prop :=
  val F canonical gauss.WS σ (bankStart n d)=0 ∧
  restRows (fun s=>val F canonical gauss.WS σ (bankStart n d+s)) (n+d) d 0=
    (rows (fun j:Fin d=>orbit S z j.val)).map read ∧
  rowVec (fun s=>val F canonical gauss.WS σ (bankStart n d+s)) 5 (n+d)=
    read (query (m:=d) (orbit S z d))

structure Input {n : Nat} (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (Sn B : Nat) (σ : Env) : Prop where
  slots : Slots F canonical gauss.WS Sn B σ
  dimension : σ.vars gauss.n=n
  stride : σ.vars strideReg=maxLength n
  fit : (n+2)*maxLength n ≤ Sn
  banks : ∀d ≤ n,Bank F S z σ d

theorem length_le {n d : Nat} (hd : d ≤ n) : rowStart (n+d) d ≤ maxLength n := by
  unfold maxLength rowStart
  gcongr <;> omega

theorem length_pos (n : Nat) : 5 ≤ maxLength n := by unfold maxLength rowStart; omega

theorem word_bounds {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) : n+2<B ∧ maxLength n<B := by
  have hl:=length_pos n
  have hs:=h.slots.slots_word
  have hf:=h.fit
  constructor <;> nlinarith

theorem bank_fit {n Sn B d : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) (hd : d ≤ n) :
    bankStart n d+rowStart (n+d) d ≤ Sn ∧ maxLength n ≤ bankStart n d := by
  have hL:=length_le hd
  have hh:=Nat.mul_le_mul_right (maxLength n) (show d+2 ≤ n+2 by omega)
  have hf:=h.fit
  unfold bankStart
  constructor <;> nlinarith

theorem bank_congr {n Sn d : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ τ : Env} (hd : d ≤ n) (hfit : bankStart n d+rowStart (n+d) d ≤ Sn)
    (hmem : ∀s<Sn,maxLength n ≤ s→val F canonical gauss.WS τ s=val F canonical gauss.WS σ s)
    (h : Bank F S z σ d) : Bank F S z τ d := by
  have hstart : maxLength n ≤ bankStart n d := by unfold bankStart; nlinarith
  have hv (s : Nat) (hs : s< rowStart (n+d) d) :
      val F canonical gauss.WS τ (bankStart n d+s)=val F canonical gauss.WS σ (bankStart n d+s) :=
    hmem _ (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · simpa using (hv 0 (by unfold rowStart; omega)).trans h.1
  · rw [←h.2.1]
    unfold restRows
    apply List.map_congr_left
    intro t ht
    simp only [List.mem_range,Nat.sub_zero] at ht
    funext i
    apply hv
    have hi:=i.isLt
    have hm:=Nat.mul_le_mul_right (n+d) (show t+1 ≤ d by omega)
    unfold rowStart
    nlinarith
  · rw [←h.2.2]
    funext i
    apply hv
    have hi:=i.isLt
    unfold rowStart
    omega

theorem input_setVar {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) (x : String) (v : Nat)
    (hx : x∉regNames canonical) (hw : x≠gauss.WS) (hn : x≠gauss.n) (hl : x≠strideReg) :
    Input F S z Sn B (σ.setVar x v) := by
  refine ⟨Slots.setVar F canonical h.slots hx hw v,?_,?_,h.fit,?_⟩
  · simpa only [vars_setVar,if_neg hn.symm] using h.dimension
  · simpa only [vars_setVar,if_neg hl.symm] using h.stride
  · intro d hd
    simpa only [Bank,val_setVar F canonical hw] using h.banks d hd

theorem input_transport {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ τ : Env} (h : Input F S z Sn B σ) (hs : Slots F canonical gauss.WS Sn B τ)
    (hn : τ.vars gauss.n=σ.vars gauss.n) (hl : τ.vars strideReg=σ.vars strideReg)
    (hm : ∀s<Sn,maxLength n ≤ s→val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) :
    Input F S z Sn B τ :=
  ⟨hs,hn.trans h.dimension,hl.trans h.stride,h.fit,
    fun d hd=>bank_congr F hd (bank_fit F h hd).1 hm (h.banks d hd)⟩

def prepared (σ : Env) (n d : Nat) : Env :=
  ((σ.setVar gauss.N (n+d)).setVar gauss.c d).setVar bankReg (bankStart n d)

theorem prepared_input {n Sn B d : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) : Input F S z Sn B (prepared σ n d) := by
  unfold prepared
  repeat' apply input_setVar F
  all_goals first | exact h | decide

theorem trial_cost_le (n d : Nat) (hd : d ≤ n) :
    copyCost (fieldMacros F) (.lit 0) (.var bankReg) (rowStart (n+d) d)+
      reduceCost (fieldMacros F) gauss (n+d) n d+zeroCost (fieldMacros F) n+34 ≤ bodyBudget F n := by
  have hc:=copyCost_le (concrete_costBound F) (Expr.lit 0) (Expr.var bankReg) (by decide) (by decide) (rowStart (n+d) d)
  have hr:=reduce_cost F gauss (n+d) n d (by omega)
  have hz:=zeroCost_le (concrete_costBound F) n
  have hc' : copyCost (fieldMacros F) (.lit 0) (.var bankReg) (rowStart (n+d) d) ≤ 200*macroBudget F*(maxLength n+1) :=
    hc.trans (by gcongr; exact length_le hd)
  have hr' : reduceCost (fieldMacros F) gauss (n+d) n d ≤ 1200*macroBudget F*(2*n+1)*(n+1)^2 :=
    hr.trans (by gcongr <;> omega)
  unfold bodyBudget
  omega

/-- An actual Gaussian call at the current prefix bank, followed by the
literal counter increment. Its flag and coefficient suffix are exact. -/
theorem body_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) (hd : σ.vars indexReg ≤ n) :
    ∃τ,Run B body σ τ (bodyBudget F n) ∧ Input F S z Sn B τ ∧
      τ.vars indexReg=σ.vars indexReg+1 ∧ τ.vars flagReg ≤ 1 ∧
      (τ.vars flagReg=0 ↔ dependence S z (σ.vars indexReg)=true) ∧
      (∀j:Fin (σ.vars indexReg),val F canonical gauss.WS τ (5+(n+j.val))=
        -coefficients S z (σ.vars indexReg) j) ∧
      (∀s<Sn,maxLength n ≤ s→val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let d:=σ.vars indexReg
  have hword:=word_bounds F h
  have hfit:=bank_fit F h hd
  have hL:=length_le hd
  have hb : bankStart n d<B := by have hs:=h.slots.slots_word; unfold d; omega
  have hsum : n+d<B := by have hlen:=length_pos n; unfold d; nlinarith [h.fit,h.slots.slots_word]
  let σ1:=σ.setVar gauss.N (n+d)
  let σ2:=σ1.setVar gauss.c d
  have eN : (Expr.add (.var gauss.n) (.var indexReg)).evalB B σ=some (n+d) := by
    apply evalB_bin
    · rw [←h.dimension]; exact evalB_var (by rw [h.dimension]; omega)
    · exact evalB_var (by dsimp [d] at *; omega)
    · exact hsum
  have ec : (Expr.var indexReg).evalB B σ1=some d := by
    apply evalB_var_iff.mpr
    exact ⟨by simp [σ1,gauss,indexReg,d],by simpa [σ1,gauss,indexReg] using (show σ.vars indexReg<B by omega)⟩
  have eb : (Expr.mul (.add (.var indexReg) (.lit 1)) (.var strideReg)).evalB B σ2=some (bankStart n d) := by
    have ei : σ2.vars indexReg=d := by simp [σ2,σ1,gauss,indexReg,d]
    have el : σ2.vars strideReg=maxLength n := by simpa [σ2,σ1,gauss,strideReg] using h.stride
    apply evalB_bin
    · apply evalB_bin
      · rw [←ei]; exact evalB_var (by rw [ei]; dsimp [d] at *; omega)
      · exact evalB_lit (by omega)
      · dsimp [d] at *; omega
    · rw [←el]; exact evalB_var (by rw [el]; omega)
    · exact hb
  have prepRun := (Run.assign (x:=gauss.N) eN).seq
    ((Run.assign (x:=gauss.c) ec).seq (Run.assign (x:=bankReg) eb))
  have hp:=prepared_input F (d:=d) h
  obtain ⟨ρ,hr,hs,hN,hflag,hiff,hcoord,hmem,hregs,hi,ho⟩ :=
    Problem18IMPIntertwinerTrialBank20261001.bank_trial_run F gauss gauss_valid flagReg scanReg bankReg
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hp.slots
      (fun j:Fin d=>orbit S z j.val) (orbit S z d)
      (by simp [prepared,gauss,bankReg])
      hp.dimension (by simp [prepared,gauss,bankReg])
      (by simpa [prepared,bankReg] using hfit.1)
      (by simp [prepared,bankReg]; exact hL.trans hfit.2)
      (by simpa [prepared,bankReg] using (hp.banks d hd).1)
      (by simpa [prepared,bankReg] using (hp.banks d hd).2.1)
      (by simpa [prepared,bankReg] using (hp.banks d hd).2.2)
  have hv (s : Nat) (hs' : s<Sn) (hge : maxLength n ≤ s) :
      val F canonical gauss.WS ρ s=val F canonical gauss.WS σ s := by
    rw [hmem s hs' (hL.trans hge)]
    simp [prepared,val_setVar,gauss,bankReg]
  have hdim : ρ.vars gauss.n=σ.vars gauss.n := by
    rw [hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [prepared,gauss,bankReg]
  have hstride : ρ.vars strideReg=σ.vars strideReg := by
    rw [hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [prepared,gauss,bankReg,strideReg]
  have hidx : ρ.vars indexReg=d := by
    rw [hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [prepared,gauss,bankReg,indexReg,d]
  have hin:=input_transport F h hs hdim hstride hv
  have einc : (Expr.add (.var indexReg) (.lit 1)).evalB B ρ=some (d+1) := by
    apply evalB_bin
    · rw [←hidx]; exact evalB_var (by rw [hidx]; dsimp [d] at *; omega)
    · exact evalB_lit (by omega)
    · dsimp [d] at *; omega
  have hall:=(Run.assign (x:=gauss.N) eN).seq
    ((Run.assign (x:=gauss.c) ec).seq
      ((Run.assign (x:=bankReg) eb).seq (hr.seq (Run.assign (x:=indexReg) einc))))
  refine ⟨ρ.setVar indexReg (d+1),?_,input_setVar F hin indexReg _ (by decide) (by decide) (by decide) (by decide),?_,?_,?_,?_,?_,hi,ho⟩
  · exact hall.mono (by have hh:=trial_cost_le F n d hd; simp only [Expr.size]; omega)
  · simp [d]
  · simpa [indexReg,flagReg] using hflag
  · simpa [d,indexReg,flagReg] using hiff.trans (dependence_iff S z d).symm
  · intro j; simpa [d,val_setVar,gauss,indexReg,coefficients] using hcoord j
  · intro s hs' hge; simpa [val_setVar,gauss,indexReg] using hv s hs' hge

theorem least_degree_unique {n d : Nat} (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (hd : dependence S z d=true) (hbefore : ∀j<d,dependence S z j≠true) :
    d=(firstDegree S z).val := by
  have hf:=firstDegree_spec S z
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hgt
  · exact hf.2 d hlt hd
  · exact hbefore _ hgt hf.1

structure Invariant {n : Nat} (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (Sn B : Nat) (σ τ : Env) : Prop where
  input : Input F S z Sn B τ
  index_le : τ.vars indexReg ≤ n+1
  flag_le : τ.vars flagReg ≤ 1
  waiting : τ.vars flagReg=1→∀j<τ.vars indexReg,dependence S z j≠true
  success : τ.vars flagReg=0→∃d ≤ n,τ.vars indexReg=d+1 ∧ d=(firstDegree S z).val ∧
    ∀j:Fin d,val F canonical gauss.WS τ (5+(n+j.val))=-coefficients S z d j
  memory : ∀s<Sn,maxLength n ≤ s→val F canonical gauss.WS τ s=val F canonical gauss.WS σ s
  input_tape : τ.inp=σ.inp
  output_tape : τ.out=σ.out

def initialized (σ : Env) := (σ.setVar indexReg 0).setVar flagReg 1

theorem initialized_invariant {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) : Invariant F S z Sn B σ (initialized σ) := by
  have h1:=input_setVar F h indexReg 0 (by decide) (by decide) (by decide) (by decide)
  have h2:=input_setVar F h1 flagReg 1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h2,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [initialized,indexReg,flagReg]
  · simp [initialized]
  · intro _ j hj
    simp [initialized,indexReg,flagReg] at hj
  · intro hh; simp [initialized] at hh
  · intro s hs hl; simp [initialized,val_setVar,gauss,indexReg,flagReg]

theorem active_index_le {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ τ : Env} (h : Invariant F S z Sn B σ τ) (hf : τ.vars flagReg=1) : τ.vars indexReg ≤ n := by
  obtain ⟨d,hd⟩:=exists_dependence S z
  by_contra hn
  have hlt : d.val<τ.vars indexReg := by have hh:=d.isLt; omega
  exact h.waiting hf d.val hlt hd

/-- Every iteration executes the concrete bank copy and Gaussian test. The
counter increases even on success, giving a uniform n+1-iteration bound. -/
theorem iteration_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ τ : Env} (h : Invariant F S z Sn B σ τ) (hf : τ.vars flagReg=1) :
    ∃ρ,Run B body τ ρ (bodyBudget F n) ∧ Invariant F S z Sn B σ ρ ∧
      ρ.vars indexReg=τ.vars indexReg+1 := by
  have hd:=active_index_le F h hf
  obtain ⟨ρ,hr,hin,hidx,hflag,hiff,hcoord,hmem,hi,ho⟩:=body_run F h.input hd
  refine ⟨ρ,hr,?_,hidx⟩
  refine ⟨hin,by omega,hflag,?_,?_,?_,hi.trans h.input_tape,ho.trans h.output_tape⟩
  · intro hfρ j hj
    rw [hidx] at hj
    by_cases he:j=τ.vars indexReg
    · subst j
      intro hh
      have hz:=hiff.mpr hh
      omega
    · exact h.waiting hf j (by omega)
  · intro hz
    exact ⟨τ.vars indexReg,hd,hidx,
      least_degree_unique S z (hiff.mp hz) (h.waiting hf),hcoord⟩
  · intro s hs hl; exact (hmem s hs hl).trans (h.memory s hs hl)

/-- The complete literal native dependence scan returns the least dependent
prefix and its exact Gaussian coefficient suffix, with an implementation-derived
polynomial step bound. No search procedure occurs in the hypotheses. -/
theorem routine_run {n Sn B : Nat} {S : Module.End K (Fin n→K)} {z : Fin n→K}
    {σ : Env} (h : Input F S z Sn B σ) :
    ∃τ,Run B routine σ τ (scanBudget F n) ∧ Slots F canonical gauss.WS Sn B τ ∧
      τ.vars answerReg=(firstDegree S z).val ∧
      (∀j:Fin (firstDegree S z).val,val F canonical gauss.WS τ (5+(n+j.val))=
        -coefficients S z (firstDegree S z).val j) ∧
      (∀s<Sn,maxLength n ≤ s→val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let I:=Invariant F S z Sn B σ
  let V:=fun τ:Env=>n+1-τ.vars indexReg
  have hB : 1<B := by have hh:=(word_bounds F h).1; omega
  have hdef : ∀τ,I τ→∃v,(Cond.eq (.var flagReg) (.lit 1)).evalB B τ=some v := by
    intro τ ht
    exact ⟨_,evalB_condEq (evalB_var (show τ.vars flagReg<B by have hh:=ht.flag_le; omega)) (evalB_lit hB)⟩
  have hstep : ∀τ,I τ→(Cond.eq (.var flagReg) (.lit 1)).evalB B τ=some true→
      ∃ρ,Run B body τ ρ (bodyBudget F n) ∧ I ρ ∧ V ρ<V τ := by
    intro τ ht he
    have hc:=evalB_condEq (evalB_var (show τ.vars flagReg<B by have hh:=ht.flag_le; omega)) (evalB_lit hB)
    rw [he] at hc
    have hf : τ.vars flagReg=1 := by simpa using hc.symm
    have hd:=active_index_le F ht hf
    obtain ⟨ρ,hr,hρ,hidx⟩:=iteration_run F ht hf
    exact ⟨ρ,hr,hρ,by dsimp [V]; rw [hidx]; omega⟩
  obtain ⟨ρ,hr,hρ,hfalse⟩:=Run.while_count I V (bodyBudget F n) hdef hstep (initialized_invariant F h)
  have hc:=evalB_condEq (evalB_var (show ρ.vars flagReg<B by have hh:=hρ.flag_le; omega)) (evalB_lit hB)
  rw [hfalse] at hc
  have hf : ρ.vars flagReg≠1 := by simpa using hc.symm
  have hz : ρ.vars flagReg=0 := by have hh:=hρ.flag_le; omega
  obtain ⟨d,hd,hidx,he,hcoeff⟩:=hρ.success hz
  subst d
  have hword:=(word_bounds F h).1
  have ea0 : (Expr.bin .sub (.var indexReg) (.lit 1)).evalB B ρ=some (ρ.vars indexReg-1) := by
    apply evalB_bin
    · exact evalB_var (by have hh:=hρ.index_le; omega)
    · exact evalB_lit hB
    · change ρ.vars indexReg-1<B
      have hh:=hρ.index_le
      omega
  have ea : (Expr.bin .sub (.var indexReg) (.lit 1)).evalB B ρ=some (firstDegree S z).val := by
    simpa only [hidx,Nat.add_sub_cancel] using ea0
  have h0:=Run.assign (x:=indexReg) (σ:=σ) (evalB_lit (by omega : 0<B))
  have h1:=Run.assign (x:=flagReg) (σ:=σ.setVar indexReg 0) (evalB_lit hB)
  have ha:=Run.assign (x:=answerReg) ea
  have hall:=h0.seq (h1.seq (hr.seq ha))
  refine ⟨ρ.setVar answerReg (firstDegree S z).val,hall.mono ?_,?_,by simp,?_,?_,hρ.input_tape,hρ.output_tape⟩
  · simp [scanBudget,V,initialized,flagReg,indexReg,Cond.size,Expr.size]
    nlinarith
  · exact Slots.setVar F canonical hρ.input.slots (by decide) (by decide) _
  · intro j; simpa [val_setVar,gauss,answerReg] using hcoeff j
  · intro s hs hl; simpa [val_setVar,gauss,answerReg] using hρ.memory s hs hl

end
end Mathproof.Problem18IMPBoundaryDependence20261001
end

