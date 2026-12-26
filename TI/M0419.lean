/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0385

@[expose] public section
set_option linter.all false

-- Module 736/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPElim20261001
section
/-!
# The elimination phase on the slot workspace

With pivot `pv` in row `u` (`v = row u`, `v_pv ≠ 0`), `elimPhase` stores `v_pv⁻¹` in slot `1`
and, for every later row `w < c` and for the residual row `x` (slots `5 .. 5 + N`), replaces
`y` by `y - (y_pv · v_pv⁻¹) · v`, i.e. by `eliminate (observe e) pv v y` (`elim_run`).
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPElim20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

/-- The update of a row `y` by the pivot row `v` at column `pv`. -/
noncomputable def elimVec {Nv : ℕ} (v : Fin Nv → K) (pv : Fin Nv) (y : Fin Nv → K) : Fin Nv → K :=
  fun j => y j - y pv * (v pv)⁻¹ * v j

open Problem18Elimination20260929 Problem18ArrayElimination20260929 in
theorem elimVec_eq {nv Nv : ℕ} (hnN : nv ≤ Nv) (v : Fin Nv → K) (pv : Fin nv) (y : Fin Nv → K) :
    eliminate (observe (Fin.castLE hnN)) pv v y = elimVec v (Fin.castLE hnN pv) y := by
  funext j
  simp only [eliminate_apply, observe_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, elimVec,
    div_eq_mul_inv]
  try ring

def rowE (q : RNames) (we pe : Expr) : Expr := plus (rowBase q we) pe

def xE (pe : Expr) : Expr := plus (.lit 5) pe

/-- One later row. -/
def rowElimBody (M : FieldMacros F r) (q : RNames) : Com :=
  .seq (mcall r q M.mul (rowE q (.var q.w) (.var q.pv)) (.lit 1) (.lit 2))
    (.seq (axpyLoop M q (rowBase q (.var q.w)) (rowBase q (.var q.u)))
      (.assign q.w (plus (.var q.w) (.lit 1))))

/-- The elimination phase. -/
def elimPhase (M : FieldMacros F r) (q : RNames) : Com :=
  .seq (mcall r q M.inv (rowE q (.var q.u) (.var q.pv)) (rowE q (.var q.u) (.var q.pv)) (.lit 1))
    (.seq (.assign q.w (plus (.var q.u) (.lit 1)))
      (.seq (.while (.lt (.var q.w) (.var q.c)) (rowElimBody M q))
        (.seq (mcall r q M.mul (xE (.var q.pv)) (.lit 1) (.lit 2))
          (axpyLoop M q (.lit 5) (rowBase q (.var q.u))))))

theorem rowStart_succ (N u : ℕ) : rowStart N (u + 1) = rowStart N u + N := by
  unfold rowStart; ring

theorem rowStart_mono {N u w : ℕ} (h : u ≤ w) : rowStart N u ≤ rowStart N w := by
  unfold rowStart; have := Nat.mul_le_mul_right N h; omega

theorem rowStart_lt {N u w : ℕ} (h : u < w) : rowStart N u + N ≤ rowStart N w := by
  rw [← rowStart_succ]; exact rowStart_mono h

theorem rowStart_ge (N u : ℕ) : 5 + N ≤ rowStart N u := by unfold rowStart; omega

theorem rowE_size (q : RNames) (we pe : Expr) : (rowE q we pe).size = we.size + pe.size + 7 := by
  simp only [rowE, plus, rowBase, Expr.size]; omega

theorem evalB_rowE {B : ℕ} {σ : Env} (q : RNames) {we pe : Expr} {wv pvv Nv : ℕ}
    (hw : we.evalB B σ = some wv) (hp : pe.evalB B σ = some pvv) (hN : σ.vars q.N = Nv)
    (hlt : rowStart Nv wv + pvv < B) :
    (rowE q we pe).evalB B σ = some (rowStart Nv wv + pvv) :=
  evalB_bin (evalB_rowBase q hw hN (by omega)) hp hlt

theorem varsIn_rowE (q : RNames) {we pe : Expr} (hw : VarsIn q.fixed we)
    (hp : VarsIn q.fixed pe) : VarsIn q.fixed (rowE q we pe) :=
  ⟨varsIn_rowBase q hw, hp⟩

/-- The cost of the phase. -/
def elimCost (M : FieldMacros F r) (q : RNames) (Nv cv : ℕ) : ℕ :=
  50 + M.costInv + (60 + M.costMul + axpyCost M (rowBase q (.var q.w)) (rowBase q (.var q.u)) Nv) *
    cv + 40 + M.costMul + axpyCost M (.lit 5) (rowBase q (.var q.u)) Nv

/-- **The elimination phase.** -/
theorem elim_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) {B Sn : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) {uv Nv cv pvv : ℕ} (hu : σ.vars q.u = uv)
    (hN : σ.vars q.N = Nv) (hc : σ.vars q.c = cv) (hpv : σ.vars q.pv = pvv) (huc : uv < cv)
    (hpN : pvv < Nv) (hfit : rowStart Nv cv ≤ Sn)
    (hnz : val F r q.WS σ (rowStart Nv uv + pvv) ≠ 0) (hcB : cv < B) :
    ∃ τ, Run B (elimPhase M q) σ τ (elimCost M q Nv cv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ w, uv < w → w < cv → ∀ k < Nv, val F r q.WS τ (rowStart Nv w + k) =
        val F r q.WS σ (rowStart Nv w + k) - val F r q.WS σ (rowStart Nv w + pvv) *
          (val F r q.WS σ (rowStart Nv uv + pvv))⁻¹ * val F r q.WS σ (rowStart Nv uv + k)) ∧
      (∀ k < Nv, val F r q.WS τ (5 + k) =
        val F r q.WS σ (5 + k) - val F r q.WS σ (5 + pvv) *
          (val F r q.WS σ (rowStart Nv uv + pvv))⁻¹ * val F r q.WS σ (rowStart Nv uv + k)) ∧
      (∀ s < Sn, (s = 0 ∨ (5 + Nv ≤ s ∧ s < rowStart Nv (uv + 1)) ∨ rowStart Nv cv ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.w → x ≠ q.j → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hrs := rowStart_ge Nv uv
  have hrc : rowStart Nv uv + Nv ≤ rowStart Nv cv := rowStart_lt huc
  have hwS : q.w ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have hwW : q.w ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hwu : q.w ≠ q.u := hq.ne_of (by intro h; simp [RNames.list, h])
  have hwN : q.w ≠ q.N := hq.ne_of (by intro h; simp [RNames.list, h])
  have hwc : q.w ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have hwp : q.w ≠ q.pv := hq.ne_of (by intro h; simp [RNames.list, h])
  have hwj : q.w ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hwA : q.w ≠ r.aBase := (hq.reg_ok (by simp [RNames.list])).2.1
  have hfixu : q.u ∈ q.fixed := by simp [RNames.fixed]
  have hfixN : q.N ∈ q.fixed := by simp [RNames.fixed]
  have hfixw : q.w ∈ q.fixed := by simp [RNames.fixed]
  have hfixp : q.pv ∈ q.fixed := by simp [RNames.fixed]
  have hfixc : q.c ∈ q.fixed := by simp [RNames.fixed]
  have hnoA : ∀ e, VarsIn q.fixed e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => hq.not_aBase (q.fixed_sub _ h)) e he
  have hVu : VarsIn q.fixed (Expr.var q.u) := hfixu
  have hVw : VarsIn q.fixed (Expr.var q.w) := hfixw
  have hVp : VarsIn q.fixed (Expr.var q.pv) := hfixp
  set rsu := rowStart Nv uv with hrsu
  set ivv := (val F r q.WS σ (rsu + pvv))⁻¹ with hivv
  -- inverse of the pivot into slot 1
  have hvu : (Expr.var q.u).evalB B σ = some uv := by
    rw [← hu]; exact evalB_var (by rw [hu]; omega)
  have hrowu' : (rowE q (.var q.u) (.var q.pv)).evalB B σ = some (rsu + pvv) :=
    evalB_rowE q hvu (by rw [← hpv]; exact evalB_var (by rw [hpv]; omega)) hN (by omega)
  obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.inv_spec hS (rowE q (.var q.u) (.var q.pv))
    (rowE q (.var q.u) (.var q.pv)) (.lit 1) hrowu' hrowu' (evalB_lit (by omega))
    (hnoA _ (varsIn_rowE q hVu hVp)) trivial trivial (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hregs1 : ∀ x ∈ q.list, τ1.vars x = σ.vars x := call_regs hq hc1
  have hval1 : ∀ s < Sn, s ≠ 1 → val F r q.WS τ1 s = val F r q.WS σ s := fun s hs h =>
    call_val hc1 hs h
  -- `w := u + 1`
  have huτ1 : τ1.vars q.u = uv := by rw [hregs1 q.u (by simp [RNames.list]), hu]
  have hwinit : (plus (.var q.u) (.lit 1)).evalB B τ1 = some (uv + 1) := by
    unfold plus
    rw [← huτ1]
    exact evalB_bin (evalB_var (by rw [huτ1]; omega))
      (evalB_lit (by omega)) (by change τ1.vars q.u + 1 < B; rw [huτ1]; omega)
  set τ2 := τ1.setVar q.w (uv + 1)
  have hr2 : Run B (.assign q.w (plus (.var q.u) (.lit 1))) τ1 τ2 4 := Run.assign hwinit
  -- the row loop
  let J : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ uv + 1 ≤ τ.vars q.w ∧ τ.vars q.w ≤ cv ∧
    (∀ x, x ∉ regNames r → x ≠ q.w → x ≠ q.j → τ.vars x = σ.vars x) ∧
    val F r q.WS τ 1 = ivv ∧
    (∀ w, uv < w → w < τ.vars q.w → ∀ k < Nv, val F r q.WS τ (rowStart Nv w + k) =
      val F r q.WS σ (rowStart Nv w + k) - val F r q.WS σ (rowStart Nv w + pvv) * ivv *
        val F r q.WS σ (rsu + k)) ∧
    (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 →
      (s < rowStart Nv (uv + 1) ∨ rowStart Nv (τ.vars q.w) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hJ2 : J τ2 := by
    refine ⟨Slots.setVar F r hc1.slots hwS hwW _, by simp [τ2], by simp [τ2]; omega, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro x hx h1 _
      simp only [τ2, vars_setVar, if_neg h1]
      exact call_regs_all hc1 x hx
    · rw [val_setVar F r hwW, hv1]
    · intro w h1 h2
      simp only [τ2, vars_setVar, if_true] at h2
      omega
    · intro s hs h1 _ _ _ _
      rw [val_setVar F r hwW]; exact hval1 s hs h1
    · intro a h1 h2; simp only [τ2, arrs_setVar]; exact hc1.arrays a h1 h2
    · simp only [τ2, inp_setVar]; exact hc1.inp
    · simp only [τ2, out_setVar]; exact hc1.out
  have hcfix : ∀ τ, J τ → τ.vars q.c = cv := fun τ hτ => by
    rw [hτ.2.2.2.1 q.c (hq.2 _ (by simp [RNames.list])) (Ne.symm hwc)
      (hq.ne_of (by intro h; simp [RNames.list, h])), hc]
  have hNfix : ∀ τ, J τ → τ.vars q.N = Nv := fun τ hτ => by
    rw [hτ.2.2.2.1 q.N (hq.2 _ (by simp [RNames.list])) (Ne.symm hwN)
      (hq.ne_of (by intro h; simp [RNames.list, h])), hN]
  have hdefJ : ∀ τ, J τ → ∃ v, (Cond.lt (.var q.w) (.var q.c)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.2.1; omega) (by rw [hcfix τ hτ]; omega)
  set Pw := 60 + M.costMul + axpyCost M (rowBase q (.var q.w)) (rowBase q (.var q.u)) Nv with hPwdef
  have hstepJ : ∀ τ, J τ → (Cond.lt (.var q.w) (.var q.c)).evalB B τ = some true →
      ∃ τ', Run B (rowElimBody M q) τ τ' (Pw - 4) ∧ J τ' ∧
        cv - τ'.vars q.w < cv - τ.vars q.w := by
    intro τ hτ hcond
    have hcτ := hcfix τ hτ
    have hNτ := hNfix τ hτ
    obtain ⟨hSτ, hw1, hwc', hregs, hv1τ, hdone, hrest, harr, hinp, hout⟩ := hτ
    have hwlt : τ.vars q.w < cv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hcτ]; omega))] at hcond
      simp only [Option.some.injEq, decide_eq_true_eq] at hcond
      rw [hcτ] at hcond; exact hcond
    set wv := τ.vars q.w with hwvdef
    have hrsw : rowStart Nv wv + Nv ≤ rowStart Nv cv := rowStart_lt hwlt
    have hrsuw : rsu + Nv ≤ rowStart Nv wv := rowStart_lt (by omega)
    have huτ : τ.vars q.u = uv := by
      rw [hregs q.u (hq.2 _ (by simp [RNames.list])) (Ne.symm hwu)
        (hq.ne_of (by intro h; simp [RNames.list, h])), hu]
    have hpτ : τ.vars q.pv = pvv := by
      rw [hregs q.pv (hq.2 _ (by simp [RNames.list])) (Ne.symm hwp)
        (hq.ne_of (by intro h; simp [RNames.list, h])), hpv]
    -- the coefficient `y_pv · v_pv⁻¹` into slot 2
    have hroww : (rowE q (.var q.w) (.var q.pv)).evalB B τ = some (rowStart Nv wv + pvv) :=
      evalB_rowE q (evalB_var (by omega))
        (by rw [← hpτ]; exact evalB_var (by rw [hpτ]; omega)) hNτ (by omega)
    obtain ⟨τa, hra, hva, hca⟩ := slot_call F r M.mul_spec hSτ (rowE q (.var q.w) (.var q.pv))
      (.lit 1) (.lit 2) hroww (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
      (by omega) (by omega) (by omega) (by have := rowStart_ge Nv wv; omega) (by omega)
    have hregsa : ∀ x ∈ q.list, τa.vars x = τ.vars x := call_regs hq hca
    -- the row update
    have hwa : τa.vars q.w = wv := hregsa q.w (by simp [RNames.list])
    have hua : τa.vars q.u = uv := (hregsa q.u (by simp [RNames.list])).trans huτ
    have hDa : (rowBase q (.var q.w)).evalB B τa = some (rowStart Nv wv) := by
      refine evalB_rowBase q ?_ (by rw [hregsa q.N (by simp [RNames.list]), hNτ]) (by omega)
      rw [← hwa]
      exact evalB_var (by rw [hwa]; omega)
    have hSa : (rowBase q (.var q.u)).evalB B τa = some rsu := by
      refine evalB_rowBase q ?_ (by rw [hregsa q.N (by simp [RNames.list]), hNτ]) (by omega)
      rw [← hua]
      exact evalB_var (by rw [hua]; omega)
    obtain ⟨τb, hrb, hSb, hdst, hfrb, hregsb, -, harrb, hinpb, houtb⟩ :=
      axpy_run M q hq (rowBase q (.var q.w)) (rowBase q (.var q.u))
        (varsIn_rowBase q hVw) (varsIn_rowBase q hVu) hca.slots hDa hSa
        (by rw [hregsa q.N (by simp [RNames.list]), hNτ]) (by omega) (by omega)
        (rowStart_ge Nv wv |>.trans' (by omega)) (rowStart_ge Nv uv |>.trans' (by omega))
        (Or.inr hrsuw)
    -- `w := w + 1`
    have hwb : τb.vars q.w = wv := by
      rw [hregsb q.w (hq.2 _ (by simp [RNames.list])) hwj, hregsa q.w (by simp [RNames.list])]
    have hinc : (plus (.var q.w) (.lit 1)).evalB B τb = some (wv + 1) := by
      unfold plus
      rw [← hwb]
      exact evalB_bin (evalB_var (by rw [hwb]; omega)) (evalB_lit (by omega))
        (by change τb.vars q.w + 1 < B; rw [hwb]; omega)
    have hrc' := Run.assign (x := q.w) hinc
    refine ⟨τb.setVar q.w (wv + 1), ?_, ⟨Slots.setVar F r hSb hwS hwW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · refine (hra.seq (hrb.seq hrc')).mono ?_
      have e1 := rowE_size q (Expr.var q.w) (Expr.var q.pv)
      have e2 : (plus (Expr.var q.w) (Expr.lit 1)).size = 3 := rfl
      simp only [Expr.size] at e1
      rw [e1, e2]
      simp only [Expr.size]
      omega
    · simp only [vars_setVar, if_true]; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx h1 h2
      simp only [vars_setVar, if_neg h1]
      rw [hregsb x hx h2, call_regs_all hca x hx]; exact hregs x hx h1 h2
    · rw [val_setVar F r hwW, hfrb 1 (by omega) (Or.inl (by have := rowStart_ge Nv wv; omega))
        (by decide) (by decide), call_val hca (s := 1) (by omega) (by decide)]
      exact hv1τ
    · intro w hw1' hw2' k hk
      rw [val_setVar F r hwW]
      simp only [vars_setVar, if_true] at hw2'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw2' with hlt | heq
      · -- an earlier row: untouched in this iteration
        have hrw : rowStart Nv w + Nv ≤ rowStart Nv wv := rowStart_lt hlt
        rw [hfrb (rowStart Nv w + k) (by omega) (Or.inl (by omega)) (by have := rowStart_ge Nv w; omega)
            (by have := rowStart_ge Nv w; omega),
          call_val hca (s := rowStart Nv w + k) (by omega) (by have := rowStart_ge Nv w; omega)]
        exact hdone w hw1' hlt k hk
      · -- the current row
        subst heq
        rw [hdst k hk, hva, call_val hca (s := rowStart Nv wv + k) (by omega) (by have := rowStart_ge Nv wv; omega),
          call_val hca (s := rsu + k) (by omega) (by omega), hv1τ]
        have hy : val F r q.WS τ (rowStart Nv wv + k) = val F r q.WS σ (rowStart Nv wv + k) :=
          hrest _ (by omega) (by have := rowStart_ge Nv wv; omega)
            (by have := rowStart_ge Nv wv; omega) (by have := rowStart_ge Nv wv; omega)
            (by have := rowStart_ge Nv wv; omega) (Or.inr (le_refl _ |>.trans (by omega)))
        have hypv : val F r q.WS τ (rowStart Nv wv + pvv) =
            val F r q.WS σ (rowStart Nv wv + pvv) :=
          hrest _ (by omega) (by have := rowStart_ge Nv wv; omega)
            (by have := rowStart_ge Nv wv; omega) (by have := rowStart_ge Nv wv; omega)
            (by have := rowStart_ge Nv wv; omega) (Or.inr (by omega))
        have hvk : val F r q.WS τ (rsu + k) = val F r q.WS σ (rsu + k) :=
          hrest _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by rw [rowStart_succ]; omega))
        rw [hy, hypv, hvk]
    · intro s hs h1 h2 h3 h4 hout'
      simp only [vars_setVar, if_true] at hout'
      rw [val_setVar F r hwW]
      have hs' : s < rowStart Nv (uv + 1) ∨ rowStart Nv wv ≤ s := by
        rcases hout' with h | h
        · exact Or.inl h
        · right; rw [rowStart_succ] at h; omega
      have hsd : s < rowStart Nv wv ∨ rowStart Nv wv + Nv ≤ s := by
        rcases hout' with h | h
        · left; have := rowStart_mono (N := Nv) (show uv + 1 ≤ wv by omega); omega
        · right; rw [rowStart_succ] at h; exact h
      rw [hfrb s hs hsd h3 h4, call_val hca hs h2]
      exact hrest s hs h1 h2 h3 h4 hs'
    · intro a h1 h2; simp only [arrs_setVar]; rw [harrb a h1 h2, hca.arrays a h1 h2]
      exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinpb, hca.inp]; exact hinp
    · simp only [out_setVar]; rw [houtb, hca.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hJw, hcw⟩ := Run.while_count J (fun τ => cv - τ.vars q.w) (Pw - 4) hdefJ
    hstepJ hJ2
  have hcτw := hcfix τw hJw
  have hNτw := hNfix τw hJw
  obtain ⟨hSw, hw1w, hwcw, hregsw, hv1w, hdonew, hrestw, harrw, hinpw, houtw⟩ := hJw
  have hweq : τw.vars q.w = cv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hcτw]; omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [hcτw] at hcw; omega
  have hpτw : τw.vars q.pv = pvv := by
    rw [hregsw q.pv (hq.2 _ (by simp [RNames.list])) (Ne.symm hwp)
      (hq.ne_of (by intro h; simp [RNames.list, h])), hpv]
  have huτw : τw.vars q.u = uv := by
    rw [hregsw q.u (hq.2 _ (by simp [RNames.list])) (Ne.symm hwu)
      (hq.ne_of (by intro h; simp [RNames.list, h])), hu]
  -- the coefficient for the residual row
  have hxpv : (xE (.var q.pv)).evalB B τw = some (5 + pvv) := by
    unfold xE; exact evalB_plus_var (evalB_lit (by omega)) hpτw (by omega)
  obtain ⟨τx, hrx, hvx, hcx⟩ := slot_call F r M.mul_spec hSw (xE (.var q.pv)) (.lit 1) (.lit 2)
    hxpv (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hregsx : ∀ x ∈ q.list, τx.vars x = τw.vars x := call_regs hq hcx
  have hux : τx.vars q.u = uv := (hregsx q.u (by simp [RNames.list])).trans huτw
  have hSx : (rowBase q (.var q.u)).evalB B τx = some rsu := by
    refine evalB_rowBase q ?_ (by rw [hregsx q.N (by simp [RNames.list]), hNτw]) (by omega)
    rw [← hux]
    exact evalB_var (by rw [hux]; omega)
  obtain ⟨τf, hrf, hSf, hdstf, hfrf, hregsf, -, harrf, hinpf, houtf⟩ :=
    axpy_run M q hq (.lit 5) (rowBase q (.var q.u)) trivial (varsIn_rowBase q hVu) hcx.slots
      (evalB_lit (by omega)) hSx (by rw [hregsx q.N (by simp [RNames.list]), hNτw]) (by omega)
      (by omega) (le_refl 5) (by omega) (Or.inl (by have := rowStart_ge Nv uv; omega))
  refine ⟨τf, ?_, hSf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hr1.seq (hr2.seq (hrw.seq (hrx.seq hrf)))).mono ?_
    have e1 := rowE_size q (Expr.var q.u) (Expr.var q.pv)
    have e2 : (xE (Expr.var q.pv)).size = 3 := rfl
    have e3 : (Cond.lt (Expr.var q.w) (Expr.var q.c)).size = 3 := rfl
    simp only [Expr.size] at e1
    have hw2 : τ2.vars q.w = uv + 1 := by simp [τ2]
    rw [hw2, e1, e2, e3]
    simp only [Expr.size]
    have hPw : 4 ≤ Pw := by rw [hPwdef]; omega
    have hmul : Pw * (cv - (uv + 1)) ≤ Pw * cv := Nat.mul_le_mul_left _ (by omega)
    have hPw' : 1 + 3 + (Pw - 4) = Pw := by omega
    rw [hPw']
    unfold elimCost
    rw [← hPwdef]
    omega
  · intro w hw1 hw2 k hk
    have hrw : rowStart Nv w + Nv ≤ rowStart Nv cv := rowStart_lt hw2
    have hrw5 := rowStart_ge Nv w
    rw [hfrf (rowStart Nv w + k) (by omega) (Or.inr (by omega)) (by omega) (by omega),
      call_val hcx (s := rowStart Nv w + k) (by omega) (by omega),
      hdonew w hw1 (by rw [hweq]; exact hw2) k hk]
  · intro k hk
    rw [hdstf k hk, hvx, call_val hcx (s := 5 + k) (by omega) (by omega),
      call_val hcx (s := rsu + k) (by omega) (by omega), hv1w,
      hrestw (5 + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by have := rowStart_ge Nv (uv + 1); omega)),
      hrestw (5 + pvv) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by have := rowStart_ge Nv (uv + 1); omega)),
      hrestw (rsu + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by rw [rowStart_succ]; omega))]
  · intro s hs hsel
    have h5 : s < 5 ∨ 5 + Nv ≤ s := by
      rcases hsel with h | h | h
      · left; omega
      · right; exact h.1
      · right; have := rowStart_ge Nv cv; omega
    have h1 : s ≠ 1 := by rcases hsel with h | h | h <;> omega
    have h2 : s ≠ 2 := by rcases hsel with h | h | h <;> omega
    have h3 : s ≠ 3 := by rcases hsel with h | h | h <;> omega
    have h4 : s ≠ 4 := by rcases hsel with h | h | h <;> omega
    rw [hfrf s hs h5 h3 h4, call_val hcx hs h2]
    apply hrestw s hs h1 h2 h3 h4
    rcases hsel with h | h | h
    · left; have := rowStart_ge Nv (uv + 1); omega
    · left; exact h.2
    · right; rw [hweq]; exact h
  · intro x hx h1 h2
    rw [hregsf x hx h2, call_regs_all hcx x hx]; exact hregsw x hx h1 h2
  · intro a h1 h2
    rw [harrf a h1 h2, hcx.arrays a h1 h2, harrw a h1 h2]
  · rw [hinpf, hcx.inp, hinpw]
  · rw [houtf, hcx.out, houtw]

end Mathproof.Problem18ClaudeIMPElim20261001
end

-- Module 737/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPReduce20261001
section
/-!
# Gaussian reduction on the slot workspace

`reduceLoop` runs, for `u = 0, …, c - 1`, the pivot scan of row `u` over the first `n` columns
and, when a pivot is found, the elimination phase.  The residual row (slots `5 .. 5 + N`) ends
as `reduce (finRange n) (observe (castLE _)) rows x` of the verified functional elimination
(`reduce_run`), with the cost bounded linearly in the macro costs.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPReduce20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

/-- One row of the reduction. -/
def stepBody (M : FieldMacros F r) (q : RNames) : Com :=
  .seq (pivotLoop M q)
    (.seq (.ite (.eq (.var q.f) (.lit 1)) (elimPhase M q) .skip)
      (.assign q.u (plus (.var q.u) (.lit 1))))

/-- The reduction. -/
def reduceLoop (M : FieldMacros F r) (q : RNames) : Com :=
  .seq (.assign q.u (.lit 0)) (.while (.lt (.var q.u) (.var q.c)) (stepBody M q))

def stepCost (M : FieldMacros F r) (q : RNames) (Nv nv cv : ℕ) : ℕ :=
  pivotCost M nv + 10 + elimCost M q Nv cv

def reduceCost (M : FieldMacros F r) (q : RNames) (Nv nv cv : ℕ) : ℕ :=
  2 + (4 + stepCost M q Nv nv cv) * cv + 4

/-- The rows `u, u+1, …, c-1` of a slot valuation. -/
noncomputable def restRows (g : ℕ → K) (Nv cv u : ℕ) : List (Fin Nv → K) :=
  (List.range (cv - u)).map fun t => rowVec g (rowStart Nv (u + t)) Nv

theorem restRows_cons (g : ℕ → K) (Nv cv u : ℕ) (h : u < cv) :
    restRows g Nv cv u = rowVec g (rowStart Nv u) Nv :: restRows g Nv cv (u + 1) := by
  unfold restRows
  have hc : cv - u = (cv - (u + 1)) + 1 := by omega
  rw [hc, List.range_succ_eq_map, List.map_cons, List.map_map]
  rw [Nat.add_zero, List.cons.injEq]
  refine ⟨rfl, List.map_congr_left fun t _ => ?_⟩
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  rw [show u + (t + 1) = u + 1 + t by omega]

theorem restRows_end (g : ℕ → K) (Nv cv : ℕ) : restRows g Nv cv cv = [] := by
  simp [restRows]

theorem restRows_zero (g : ℕ → K) (Nv cv : ℕ) :
    restRows g Nv cv 0 = (List.range cv).map fun t => rowVec g (rowStart Nv t) Nv := by
  simp [restRows]

theorem reduce_cons_some {Nv nv : ℕ} (hnN : nv ≤ Nv) (v : Fin Nv → K) (vs : List (Fin Nv → K))
    (x : Fin Nv → K) (i : Fin nv)
    (h : pivot (List.finRange nv) (observe (Fin.castLE hnN)) v = some i) :
    reduce (List.finRange nv) (observe (Fin.castLE hnN)) (v :: vs) x =
      reduce (List.finRange nv) (observe (Fin.castLE hnN))
        (vs.map (eliminate (observe (Fin.castLE hnN)) i v))
        (eliminate (observe (Fin.castLE hnN)) i v x) := by
  simp only [reduce, h, LinearMap.comp_apply]

theorem reduce_cons_none {Nv nv : ℕ} (hnN : nv ≤ Nv) (v : Fin Nv → K) (vs : List (Fin Nv → K))
    (x : Fin Nv → K) (h : pivot (List.finRange nv) (observe (Fin.castLE hnN)) v = none) :
    reduce (List.finRange nv) (observe (Fin.castLE hnN)) (v :: vs) x =
      reduce (List.finRange nv) (observe (Fin.castLE hnN)) vs x := by
  simp only [reduce, h]

/-- **The reduction routine.** -/
theorem reduce_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) {B Sn : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) {Nv nv cv : ℕ} (hN : σ.vars q.N = Nv) (hn : σ.vars q.n = nv)
    (hc : σ.vars q.c = cv) (hnN : nv ≤ Nv) (hfit : rowStart Nv cv ≤ Sn)
    (hz : val F r q.WS σ 0 = 0) (hcB : cv < B) :
    ∃ τ, Run B (reduceLoop M q) σ τ (reduceCost M q Nv nv cv) ∧ Slots F r q.WS Sn B τ ∧
      rowVec (val F r q.WS τ) 5 Nv = reduce (List.finRange nv) (observe (Fin.castLE hnN))
        (restRows (val F r q.WS σ) Nv cv 0) (rowVec (val F r q.WS σ) 5 Nv) ∧
      (∀ s < Sn, (s = 0 ∨ rowStart Nv cv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ∉ q.moving → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have huS : q.u ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have huW : q.u ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hmov : ∀ x, x ∉ q.moving → x ≠ q.u ∧ x ≠ q.w ∧ x ≠ q.j ∧ x ≠ q.i ∧
      x ≠ q.pv ∧ x ≠ q.f := by
    intro x hx
    simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact hx
  set target := reduce (List.finRange nv) (observe (Fin.castLE hnN))
    (restRows (val F r q.WS σ) Nv cv 0) (rowVec (val F r q.WS σ) 5 Nv) with htarget
  let L : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.u ≤ cv ∧ (∀ x, x ∉ regNames r → x ∉ q.moving → τ.vars x = σ.vars x) ∧
    val F r q.WS τ 0 = 0 ∧
    reduce (List.finRange nv) (observe (Fin.castLE hnN))
      (restRows (val F r q.WS τ) Nv cv (τ.vars q.u)) (rowVec (val F r q.WS τ) 5 Nv) = target ∧
    (∀ s < Sn, rowStart Nv cv ≤ s → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hL0 : L (σ.setVar q.u 0) := by
    have hv0 : val F r q.WS (σ.setVar q.u 0) = val F r q.WS σ := by
      funext s; exact val_setVar F r huW σ 0 s
    refine ⟨Slots.setVar F r hS huS huW 0, by simp, ?_, by rw [hv0]; exact hz, ?_, ?_,
      fun _ _ _ => rfl, rfl, rfl⟩
    · intro x hx hxm
      simp only [vars_setVar, if_neg (hmov x hxm).1]
    · rw [hv0]; simp only [vars_setVar, eq_self_iff_true, if_true, ite_true]; try rfl
    · intro s _ _; rw [hv0]
  have hkeep : ∀ τ, L τ → τ.vars q.N = Nv ∧ τ.vars q.n = nv ∧ τ.vars q.c = cv := by
    intro τ hτ
    have h3 := hτ.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [h3 q.N (hq.2 _ (by simp [RNames.list])) (by
        simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h]),
          hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h]),
          hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h])⟩), hN]
    · rw [h3 q.n (hq.2 _ (by simp [RNames.list])) (by
        simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h]),
          hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h]),
          hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h])⟩), hn]
    · rw [h3 q.c (hq.2 _ (by simp [RNames.list])) (by
        simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h]),
          hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h]),
          hq.ne_of (by intro h; simp [RNames.list, h]), hq.ne_of (by intro h; simp [RNames.list, h])⟩), hc]
  have hdef : ∀ τ, L τ → ∃ v, (Cond.lt (.var q.u) (.var q.c)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [(hkeep τ hτ).2.2]; omega)
  have hstep : ∀ τ, L τ → (Cond.lt (.var q.u) (.var q.c)).evalB B τ = some true →
      ∃ τ', Run B (stepBody M q) τ τ' (stepCost M q Nv nv cv) ∧ L τ' ∧
        cv - τ'.vars q.u < cv - τ.vars q.u := by
    intro τ hτ hcond
    obtain ⟨hNτ, hnτ, hcτ⟩ := hkeep τ hτ
    obtain ⟨hSτ, hule, hregs, hzτ, hred, hhigh, harr, hinp, hout⟩ := hτ
    have hult : τ.vars q.u < cv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hcτ]; omega))] at hcond
      simp only [Option.some.injEq, decide_eq_true_eq] at hcond
      rw [hcτ] at hcond; exact hcond
    set uv := τ.vars q.u with huvdef
    have hfitu : rowStart Nv uv + Nv ≤ Sn := (rowStart_lt hult).trans hfit
    obtain ⟨τp, hrp, hSp, hvalp, hregsp, hscan, harrp, hinpp, houtp⟩ :=
      pivot_run M q hq hSτ rfl hNτ hnτ hnN hfitu hzτ (by omega)
    have hpiv := pivot_of_scan hnN (val F r q.WS τ) (rowStart Nv uv) (τp.vars q.f) (τp.vars q.pv)
      hscan
    have hui : q.u ≠ q.i := hq.ne_of (by intro h; simp [RNames.list, h])
    have huf : q.u ≠ q.f := hq.ne_of (by intro h; simp [RNames.list, h])
    have hup : q.u ≠ q.pv := hq.ne_of (by intro h; simp [RNames.list, h])
    have huw : q.u ≠ q.w := hq.ne_of (by intro h; simp [RNames.list, h])
    have huj : q.u ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
    have hNi : q.N ≠ q.i := hq.ne_of (by intro h; simp [RNames.list, h])
    have hNf : q.N ≠ q.f := hq.ne_of (by intro h; simp [RNames.list, h])
    have hNp : q.N ≠ q.pv := hq.ne_of (by intro h; simp [RNames.list, h])
    have hci : q.c ≠ q.i := hq.ne_of (by intro h; simp [RNames.list, h])
    have hcf : q.c ≠ q.f := hq.ne_of (by intro h; simp [RNames.list, h])
    have hcp : q.c ≠ q.pv := hq.ne_of (by intro h; simp [RNames.list, h])
    have hup' : τp.vars q.u = uv := hregsp q.u (hq.2 _ (by simp [RNames.list])) hui huf hup
    have hNp' : τp.vars q.N = Nv := by rw [hregsp q.N (hq.2 _ (by simp [RNames.list])) hNi hNf hNp, hNτ]
    have hcp' : τp.vars q.c = cv := by rw [hregsp q.c (hq.2 _ (by simp [RNames.list])) hci hcf hcp, hcτ]
    have hf01 : τp.vars q.f = 0 ∨ τp.vars q.f = 1 := by
      rcases hscan with ⟨h, _⟩ | ⟨h, _⟩
      · right; exact h
      · left; exact h
    have hfB : τp.vars q.f < B := by rcases hf01 with h | h <;> rw [h] <;> omega
    have hrestτ := restRows_cons (val F r q.WS τ) Nv cv uv hult
    have hcond_eval : (Cond.eq (.var q.f) (.lit 1)).evalB B τp =
        some (τp.vars q.f == 1) := evalB_condEq (evalB_var hfB) (evalB_lit (by omega))
    by_cases hf : τp.vars q.f = 1
    · -- a pivot: eliminate
      obtain ⟨hp, hpv⟩ := hpiv.1 hf
      have hnz : val F r q.WS τ (rowStart Nv uv + τp.vars q.pv) ≠ 0 := by
        rcases hscan with ⟨_, _, hne, _⟩ | ⟨h0, _⟩
        · exact hne
        · omega
      obtain ⟨τe, hre, hSe, hrows, hxe, hfre, hregse, harre, hinpe, houte⟩ :=
        elim_run M q hq hSp hup' hNp' hcp' rfl hult (by omega) hfit
          (by rw [hvalp]; exact hnz) hcB
      have hue : τe.vars q.u = uv := by rw [hregse q.u (hq.2 _ (by simp [RNames.list])) huw huj, hup']
      have hinc : (plus (.var q.u) (.lit 1)).evalB B τe = some (uv + 1) := by
        unfold plus
        rw [← hue]
        exact evalB_bin (evalB_var (by rw [hue]; omega)) (evalB_lit (by omega))
          (by change τe.vars q.u + 1 < B; rw [hue]; omega)
      have hct : (Cond.eq (.var q.f) (.lit 1)).evalB B τp = some true := by
        rw [hcond_eval, hf]; rfl
      refine ⟨τe.setVar q.u (uv + 1), ?_, ⟨Slots.setVar F r hSe huS huW _, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩, ?_⟩
      · refine (hrp.seq ((Run.ite_true hct hre).seq (Run.assign hinc))).mono ?_
        have e1 : (Cond.eq (Expr.var q.f) (Expr.lit 1)).size = 3 := rfl
        have e2 : (plus (Expr.var q.u) (Expr.lit 1)).size = 3 := rfl
        rw [e1, e2]; unfold stepCost; omega
      · simp only [vars_setVar, if_true]; omega
      · intro x hx hxm
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmov x hxm
        simp only [vars_setVar, if_neg h1]
        rw [hregse x hx h2 h3, hregsp x hx h4 h6 h5]; exact hregs x hx hxm
      · rw [val_setVar F r huW, hfre 0 (by omega) (Or.inl rfl), hvalp]; exact hzτ
      · have hlist : restRows (val F r q.WS (τe.setVar q.u (uv + 1))) Nv cv (uv + 1) =
            (restRows (val F r q.WS τ) Nv cv (uv + 1)).map
              (eliminate (observe (Fin.castLE hnN)) ⟨τp.vars q.pv, hp⟩
                (rowVec (val F r q.WS τ) (rowStart Nv uv) Nv)) := by
          unfold restRows
          rw [List.map_map]
          apply List.map_congr_left
          intro t ht
          have ht' := List.mem_range.mp ht
          simp only [Function.comp_apply]
          rw [elimVec_eq hnN]
          funext k
          simp only [rowVec, elimVec, Fin.coe_castLE]
          rw [val_setVar F r huW, hrows (uv + 1 + t) (by omega) (by omega) k.val k.isLt, hvalp,
            hvalp, hvalp, hvalp]
        have hxv : rowVec (val F r q.WS (τe.setVar q.u (uv + 1))) 5 Nv =
            eliminate (observe (Fin.castLE hnN)) ⟨τp.vars q.pv, hp⟩
              (rowVec (val F r q.WS τ) (rowStart Nv uv) Nv) (rowVec (val F r q.WS τ) 5 Nv) := by
          rw [elimVec_eq hnN]
          funext k
          simp only [rowVec, elimVec, Fin.coe_castLE]
          rw [val_setVar F r huW, hxe k.val k.isLt, hvalp, hvalp, hvalp, hvalp]
        have hu' : (τe.setVar q.u (uv + 1)).vars q.u = uv + 1 := by simp
        rw [hu', hlist, hxv, ← hred, hrestτ, reduce_cons_some hnN _ _ _ _ hpv]
      · intro s hs hge
        rw [val_setVar F r huW, hfre s hs (Or.inr (Or.inr hge)), hvalp]; exact hhigh s hs hge
      · intro a h1 h2
        simp only [arrs_setVar]; rw [harre a h1 h2, harrp a h1 h2]; exact harr a h1 h2
      · simp only [inp_setVar]; rw [hinpe, hinpp]; exact hinp
      · simp only [out_setVar]; rw [houte, houtp]; exact hout
      · simp only [vars_setVar, if_true]; omega
    · -- no pivot: skip
      have hnone := hpiv.2 hf
      have hinc : (plus (.var q.u) (.lit 1)).evalB B τp = some (uv + 1) := by
        unfold plus
        rw [← hup']
        exact evalB_bin (evalB_var (by rw [hup']; omega)) (evalB_lit (by omega))
          (by change τp.vars q.u + 1 < B; rw [hup']; omega)
      have hcf' : (Cond.eq (.var q.f) (.lit 1)).evalB B τp = some false := by
        rw [hcond_eval]
        rcases hf01 with h | h
        · rw [h]; rfl
        · exact absurd h hf
      refine ⟨τp.setVar q.u (uv + 1), ?_, ⟨Slots.setVar F r hSp huS huW _, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩, ?_⟩
      · refine (hrp.seq ((Run.ite_false hcf' Run.skip).seq (Run.assign hinc))).mono ?_
        have e1 : (Cond.eq (Expr.var q.f) (Expr.lit 1)).size = 3 := rfl
        have e2 : (plus (Expr.var q.u) (Expr.lit 1)).size = 3 := rfl
        rw [e1, e2]; unfold stepCost; omega
      · simp only [vars_setVar, if_true]; omega
      · intro x hx hxm
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmov x hxm
        simp only [vars_setVar, if_neg h1]
        rw [hregsp x hx h4 h6 h5]; exact hregs x hx hxm
      · rw [val_setVar F r huW, hvalp]; exact hzτ
      · have hv : val F r q.WS (τp.setVar q.u (uv + 1)) = val F r q.WS τ := by
          funext s; rw [val_setVar F r huW, hvalp]
        have hu' : (τp.setVar q.u (uv + 1)).vars q.u = uv + 1 := by simp
        rw [hu', hv, ← hred, hrestτ, reduce_cons_none hnN _ _ _ hnone]
      · intro s hs hge
        rw [val_setVar F r huW, hvalp]; exact hhigh s hs hge
      · intro a h1 h2
        simp only [arrs_setVar]; rw [harrp a h1 h2]; exact harr a h1 h2
      · simp only [inp_setVar]; rw [hinpp]; exact hinp
      · simp only [out_setVar]; rw [houtp]; exact hout
      · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hLf, hcf⟩ := Run.while_count L (fun τ => cv - τ.vars q.u)
    (stepCost M q Nv nv cv) hdef hstep hL0
  obtain ⟨hNf, hnf, hcf'⟩ := hkeep τf hLf
  obtain ⟨hSf, hulef, hregsf, hzf, hredf, hhighf, harrf, hinpf, houtf⟩ := hLf
  have hueq : τf.vars q.u = cv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hcf']; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hcf'] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, ?_, hregsf, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := q.u) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.u) (Expr.var q.c)).size = 3 := rfl
    rw [e1, e2]; unfold reduceCost; ring_nf; try omega
  · rw [hueq, restRows_end] at hredf
    simpa [reduce] using hredf
  · intro s hs hsel
    rcases hsel with h | h
    · rw [h, hzf, hz]
    · exact hhighf s hs h

end Mathproof.Problem18ClaudeIMPReduce20261001
end

-- Module 738/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPZero20261001
section
/-!
# Zero test of the residual row

`zeroTest`: `z := 1` if some entry of the residual row (slots `5 .. 5 + N`) is nonzero, else
`z = 0`; slot `0` holds zero and slot `1` is the unused output of the equality macro.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPZero20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def zeroBody (M : FieldMacros F r) (q : RNames) (z k : String) : Com :=
  .seq (mcall r q M.eq (plus (.lit 5) (.var k)) (.lit 0) (.lit 1))
    (.seq (.ite (.eq (.var r.flag) (.lit 1)) .skip (.assign z (.lit 1)))
      (.assign k (plus (.var k) (.lit 1))))

def zeroTest (M : FieldMacros F r) (q : RNames) (z k : String) : Com :=
  .seq (.assign z (.lit 0)) (.seq (.assign k (.lit 0))
    (.while (.lt (.var k) (.var q.N)) (zeroBody M q z k)))

def zeroCost (M : FieldMacros F r) (N : ℕ) : ℕ := 8 + (40 + M.costEq) * N

/-- **The zero test.** -/
theorem zero_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (z k : String)
    (hzS : z ∉ regNames r) (hkS : k ∉ regNames r) (hzk : z ≠ k) (hzW : z ≠ q.WS)
    (hkW : k ≠ q.WS) (hzN : z ≠ q.N) (hkN : k ≠ q.N)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {Nv : ℕ} (hN : σ.vars q.N = Nv)
    (hfit : 5 + Nv ≤ Sn) (hz : val F r q.WS σ 0 = 0) :
    ∃ τ, Run B (zeroTest M q z k) σ τ (zeroCost M Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ s, val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ z → x ≠ k → τ.vars x = σ.vars x) ∧
      (τ.vars z = 1 ↔ ∃ m < Nv, val F r q.WS σ (5 + m) ≠ 0) ∧ τ.vars z ≤ 1 ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hNB : Nv < B := by omega
  have hkA : k ≠ r.aBase := fun h => hkS (h ▸ by simp [regNames, scalarNames])
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ (∀ s, val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ x, x ∉ regNames r → x ≠ z → x ≠ k → τ.vars x = σ.vars x) ∧ τ.vars k ≤ Nv ∧
    (τ.vars z = 1 ↔ ∃ m < τ.vars k, val F r q.WS σ (5 + m) ≠ 0) ∧ τ.vars z ≤ 1 ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I ((σ.setVar z 0).setVar k 0) := by
    refine ⟨Slots.setVar F r (Slots.setVar F r hS hzS hzW 0) hkS hkW 0, ?_, ?_, ?_, ?_, ?_,
      fun _ _ _ => rfl, rfl, rfl⟩
    · intro s; rw [val_setVar F r hkW, val_setVar F r hzW]
    · intro x _ h1 h2; simp only [vars_setVar, if_neg h1, if_neg h2]
    · simp
    · simp only [vars_setVar, if_neg hzk, if_true]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨m, hm, _⟩; exact absurd hm (Nat.not_lt_zero m)
    · simp only [vars_setVar, if_neg hzk, if_true]; omega
  have hNfix : ∀ τ, I τ → τ.vars q.N = Nv := fun τ hτ => by
    rw [hτ.2.2.1 q.N hNS (Ne.symm hzN) (Ne.symm hkN), hN]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var k) (.var q.N)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.2.2.1; omega) (by rw [hNfix τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var k) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (zeroBody M q z k) τ τ' (36 + M.costEq) ∧ I τ' ∧
        Nv - τ'.vars k < Nv - τ.vars k := by
    intro τ hτ hc
    have hNτ := hNfix τ hτ
    obtain ⟨hSτ, hval, hregs, hkle, hzz, hz1, harr, hinp, hout⟩ := hτ
    have hkN' : τ.vars k < Nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNτ]; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hNτ] at hc; exact hc
    obtain ⟨τ1, hr1, hflag, he1⟩ := slot_eq F r M.eq_spec hSτ (plus (.lit 5) (.var k)) (.lit 0)
      (.lit 1) (evalB_plus_var (evalB_lit (by omega)) rfl (by omega)) (evalB_lit (by omega))
      (evalB_lit (by omega)) trivial trivial trivial (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hk1 : τ1.vars k = τ.vars k := eq_regs_all he1 k hkS
    have hz1' : τ1.vars z = τ.vars z := eq_regs_all he1 z hzS
    have hinc : (plus (.var k) (.lit 1)).evalB B τ1 = some (τ.vars k + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hk1]; exact evalB_var (by rw [hk1]; omega)) (evalB_lit (by omega))
        (by change τ.vars k + 1 < B; omega)
    have hz0 : val F r q.WS τ 0 = 0 := by rw [hval]; exact hz
    by_cases hzero : val F r q.WS σ (5 + τ.vars k) = 0
    · have hfl : τ1.vars r.flag = 1 := by
        rw [hflag, if_pos (by rw [hval, hz0]; exact hzero)]
      have hct : (Cond.eq (.var r.flag) (.lit 1)).evalB B τ1 = some true := by
        rw [evalB_condEq (evalB_var (by rw [hfl]; omega)) (evalB_lit (by omega)), hfl]; rfl
      have hinc' : (plus (.var k) (.lit 1)).evalB B τ1 = some (τ.vars k + 1) := hinc
      refine ⟨τ1.setVar k (τ.vars k + 1), ?_, ⟨Slots.setVar F r he1.slots hkS hkW _, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · refine (hr1.seq ((Run.ite_true hct Run.skip).seq (Run.assign hinc'))).mono ?_
        have e1 : (plus (Expr.lit 5) (Expr.var k)).size = 3 := rfl
        have e2 : (Cond.eq (Expr.var r.flag) (Expr.lit 1)).size = 3 := rfl
        have e3 : (plus (Expr.var k) (Expr.lit 1)).size = 3 := rfl
        rw [e1, e2, e3]; simp only [Expr.size]; omega
      · intro s; rw [val_setVar F r hkW, he1.vals, hval]
      · intro x hx h1 h2
        simp only [vars_setVar, if_neg h2]
        rw [eq_regs_all he1 x hx]; exact hregs x hx h1 h2
      · simp only [vars_setVar, if_true]; omega
      · simp only [vars_setVar, if_true, if_neg hzk, hz1']
        rw [hzz]
        constructor
        · rintro ⟨m, hm, hne⟩; exact ⟨m, by omega, hne⟩
        · rintro ⟨m, hm, hne⟩
          refine ⟨m, ?_, hne⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
          · exact h
          · exact absurd (h ▸ hzero) hne
      · simp only [vars_setVar, if_neg hzk, hz1']; exact hz1
      · intro a h1 h2; simp only [arrs_setVar]; rw [he1.arrays]; exact harr a h1 h2
      · simp only [inp_setVar]; rw [he1.inp]; exact hinp
      · simp only [out_setVar]; rw [he1.out]; exact hout
      · simp only [vars_setVar, if_true]; omega
    · have hfl : τ1.vars r.flag = 0 := by
        rw [hflag, if_neg (by rw [hval, hz0]; exact hzero)]
      have hcf : (Cond.eq (.var r.flag) (.lit 1)).evalB B τ1 = some false := by
        rw [evalB_condEq (evalB_var (by rw [hfl]; omega)) (evalB_lit (by omega)), hfl]; rfl
      set τ2 := τ1.setVar z 1
      have hk2 : τ2.vars k = τ.vars k := by simp only [τ2, vars_setVar, if_neg (Ne.symm hzk)]; exact hk1
      have hinc2 : (plus (.var k) (.lit 1)).evalB B τ2 = some (τ.vars k + 1) := by
        unfold plus
        exact evalB_bin (by rw [← hk2]; exact evalB_var (by rw [hk2]; omega)) (evalB_lit (by omega))
          (by change τ.vars k + 1 < B; omega)
      refine ⟨τ2.setVar k (τ.vars k + 1), ?_, ⟨Slots.setVar F r (Slots.setVar F r he1.slots hzS hzW _)
        hkS hkW _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · refine (hr1.seq ((Run.ite_false hcf (Run.assign (evalB_lit (by omega)))).seq
          (Run.assign hinc2))).mono ?_
        have e1 : (plus (Expr.lit 5) (Expr.var k)).size = 3 := rfl
        have e2 : (Cond.eq (Expr.var r.flag) (Expr.lit 1)).size = 3 := rfl
        have e3 : (plus (Expr.var k) (Expr.lit 1)).size = 3 := rfl
        rw [e1, e2, e3]; simp only [Expr.size]; omega
      · intro s; rw [val_setVar F r hkW, val_setVar F r hzW, he1.vals, hval]
      · intro x hx h1 h2
        simp only [τ2, vars_setVar, if_neg h1, if_neg h2]
        rw [eq_regs_all he1 x hx]; exact hregs x hx h1 h2
      · simp only [vars_setVar, if_true]; omega
      · simp only [τ2, vars_setVar, if_neg hzk, if_true]
        first
        | exact ⟨fun _ => ⟨τ.vars k, by omega, hzero⟩, fun _ => rfl⟩
        | exact ⟨τ.vars k, by omega, hzero⟩
        | exact iff_of_true trivial ⟨τ.vars k, by omega, hzero⟩
      · simp only [τ2, vars_setVar, if_neg hzk, if_true]; exact le_refl _
      · intro a h1 h2; simp only [τ2, arrs_setVar]; rw [he1.arrays]; exact harr a h1 h2
      · simp only [τ2, inp_setVar]; rw [he1.inp]; exact hinp
      · simp only [τ2, out_setVar]; rw [he1.out]; exact hout
      · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars k) (36 + M.costEq)
    hdef hstep hI0
  have hNf := hNfix τf hIf
  obtain ⟨hSf, hvalf, hregsf, hkf, hzzf, hz1f, harrf, hinpf, houtf⟩ := hIf
  have hkeq : τf.vars k = Nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hNf] at hcf; omega
  refine ⟨τf, ?_, hSf, hvalf, hregsf, by rw [hzzf, hkeq], hz1f, harrf, hinpf, houtf⟩
  refine ((Run.assign (x := z) (evalB_lit (σ := σ) (by omega : 0 < B))).seq
    ((Run.assign (x := k) (evalB_lit (σ := σ.setVar z 0) (by omega : 0 < B))).seq hrf)).mono ?_
  simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
  have e1 : (Expr.lit 0).size = 1 := rfl
  have e2 : (Cond.lt (Expr.var k) (Expr.var q.N)).size = 3 := rfl
  rw [e1, e2]; unfold zeroCost; ring_nf; try omega

end Mathproof.Problem18ClaudeIMPZero20261001
end

-- Module 739/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCopy20261001
section
/-!
# Row copies on the slot workspace

`copyLoop D S`: for `j < N`, `dst[j] := src[j]` with the copy macro; `dst = [dv, dv + N)` and
`src = [sv, sv + N)` are disjoint slot ranges given by expressions over registers that the loop
does not touch.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPCopy20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def copyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (mcall r q M.copy (plus S (.var q.j)) (plus S (.var q.j)) (plus D (.var q.j)))
    (.assign q.j (plus (.var q.j) (.lit 1)))

def copyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (copyBody M q D S))

def copyStep (M : FieldMacros F r) (D S : Expr) : ℕ := 30 + D.size + 2 * S.size + M.costPoint

def copyCost (M : FieldMacros F r) (D S : Expr) (N : ℕ) : ℕ :=
  2 + (4 + copyStep M D S) * N + 4

/-- **The row copy.** -/
theorem copy_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j) (D S : Expr) (hDp : VarsIn l D)
    (hSp : VarsIn l S) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    {dv sv Nv : ℕ} (hDv : D.evalB B σ = some dv) (hSv : S.evalB B σ = some sv)
    (hN : σ.vars q.N = Nv) (hdfit : dv + Nv ≤ Sn) (hsfit : sv + Nv ≤ Sn)
    (hds : dv + Nv ≤ sv ∨ sv + Nv ≤ dv) :
    ∃ τ, Run B (copyLoop M q D S) σ τ (copyCost M D S Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < Nv, val F r q.WS τ (dv + k) = val F r q.WS σ (sv + k)) ∧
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
      if k < τ.vars q.j then val F r q.WS σ (sv + k) else val F r q.WS σ (dv + k)) ∧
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
      ∃ τ', Run B (copyBody M q D S) τ τ' (copyStep M D S) ∧ I τ' ∧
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
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.copy_spec hSτ (plus S (.var q.j))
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
      rw [e1, e2, e3]; unfold copyStep; omega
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
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars q.j) (copyStep M D S)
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
    rw [e1, e2]; unfold copyCost; ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]

end Mathproof.Problem18ClaudeIMPCopy20261001
end

-- Module 740/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPLoad20261001
section
/-!
# Loading the chosen rows into the work rows

The chosen rows are stored in insertion order at slots `stStart N s + j`; the work rows of the
reduction sit at `rowStart N u + j`.  `loadChosen` copies store row `cc - 1 - u` to work row `u`
for `u < cc`, so the work rows list the chosen rows newest first (`load_run`).
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPLoad20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- Store row `s`. -/
def stStart (N s : ℕ) : ℕ := rowStart N N + s * N

/-- Input row `t`. -/
def inStart (N t : ℕ) : ℕ := rowStart N N + N * N + t * N

def nn (q : RNames) : Expr := .bin .mul (.var q.N) (.var q.N)

def stBase (q : RNames) (se : Expr) : Expr :=
  plus (plus (plus (.lit 5) (.var q.N)) (nn q)) (.bin .mul se (.var q.N))

def inBase (q : RNames) (te : Expr) : Expr :=
  plus (plus (plus (plus (.lit 5) (.var q.N)) (nn q)) (nn q)) (.bin .mul te (.var q.N))

theorem evalB_stBase {B : ℕ} {σ : Env} (q : RNames) {se : Expr} {sv Nv : ℕ}
    (hs : se.evalB B σ = some sv) (hN : σ.vars q.N = Nv) (hlt : stStart Nv sv < B) :
    (stBase q se).evalB B σ = some (stStart Nv sv) := by
  unfold stBase plus nn stStart rowStart at *
  have hNv : (Expr.var q.N).evalB B σ = some Nv := by
    rw [← hN]; exact evalB_var (by rw [hN]; nlinarith)
  have h1 : (Expr.bin .add (.lit 5) (.var q.N)).evalB B σ = some (5 + Nv) :=
    evalB_bin (evalB_lit (by omega)) hNv (by change 5 + Nv < B; nlinarith)
  have h2 : (Expr.bin .mul (.var q.N) (.var q.N)).evalB B σ = some (Nv * Nv) :=
    evalB_bin hNv hNv (by change Nv * Nv < B; nlinarith)
  have h3 : (Expr.bin .add (Expr.bin .add (.lit 5) (.var q.N))
      (Expr.bin .mul (.var q.N) (.var q.N))).evalB B σ = some (5 + Nv + Nv * Nv) :=
    evalB_bin h1 h2 (by change 5 + Nv + Nv * Nv < B; nlinarith)
  have h4 : (Expr.bin .mul se (.var q.N)).evalB B σ = some (sv * Nv) :=
    evalB_bin hs hNv (by change sv * Nv < B; nlinarith)
  exact evalB_bin h3 h4 (by change 5 + Nv + Nv * Nv + sv * Nv < B; nlinarith)

theorem evalB_inBase {B : ℕ} {σ : Env} (q : RNames) {te : Expr} {tv Nv : ℕ}
    (ht : te.evalB B σ = some tv) (hN : σ.vars q.N = Nv) (hlt : inStart Nv tv < B) :
    (inBase q te).evalB B σ = some (inStart Nv tv) := by
  unfold inBase plus nn inStart rowStart at *
  have hNv : (Expr.var q.N).evalB B σ = some Nv := by
    rw [← hN]; exact evalB_var (by rw [hN]; nlinarith)
  have h1 : (Expr.bin .add (.lit 5) (.var q.N)).evalB B σ = some (5 + Nv) :=
    evalB_bin (evalB_lit (by omega)) hNv (by change 5 + Nv < B; nlinarith)
  have h2 : (Expr.bin .mul (.var q.N) (.var q.N)).evalB B σ = some (Nv * Nv) :=
    evalB_bin hNv hNv (by change Nv * Nv < B; nlinarith)
  have h3 : (Expr.bin .add (Expr.bin .add (.lit 5) (.var q.N))
      (Expr.bin .mul (.var q.N) (.var q.N))).evalB B σ = some (5 + Nv + Nv * Nv) :=
    evalB_bin h1 h2 (by change 5 + Nv + Nv * Nv < B; nlinarith)
  have h3' : (Expr.bin .add (Expr.bin .add (Expr.bin .add (.lit 5) (.var q.N))
      (Expr.bin .mul (.var q.N) (.var q.N))) (Expr.bin .mul (.var q.N) (.var q.N))).evalB B σ =
      some (5 + Nv + Nv * Nv + Nv * Nv) :=
    evalB_bin h3 h2 (by change 5 + Nv + Nv * Nv + Nv * Nv < B; nlinarith)
  have h4 : (Expr.bin .mul te (.var q.N)).evalB B σ = some (tv * Nv) :=
    evalB_bin ht hNv (by change tv * Nv < B; nlinarith)
  exact evalB_bin h3' h4 (by change 5 + Nv + Nv * Nv + Nv * Nv + tv * Nv < B; nlinarith)

/-- `cc - 1 - u`. -/
def revIdx (q : RNames) (cc : String) : Expr :=
  .bin .sub (.bin .sub (.var cc) (.lit 1)) (.var q.u)

def loadBody (M : FieldMacros F r) (q : RNames) (cc : String) : Com :=
  .seq (copyLoop M q (rowBase q (.var q.u)) (stBase q (revIdx q cc)))
    (.assign q.u (plus (.var q.u) (.lit 1)))

def loadChosen (M : FieldMacros F r) (q : RNames) (cc : String) : Com :=
  .seq (.assign q.u (.lit 0)) (.while (.lt (.var q.u) (.var cc)) (loadBody M q cc))

def loadStep (M : FieldMacros F r) (q : RNames) (cc : String) (Nv : ℕ) : ℕ :=
  copyCost M (rowBase q (.var q.u)) (stBase q (revIdx q cc)) Nv + 4

def loadCost (M : FieldMacros F r) (q : RNames) (cc : String) (Nv ccv : ℕ) : ℕ :=
  2 + (4 + loadStep M q cc Nv) * ccv + 4

theorem stStart_ge (N s : ℕ) : rowStart N N ≤ stStart N s := by unfold stStart; omega

/-- **Loading the chosen rows.** -/
theorem load_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (cc : String)
    (hcS : cc ∉ regNames r) (hcj : cc ≠ q.j) (hcu : cc ≠ q.u) (hcW : cc ≠ q.WS)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {Nv ccv : ℕ} (hN : σ.vars q.N = Nv)
    (hcc : σ.vars cc = ccv) (hcN : ccv ≤ Nv) (hfit : stStart Nv Nv ≤ Sn) :
    ∃ τ, Run B (loadChosen M q cc) σ τ (loadCost M q cc Nv ccv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ u < ccv, ∀ k < Nv, val F r q.WS τ (rowStart Nv u + k) =
        val F r q.WS σ (stStart Nv (ccv - 1 - u) + k)) ∧
      (∀ s < Sn, (s < rowStart Nv 0 ∨ rowStart Nv ccv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.u → x ≠ q.j → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have huS : q.u ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have huW : q.u ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have huj : q.u ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNu : q.N ≠ q.u := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hrN : rowStart Nv Nv ≤ Sn := (stStart_ge Nv Nv).trans hfit
  have hNB : stStart Nv Nv < B := by omega
  have hNB2 : Nv < B := by have := hNB; unfold stStart rowStart at this; omega
  have hccB : ccv < B := by omega
  let l : List String := [q.N, q.u, cc]
  have hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j := by
    intro x hx
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hNS, hNj⟩
    · exact ⟨huS, huj⟩
    · exact ⟨hcS, hcj⟩
  have hNl : q.N ∈ l := by simp [l]
  have hul : q.u ∈ l := by simp [l]
  have hcl : cc ∈ l := by simp [l]
  let J : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.u ≤ ccv ∧
    (∀ x, x ∉ regNames r → x ≠ q.u → x ≠ q.j → τ.vars x = σ.vars x) ∧
    (∀ u < τ.vars q.u, ∀ k < Nv, val F r q.WS τ (rowStart Nv u + k) =
      val F r q.WS σ (stStart Nv (ccv - 1 - u) + k)) ∧
    (∀ s < Sn, (s < rowStart Nv 0 ∨ rowStart Nv (τ.vars q.u) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hJ0 : J (σ.setVar q.u 0) := by
    refine ⟨Slots.setVar F r hS huS huW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ h1 _; simp only [vars_setVar, if_neg h1]
    · intro u hu; simp at hu
    · intro s _ _; exact val_setVar F r huW σ 0 s
  have hfix : ∀ τ, J τ → τ.vars q.N = Nv ∧ τ.vars cc = ccv := fun τ hτ =>
    ⟨by rw [hτ.2.2.1 q.N hNS hNu hNj, hN], by rw [hτ.2.2.1 cc hcS hcu hcj, hcc]⟩
  have hdef : ∀ τ, J τ → ∃ v, (Cond.lt (.var q.u) (.var cc)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega)
      (by rw [(hfix τ hτ).2]; omega)
  have hstep : ∀ τ, J τ → (Cond.lt (.var q.u) (.var cc)).evalB B τ = some true →
      ∃ τ', Run B (loadBody M q cc) τ τ' (loadStep M q cc Nv) ∧ J τ' ∧
        ccv - τ'.vars q.u < ccv - τ.vars q.u := by
    intro τ hτ hc
    obtain ⟨hNτ, hcτ⟩ := hfix τ hτ
    obtain ⟨hSτ, hule, hregs, hdone, hrest, harr, hinp, hout⟩ := hτ
    have hult : τ.vars q.u < ccv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hcτ]; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hcτ] at hc; exact hc
    set uv := τ.vars q.u with huv
    have hsrc : stStart Nv (ccv - 1 - uv) + Nv ≤ stStart Nv Nv := by
      unfold stStart
      have := Nat.mul_le_mul_right Nv (show ccv - 1 - uv + 1 ≤ Nv by omega)
      rw [Nat.succ_mul] at this; omega
    have hdst : rowStart Nv uv + Nv ≤ rowStart Nv Nv := by
      unfold rowStart
      have := Nat.mul_le_mul_right Nv (show uv + 1 ≤ Nv by omega)
      rw [Nat.succ_mul] at this; omega
    have hD : (rowBase q (.var q.u)).evalB B τ = some (rowStart Nv uv) :=
      evalB_rowBase q (evalB_var (by omega)) hNτ (by omega)
    have hrev : (revIdx q cc).evalB B τ = some (ccv - 1 - uv) := by
      unfold revIdx
      have h1 : (Expr.bin .sub (.var cc) (.lit 1)).evalB B τ = some (ccv - 1) := by
        rw [← hcτ]; exact evalB_bin (evalB_var (by rw [hcτ]; omega))
          (evalB_lit (by omega)) (by change τ.vars cc - 1 < B; rw [hcτ]; omega)
      exact evalB_bin h1 (evalB_var (by omega))
        (by change ccv - 1 - uv < B; omega)
    have hSrc : (stBase q (revIdx q cc)).evalB B τ = some (stStart Nv (ccv - 1 - uv)) :=
      evalB_stBase q hrev hNτ (by omega)
    obtain ⟨τ1, hr1, hS1, hcp, hfr1, hregs1, -, harr1, hinp1, hout1⟩ :=
      copy_run M q hq l hl (rowBase q (.var q.u)) (stBase q (revIdx q cc))
        ⟨⟨trivial, hNl⟩, hul, hNl⟩
        ⟨⟨⟨trivial, hNl⟩, ⟨hNl, hNl⟩⟩, ⟨⟨⟨hcl, trivial⟩, hul⟩, hNl⟩⟩
        hSτ hD hSrc hNτ (by omega) (by omega)
        (Or.inl (by have := stStart_ge Nv (ccv - 1 - uv); omega))
    have hu1 : τ1.vars q.u = uv := hregs1 q.u huS huj
    have hinc : (plus (.var q.u) (.lit 1)).evalB B τ1 = some (uv + 1) := by
      unfold plus
      rw [← hu1]
      exact evalB_bin (evalB_var (by rw [hu1]; omega)) (evalB_lit (by omega))
        (by change τ1.vars q.u + 1 < B; rw [hu1]; omega)
    refine ⟨τ1.setVar q.u (uv + 1), ?_, ⟨Slots.setVar F r hS1 huS huW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono ?_
      have e : (plus (Expr.var q.u) (Expr.lit 1)).size = 3 := rfl
      rw [e]; unfold loadStep; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx h1 h2
      simp only [vars_setVar, if_neg h1]
      rw [hregs1 x hx h2]; exact hregs x hx h1 h2
    · intro u hu k hk
      simp only [vars_setVar, if_true] at hu
      rw [val_setVar F r huW]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · have hrw : rowStart Nv u + Nv ≤ rowStart Nv uv := by
          unfold rowStart
          have := Nat.mul_le_mul_right Nv (show u + 1 ≤ uv by omega)
          rw [Nat.succ_mul] at this; omega
        rw [hfr1 _ (by omega) (Or.inl (by omega))]
        exact hdone u hlt k hk
      · rw [heq, hcp k hk]
        apply hrest _ (by have := stStart_ge Nv (ccv - 1 - uv); omega)
        right
        have := stStart_ge Nv (ccv - 1 - uv)
        have hmono : rowStart Nv uv ≤ rowStart Nv Nv := by
          unfold rowStart; have := Nat.mul_le_mul_right Nv (show uv ≤ Nv by omega); omega
        omega
    · intro s hs hsel
      simp only [vars_setVar, if_true] at hsel
      rw [val_setVar F r huW]
      have hsel' : s < rowStart Nv 0 ∨ rowStart Nv uv ≤ s := by
        rcases hsel with h | h
        · exact Or.inl h
        · right; unfold rowStart at h ⊢; rw [Nat.succ_mul] at h; omega
      have hsd : s < rowStart Nv uv ∨ rowStart Nv uv + Nv ≤ s := by
        rcases hsel with h | h
        · left; unfold rowStart at h ⊢; omega
        · right; unfold rowStart at h ⊢; rw [Nat.succ_mul] at h; omega
      rw [hfr1 s hs hsd]
      exact hrest s hs hsel'
    · intro a h1 h2; simp only [arrs_setVar]; rw [harr1 a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinp1]; exact hinp
    · simp only [out_setVar]; rw [hout1]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hJf, hcf⟩ := Run.while_count J (fun τ => ccv - τ.vars q.u)
    (loadStep M q cc Nv) hdef hstep hJ0
  obtain ⟨hNf, hcf'⟩ := hfix τf hJf
  obtain ⟨hSf, hulef, hregsf, hdonef, hrestf, harrf, hinpf, houtf⟩ := hJf
  have hueq : τf.vars q.u = ccv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hcf']; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hcf'] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, ?_, hregsf, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := q.u) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.u) (Expr.var cc)).size = 3 := rfl
    rw [e1, e2]; unfold loadCost; ring_nf; try omega
  · intro u hu k hk; exact hdonef u (by rw [hueq]; exact hu) k hk
  · intro s hs hsel; rw [← hueq] at hsel; exact hrestf s hs hsel

end Mathproof.Problem18ClaudeIMPLoad20261001
end

-- Module 741/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCompress20261001
section
/-!
# The compression routine as an IMP program over the field macros

`compressCom M q cn` runs the verified functional `compress` (`Problem18PolynomialCompression`)
on dense rows stored in the slot workspace: for each input row it loads the chosen rows (newest
first) into the work rows, reduces the candidate against them, tests the residual for zero, and
stores the candidate when it is new.  `compress_run` proves that the stored rows, read newest
first, are exactly `(compress rows).1`, with a Run bound linear in the macro costs.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPCompress20261001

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
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18PolynomialCompression20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929

/-- Registers of the compression loop. -/
structure CNames where
  t : String
  cc : String
  R : String
  z : String
  k : String

def CNames.list (cn : CNames) : List String := [cn.t, cn.cc, cn.R, cn.z, cn.k]

structure CNames.Valid (r : FieldNames) (q : RNames) (cn : CNames) : Prop where
  nodup : (q.list ++ cn.list).Nodup
  avoid : ∀ x ∈ cn.list, x ∉ regNames r

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-- One candidate. -/
def candBody (M : FieldMacros F r) (q : RNames) (cn : CNames) : Com :=
  .seq (loadChosen M q cn.cc)
    (.seq (copyLoop M q (.lit 5) (inBase q (.var cn.t)))
      (.seq (.assign q.c (.var cn.cc))
        (.seq (.assign q.n (.var q.N))
          (.seq (reduceLoop M q)
            (.seq (zeroTest M q cn.z cn.k)
              (.seq (.ite (.eq (.var cn.z) (.lit 1))
                  (.seq (copyLoop M q (stBase q (.var cn.cc)) (inBase q (.var cn.t)))
                    (.assign cn.cc (plus (.var cn.cc) (.lit 1))))
                  .skip)
                (.assign cn.t (plus (.var cn.t) (.lit 1)))))))))

/-- **The compression program.** -/
def compressCom (M : FieldMacros F r) (q : RNames) (cn : CNames) : Com :=
  .seq (.assign cn.cc (.lit 0))
    (.seq (.assign cn.t (.lit 0)) (.while (.lt (.var cn.t) (.var cn.R)) (candBody M q cn)))

def candCost (M : FieldMacros F r) (q : RNames) (cn : CNames) (Nv : ℕ) : ℕ :=
  loadCost M q cn.cc Nv Nv + copyCost M (.lit 5) (inBase q (.var cn.t)) Nv + 4 +
    reduceCost M q Nv Nv Nv + zeroCost M Nv + 12 +
    copyCost M (stBase q (.var cn.cc)) (inBase q (.var cn.t)) Nv + 8

/-- The Run bound: `R` candidates, each a format polynomial in `N` times the macro costs. -/
def compressCost (M : FieldMacros F r) (q : RNames) (cn : CNames) (Nv Rv : ℕ) : ℕ :=
  4 + (4 + candCost M q cn Nv) * Rv + 4

theorem map_reverse_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).reverse.map f = (List.range n).map (fun u => f (n - 1 - u)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]

/-- The chosen rows stored in a state, newest first. -/
noncomputable def chosenOf (g : ℕ → K) (Nv ccv : ℕ) : List (Vector K Nv) :=
  (List.range ccv).reverse.map fun s => Vector.ofFn (rowVec g (stStart Nv s) Nv)

theorem loadCost_mono (M : FieldMacros F r) (q : RNames) (cc : String) (Nv : ℕ) {a b : ℕ}
    (h : a ≤ b) : loadCost M q cc Nv a ≤ loadCost M q cc Nv b := by
  unfold loadCost; have := Nat.mul_le_mul_left (4 + loadStep M q cc Nv) h; omega

theorem elimCost_mono (M : FieldMacros F r) (q : RNames) (Nv : ℕ) {a b : ℕ} (h : a ≤ b) :
    elimCost M q Nv a ≤ elimCost M q Nv b := by
  unfold elimCost
  have := Nat.mul_le_mul_left
    (60 + M.costMul + axpyCost M (rowBase q (.var q.w)) (rowBase q (.var q.u)) Nv) h
  omega

theorem reduceCost_mono (M : FieldMacros F r) (q : RNames) (Nv nv : ℕ) {a b : ℕ}
    (h : a ≤ b) : reduceCost M q Nv nv a ≤ reduceCost M q Nv nv b := by
  unfold reduceCost stepCost
  have h1 := elimCost_mono M q Nv h
  have h2 : (4 + (pivotCost M nv + 10 + elimCost M q Nv a)) * a ≤
      (4 + (pivotCost M nv + 10 + elimCost M q Nv b)) * b := Nat.mul_le_mul (by omega) h
  omega

theorem CNames.Valid.ne_of {q : RNames} {cn : CNames} (hc : cn.Valid r q) {x y : String}
    (h : x = y → ¬ (q.list ++ cn.list).Nodup) : x ≠ y := fun e => h e hc.1

/-- The registers the compression loop changes. -/
def movingC (q : RNames) (cn : CNames) : List String :=
  [q.u, q.w, q.j, q.i, q.pv, q.f, q.c, q.n, cn.t, cn.cc, cn.z, cn.k]

theorem inStart_zero (N : ℕ) : inStart N 0 = stStart N N := by
  unfold inStart stStart; ring

theorem stStart_succ_le {N s : ℕ} (h : s < N) : stStart N s + N ≤ inStart N 0 := by
  rw [inStart_zero]; unfold stStart
  have := Nat.mul_le_mul_right N (show s + 1 ≤ N by omega)
  rw [Nat.succ_mul] at this; omega

theorem inStart_le {N t R : ℕ} (h : t < R) : inStart N t + N ≤ inStart N R := by
  unfold inStart
  have := Nat.mul_le_mul_right N (show t + 1 ≤ R by omega)
  rw [Nat.succ_mul] at this; omega

theorem rowStart_le_N {N u : ℕ} (h : u ≤ N) : rowStart N u ≤ rowStart N N := by
  unfold rowStart; have := Nat.mul_le_mul_right N h; omega

theorem rowStart_N_le_st (N s : ℕ) : rowStart N N ≤ stStart N s := stStart_ge N s

theorem inStart_zero_le (N t : ℕ) : inStart N 0 ≤ inStart N t := by
  unfold inStart; have := Nat.zero_le (t * N); omega

theorem rowStart_le_inStart (N t : ℕ) : rowStart N N ≤ inStart N t := by
  unfold inStart; omega

theorem ofFn_read {N : ℕ} (v : Vector K N) :
    Vector.ofFn (Problem18ArrayElimination20260929.read v) = v := by
  ext i hi
  simp [Problem18ArrayElimination20260929.read]

theorem castLE_refl_eq (N : ℕ) : (Fin.castLE (le_refl N) : Fin N → Fin N) = id := by
  funext i; exact Fin.ext rfl

/-- The span test of `compress` in terms of `reduce`. -/
theorem spanCheck_fst_iff {Nv : ℕ} (ch : List (Vector K Nv)) (v : Vector K Nv) :
    (spanCheck ch v).1 = true ↔
      reduce (List.finRange Nv) (observe (Fin.castLE (le_refl Nv))) (ch.map read) (read v) = 0 := by
  rw [castLE_refl_eq]
  simp only [spanCheck, decide_eq_true_eq, reduceArray_read]

/-- One step of `selectRows`, on the first component. -/
theorem selectRows_cons_fst {Nv : ℕ} (ch : List (Vector K Nv)) (v : Vector K Nv)
    (rest : List (Vector K Nv)) :
    (selectRows ch (v :: rest)).1 =
      (selectRows (if (spanCheck ch v).1 then ch else v :: ch) rest).1 := by
  simp only [selectRows]

theorem selectRows_single {Nv : ℕ} (ch : List (Vector K Nv)) (v : Vector K Nv) :
    (selectRows ch [v]).1 = if (spanCheck ch v).1 then ch else v :: ch := by
  simp only [selectRows]

theorem chosenOf_length (g : ℕ → K) (Nv ccv : ℕ) : (chosenOf g Nv ccv).length = ccv := by
  simp [chosenOf]

theorem chosenOf_succ (g : ℕ → K) (Nv ccv : ℕ) :
    chosenOf g Nv (ccv + 1) =
      Vector.ofFn (rowVec g (stStart Nv ccv) Nv) :: chosenOf g Nv ccv := by
  simp [chosenOf, List.range_succ, List.reverse_append]

theorem chosenOf_congr {g h : ℕ → K} {Nv ccv : ℕ}
    (hgh : ∀ s < ccv, ∀ k < Nv, h (stStart Nv s + k) = g (stStart Nv s + k)) :
    chosenOf h Nv ccv = chosenOf g Nv ccv := by
  unfold chosenOf
  apply List.map_congr_left
  intro s hs
  have hs' : s < ccv := by simpa using hs
  congr 1
  funext k
  exact hgh s hs' k.val k.isLt

theorem chosenOf_read (g : ℕ → K) (Nv ccv : ℕ) :
    (chosenOf g Nv ccv).map read =
      (List.range ccv).map fun u => rowVec g (stStart Nv (ccv - 1 - u)) Nv := by
  unfold chosenOf
  rw [List.map_map, map_reverse_range]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply, read_ofFn]

set_option maxHeartbeats 4000000 in
/-- **The compression program computes `compress`.** -/
theorem compress_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (cn : CNames)
    (hc : cn.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {Nv : ℕ}
    (rows : List (Vector K Nv)) (hN : σ.vars q.N = Nv) (hR : σ.vars cn.R = rows.length)
    (hfit : inStart Nv rows.length ≤ Sn) (hz : val F r q.WS σ 0 = 0) (hRB : rows.length < B)
    (hin : ∀ t (ht : t < rows.length) (k : Fin Nv),
      val F r q.WS σ (inStart Nv t + k.val) = read (rows[t]'ht) k) :
    ∃ τ, Run B (compressCom M q cn) σ τ (compressCost M q cn Nv rows.length) ∧
      Slots F r q.WS Sn B τ ∧ τ.vars cn.cc = (compress rows).1.length ∧
      (compress rows).1 = chosenOf (val F r q.WS τ) Nv (τ.vars cn.cc) ∧
      (∀ s < Sn, (s = 0 ∨ inStart Nv 0 ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ∉ movingC q cn → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  classical
  set Rv := rows.length with hRv
  have hSB := hS.slots_word
  have hst : stStart Nv Nv ≤ Sn := by
    rw [← inStart_zero]; unfold inStart at hfit ⊢; omega
  have hSn5 : 5 + Nv ≤ Sn := by
    have h1 := rowStart_N_le_st Nv Nv; have h2 := rowStart_ge Nv Nv; omega
  -- register facts
  have hcS : ∀ x ∈ cn.list, x ∉ regNames r := hc.2
  have hqS : ∀ x ∈ q.list, x ∉ regNames r := hq.2
  have hccS : cn.cc ∉ regNames r := hcS _ (by simp [CNames.list])
  have htS : cn.t ∉ regNames r := hcS _ (by simp [CNames.list])
  have hzS : cn.z ∉ regNames r := hcS _ (by simp [CNames.list])
  have hkS : cn.k ∉ regNames r := hcS _ (by simp [CNames.list])
  have hRS : cn.R ∉ regNames r := hcS _ (by simp [CNames.list])
  have hcqS : q.c ∉ regNames r := hqS _ (by simp [RNames.list])
  have hnqS : q.n ∉ regNames r := hqS _ (by simp [RNames.list])
  have hNS : q.N ∉ regNames r := hqS _ (by simp [RNames.list])
  have d1 : cn.cc ≠ q.j := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d2 : cn.cc ≠ q.u := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d3 : cn.cc ≠ q.WS := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d4 : cn.t ≠ q.WS := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d5 : cn.z ≠ cn.k := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d6 : cn.z ≠ q.WS := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d7 : cn.k ≠ q.WS := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d8 : cn.z ≠ q.N := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d9 : cn.k ≠ q.N := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d10 : q.c ≠ q.WS := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d11 : q.n ≠ q.WS := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have d12 : q.c ≠ q.n := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have hmovC : ∀ x, x ∉ movingC q cn → x ≠ q.u ∧ x ≠ q.w ∧ x ≠ q.j ∧ x ≠ q.i ∧ x ≠ q.pv ∧
      x ≠ q.f ∧ x ≠ q.c ∧ x ≠ q.n ∧ x ≠ cn.t ∧ x ≠ cn.cc ∧ x ≠ cn.z ∧ x ≠ cn.k := by
    intro x hx
    simp only [movingC, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact hx
  have hNm : q.N ∉ movingC q cn := by
    simp only [movingC, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have hRm : cn.R ∉ movingC q cn := by
    simp only [movingC, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have hWm : q.WS ∉ movingC q cn := by
    simp only [movingC, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  -- the invariant
  let P : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars cn.t ≤ Rv ∧ τ.vars cn.cc ≤ Nv ∧
    (∀ x, x ∉ regNames r → x ∉ movingC q cn → τ.vars x = σ.vars x) ∧
    (∀ s < Sn, (s = 0 ∨ inStart Nv 0 ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (selectRows (chosenOf (val F r q.WS τ) Nv (τ.vars cn.cc)) (rows.drop (τ.vars cn.t))).1 =
      (selectRows [] rows).1 ∧
    LinearIndepOn K read {v | v ∈ chosenOf (val F r q.WS τ) Nv (τ.vars cn.cc)} ∧
    (chosenOf (val F r q.WS τ) Nv (τ.vars cn.cc)).Nodup ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have htcc : cn.t ≠ cn.cc := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
  have hP0 : P ((σ.setVar cn.cc 0).setVar cn.t 0) := by
    have hv0 : val F r q.WS ((σ.setVar cn.cc 0).setVar cn.t 0) = val F r q.WS σ := by
      funext s; rw [val_setVar F r d4, val_setVar F r d3]
    refine ⟨Slots.setVar F r (Slots.setVar F r hS hccS d3 0) htS d4 0, by simp, ?_, ?_, ?_, ?_,
      ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · simp [htcc.symm]
    · intro x _ hxm
      obtain ⟨-, -, -, -, -, -, -, -, h1, h2, -, -⟩ := hmovC x hxm
      simp only [vars_setVar, if_neg h1, if_neg h2]
    · intro s _ _; rw [hv0]
    · simp [htcc.symm, chosenOf]
    · simp [htcc.symm, chosenOf]
    · simp [htcc.symm, chosenOf]
  have hkeep : ∀ τ, P τ → τ.vars q.N = Nv ∧ τ.vars cn.R = Rv ∧ τ.vars q.WS = σ.vars q.WS :=
    fun τ hτ => ⟨by rw [hτ.2.2.2.1 q.N hNS hNm, hN], by rw [hτ.2.2.2.1 cn.R hRS hRm, hR],
      hτ.2.2.2.1 q.WS (hqS _ q.WS_mem) hWm⟩
  have hdef : ∀ τ, P τ → ∃ v, (Cond.lt (.var cn.t) (.var cn.R)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [(hkeep τ hτ).2.1]; omega)
  have hstep : ∀ τ, P τ → (Cond.lt (.var cn.t) (.var cn.R)).evalB B τ = some true →
      ∃ τ', Run B (candBody M q cn) τ τ' (candCost M q cn Nv) ∧ P τ' ∧
        Rv - τ'.vars cn.t < Rv - τ.vars cn.t := by
    intro τ hτ hcond
    obtain ⟨hNτ, hRτ, -⟩ := hkeep τ hτ
    obtain ⟨hSτ, htle, hccle, hregs, hkeepv, hsel, hind, hnd, harr, hinp, hout⟩ := hτ
    have htlt : τ.vars cn.t < Rv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hRτ]; omega))] at hcond
      simp only [Option.some.injEq, decide_eq_true_eq] at hcond
      rw [hRτ] at hcond; exact hcond
    obtain ⟨tv, htv⟩ : ∃ t, τ.vars cn.t = t := ⟨_, rfl⟩
    obtain ⟨ccv, hccv⟩ : ∃ c, τ.vars cn.cc = c := ⟨_, rfl⟩
    rw [htv] at htlt htle hsel
    rw [hccv] at hccle hsel hind hnd
    set g := val F r q.WS τ with hg
    set ch := chosenOf g Nv ccv with hch
    set v := rows[tv]'htlt with hv
    have hinv : ∀ k : Fin Nv, g (inStart Nv tv + k.val) = read v k := by
      intro k
      rw [hkeepv (inStart Nv tv + k.val) (by have := inStart_le (N := Nv) htlt; have := k.isLt; omega)
        (Or.inr (by have := inStart_zero_le Nv tv; omega))]
      exact hin tv htlt k
    have hinT : inStart Nv tv + Nv ≤ Sn := (inStart_le htlt).trans hfit
    -- (1) load the chosen rows
    obtain ⟨τ1, hr1, hS1, hload, hfr1, hregs1, harr1, hinp1, hout1⟩ :=
      load_run M q hq cn.cc hccS d1 d2 d3 hSτ hNτ hccv hccle hst
    -- (2) load the candidate into the residual row
    have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
    have hNu : q.N ≠ q.u := hq.ne_of (by intro h; simp [RNames.list, h])
    have htj : cn.t ≠ q.j := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have htu : cn.t ≠ q.u := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have hN1 : τ1.vars q.N = Nv := by rw [hregs1 q.N hNS hNu hNj, hNτ]
    have ht1 : τ1.vars cn.t = tv := (hregs1 cn.t htS htu htj).trans htv
    let l2 : List String := [q.N, cn.t]
    have hl2 : ∀ x ∈ l2, x ∉ regNames r ∧ x ≠ q.j := by
      intro x hx
      simp only [l2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hNS, hNj⟩
      · exact ⟨htS, htj⟩
    have hin1 : (inBase q (.var cn.t)).evalB B τ1 = some (inStart Nv tv) :=
      evalB_inBase q (by rw [← ht1]; exact evalB_var (by rw [ht1]; omega))
        hN1 (by omega)
    obtain ⟨τ2, hr2, hS2, hcpx, hfr2, hregs2, -, harr2, hinp2, hout2⟩ :=
      copy_run M q hq l2 hl2 (.lit 5) (inBase q (.var cn.t)) trivial
        (by simp [VarsIn, inBase, plus, nn, l2])
        hS1 (evalB_lit (by omega)) hin1 hN1 hSn5 hinT
        (Or.inl (by have := rowStart_le_inStart Nv tv; have := rowStart_ge Nv Nv; omega))
    -- (3) `c := cc`, `n := N`
    have hcc2 : τ2.vars cn.cc = ccv := by rw [hregs2 cn.cc hccS d1, hregs1 cn.cc hccS d2 d1, hccv]
    have hN2 : τ2.vars q.N = Nv := by rw [hregs2 q.N hNS hNj, hN1]
    have hcB : ccv < B := by have := stStart_ge Nv Nv; unfold rowStart at this; omega
    have hNB : Nv < B := by have := stStart_ge Nv Nv; unfold rowStart at this; omega
    have hr3a : Run B (.assign q.c (.var cn.cc)) τ2 (τ2.setVar q.c ccv) 2 := by
      have := Run.assign (x := q.c) (evalB_var (σ := τ2) (x := cn.cc) (B := B) (by rw [hcc2]; omega))
      rw [hcc2] at this; exact this
    have hN2' : (τ2.setVar q.c ccv).vars q.N = Nv := by
      simp only [vars_setVar, if_neg (hq.ne_of (by intro h; simp [RNames.list, h]) : q.N ≠ q.c)]
      exact hN2
    have hr3b : Run B (.assign q.n (.var q.N)) (τ2.setVar q.c ccv)
        ((τ2.setVar q.c ccv).setVar q.n Nv) 2 := by
      have := Run.assign (x := q.n) (evalB_var (σ := τ2.setVar q.c ccv) (x := q.N) (B := B)
        (by rw [hN2']; omega))
      rw [hN2'] at this; exact this
    set τ3 := (τ2.setVar q.c ccv).setVar q.n Nv with hτ3
    have hS3 : Slots F r q.WS Sn B τ3 := Slots.setVar F r (Slots.setVar F r hS2 hcqS d10 _) hnqS d11 _
    have hv3 : val F r q.WS τ3 = val F r q.WS τ2 := by
      funext s; rw [hτ3, val_setVar F r d11, val_setVar F r d10]
    have hNn : q.N ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
    have hN3 : τ3.vars q.N = Nv := by simp only [hτ3, vars_setVar, if_neg hNn]; exact hN2'
    have hn3 : τ3.vars q.n = Nv := by simp [hτ3]
    have hc3 : τ3.vars q.c = ccv := by simp [hτ3, d12]
    -- values seen by the reduction
    have hz3 : val F r q.WS τ3 0 = 0 := by
      rw [hv3, hfr2 0 (by omega) (Or.inl (by omega)), hfr1 0 (by omega)
        (Or.inl (by unfold rowStart; omega)), ← hg, hkeepv 0 (by omega) (Or.inl rfl)]
      exact hz
    have hrows3 : restRows (val F r q.WS τ3) Nv ccv 0 = ch.map read := by
      rw [restRows_zero, hch, chosenOf_read]
      apply List.map_congr_left
      intro u hu
      have hu' : u < ccv := List.mem_range.mp hu
      funext k
      have hru : rowStart Nv u + Nv ≤ rowStart Nv Nv := by
        have := rowStart_le_N (N := Nv) (show u + 1 ≤ Nv by omega)
        rw [rowStart_succ] at this; exact this
      simp only [rowVec]
      have hk := k.isLt
      have hru5 := rowStart_ge Nv u
      have hrNs := rowStart_N_le_st Nv Nv
      rw [hv3, hfr2 (rowStart Nv u + k.val) (by omega) (Or.inr (by omega)),
        hload u hu' k.val k.isLt]
    have hx3 : rowVec (val F r q.WS τ3) 5 Nv = read v := by
      funext k
      simp only [rowVec]
      have hk := k.isLt
      have h1 := rowStart_le_N (N := Nv) hccle
      have h2 := rowStart_le_inStart Nv tv
      rw [hv3, hcpx k.val k.isLt, hfr1 (inStart Nv tv + k.val) (by omega) (Or.inr (by omega))]
      exact hinv k
    -- (4) reduce
    have hrsc : rowStart Nv ccv ≤ Sn :=
      (rowStart_le_N hccle).trans ((rowStart_N_le_st Nv Nv).trans hst)
    obtain ⟨τ4, hr4, hS4, hres, hfr4, hregs4, harr4, hinp4, hout4⟩ :=
      reduce_run M q hq hS3 hN3 hn3 hc3 (le_refl Nv) hrsc hz3 hcB
    rw [hrows3, hx3] at hres
    have hmovR : ∀ x, x ∉ movingC q cn → x ∉ q.moving := by
      intro x hx hm
      apply hx
      simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [movingC, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    have hNmR : q.N ∉ q.moving := hmovR q.N hNm
    have hN4 : τ4.vars q.N = Nv := by rw [hregs4 q.N hNS hNmR, hN3]
    have hz4 : val F r q.WS τ4 0 = 0 := by rw [hfr4 0 (by omega) (Or.inl rfl)]; exact hz3
    -- (5) zero test
    obtain ⟨τ5, hr5, hS5, hval5, hregs5, hzz5, hz15, harr5, hinp5, hout5⟩ :=
      zero_run M q hq cn.z cn.k hzS hkS d5 d6 d7 d8 d9 hS4 hN4 (by omega) hz4
    have hspan : (spanCheck ch v).1 = true ↔ ¬ τ5.vars cn.z = 1 := by
      rw [spanCheck_fst_iff, ← hres, hzz5]
      constructor
      · rintro h ⟨m, hm, hne⟩
        apply hne
        have := congrFun h ⟨m, hm⟩
        simpa [rowVec] using this
      · intro h
        funext m
        by_contra hne
        exact h ⟨m.val, m.isLt, by simpa [rowVec] using hne⟩
    have hsel1 := hsel
    rw [List.drop_eq_getElem_cons htlt, selectRows_cons_fst] at hsel1
    have hnew_ind := selectedRows_independent ch [v] hind
    have hnew_nd := selectedRows_nodup ch [v] hnd
    rw [selectRows_single] at hnew_ind hnew_nd
    -- registers carried to τ5
    have hcz : cn.cc ≠ cn.z := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have hck : cn.cc ≠ cn.k := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have htz : cn.t ≠ cn.z := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have htk : cn.t ≠ cn.k := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have hccR : cn.cc ∉ q.moving := by
      simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have htR : cn.t ∉ q.moving := by
      simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have hcn : cn.cc ≠ q.n := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have hcc' : cn.cc ≠ q.c := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have htn : cn.t ≠ q.n := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have htc : cn.t ≠ q.c := hc.ne_of (by intro h; simp [RNames.list, CNames.list, h])
    have hcc5 : τ5.vars cn.cc = ccv := by
      rw [hregs5 cn.cc hccS hcz hck, hregs4 cn.cc hccS hccR]
      simp only [hτ3, vars_setVar, if_neg hcn, if_neg hcc']; exact hcc2
    have ht5 : τ5.vars cn.t = tv := by
      rw [hregs5 cn.t htS htz htk, hregs4 cn.t htS htR]
      simp only [hτ3, vars_setVar, if_neg htn, if_neg htc]
      rw [hregs2 cn.t htS htj]; exact ht1
    have hN5 : τ5.vars q.N = Nv := by rw [hregs5 q.N hNS (Ne.symm d8) (Ne.symm d9), hN4]
    have hz5B : τ5.vars cn.z < B := by have := hz15; omega
    have hcond5 : (Cond.eq (.var cn.z) (.lit 1)).evalB B τ5 = some (τ5.vars cn.z == 1) :=
      evalB_condEq (evalB_var hz5B) (evalB_lit (by omega))
    -- the values of τ5 on the store and the protected region
    have hv5 : ∀ s < Sn, (s = 0 ∨ rowStart Nv Nv ≤ s) → val F r q.WS τ5 s = g s := by
      intro s hs hsel'
      have h0 : s = 0 ∨ rowStart Nv ccv ≤ s := by
        rcases hsel' with h | h
        · exact Or.inl h
        · right; exact (rowStart_le_N hccle).trans h
      rw [hval5, hfr4 s hs h0, hv3]
      rcases hsel' with h | h
      · rw [h, hfr2 0 (by omega) (Or.inl (by omega)),
          hfr1 0 (by omega) (Or.inl (by unfold rowStart; omega))]
      · rw [hfr2 s hs (Or.inr (by have := rowStart_ge Nv Nv; omega)),
          hfr1 s hs (Or.inr ((rowStart_le_N hccle).trans h))]
    have ht5' : (plus (.var cn.t) (.lit 1)).evalB B τ5 = some (tv + 1) := by
      unfold plus
      rw [← ht5]
      exact evalB_bin (evalB_var (by rw [ht5]; omega)) (evalB_lit (by omega))
        (by change τ5.vars cn.t + 1 < B; rw [ht5]; omega)
    have hmovAll : ∀ x, x ∉ regNames r → x ∉ movingC q cn → τ5.vars x = σ.vars x := by
      intro x hx hxm
      obtain ⟨hxu, -, hxj, -, -, -, hxc, hxn, -, -, hxz, hxk⟩ := hmovC x hxm
      rw [hregs5 x hx hxz hxk, hregs4 x hx (hmovR x hxm)]
      simp only [hτ3, vars_setVar, if_neg hxn, if_neg hxc]
      rw [hregs2 x hx hxj, hregs1 x hx hxu hxj]
      exact hregs x hx hxm
    have hcost_load := loadCost_mono M q cn.cc Nv hccle
    have hcost_red := reduceCost_mono M q Nv Nv hccle
    by_cases hzv : τ5.vars cn.z = 1
    · -- a new row: store it
      have hsp : (spanCheck ch v).1 = false := by
        cases h : (spanCheck ch v).1
        · rfl
        · exact absurd hzv (hspan.mp h)
      rw [hsp] at hnew_ind hnew_nd hsel1
      simp only [Bool.false_eq_true, if_false] at hnew_ind hnew_nd hsel1
      have hlen : (v :: ch).length ≤ Nv := independent_rows_length _ hnew_ind hnew_nd
      have hccN : ccv + 1 ≤ Nv := by
        simp only [List.length_cons, hch, chosenOf_length] at hlen; exact hlen
      have hstc : stStart Nv ccv + Nv ≤ inStart Nv 0 := stStart_succ_le (by omega)
      have hcct : cn.cc ≠ cn.t := fun h => htcc h.symm
      let l6 : List String := [q.N, cn.cc, cn.t]
      have hl6 : ∀ x ∈ l6, x ∉ regNames r ∧ x ≠ q.j := by
        intro x hx
        simp only [l6, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hNS, hNj⟩
        · exact ⟨hccS, d1⟩
        · exact ⟨htS, htj⟩
      have hst5 : (stBase q (.var cn.cc)).evalB B τ5 = some (stStart Nv ccv) :=
        evalB_stBase q (by rw [← hcc5]; exact evalB_var (by rw [hcc5]; omega)) hN5
          (by have h1 := inStart_le (N := Nv) htlt; have h2 := inStart_zero_le Nv tv; omega)
      have hin5 : (inBase q (.var cn.t)).evalB B τ5 = some (inStart Nv tv) :=
        evalB_inBase q (by rw [← ht5]; exact evalB_var (by rw [ht5]; omega)) hN5 (by omega)
      obtain ⟨τ6, hr6, hS6, hcp6, hfr6, hregs6, -, harr6, hinp6, hout6⟩ :=
        copy_run M q hq l6 hl6 (stBase q (.var cn.cc)) (inBase q (.var cn.t))
          (by simp [VarsIn, stBase, plus, nn, l6]) (by simp [VarsIn, inBase, plus, nn, l6])
          hS5 hst5 hin5 hN5 (by have h1 := inStart_le (N := Nv) htlt; have h2 := inStart_zero_le Nv tv; omega)
          hinT (Or.inl (by have h1 := inStart_le (N := Nv) htlt; have h2 := inStart_zero_le Nv tv; omega))
      have hcc6 : τ6.vars cn.cc = ccv := by rw [hregs6 cn.cc hccS d1, hcc5]
      have ht6 : τ6.vars cn.t = tv := by rw [hregs6 cn.t htS htj, ht5]
      have hinc6 : (plus (.var cn.cc) (.lit 1)).evalB B τ6 = some (ccv + 1) := by
        unfold plus
        rw [← hcc6]
        exact evalB_bin (evalB_var (by rw [hcc6]; omega)) (evalB_lit (by omega))
          (by change τ6.vars cn.cc + 1 < B; rw [hcc6]; omega)
      set τ7 := τ6.setVar cn.cc (ccv + 1) with hτ7
      have ht7 : τ7.vars cn.t = tv := by simp only [hτ7, vars_setVar, if_neg htcc]; exact ht6
      have hinc7 : (plus (.var cn.t) (.lit 1)).evalB B τ7 = some (tv + 1) := by
        unfold plus
        rw [← ht7]
        exact evalB_bin (evalB_var (by rw [ht7]; omega)) (evalB_lit (by omega))
          (by change τ7.vars cn.t + 1 < B; rw [ht7]; omega)
      have hct : (Cond.eq (.var cn.z) (.lit 1)).evalB B τ5 = some true := by
        rw [hcond5, hzv]; rfl
      have hv8 : ∀ s, val F r q.WS (τ7.setVar cn.t (tv + 1)) s = val F r q.WS τ6 s := by
        intro s; rw [val_setVar F r d4, hτ7, val_setVar F r d3]
      have hinR : rowStart Nv Nv ≤ inStart Nv 0 := by
        have h1 := rowStart_N_le_st Nv Nv; rw [← inStart_zero] at h1; exact h1
      have hch' : chosenOf (val F r q.WS (τ7.setVar cn.t (tv + 1))) Nv (ccv + 1) = v :: ch := by
        rw [chosenOf_succ]
        congr 1
        · have hrv : rowVec (val F r q.WS (τ7.setVar cn.t (tv + 1))) (stStart Nv ccv) Nv =
              read v := by
            funext k
            simp only [rowVec]
            have hk := k.isLt
            have h2 := rowStart_le_inStart Nv tv
            rw [hv8, hcp6 k.val k.isLt, hv5 (inStart Nv tv + k.val) (by omega) (Or.inr (by omega))]
            exact hinv k
          rw [hrv]
          exact ofFn_read v
        · rw [hch]
          apply chosenOf_congr
          intro s hs k hk
          have hsN : stStart Nv s + Nv ≤ stStart Nv ccv := by
            unfold stStart
            have := Nat.mul_le_mul_right Nv (show s + 1 ≤ ccv by omega)
            rw [Nat.succ_mul] at this; omega
          have h3 := stStart_ge Nv s
          have h4 := inStart_zero_le Nv tv
          rw [hv8, hfr6 (stStart Nv s + k) (by omega) (Or.inl (by omega)),
            hv5 (stStart Nv s + k) (by omega) (Or.inr (by omega))]
      have hcc8 : (τ7.setVar cn.t (tv + 1)).vars cn.cc = ccv + 1 := by
        simp only [vars_setVar, if_neg hcct, hτ7, if_true]
      refine ⟨τ7.setVar cn.t (tv + 1), ?_, ⟨Slots.setVar F r (Slots.setVar F r hS6 hccS d3 _) htS d4 _,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · refine (hr1.seq (hr2.seq (hr3a.seq (hr3b.seq (hr4.seq (hr5.seq
          ((Run.ite_true hct (hr6.seq (Run.assign hinc6))).seq (Run.assign hinc7)))))))).mono ?_
        have e1 : (Cond.eq (Expr.var cn.z) (Expr.lit 1)).size = 3 := rfl
        have e2 : (plus (Expr.var cn.cc) (Expr.lit 1)).size = 3 := rfl
        have e3 : (plus (Expr.var cn.t) (Expr.lit 1)).size = 3 := rfl
        rw [e1, e2, e3]
        unfold candCost
        omega
      · simp only [vars_setVar, if_true]; omega
      · rw [hcc8]; exact hccN
      · intro x hx hxm
        obtain ⟨-, -, hxj, -, -, -, -, -, hxt, hxc, -, -⟩ := hmovC x hxm
        simp only [vars_setVar, if_neg hxt, hτ7, if_neg hxc]
        rw [hregs6 x hx hxj]; exact hmovAll x hx hxm
      · intro s hs hsel'
        have hsd : s < stStart Nv ccv ∨ stStart Nv ccv + Nv ≤ s := by
          rcases hsel' with h | h
          · left; rw [h]; have := stStart_ge Nv ccv; unfold rowStart at this; omega
          · right; omega
        have hsr : s = 0 ∨ rowStart Nv Nv ≤ s := by
          rcases hsel' with h | h
          · exact Or.inl h
          · right; omega
        rw [hv8, hfr6 s hs hsd, hv5 s hs hsr]
        exact hkeepv s hs hsel'
      · have ht8 : (τ7.setVar cn.t (tv + 1)).vars cn.t = tv + 1 := by simp
        rw [ht8, hcc8, hch']
        exact hsel1
      · rw [hcc8, hch']; exact hnew_ind
      · rw [hcc8, hch']; exact hnew_nd
      · intro a h1 h2
        simp only [hτ7, arrs_setVar]
        rw [harr6 a h1 h2, harr5 a h1 h2, harr4 a h1 h2, hτ3]
        simp only [arrs_setVar]
        rw [harr2 a h1 h2, harr1 a h1 h2]; exact harr a h1 h2
      · simp only [hτ7, inp_setVar]
        rw [hinp6, hinp5, hinp4, hτ3]; simp only [inp_setVar]; rw [hinp2, hinp1]; exact hinp
      · simp only [hτ7, out_setVar]
        rw [hout6, hout5, hout4, hτ3]; simp only [out_setVar]; rw [hout2, hout1]; exact hout
      · simp only [vars_setVar, if_true]; omega
    · -- in the span: nothing stored
      have hsp : (spanCheck ch v).1 = true := hspan.mpr hzv
      rw [hsp] at hnew_ind hnew_nd hsel1
      simp only [if_true] at hnew_ind hnew_nd hsel1
      have hcf : (Cond.eq (.var cn.z) (.lit 1)).evalB B τ5 = some false := by
        rw [hcond5]
        simp only [Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
        exact hzv
      have hv6 : ∀ s, val F r q.WS (τ5.setVar cn.t (tv + 1)) s = val F r q.WS τ5 s :=
        fun s => val_setVar F r d4 τ5 _ s
      have hch' : chosenOf (val F r q.WS (τ5.setVar cn.t (tv + 1))) Nv ccv = ch := by
        rw [hch]
        apply chosenOf_congr
        intro s hs k hk
        have hsN : stStart Nv s + Nv ≤ inStart Nv 0 := stStart_succ_le (by omega)
        have h3 := stStart_ge Nv s
        have h4 := inStart_zero_le Nv tv
        rw [hv6, hv5 (stStart Nv s + k) (by omega) (Or.inr (by omega))]
      have hcc6 : (τ5.setVar cn.t (tv + 1)).vars cn.cc = ccv := by
        simp only [vars_setVar, if_neg (Ne.symm htcc)]; exact hcc5
      refine ⟨τ5.setVar cn.t (tv + 1), ?_, ⟨Slots.setVar F r hS5 htS d4 _, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩, ?_⟩
      · refine (hr1.seq (hr2.seq (hr3a.seq (hr3b.seq (hr4.seq (hr5.seq
          ((Run.ite_false hcf Run.skip).seq (Run.assign ht5')))))))).mono ?_
        have e1 : (Cond.eq (Expr.var cn.z) (Expr.lit 1)).size = 3 := rfl
        have e3 : (plus (Expr.var cn.t) (Expr.lit 1)).size = 3 := rfl
        rw [e1, e3]
        unfold candCost
        omega
      · simp only [vars_setVar, if_true]; omega
      · rw [hcc6]; exact hccle
      · intro x hx hxm
        obtain ⟨-, -, -, -, -, -, -, -, hxt, -, -, -⟩ := hmovC x hxm
        simp only [vars_setVar, if_neg hxt]
        exact hmovAll x hx hxm
      · intro s hs hsel'
        rw [hv6, hv5 s hs (by
          rcases hsel' with h | h
          · exact Or.inl h
          · right
            have h1 := rowStart_N_le_st Nv Nv; rw [← inStart_zero] at h1; omega)]
        exact hkeepv s hs hsel'
      · have ht6' : (τ5.setVar cn.t (tv + 1)).vars cn.t = tv + 1 := by simp
        rw [ht6', hcc6, hch']
        exact hsel1
      · rw [hcc6, hch']; exact hnew_ind
      · rw [hcc6, hch']; exact hnew_nd
      · intro a h1 h2
        simp only [arrs_setVar]
        rw [harr5 a h1 h2, harr4 a h1 h2, hτ3]
        simp only [arrs_setVar]
        rw [harr2 a h1 h2, harr1 a h1 h2]; exact harr a h1 h2
      · simp only [inp_setVar]
        rw [hinp5, hinp4, hτ3]; simp only [inp_setVar]; rw [hinp2, hinp1]; exact hinp
      · simp only [out_setVar]
        rw [hout5, hout4, hτ3]; simp only [out_setVar]; rw [hout2, hout1]; exact hout
      · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hPf, hcf⟩ := Run.while_count P (fun τ => Rv - τ.vars cn.t)
    (candCost M q cn Nv) hdef hstep hP0
  obtain ⟨hNf, hRf, -⟩ := hkeep τf hPf
  obtain ⟨hSf, htf, hccf, hregsf, hkeepf, hself, -, -, harrf, hinpf, houtf⟩ := hPf
  have hteq : τf.vars cn.t = Rv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hRf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hRf] at hcf; omega
  rw [hteq, List.drop_eq_nil_of_le (le_of_eq hRv.symm)] at hself
  simp only [selectRows] at hself
  have hcomp : (compress rows).1 = chosenOf (val F r q.WS τf) Nv (τf.vars cn.cc) := by
    unfold compress; rw [← hself]
  refine ⟨τf, ?_, hSf, ?_, hcomp, hkeepf, hregsf, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := cn.cc) (evalB_lit (σ := σ) (by omega : 0 < B))).seq
      ((Run.assign (x := cn.t) (evalB_lit (σ := σ.setVar cn.cc 0) (by omega : 0 < B))).seq
        hrf)).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var cn.t) (Expr.var cn.R)).size = 3 := rfl
    rw [e1, e2]; unfold compressCost; ring_nf; try omega
  · rw [hcomp, chosenOf_length]

end Mathproof.Problem18ClaudeIMPCompress20261001
end

-- Module 742/1686: Mathproof.Meta.Problem18IMPFieldPrimitives20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldPrimitives20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldMultiplicationLoop20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPower20261001
open Problem18IMPFieldPowerInitialization20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- A concrete coefficient-memory invariant, independent of the operation pointers. -/
structure ValidMemory (B : Nat) (σ : Env) : Prop where
  degree : σ.vars canonical.e=F.e
  prime : σ.vars canonical.p=F.p
  arithmetic_word : (F.p+1)^2<B
  inverse_word : (F.p+1)^(F.e+1)<B
  memory_word : (σ.arrs canonical.mem).length<B
  scratch_word : (σ.arrs canonical.scratch).length<B
  scratch_fit : 5*F.e ≤ (σ.arrs canonical.scratch).length
  modulus_fit : σ.vars canonical.modBase+F.e ≤ (σ.arrs canonical.mem).length
  modulus_value : ∀i:Fin F.e,sourceCoeff σ canonical.mem canonical.modBase i.val=(F.modulus i).val
  coefficients : ∀j<(σ.arrs canonical.mem).length,(σ.arrs canonical.mem).getD j 0<F.p

abbrev Fits (σ : Env) (base : Nat) : Prop := base+F.e ≤ (σ.arrs canonical.mem).length
abbrev Disjoint (a b : Nat) : Prop := a+F.e ≤ b ∨ b+F.e ≤ a

def scratchRegisters : List String :=
  clobberedRegisters canonical true ++ [canonical.i,canonical.j,canonical.k,canonical.value]

def Preserves (σ τ : Env) : Prop :=
  (∀x,x∉scratchRegisters → τ.vars x=σ.vars x) ∧
  (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
  (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

variable {F} {B : Nat} {σ τ : Env}

theorem ValidMemory.slice_canonical (h : ValidMemory F B σ) (a : Nat) (ha : Fits F σ a) :
    Canonical F (slice F σ canonical a) := by
  intro i
  exact h.coefficients (a+i.val) (by have hi:=i.isLt; omega)

theorem ValidMemory.degree_word (h : ValidMemory F B σ) : F.e<B := by
  have hf:=h.scratch_fit
  have hw:=h.scratch_word
  omega

theorem ValidMemory.powerInput (h : ValidMemory F B σ)
    (ha : Fits F σ (σ.vars canonical.aBase)) (ho : Fits F σ (σ.vars canonical.outBase)) :
    PowerInput F canonical B σ := by
  exact {
    degree:=h.degree,prime:=h.prime,separate:=by decide,
    outer_names:=canonical_valid.1,inner_names:=canonical_innerNames,
    private_names:=canonical_privateNames,arithmetic_word:=h.arithmetic_word,
    memory_word:=h.memory_word,scratch_word:=h.scratch_word,scratch_fit:=h.scratch_fit,
    modulus_fit:=h.modulus_fit,modulus_value:=h.modulus_value,
    first_fit:=ha,first_canonical:=h.slice_canonical _ ha,output_fit:=ho }

theorem ValidMemory.pointInput (h : ValidMemory F B σ)
    (ha : Fits F σ (σ.vars canonical.aBase)) (hb : Fits F σ (σ.vars canonical.bBase))
    (ho : Fits F σ (σ.vars canonical.outBase))
    (hoa : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.aBase))
    (hob : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.bBase)) :
    PointInput F canonical B σ := by
  exact {
    degree:=h.degree,prime:=h.prime,names:=by decide,
    degree_word:=by rw [h.degree]; exact h.degree_word,
    arithmetic_word:=by rw [h.prime]; exact h.arithmetic_word,
    memory_word:=h.memory_word,
    first_fits:=by rw [h.degree]; exact ha,
    second_fits:=by rw [h.degree]; exact hb,
    output_fits:=by rw [h.degree]; exact ho,
    first_disjoint:=by rw [h.degree]; exact hoa,
    second_disjoint:=by rw [h.degree]; exact hob,
    first_canonical:=h.slice_canonical _ ha,second_canonical:=h.slice_canonical _ hb }

theorem ValidMemory.mulInput (h : ValidMemory F B σ)
    (ha : Fits F σ (σ.vars canonical.aBase)) (hb : Fits F σ (σ.vars canonical.bBase))
    (ho : Fits F σ (σ.vars canonical.outBase)) : MulInput canonical canonical.mem B σ := by
  refine {
    scalar_names:=canonical_valid.1,degree_pos:=by rw [h.degree]; exact F.degree_pos,
    arithmetic_word:=by rw [h.prime]; exact h.arithmetic_word,
    memory_word:=h.memory_word,modulus_word:=h.memory_word,scratch_word:=h.scratch_word,
    scratch_fit:=by rw [h.degree]; have hh:=h.scratch_fit; omega,
    first_fit:=by rw [h.degree]; exact ha,
    second_fit:=by rw [h.degree]; exact hb,
    modulus_fit:=by rw [h.degree]; exact h.modulus_fit,
    output_fit:=by rw [h.degree]; exact ho,
    first_separate:=Or.inl (by decide),second_separate:=Or.inl (by decide),
    modulus_separate:=Or.inl (by decide),output_separate:=Or.inl (by decide),
    coefficients:=?_ }
  intro j hj
  rw [h.degree] at hj
  rw [h.prime]
  exact ⟨h.coefficients _ (by omega),h.coefficients _ (by omega),
    h.coefficients _ (by have hh:=h.modulus_fit; omega)⟩

/-- The preserved cells and computed output suffice to re-establish the full invariant. -/
theorem ValidMemory.after (h : ValidMemory F B σ) (hf : Preserves σ τ)
    (hm : MemoryFrame F.e canonical σ τ)
    (hc : Canonical F (slice F τ canonical (σ.vars canonical.outBase)))
    (hd : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.modBase)) :
    ValidMemory F B τ := by
  have hp : τ.vars canonical.p=σ.vars canonical.p:=hf.1 _ (by decide)
  have he : τ.vars canonical.e=σ.vars canonical.e:=hf.1 _ (by decide)
  have hmod : τ.vars canonical.modBase=σ.vars canonical.modBase:=hf.1 _ (by decide)
  refine {
    degree:=he.trans h.degree,prime:=hp.trans h.prime,
    arithmetic_word:=h.arithmetic_word,inverse_word:=h.inverse_word,
    memory_word:=by rw [hf.2.2.1]; exact h.memory_word,
    scratch_word:=by rw [hf.2.2.1]; exact h.scratch_word,
    scratch_fit:=by rw [hf.2.2.1]; exact h.scratch_fit,
    modulus_fit:=by rw [hmod,hf.2.2.1]; exact h.modulus_fit,
    modulus_value:=?_,coefficients:=?_ }
  · intro i
    unfold sourceCoeff
    rw [hmod,hm]
    · exact h.modulus_value i
    · have hi:=i.isLt; have hh:=h.modulus_fit; omega
    · have hi:=i.isLt; rcases hd with hd|hd <;> omega
  · intro j hj
    rw [hf.2.2.1] at hj
    by_cases hlo : j<σ.vars canonical.outBase
    · rw [hm j hj (Or.inl hlo)]; exact h.coefficients j hj
    by_cases hhi : σ.vars canonical.outBase+F.e ≤ j
    · rw [hm j hj (Or.inr hhi)]; exact h.coefficients j hj
    have hi : j-σ.vars canonical.outBase<F.e:=by omega
    have hh:=hc ⟨j-σ.vars canonical.outBase,hi⟩
    change (τ.arrs canonical.mem).getD (σ.vars canonical.outBase+(j-σ.vars canonical.outBase)) 0<F.p at hh
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hlo)] using hh

inductive Primitive where
  | point (op : PointOp)
  | multiply
  | power
  | inverse

def Primitive.code : Primitive → Com
  | .point op=>pointRoutine canonical op
  | .multiply=>mulRoutine canonical
  | .power=>powRoutine canonical
  | .inverse=>invRoutine canonical

def Primitive.value (op : Primitive) (q : Nat) (a b : K) : K :=
  match op with
  | .point p=>fieldValue p a b
  | .multiply=>a*b
  | .power=>a^q
  | .inverse=>a⁻¹

def Primitive.cost (op : Primitive) (F : FieldPresentation K) (q : Nat) : Nat :=
  match op with
  | .point _=>1000*(F.e+1)
  | .multiply=>10000*(F.e+1)^2
  | .power=>100000*(F.e+1)^2*(q.size+1)
  | .inverse=>1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)

theorem primitive_preserves (op : Primitive) {cost : Nat}
    (hr : Run B op.code σ τ cost) : Preserves σ τ := by
  cases op with
  | point op =>
    have hf:=run_frame hr
    refine ⟨?_,?_,hf.2.2.1,?_,?_⟩
    · intro x hx
      apply hf.1 x
      simp only [Primitive.code,scalarWrites,pointRoutine,pointBody,Finset.mem_union,
        Finset.mem_singleton,Finset.notMem_empty,or_false,false_or,or_self]
      intro hxi
      subst x
      exact hx (by simp [scratchRegisters])
    · intro arr hm hs
      apply hf.2.1 arr
      simp [Primitive.code,arrayWrites,pointRoutine,pointBody,hm]
    · apply hf.2.2.2.1
      simp [Primitive.code,noRead,pointRoutine,pointBody]
    · apply hf.2.2.2.2
      simp [Primitive.code,Com.NoWrite,pointRoutine,pointBody]
  | multiply =>
    have hf:=run_frame hr
    refine ⟨?_,?_,hf.2.2.1,?_,?_⟩
    · intro x hx
      apply hf.1 x
      simp only [scratchRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
      simp only [Primitive.code,scalarWrites,mulRoutine,mulCore,initAccumulator,hornerIteration,
        storeLoop,storeBody,workNames,finishNames,Finset.mem_union,Finset.mem_singleton,
        Finset.notMem_empty,or_false,false_or,not_or]
      tauto
    · intro arr hm hs
      apply hf.2.1 arr
      simp [Primitive.code,arrayWrites,mulRoutine,mulCore,initAccumulator,hornerIteration,
        storeLoop,storeBody,workNames,finishNames,hm,hs]
    · apply hf.2.2.2.1
      simp [Primitive.code,noRead,mulRoutine,mulCore,initAccumulator,hornerIteration,storeLoop,storeBody]
    · apply hf.2.2.2.2
      simp [Primitive.code,Com.NoWrite,mulRoutine,mulCore,initAccumulator,hornerIteration,storeLoop,storeBody]
  | power =>
    have hf:=power_inverse_frame canonical false hr
    refine ⟨?_,hf.2⟩
    intro x hx
    apply hf.1 x
    intro hh
    apply hx
    simp only [scratchRegisters,List.mem_append]
    left
    simp only [clobberedRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto
  | inverse =>
    have hf:=power_inverse_frame canonical true hr
    refine ⟨?_,hf.2⟩
    intro x hx
    apply hf.1 x
    intro hh
    exact hx (List.mem_append_left _ hh)

/-- Execution and field semantics of each literal macro, with the exact output-cell frame. -/
theorem primitive_run (op : Primitive) (h : ValidMemory F B σ)
    (ha : Fits F σ (σ.vars canonical.aBase)) (hb : Fits F σ (σ.vars canonical.bBase))
    (ho : Fits F σ (σ.vars canonical.outBase))
    (hoa : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.aBase))
    (hob : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.bBase))
    (hex : σ.vars canonical.exp<B) :
    ∃τ,Run B op.code σ τ (op.cost F (σ.vars canonical.exp)) ∧
      decode F (slice F τ canonical (σ.vars canonical.outBase))=
        op.value (σ.vars canonical.exp)
          (decode F (slice F σ canonical (σ.vars canonical.aBase)))
          (decode F (slice F σ canonical (σ.vars canonical.bBase))) ∧
      Canonical F (slice F τ canonical (σ.vars canonical.outBase)) ∧
      MemoryFrame F.e canonical σ τ ∧ Preserves σ τ := by
  cases op with
  | point op =>
    have hi:=h.pointInput ha hb ho hoa hob
    obtain ⟨τ,hr,hv,hc,hrest⟩:=pointRoutine_correct F canonical op σ hi
    have hp : 0<σ.vars canonical.p:=by rw [h.prime]; exact F.prime.pos
    have hcoeff : ∀j<σ.vars canonical.e,
        (σ.arrs canonical.mem).getD (σ.vars canonical.aBase+j) 0<σ.vars canonical.p ∧
        (σ.arrs canonical.mem).getD (σ.vars canonical.bBase+j) 0<σ.vars canonical.p := by
      intro j hj
      rw [h.degree] at hj
      rw [h.prime]
      exact ⟨h.coefficients _ (by omega),h.coefficients _ (by omega)⟩
    have hknown:=pointRoutine_run (B:=B) canonical op σ hi.names hp hi.degree_word
      hi.arithmetic_word hi.memory_word hi.first_fits hi.second_fits hi.output_fits
      hi.first_disjoint hi.second_disjoint hcoeff
    have heq : τ=pointState σ canonical (resultValues σ canonical op) (σ.vars canonical.e) := by
      obtain ⟨k,hk,hkstep⟩:=hr.bigStep
      obtain ⟨l,hl,hlstep⟩:=hknown.bigStep
      exact (hkstep.unique hlstep).1
    refine ⟨τ,hr,hv,hc,?_,primitive_preserves (.point op) hr⟩
    intro j hj hsep
    rw [heq]
    apply pointState_read_preserved canonical σ _ _ j canonical.mem hj
    right
    simpa only [h.degree] using hsep
  | multiply =>
    have hi:=h.mulInput ha hb ho
    have hh:=mulCore_field_correct F canonical canonical.mem σ hi h.degree h.prime h.modulus_value
    refine ⟨completed canonical canonical.mem σ,hh.1,hh.2.1,hh.2.2,?_,
      primitive_preserves .multiply hh.1⟩
    intro j hj hsep
    exact completed_read_preserved hi canonical.mem j hj (Or.inl (by decide))
      (Or.inr (by simpa only [h.degree] using hsep))
  | power =>
    obtain ⟨τ,hr,hv,hc,hm⟩:=powRoutine_correct (h.powerInput ha ho) hex
    exact ⟨τ,hr,hv,hc,hm,primitive_preserves .power hr⟩
  | inverse =>
    obtain ⟨τ,hr,hv,hc,hm⟩:=invRoutine_correct (h.powerInput ha ho) canonical_cardPrivate
      canonical_cardNames_distinct h.inverse_word
    exact ⟨τ,hr,hv,hc,hm,primitive_preserves .inverse hr⟩

/-- The next macro receives the same valid field memory after the actual current macro executes. -/
theorem primitive_run_preserving (op : Primitive) (h : ValidMemory F B σ)
    (ha : Fits F σ (σ.vars canonical.aBase)) (hb : Fits F σ (σ.vars canonical.bBase))
    (ho : Fits F σ (σ.vars canonical.outBase))
    (hoa : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.aBase))
    (hob : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.bBase))
    (hom : Disjoint F (σ.vars canonical.outBase) (σ.vars canonical.modBase))
    (hex : σ.vars canonical.exp<B) :
    ∃τ,Run B op.code σ τ (op.cost F (σ.vars canonical.exp)) ∧ ValidMemory F B τ ∧
      decode F (slice F τ canonical (σ.vars canonical.outBase))=
        op.value (σ.vars canonical.exp)
          (decode F (slice F σ canonical (σ.vars canonical.aBase)))
          (decode F (slice F σ canonical (σ.vars canonical.bBase))) ∧
      MemoryFrame F.e canonical σ τ ∧ Preserves σ τ := by
  obtain ⟨τ,hr,hv,hc,hm,hf⟩:=primitive_run op h ha hb ho hoa hob hex
  exact ⟨τ,hr,h.after hf hm hc hom,hv,hm,hf⟩

end Mathproof.Problem18IMPFieldPrimitives20261001
end

-- Module 743/1686: Mathproof.Meta.Problem18IMPFieldCalls20261001
section
/-! Literal caller-side argument installation for the audited field macros.
The hypotheses are bounded expression evaluations and concrete memory layouts;
no execution of a field routine is supplied by the caller. -/
namespace Mathproof.Problem18IMPFieldCalls20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldAddition20261001
open Mathproof.Problem18IMPFieldMultiplication20261001
open Mathproof.Problem18IMPFieldMultiplicationLoop20261001
open Mathproof.Problem18IMPFieldPresentation20261001

/-- Argument expressions are evaluated from left to right, as in the concrete code. -/
def arguments (r : FieldNames) (σ : Env) (a b o : Nat) : Env :=
  ((σ.setVar r.aBase a).setVar r.bBase b).setVar r.outBase o

def call (r : FieldNames) (a b o : Expr) (body : Com) : Com :=
  .seq (.assign r.aBase a) (.seq (.assign r.bBase b) (.seq (.assign r.outBase o) body))

theorem call_run (r : FieldNames) (a b o : Expr) (body : Com)
    {B av bv ov cost : Nat} {σ τ : Env}
    (ha : a.evalB B σ=some av)
    (hb : b.evalB B (σ.setVar r.aBase av)=some bv)
    (ho : o.evalB B ((σ.setVar r.aBase av).setVar r.bBase bv)=some ov)
    (hbody : Run B body (arguments r σ av bv ov) τ cost) :
    Run B (call r a b o body) σ τ (3+a.size+b.size+o.size+cost) := by
  have hh := (Run.assign (x:=r.aBase) ha).seq
    ((Run.assign (x:=r.bBase) hb).seq ((Run.assign (x:=r.outBase) ho).seq hbody))
  exact hh.mono (by omega)

theorem arguments_vars (r : FieldNames) (σ : Env) (a b o : Nat) (x : String)
    (ha : x≠r.aBase) (hb : x≠r.bBase) (ho : x≠r.outBase) :
    (arguments r σ a b o).vars x=σ.vars x := by
  simp [arguments,ha,hb,ho]

theorem arguments_arrays (r : FieldNames) (σ : Env) (a b o : Nat) :
    (arguments r σ a b o).arrs=σ.arrs := rfl

theorem install_run (r : FieldNames) (a b o : Expr)
    {B av bv ov : Nat} {σ : Env}
    (ha : a.evalB B σ=some av)
    (hb : b.evalB B (σ.setVar r.aBase av)=some bv)
    (ho : o.evalB B ((σ.setVar r.aBase av).setVar r.bBase bv)=some ov) :
    Run B (call r a b o .skip) σ (arguments r σ av bv ov)
      (4+a.size+b.size+o.size) := by
  have h := call_run r a b o .skip ha hb ho (Run.skip (B:=B))
  convert h using 1 <;> omega

variable {K : Type} [Field K] [Fintype K]
variable (F : Mathproof.Problem18AllFormatRoot20260930.FieldPresentation K)

theorem arguments_slice (r : FieldNames) (σ : Env) (a b o base : Nat) :
    slice F (arguments r σ a b o) r base=slice F σ r base := rfl

end Mathproof.Problem18IMPFieldCalls20261001
end

-- Module 744/1686: Mathproof.Meta.Problem18IMPFieldCircuit20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldCircuit20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPModularArithmetic20261001

structure Location where
  base : String
  offset : Nat

def Location.expr (l : Location) : Expr :=
  .add (.var l.base) (.mul (.lit l.offset) (.var canonical.e))

def Location.address (l : Location) (σ : Env) : Nat :=
  σ.vars l.base+l.offset*σ.vars canonical.e

def callRegisters : List String :=
  scratchRegisters++[canonical.aBase,canonical.bBase,canonical.outBase]

def Location.Safe (l : Location) : Prop := l.base∉callRegisters

def CallPreserves (σ τ : Env) : Prop :=
  (∀x,x∉callRegisters → τ.vars x=σ.vars x) ∧
  (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
  (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

theorem preserves_toCall {σ τ : Env} (h : Preserves σ τ) : CallPreserves σ τ := by
  refine ⟨?_,h.2⟩
  intro x hx
  apply h.1 x
  intro hh
  exact hx (List.mem_append_left _ hh)

variable {K : Type} [Field K] {F : FieldPresentation K} {B : Nat} {σ τ : Env}

theorem Location.eval (l : Location) (h : ValidMemory F B σ)
    (hfit : Fits F σ (l.address σ)) : l.expr.evalB B σ=some (l.address σ) := by
  have ha : l.address σ<B:=lt_of_le_of_lt (Nat.le_add_right _ _) (hfit.trans_lt h.memory_word)
  have hb : σ.vars l.base<B:=by unfold Location.address at ha; omega
  have he : σ.vars canonical.e<B:=by rw [h.degree]; exact h.degree_word
  have hp : l.offset*σ.vars canonical.e<B:=by unfold Location.address at ha; omega
  have hn : l.offset<B := by
    have hm:=Nat.le_mul_of_pos_right l.offset (by rw [h.degree]; exact F.degree_pos : 0 < σ.vars canonical.e)
    exact hm.trans_lt hp
  have hm:=evalB_bin (op:=Bop.mul) (evalB_lit hn) (evalB_var he) hp
  exact evalB_bin (op:=Bop.add) (evalB_var hb) hm ha

theorem Location.address_preserved (l : Location) (hs : l.Safe) (hf : CallPreserves σ τ) :
    l.address τ=l.address σ := by
  unfold Location.address
  rw [hf.1 l.base hs,hf.1 canonical.e (by decide)]

theorem validMemory_arguments (h : ValidMemory F B σ) (a b o : Nat) :
    ValidMemory F B (arguments canonical σ a b o) := by
  refine {
    degree:=?_,prime:=?_,arithmetic_word:=h.arithmetic_word,inverse_word:=h.inverse_word,
    memory_word:=h.memory_word,scratch_word:=h.scratch_word,scratch_fit:=h.scratch_fit,
    modulus_fit:=?_,modulus_value:=?_,coefficients:=h.coefficients }
  · simpa [arguments,canonical] using h.degree
  · simpa [arguments,canonical] using h.prime
  · simpa [arguments,canonical] using h.modulus_fit
  · intro i
    simpa [Problem18IMPFieldMultiplication20261001.sourceCoeff,arguments,canonical] using h.modulus_value i

structure Instruction (ι : Type) where
  op : Primitive
  first : ι
  second : ι
  output : ι

def Instruction.code {ι : Type} (loc : ι→Location) (i : Instruction ι) : Com :=
  call canonical (loc i.first).expr (loc i.second).expr (loc i.output).expr i.op.code

def Instruction.cost {ι : Type} (loc : ι→Location) (i : Instruction ι)
    (F : FieldPresentation K) (q : Nat) : Nat :=
  3+(loc i.first).expr.size+(loc i.second).expr.size+(loc i.output).expr.size+i.op.cost F q

def Represents {ι : Type} (F : FieldPresentation K) (loc : ι→Location) (σ : Env) (v : ι→K) : Prop :=
  ∀i,decode F (slice F σ canonical ((loc i).address σ))=v i

def OutsideFrame {ι : Type} (F : FieldPresentation K) (loc : ι→Location) (σ τ : Env) : Prop :=
  ∀j<(σ.arrs canonical.mem).length,
    (∀i,j<(loc i).address σ ∨ (loc i).address σ+F.e ≤ j) →
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0

structure Layout {ι : Type} (F : FieldPresentation K) (loc : ι→Location) (σ : Env) : Prop where
  safe : ∀i,(loc i).Safe
  fits : ∀i,Fits F σ ((loc i).address σ)
  disjoint : ∀i j,i≠j → Disjoint F ((loc i).address σ) ((loc j).address σ)
  modulus : ∀i,Disjoint F ((loc i).address σ) (σ.vars canonical.modBase)

/-- An instruction always writes a separate slot; the literal macro can then preserve its inputs. -/
def Instruction.Valid {ι : Type} (i : Instruction ι) : Prop :=
  i.output≠i.first ∧ i.output≠i.second

variable {ι : Type} [DecidableEq ι] {loc : ι→Location} {v : ι→K}

def Instruction.value (i : Instruction ι) (q : Nat) (v : ι→K) : ι→K :=
  Function.update v i.output (i.op.value q (v i.first) (v i.second))

theorem CallPreserves.trans {ξ : Env} (h : CallPreserves σ τ) (h' : CallPreserves τ ξ) :
    CallPreserves σ ξ := by
  exact ⟨fun x hx=>(h'.1 x hx).trans (h.1 x hx),
    fun a hm hs=>(h'.2.1 a hm hs).trans (h.2.1 a hm hs),
    fun a=>(h'.2.2.1 a).trans (h.2.2.1 a),h'.2.2.2.1.trans h.2.2.2.1,h'.2.2.2.2.trans h.2.2.2.2⟩

theorem Layout.preserved (hl : Layout F loc σ) (hf : CallPreserves σ τ) : Layout F loc τ := by
  refine ⟨hl.safe,?_,?_,?_⟩
  · intro i
    unfold Fits
    rw [(loc i).address_preserved (hl.safe i) hf,hf.2.2.1]
    exact hl.fits i
  · intro i j hij
    rw [(loc i).address_preserved (hl.safe i) hf,(loc j).address_preserved (hl.safe j) hf]
    exact hl.disjoint i j hij
  · intro i
    rw [(loc i).address_preserved (hl.safe i) hf,hf.1 canonical.modBase (by decide)]
    exact hl.modulus i

theorem Location.eval_setVar (l : Location) (x : String) (n : Nat)
    (hx : l.base≠x) (he : canonical.e≠x) :
    l.expr.evalB B (σ.setVar x n)=l.expr.evalB B σ := by
  simp [Location.expr,Expr.evalB,hx,he]

theorem Location.safe_args (l : Location) (hs : l.Safe) :
    l.base≠canonical.aBase ∧ l.base≠canonical.bBase ∧ l.base≠canonical.outBase := by
  simp only [Location.Safe,callRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  exact hs.2

/-- The fixed instruction code runs using the certified primitive, then updates exactly its slot. -/
theorem instruction_run (i : Instruction ι) (hi : i.Valid)
    (h : ValidMemory F B σ) (hl : Layout F loc σ) (hv : Represents F loc σ v)
    (hex : σ.vars canonical.exp<B) :
    ∃τ,Run B (i.code loc) σ τ (i.cost loc F (σ.vars canonical.exp)) ∧
      ValidMemory F B τ ∧ Layout F loc τ ∧
      Represents F loc τ (i.value (σ.vars canonical.exp) v) ∧ CallPreserves σ τ ∧ OutsideFrame F loc σ τ := by
  let av:=(loc i.first).address σ
  let bv:=(loc i.second).address σ
  let ov:=(loc i.output).address σ
  let ξ:=arguments canonical σ av bv ov
  have hξ : ValidMemory F B ξ:=validMemory_arguments h av bv ov
  have ha : ξ.vars canonical.aBase=av:=by simp [ξ,arguments,canonical]
  have hb : ξ.vars canonical.bBase=bv:=by simp [ξ,arguments,canonical]
  have ho : ξ.vars canonical.outBase=ov:=by simp [ξ,arguments,canonical]
  have hq : ξ.vars canonical.exp=σ.vars canonical.exp:=by simp [ξ,arguments,canonical]
  have hm : ξ.vars canonical.modBase=σ.vars canonical.modBase:=by simp [ξ,arguments,canonical]
  obtain ⟨τ,hr,hτ,hval,hmem,hframe⟩:=primitive_run_preserving i.op hξ
    (by change ξ.vars canonical.aBase+F.e ≤ (σ.arrs canonical.mem).length; rw [ha]; exact hl.fits i.first)
    (by change ξ.vars canonical.bBase+F.e ≤ (σ.arrs canonical.mem).length; rw [hb]; exact hl.fits i.second)
    (by change ξ.vars canonical.outBase+F.e ≤ (σ.arrs canonical.mem).length; rw [ho]; exact hl.fits i.output)
    (by rw [ho,ha]; exact hl.disjoint i.output i.first hi.1)
    (by rw [ho,hb]; exact hl.disjoint i.output i.second hi.2)
    (by rw [ho,hm]; exact hl.modulus i.output)
    (by rw [hq]; exact hex)
  have hrun : Run B (i.code loc) σ τ (i.cost loc F (σ.vars canonical.exp)) := by
    have hea:=(loc i.first).eval h (hl.fits i.first)
    have heb : (loc i.second).expr.evalB B (σ.setVar canonical.aBase av)=some bv := by
      rw [Location.eval_setVar _ _ _ ((loc i.second).safe_args (hl.safe i.second)).1 (by decide)]
      exact (loc i.second).eval h (hl.fits i.second)
    have heo : (loc i.output).expr.evalB B ((σ.setVar canonical.aBase av).setVar canonical.bBase bv)=some ov := by
      rw [Location.eval_setVar _ _ _ ((loc i.output).safe_args (hl.safe i.output)).2.1 (by decide)]
      rw [Location.eval_setVar _ _ _ ((loc i.output).safe_args (hl.safe i.output)).1 (by decide)]
      exact (loc i.output).eval h (hl.fits i.output)
    have hh:=call_run canonical _ _ _ i.op.code hea heb heo hr
    simpa only [Instruction.code,Instruction.cost,hq] using hh
  have hf : CallPreserves σ τ := by
    refine ⟨?_,hframe.2⟩
    intro x hx
    simp only [callRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    exact (hframe.1 x hx.1).trans (arguments_vars canonical σ av bv ov x hx.2.1 hx.2.2.1 hx.2.2.2)
  have hvalue : decode F (slice F τ canonical ov)=i.op.value (σ.vars canonical.exp)
      (v i.first) (v i.second) := by
    rw [ha,hb,ho,hq] at hval
    change decode F (slice F τ canonical ov)=i.op.value (σ.vars canonical.exp)
      (decode F (slice F σ canonical av)) (decode F (slice F σ canonical bv)) at hval
    change decode F (slice F τ canonical ov)=i.op.value (σ.vars canonical.exp)
      (decode F (slice F σ canonical ((loc i.first).address σ)))
      (decode F (slice F σ canonical ((loc i.second).address σ))) at hval
    rw [hv i.first,hv i.second] at hval
    exact hval
  have houtside : OutsideFrame F loc σ τ := by
    intro j hj hd
    apply hmem j hj
    simpa only [ho] using hd i.output
  refine ⟨τ,hrun,hτ,hl.preserved hf,?_,hf,houtside⟩
  intro j
  rw [(loc j).address_preserved (hl.safe j) hf]
  by_cases hjo : j=i.output
  · subst j
    simpa only [Instruction.value,Function.update_self,ov] using hvalue
  · rw [Instruction.value,Function.update_of_ne hjo]
    have hslice : slice F τ canonical ((loc j).address σ)=slice F σ canonical ((loc j).address σ) := by
      funext k
      apply hmem
      · change (loc j).address σ+k.val<(σ.arrs canonical.mem).length
        have hh:=hl.fits j; have hk:=k.isLt; omega
      · rw [ho]
        have hd:=hl.disjoint i.output j (Ne.symm hjo)
        have hk:=k.isLt
        change (loc j).address σ+k.val<ov ∨ ov+F.e ≤ (loc j).address σ+k.val
        rcases hd with hd|hd <;> dsimp [ov] <;> omega
    rw [hslice]
    exact hv j

def programCode (loc : ι→Location) : List (Instruction ι) → Com
  | []=>.skip
  | i::is=>.seq (i.code loc) (programCode loc is)

def programCost (loc : ι→Location) (F : FieldPresentation K) (q : Nat) : List (Instruction ι)→Nat
  | []=>1
  | i::is=>i.cost loc F q+programCost loc F q is

def programValue (q : Nat) : List (Instruction ι)→(ι→K)→(ι→K)
  | [],v=>v
  | i::is,v=>programValue q is (i.value q v)

/-- Actual execution of a fixed finite field circuit, with no evaluator or solver premise. -/
theorem program_run (is : List (Instruction ι)) (hi : ∀i∈is,i.Valid)
    (h : ValidMemory F B σ) (hl : Layout F loc σ) (hv : Represents F loc σ v)
    (hex : σ.vars canonical.exp<B) :
    ∃τ,Run B (programCode loc is) σ τ (programCost loc F (σ.vars canonical.exp) is) ∧
      ValidMemory F B τ ∧ Layout F loc τ ∧
      Represents F loc τ (programValue (σ.vars canonical.exp) is v) ∧ CallPreserves σ τ ∧ OutsideFrame F loc σ τ := by
  induction is generalizing σ v with
  | nil =>
    exact ⟨σ,Run.skip,h,hl,hv,⟨fun _ _=>rfl,fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩,fun _ _ _=>rfl⟩
  | cons i is ih =>
    obtain ⟨ξ,hr,hξ,hlξ,hvξ,hf,hm⟩:=instruction_run i (hi i (by simp)) h hl hv hex
    have hq : ξ.vars canonical.exp=σ.vars canonical.exp:=hf.1 _ (by decide)
    obtain ⟨τ,hr',hτ,hlτ,hvτ,hf',hm'⟩:=ih (fun j hj=>hi j (by simp [hj])) hξ hlξ hvξ (by rw [hq]; exact hex)
    rw [hq] at hr' hvτ
    refine ⟨τ,hr.seq hr',hτ,hlτ,hvτ,hf.trans hf',?_⟩
    intro j hj hd
    apply (hm' j (by rw [hf.2.2.1]; exact hj) ?_).trans (hm j hj hd)
    intro i
    rw [(loc i).address_preserved (hl.safe i) hf]
    exact hd i

end Mathproof.Problem18IMPFieldCircuit20261001
end

-- Module 745/1686: Mathproof.Meta.Problem18ExplicitFixedCoordinates20261001
section
namespace Mathproof.Problem18ExplicitFixedCoordinates20261001
open Problem18AllFormatRoot20260930 Problem18InvolutionNorm20260930
open scoped BigOperators
variable {K : Type} [Field K] [Fintype K]

theorem presentation_generator_not_fixed (F : FieldPresentation K) (σ : K≃+*K) (hne : σ≠1) :
    σ F.generator≠F.generator := by
  intro hg
  apply hne
  apply RingEquiv.ext
  intro x
  change σ x=x
  calc σ x=σ (∑i : Fin F.e,((F.coordinate x i).val : K)*F.generator^i.val) :=
        congrArg σ (F.coordinate_spec x)
       _=∑i : Fin F.e,((F.coordinate x i).val : K)*F.generator^i.val := by simp [hg]
       _=x := (F.coordinate_spec x).symm

def coefficientB (σ : K≃+*K) (θ x : K) : K := (x-σ x)/(θ-σ θ)
def coefficientA (σ : K≃+*K) (θ x : K) : K := x-coefficientB σ θ x*θ

theorem coefficientB_fixed (σ : K≃+*K) (hinv : Function.Involutive σ)
    (θ : K) (hθ : θ≠σ θ) (x : K) : σ (coefficientB σ θ x)=coefficientB σ θ x := by
  simp only [coefficientB,map_div₀,map_sub,hinv x,hinv θ]
  apply (div_eq_div_iff (sub_ne_zero.mpr hθ.symm) (sub_ne_zero.mpr hθ)).mpr
  ring

theorem coefficientA_fixed (σ : K≃+*K) (hinv : Function.Involutive σ)
    (θ : K) (hθ : θ≠σ θ) (x : K) : σ (coefficientA σ θ x)=coefficientA σ θ x := by
  rw [coefficientA,map_sub,map_mul,coefficientB_fixed σ hinv θ hθ]
  have h : coefficientB σ θ x*(θ-σ θ)=x-σ x:=div_mul_cancel₀ _ (sub_ne_zero.mpr hθ)
  linear_combination h

def coordinates (σ : K≃+*K) (hinv : Function.Involutive σ) (θ : K) (hθ : θ≠σ θ)
    (x : K) : fixedField σ × fixedField σ :=
  (⟨coefficientA σ θ x,(mem_fixedField σ _).mpr (coefficientA_fixed σ hinv θ hθ x)⟩,
   ⟨coefficientB σ θ x,(mem_fixedField σ _).mpr (coefficientB_fixed σ hinv θ hθ x)⟩)

def fromCoordinates (σ : K≃+*K) (θ : K) (v : fixedField σ × fixedField σ) : K :=
  v.1.val+v.2.val*θ

theorem coordinates_reconstruct (σ : K≃+*K) (hinv : Function.Involutive σ)
    (θ : K) (hθ : θ≠σ θ) (x : K) :
    fromCoordinates σ θ (coordinates σ hinv θ hθ x)=x := by
  simp only [fromCoordinates,coordinates,coefficientA]
  ring

theorem coefficientB_fromCoordinates (σ : K≃+*K) (θ : K) (hθ : θ≠σ θ)
    (v : fixedField σ × fixedField σ) : coefficientB σ θ (fromCoordinates σ θ v)=v.2.val := by
  simp only [coefficientB,fromCoordinates,map_add,map_mul,
    (mem_fixedField σ _).mp v.1.property,(mem_fixedField σ _).mp v.2.property]
  apply (div_eq_iff (sub_ne_zero.mpr hθ)).mpr
  ring

theorem coordinates_fromCoordinates (σ : K≃+*K) (hinv : Function.Involutive σ)
    (θ : K) (hθ : θ≠σ θ) (v : fixedField σ × fixedField σ) :
    coordinates σ hinv θ hθ (fromCoordinates σ θ v)=v := by
  apply Prod.ext <;> apply Subtype.ext
  · change coefficientA σ θ (fromCoordinates σ θ v)=v.1.val
    rw [coefficientA,coefficientB_fromCoordinates σ θ hθ]
    simp [fromCoordinates]
  · exact coefficientB_fromCoordinates σ θ hθ v

def coordinateEquiv (σ : K≃+*K) (hinv : Function.Involutive σ) (θ : K) (hθ : θ≠σ θ) :
    K≃(fixedField σ × fixedField σ) where
  toFun:=coordinates σ hinv θ hθ
  invFun:=fromCoordinates σ θ
  left_inv:=coordinates_reconstruct σ hinv θ hθ
  right_inv:=coordinates_fromCoordinates σ hinv θ hθ

/-- Every supplied presentation yields explicit coordinates over the actual
q-Frobenius fixed field; its generator already supplies the required quadratic basis. -/
def rootCoordinates (F : FieldPresentation K) {q : ℕ}
    (d : Problem18UnitaryRootField20260930.UnitaryFieldData (K:=K) q) :
    K≃(fixedField d.automorphism × fixedField d.automorphism) :=
  coordinateEquiv d.automorphism d.involutive F.generator
    (presentation_generator_not_fixed F d.automorphism d.nontrivial).symm

theorem root_coordinateB_formula (F : FieldPresentation K) {q : ℕ}
    (d : Problem18UnitaryRootField20260930.UnitaryFieldData (K:=K) q) (x : K) :
    ((rootCoordinates F d x).2 : K)=(x-x^q)/(F.generator-F.generator^q) := by
  simp only [rootCoordinates,coordinateEquiv,Equiv.coe_fn_mk,coordinates,coefficientB,d.frobenius]

theorem root_coordinateA_formula (F : FieldPresentation K) {q : ℕ}
    (d : Problem18UnitaryRootField20260930.UnitaryFieldData (K:=K) q) (x : K) :
    ((rootCoordinates F d x).1 : K)=x-(x-x^q)/(F.generator-F.generator^q)*F.generator := by
  simp only [rootCoordinates,coordinateEquiv,Equiv.coe_fn_mk,coordinates,coefficientA,coefficientB,d.frobenius]

end Mathproof.Problem18ExplicitFixedCoordinates20261001
end

-- Module 746/1686: Mathproof.Meta.Problem18BoundedQuadraticCoordinates20260930
section
/-!
# Quadratic coordinates for the deterministic unitary branch

Contribution to the unchanged bounded solver target: an actual basis `(1, theta)`
identifies the quadratic extension with pairs over the fixed field. In these
coordinates multiplication and the involution have degree two formulas, so the
unitary equations do not acquire degree-q Frobenius terms.

Falsifier: the coordinate evaluator is not bijective, multiplication fails to
transport to the displayed pair formula, or the involution fails to transport
to `(x + s*y, -y)`. A quadratic identity for theta without the basis hypothesis
does not satisfy this statement.
-/

namespace Mathproof.Meta.Problem18BoundedQuadraticCoordinates20260930

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The two coordinates, viewed as a function on `Fin 2`. -/
def pairVector (p : F × F) : Fin 2 → F := ![p.1, p.2]

/-- Evaluation in an actual two-element basis. -/
noncomputable def basisEval (b : Module.Basis (Fin 2) F K) (p : F × F) : K :=
  b.equivFun.symm (pairVector p)

theorem pairVector_injective : Function.Injective (pairVector (F := F)) := by
  intro p q h
  apply Prod.ext
  · exact congrFun h 0
  · exact congrFun h 1

theorem pairVector_surjective : Function.Surjective (pairVector (F := F)) := by
  intro v
  refine ⟨(v 0, v 1), ?_⟩
  funext i
  fin_cases i <;> rfl

/-- Completeness and uniqueness of pair coordinates come from the actual basis. -/
theorem basisEval_bijective (b : Module.Basis (Fin 2) F K) :
    Function.Bijective (basisEval b) := by
  constructor
  · exact b.equivFun.symm.injective.comp pairVector_injective
  · exact b.equivFun.symm.surjective.comp pairVector_surjective

theorem basisEval_eq (b : Module.Basis (Fin 2) F K) (theta : K)
    (hb0 : b 0 = 1) (hb1 : b 1 = theta) (p : F × F) :
    basisEval b p = algebraMap F K p.1 + algebraMap F K p.2 * theta := by
  rw [basisEval, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hb0, hb1]
  simp [pairVector, Algebra.smul_def]

/-- Pair multiplication when `theta^2 = s*theta + t`. -/
def coordinateMul (s t : F) (p q : F × F) : F × F :=
  (p.1 * q.1 + t * p.2 * q.2,
    p.1 * q.2 + p.2 * q.1 + s * p.2 * q.2)

/-- Pair conjugation when `sigma(theta) = s - theta`. -/
def coordinateConj (s : F) (p : F × F) : F × F :=
  (p.1 + s * p.2, -p.2)

theorem basisEval_coordinateMul (b : Module.Basis (Fin 2) F K) (theta : K)
    (hb0 : b 0 = 1) (hb1 : b 1 = theta) (s t : F)
    (htheta : theta ^ 2 = algebraMap F K s * theta + algebraMap F K t)
    (p q : F × F) :
    basisEval b (coordinateMul s t p q) = basisEval b p * basisEval b q := by
  simp only [basisEval_eq b theta hb0 hb1, coordinateMul, map_add, map_mul,
    Prod.fst, Prod.snd]
  ring_nf
  rw [htheta]
  ring

theorem basisEval_coordinateConj (b : Module.Basis (Fin 2) F K) (theta : K)
    (hb0 : b 0 = 1) (hb1 : b 1 = theta) (sigma : K ≃ₐ[F] K) (s : F)
    (hsigma : sigma theta = algebraMap F K s - theta) (p : F × F) :
    basisEval b (coordinateConj s p) = sigma (basisEval b p) := by
  simp only [basisEval_eq b theta hb0 hb1, coordinateConj, map_add, map_mul,
    map_neg, AlgEquiv.commutes, Prod.fst, Prod.snd, hsigma]
  ring

end Mathproof.Meta.Problem18BoundedQuadraticCoordinates20260930
end

-- Module 747/1686: Mathproof.Meta.Problem18BoundedGeneratorBasis20260930
section
/-!
# The supplied non-scalar generator gives the quadratic basis

Contribution to the unchanged bounded solver target: in an extension of finrank two,
any theta outside the scalar image makes `(1, theta)` an actual basis. Combined
with the quadratic-coordinate bridge, this removes any need to search randomly
for a special quadratic generator.

Falsifier: a non-scalar theta admits a nontrivial scalar relation with one, or the
constructed basis does not evaluate to one and theta. This is an algebraic bridge;
the bit-cost proof that the fixed field and the non-membership test are computed
from the encoded field remains separate.
-/

namespace Mathproof.Meta.Problem18BoundedGeneratorBasis20260930

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem one_theta_linearIndependent (theta : K)
    (hout : theta ∉ Set.range (algebraMap F K)) :
    LinearIndependent F ![(1 : K), theta] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hzero
    change theta = 0 at hzero
    apply hout
    refine ⟨0, ?_⟩
    simp [hzero]
  · intro a ha
    apply hout
    by_cases hzero : a = 0
    · subst a
      simp at ha
    · refine ⟨a⁻¹, ?_⟩
      have hmap : algebraMap F K a ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hzero
      have hinv :
          theta = (algebraMap F K a)⁻¹ * (algebraMap F K a * theta) := by
        rw [← mul_assoc, inv_mul_cancel₀ hmap, one_mul]
      rw [hinv, show algebraMap F K a * theta = 1 by
        simpa [Algebra.smul_def] using ha]
      simp

/-- The actual basis `(1, theta)` supplied by a non-scalar element in degree two. -/
noncomputable def generatorBasis [FiniteDimensional F K] (theta : K)
    (hout : theta ∉ Set.range (algebraMap F K)) (hfinrank : Module.finrank F K = 2) :
    Module.Basis (Fin 2) F K :=
  basisOfLinearIndependentOfCardEqFinrank' ![(1 : K), theta]
    (one_theta_linearIndependent theta hout) (by simpa using hfinrank.symm)

@[simp] theorem generatorBasis_zero [FiniteDimensional F K] (theta : K)
    (hout : theta ∉ Set.range (algebraMap F K)) (hfinrank : Module.finrank F K = 2) :
    generatorBasis theta hout hfinrank 0 = 1 := by
  simp [generatorBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

@[simp] theorem generatorBasis_one [FiniteDimensional F K] (theta : K)
    (hout : theta ∉ Set.range (algebraMap F K)) (hfinrank : Module.finrank F K = 2) :
    generatorBasis theta hout hfinrank 1 = theta := by
  simp [generatorBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

end Mathproof.Meta.Problem18BoundedGeneratorBasis20260930
end

-- Module 748/1686: Mathproof.Meta.Problem18RootQuadraticBasis20261001
section
namespace Mathproof.Problem18RootQuadraticBasis20261001
open Problem18AllFormatRoot20260930 Problem18InvolutionNorm20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18UnitaryRootField20260930
open Meta.Problem18BoundedGeneratorBasis20260930 Meta.Problem18BoundedQuadraticCoordinates20260930
variable {K : Type} [Field K] [Fintype K]

theorem generator_out (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    F.generator∉Set.range (algebraMap (fixedField d.automorphism) K) := by
  rintro ⟨z,hz⟩
  apply presentation_generator_not_fixed F d.automorphism d.nontrivial
  rw [←hz]
  exact (mem_fixedField d.automorphism z.val).mp z.property

noncomputable def rootBasis (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    Module.Basis (Fin 2) (fixedField d.automorphism) K :=
  generatorBasis F.generator (generator_out F d)
    (finrank_fixedField d.automorphism d.involutive d.nontrivial)

theorem rootBasis_zero (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    rootBasis F d 0=1 := by simp only [rootBasis,generatorBasis_zero]

theorem rootBasis_one (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    rootBasis F d 1=F.generator := by simp only [rootBasis,generatorBasis_one]

theorem root_coordinates_basisEval (F : FieldPresentation K) {q : ℕ}
    (d : UnitaryFieldData (K:=K) q) (x : K) : basisEval (rootBasis F d) (rootCoordinates F d x)=x := by
  rw [basisEval_eq (rootBasis F d) F.generator (rootBasis_zero F d) (rootBasis_one F d)]
  exact coordinates_reconstruct d.automorphism d.involutive F.generator
    (presentation_generator_not_fixed F d.automorphism d.nontrivial).symm x

def rootTrace (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    fixedField d.automorphism :=
  ⟨F.generator+d.automorphism F.generator,(mem_fixedField _ _).mpr (by
    rw [map_add,d.involutive,add_comm])⟩

def rootNegNorm (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    fixedField d.automorphism :=
  ⟨-(F.generator*d.automorphism F.generator),(mem_fixedField _ _).mpr (by
    rw [map_neg,map_mul,d.involutive,mul_comm])⟩

theorem generator_quadratic (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    F.generator^2=algebraMap (fixedField d.automorphism) K (rootTrace F d)*F.generator+
      algebraMap (fixedField d.automorphism) K (rootNegNorm F d) := by
  change F.generator^2=(F.generator+d.automorphism F.generator)*F.generator+
    -(F.generator*d.automorphism F.generator)
  ring

theorem coordinates_mul (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) (x y : K) :
    rootCoordinates F d (x*y)=coordinateMul (rootTrace F d) (rootNegNorm F d)
      (rootCoordinates F d x) (rootCoordinates F d y) := by
  apply (basisEval_bijective (rootBasis F d)).1
  rw [root_coordinates_basisEval,basisEval_coordinateMul (rootBasis F d) F.generator
    (rootBasis_zero F d) (rootBasis_one F d) (rootTrace F d) (rootNegNorm F d)
    (generator_quadratic F d),root_coordinates_basisEval,root_coordinates_basisEval]

theorem coordinates_conjugate (F : FieldPresentation K) {q : ℕ} (d : UnitaryFieldData (K:=K) q) (x : K) :
    rootCoordinates F d (d.automorphism x)=coordinateConj (rootTrace F d) (rootCoordinates F d x) := by
  apply (basisEval_bijective (rootBasis F d)).1
  have ht : fixedFieldAlgEquiv d.automorphism F.generator=
      algebraMap (fixedField d.automorphism) K (rootTrace F d)-F.generator := by
    change d.automorphism F.generator=(F.generator+d.automorphism F.generator)-F.generator
    ring
  rw [root_coordinates_basisEval,basisEval_coordinateConj (rootBasis F d) F.generator
    (rootBasis_zero F d) (rootBasis_one F d) (fixedFieldAlgEquiv d.automorphism) (rootTrace F d) ht,
    root_coordinates_basisEval]
  rfl

end Mathproof.Problem18RootQuadraticBasis20261001
end

-- Module 752/1686: Mathproof.Meta.Problem18QuadraticExpressionCompiler20261001
section
/-! Literal quadratic-coordinate compilation, with no degree-q Frobenius polynomial. -/
namespace Mathproof.Problem18QuadraticExpressionCompiler20261001
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
  Problem18InvolutionNorm20260930 Problem18ExplicitFixedCoordinates20261001
  Problem18RootQuadraticBasis20261001 Problem18BoundedEncoding20260930
  Meta.Problem18BoundedQuadraticCoordinates20260930
variable {K : Type} [Field K] [Fintype K] {σ : Type*} {q : Nat}

inductive StarExpr (σ K : Type*) where
  | const : K→StarExpr σ K
  | var : σ→StarExpr σ K
  | add : StarExpr σ K→StarExpr σ K→StarExpr σ K
  | mul : StarExpr σ K→StarExpr σ K→StarExpr σ K
  | conj : StarExpr σ K→StarExpr σ K

def StarExpr.eval (d : UnitaryFieldData (K:=K) q) (x : σ→K) : StarExpr σ K→K
  | .const c=>c
  | .var i=>x i
  | .add a b=>a.eval d x+b.eval d x
  | .mul a b=>a.eval d x*b.eval d x
  | .conj a=>d.automorphism (a.eval d x)

def StarExpr.degree : StarExpr σ K→Nat
  | .const _=>0
  | .var _=>1
  | .add a b=>max a.degree b.degree
  | .mul a b=>a.degree+b.degree
  | .conj a=>a.degree

def coordinateAssignment (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) :
    (σ→K)≃((Fin 2×σ)→fixedField d.automorphism) where
  toFun x j:=Fin.cases (rootCoordinates F d (x j.2)).1
    (fun _=>(rootCoordinates F d (x j.2)).2) j.1
  invFun y j:=(rootCoordinates F d).symm (y (0,j),y (1,j))
  left_inv x:=by funext j; exact (rootCoordinates F d).symm_apply_apply (x j)
  right_inv y:=by
    funext z
    rcases z with ⟨i,j⟩
    fin_cases i <;> simp <;> rfl

abbrev PairExpr (d : UnitaryFieldData (K:=K) q) (σ : Type*) :=
  PolyExpr (Fin 2×σ) (fixedField d.automorphism) ×
    PolyExpr (Fin 2×σ) (fixedField d.automorphism)

def compile (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) : StarExpr σ K→PairExpr d σ
  | .const c=>let z:=rootCoordinates F d c; (.const z.1,.const z.2)
  | .var i=>(.var (0,i),.var (1,i))
  | .add a b=>let u:=compile F d a; let v:=compile F d b; (.add u.1 v.1,.add u.2 v.2)
  | .mul a b=>
      let u:=compile F d a; let v:=compile F d b
      (.add (.mul u.1 v.1) (.mul (.mul (.const (rootNegNorm F d)) u.2) v.2),
       .add (.add (.mul u.1 v.2) (.mul u.2 v.1))
         (.mul (.mul (.const (rootTrace F d)) u.2) v.2))
  | .conj a=>let u:=compile F d a
      (.add u.1 (.mul (.const (rootTrace F d)) u.2),PolyExpr.neg u.2)

def pairEval (d : UnitaryFieldData (K:=K) q)
    (x : (Fin 2×σ)→fixedField d.automorphism) (p : PairExpr d σ) :
    fixedField d.automorphism × fixedField d.automorphism := (p.1.eval x,p.2.eval x)

theorem rootCoordinates_add (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (x y : K) :
    rootCoordinates F d (x+y)=
      ((rootCoordinates F d x).1+(rootCoordinates F d y).1,
        (rootCoordinates F d x).2+(rootCoordinates F d y).2) := by
  apply Prod.ext <;> apply Subtype.ext
  all_goals simp only [rootCoordinates,coordinateEquiv,Equiv.coe_fn_mk,coordinates,
    coefficientA,coefficientB,map_add,add_div,sub_div,Subfield.coe_add,Prod.fst,Prod.snd]
  all_goals ring

theorem rootCoordinates_zero (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) :
    rootCoordinates F d 0=(0,0) := by
  apply Prod.ext <;> apply Subtype.ext
  all_goals simp [rootCoordinates,coordinateEquiv,coordinates,coefficientA,coefficientB]

theorem compile_correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (p : StarExpr σ K) (x : σ→K) :
    pairEval d (coordinateAssignment F d x) (compile F d p)=rootCoordinates F d (p.eval d x) := by
  induction p with
  | const c=>rfl
  | var i=>rfl
  | add a b iha ihb=>
    rw [StarExpr.eval,rootCoordinates_add,←iha,←ihb]
    rfl
  | mul a b iha ihb=>
    rw [StarExpr.eval,coordinates_mul,←iha,←ihb]
    rfl
  | conj a iha=>
    rw [StarExpr.eval,coordinates_conjugate,←iha]
    simp [compile,pairEval,coordinateConj,PolyExpr.neg,PolyExpr.eval]

/-- Conjugation preserves degree and multiplication adds degrees, over the actual fixed field. -/
theorem compile_degree (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (p : StarExpr σ K) :
    (compile F d p).1.degree≤p.degree ∧ (compile F d p).2.degree≤p.degree := by
  induction p with
  | const c=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | var i=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | add a b iha ihb=>
    simp only [compile,StarExpr.degree,PolyExpr.degree]
    omega
  | mul a b iha ihb=>
    simp only [compile,StarExpr.degree,PolyExpr.degree,zero_add]
    omega
  | conj a iha=>
    simp only [compile,StarExpr.degree,PolyExpr.degree,degree_neg,zero_add]
    omega

end Mathproof.Problem18QuadraticExpressionCompiler20261001
end

-- Module 753/1686: Mathproof.Meta.Problem18CountedQuadraticCompiler20261001
section
/-! Actual binary-power coordinate conversion and coefficient compilation. -/
namespace Mathproof.Problem18CountedQuadraticCompiler20261001
open Problem18QuadraticExpressionCompiler20261001 Problem18BinaryPower20260930
  Problem18ExplicitFixedCoordinates20261001 Problem18RootQuadraticBasis20261001
  Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
  Problem18InvolutionNorm20260930 Problem18BoundedEncoding20260930
variable {K : Type} [Field K] [Fintype K] {q : Nat} {σ : Type*}

def rawCoordinates (θ x : K) (q : Nat) : (K×K)×Nat :=
  let t:=binaryPower θ q
  let u:=binaryPower x q
  let b:=(x-u.1)/(θ-t.1)
  ((x-b*θ,b),t.2+u.2+5)

theorem rawCoordinates_correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (x : K) :
    (rawCoordinates F.generator x q).1=
      (((rootCoordinates F d x).1:K),((rootCoordinates F d x).2:K)) := by
  simp only [rawCoordinates,binaryPower_correct,root_coordinateA_formula,root_coordinateB_formula]

theorem rawCoordinates_cost (θ x : K) (q : Nat) :
    (rawCoordinates θ x q).2≤4*q.size+5 := by
  have ht:=binaryPower_cost θ q
  have hx:=binaryPower_cost x q
  simp only [rawCoordinates]
  omega

/-- The subtype checks are proofs; both actual coordinates share the computed division. -/
def countedCoordinates (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (x : K) :
    (fixedField d.automorphism×fixedField d.automorphism)×Nat :=
  let z:=rawCoordinates F.generator x q
  ((⟨z.1.1,by rw [show z.1.1=((rootCoordinates F d x).1:K) from
      congrArg (fun p:K×K=>p.1) (rawCoordinates_correct F d x)]; exact (rootCoordinates F d x).1.property⟩,
    ⟨z.1.2,by rw [show z.1.2=((rootCoordinates F d x).2:K) from
      congrArg (fun p:K×K=>p.2) (rawCoordinates_correct F d x)]; exact (rootCoordinates F d x).2.property⟩),z.2)

theorem countedCoordinates_correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (x : K) :
    (countedCoordinates F d x).1=rootCoordinates F d x := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun p:K×K=>p.1) (rawCoordinates_correct F d x)
  · exact congrArg (fun p:K×K=>p.2) (rawCoordinates_correct F d x)

theorem countedCoordinates_cost (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) (x : K) :
    (countedCoordinates F d x).2≤4*q.size+5 := rawCoordinates_cost _ _ _

/-- The trace and negative norm are computed together with one binary powering. -/
def countedParameters (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) :
    (fixedField d.automorphism×fixedField d.automorphism)×Nat :=
  let t:=binaryPower F.generator q
  ((⟨F.generator+t.1,by
      change F.generator+(binaryPower F.generator q).1∈fixedField d.automorphism
      simpa only [rootTrace,binaryPower_correct,d.frobenius] using (rootTrace F d).property⟩,
    ⟨-(F.generator*t.1),by
      change -(F.generator*(binaryPower F.generator q).1)∈fixedField d.automorphism
      simpa only [rootNegNorm,binaryPower_correct,d.frobenius] using (rootNegNorm F d).property⟩),t.2+3)

theorem countedParameters_correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) :
    (countedParameters F d).1=(rootTrace F d,rootNegNorm F d) := by
  apply Prod.ext <;> apply Subtype.ext
  all_goals simp only [countedParameters,rootTrace,rootNegNorm,binaryPower_correct,d.frobenius]

theorem countedParameters_cost (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q) :
    (countedParameters F d).2≤2*q.size+3 := Nat.add_le_add_right (binaryPower_cost _ _) _

def constantLeaves : StarExpr σ K→Nat
  | .const _=>1
  | .var _=>0
  | .add a b=>constantLeaves a+constantLeaves b
  | .mul a b=>constantLeaves a+constantLeaves b
  | .conj a=>constantLeaves a

/-- Arithmetic happens only when coefficient constants are converted. All other
steps build expressions over the two shared structure constants. -/
def compileCore (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (s t : fixedField d.automorphism) : StarExpr σ K→PairExpr d σ×Nat
  | .const c=>let z:=countedCoordinates F d c; ((.const z.1.1,.const z.1.2),z.2)
  | .var i=>((.var (0,i),.var (1,i)),0)
  | .add a b=>let u:=compileCore F d s t a; let v:=compileCore F d s t b
      ((.add u.1.1 v.1.1,.add u.1.2 v.1.2),u.2+v.2)
  | .mul a b=>let u:=compileCore F d s t a; let v:=compileCore F d s t b
      ((.add (.mul u.1.1 v.1.1) (.mul (.mul (.const t) u.1.2) v.1.2),
        .add (.add (.mul u.1.1 v.1.2) (.mul u.1.2 v.1.1))
          (.mul (.mul (.const s) u.1.2) v.1.2)),u.2+v.2)
  | .conj a=>let u:=compileCore F d s t a
      ((.add u.1.1 (.mul (.const s) u.1.2),PolyExpr.neg u.1.2),u.2)

theorem compileCore_correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (p : StarExpr σ K) :
    (compileCore F d (rootTrace F d) (rootNegNorm F d) p).1=compile F d p := by
  induction p <;> simp_all only [compileCore,compile,countedCoordinates_correct]

theorem compileCore_cost (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (s t : fixedField d.automorphism) (p : StarExpr σ K) :
    (compileCore F d s t p).2≤ constantLeaves p*(4*q.size+5) := by
  induction p with
  | const c=>simpa only [compileCore,constantLeaves,one_mul] using countedCoordinates_cost F d c
  | var i=>simp [compileCore,constantLeaves]
  | add a b iha ihb=>simpa only [compileCore,constantLeaves,add_mul] using Nat.add_le_add iha ihb
  | mul a b iha ihb=>simpa only [compileCore,constantLeaves,add_mul] using Nat.add_le_add iha ihb
  | conj a ih=>exact ih

def compileCounted (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (p : StarExpr σ K) : PairExpr d σ×Nat :=
  let z:=countedParameters F d
  let u:=compileCore F d z.1.1 z.1.2 p
  (u.1,z.2+u.2)

theorem compileCounted_correct (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (p : StarExpr σ K) : (compileCounted F d p).1=compile F d p := by
  simp only [compileCounted,countedParameters_correct,compileCore_correct]

theorem compileCounted_cost (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (p : StarExpr σ K) :
    (compileCounted F d p).2≤2*q.size+3+constantLeaves p*(4*q.size+5) :=
  Nat.add_le_add (countedParameters_cost F d) (compileCore_cost F d _ _ p)

end Mathproof.Problem18CountedQuadraticCompiler20261001
end

-- Module 762/1686: Mathproof.Meta.Problem18IMPMatrixMemory20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPMatrixMemory20261001
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldPowerInitialization20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

def address (base cols i j : Nat) : Nat := base+F.e*(i*cols+j)

def matrix (σ : Env) (base m n : Nat) : Matrix (Fin m) (Fin n) K :=
  fun i j=>decode F (slice F σ canonical (address F base n i.val j.val))

theorem index_lt {m n : Nat} (i : Fin m) (j : Fin n) : i.val * n + j.val < m * n := by
  have hi:=i.isLt
  have hj:=j.isLt
  have hh:=Nat.mul_le_mul_right n (show i.val+1 ≤ m by omega)
  nlinarith

end Mathproof.Problem18IMPMatrixMemory20261001
end

-- Module 763/1686: Mathproof.Meta.Problem18IMPMatrixFieldCall20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPMatrixFieldCall20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldPowerInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Dynamic matrix addresses need not be distinct from one another when both
are read-only. Only the actual output slice must be separate. -/
theorem dynamic_call_run (op : Primitive) (a b o : Expr)
    {B av bv ov : Nat} {σ : Env} (h : ValidMemory F B σ)
    (hea : a.evalB B σ=some av)
    (heb : b.evalB B (σ.setVar canonical.aBase av)=some bv)
    (heo : o.evalB B ((σ.setVar canonical.aBase av).setVar canonical.bBase bv)=some ov)
    (ha : Fits F σ av) (hb : Fits F σ bv) (ho : Fits F σ ov)
    (hoa : Disjoint F ov av) (hob : Disjoint F ov bv)
    (hom : Disjoint F ov (σ.vars canonical.modBase))
    (hex : σ.vars canonical.exp<B) :
    ∃τ, Run B (call canonical a b o op.code) σ τ
      (3+a.size+b.size+o.size+op.cost F (σ.vars canonical.exp)) ∧
      ValidMemory F B τ ∧
      decode F (slice F τ canonical ov)=op.value (σ.vars canonical.exp)
        (decode F (slice F σ canonical av)) (decode F (slice F σ canonical bv)) ∧
      (∀j<(σ.arrs canonical.mem).length,j<ov ∨ ov+F.e≤j →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      CallPreserves σ τ := by
  let ξ:=arguments canonical σ av bv ov
  have hξ : ValidMemory F B ξ:=validMemory_arguments h av bv ov
  have hA : ξ.vars canonical.aBase=av:=by simp [ξ,arguments,canonical]
  have hB : ξ.vars canonical.bBase=bv:=by simp [ξ,arguments,canonical]
  have hO : ξ.vars canonical.outBase=ov:=by simp [ξ,arguments,canonical]
  have hQ : ξ.vars canonical.exp=σ.vars canonical.exp:=by simp [ξ,arguments,canonical]
  have hM : ξ.vars canonical.modBase=σ.vars canonical.modBase:=by simp [ξ,arguments,canonical]
  obtain ⟨τ,hr,hτ,hv,hm,hf⟩:=primitive_run_preserving op hξ
    (by change ξ.vars canonical.aBase+F.e≤(σ.arrs canonical.mem).length; rw [hA]; exact ha)
    (by change ξ.vars canonical.bBase+F.e≤(σ.arrs canonical.mem).length; rw [hB]; exact hb)
    (by change ξ.vars canonical.outBase+F.e≤(σ.arrs canonical.mem).length; rw [hO]; exact ho)
    (by rw [hO,hA]; exact hoa) (by rw [hO,hB]; exact hob)
    (by rw [hO,hM]; exact hom) (by rw [hQ]; exact hex)
  refine ⟨τ,?_,hτ,?_,?_,?_⟩
  · simpa only [hQ] using call_run canonical a b o op.code hea heb heo hr
  · rw [hA,hB,hO,hQ] at hv
    exact hv
  · intro j hj hd
    exact hm j hj (by simpa only [hO] using hd)
  · refine ⟨?_,hf.2⟩
    intro x hx
    simp only [callRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    exact (hf.1 x hx.1).trans
      (arguments_vars canonical σ av bv ov x hx.2.1 hx.2.2.1 hx.2.2.2)

end Mathproof.Problem18IMPMatrixFieldCall20261001
end

-- Module 764/1686: Mathproof.Meta.Problem18IMPMatrixMultiplyAdd20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPMatrixMultiplyAdd20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001 Problem18IMPFieldAddition20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- A fixed two-macro instruction used by the matrix dot-product loop. -/
def code (a b : Expr) (acc product output : String) : Com :=
  .seq (call canonical a b (.var product) Primitive.multiply.code)
    (call canonical (.var acc) (.var product) (.var output) (Primitive.point .add).code)

private theorem slice_frame_m0763 {σ τ : Env} {out base : Nat}
    (hf : Fits F σ base) (hd : Disjoint F base out)
    (hm : ∀j<(σ.arrs canonical.mem).length,j<out ∨ out+F.e≤j →
      (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) :
    slice F τ canonical base=slice F σ canonical base := by
  funext i
  apply hm
  · have hi:=i.isLt; unfold Fits at hf; omega
  · have hi:=i.isLt; rcases hd with hd|hd <;> omega

/-- The actual multiply/add code computes c+a*b, allowing the two read addresses
to coincide, and preserves every memory cell outside the two output slices. -/
theorem code_run (a b : Expr) (acc product output : String)
    {B av bv : Nat} {σ : Env} (h : ValidMemory F B σ)
    (hs : ∀x∈[acc,product,output],x∉callRegisters)
    (hea : a.evalB B σ=some av)
    (heb : b.evalB B (σ.setVar canonical.aBase av)=some bv)
    (ha : Fits F σ av) (hb : Fits F σ bv)
    (hc : Fits F σ (σ.vars acc)) (hp : Fits F σ (σ.vars product))
    (ho : Fits F σ (σ.vars output))
    (hpa : Disjoint F (σ.vars product) av) (hpb : Disjoint F (σ.vars product) bv)
    (hpc : Disjoint F (σ.vars acc) (σ.vars product))
    (hpm : Disjoint F (σ.vars product) (σ.vars canonical.modBase))
    (hoc : Disjoint F (σ.vars output) (σ.vars acc))
    (hop : Disjoint F (σ.vars output) (σ.vars product))
    (hom : Disjoint F (σ.vars output) (σ.vars canonical.modBase))
    (hex : σ.vars canonical.exp<B) :
    ∃τ,Run B (code a b acc product output) σ τ
        (3+a.size+b.size+1+10000*(F.e+1)^2+6+1000*(F.e+1)) ∧
      ValidMemory F B τ ∧ CallPreserves σ τ ∧
      decode F (slice F τ canonical (σ.vars output))=
        decode F (slice F σ canonical (σ.vars acc))+
          decode F (slice F σ canonical av)*decode F (slice F σ canonical bv) ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars product ∨ σ.vars product+F.e≤j) →
        (j<σ.vars output ∨ σ.vars output+F.e≤j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) := by
  have hsafe (x:String) (hx:x∈[acc,product,output]) :
      x≠canonical.aBase ∧ x≠canonical.bBase ∧ x≠canonical.outBase := by
    have hh:=hs x hx
    simp only [callRegisters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    exact hh.2
  have wp : σ.vars product<B:=lt_of_le_of_lt (Nat.le_add_right _ _) (hp.trans_lt h.memory_word)
  have hep : (Expr.var product).evalB B
      ((σ.setVar canonical.aBase av).setVar canonical.bBase bv)=some (σ.vars product) := by
    simpa [Expr.evalB,(hsafe product (by simp)).1,(hsafe product (by simp)).2.1] using
      (evalB_var wp : (Expr.var product).evalB B σ=some (σ.vars product))
  obtain ⟨ξ,hr,hξ,hv,hm,hframe⟩:=dynamic_call_run F .multiply a b (.var product) h
    hea heb hep ha hb hp hpa hpb hpm hex
  have hcξ : Fits F ξ (σ.vars acc):=by unfold Fits; rw [hframe.2.2.1]; exact hc
  have hpξ : Fits F ξ (σ.vars product):=by unfold Fits; rw [hframe.2.2.1]; exact hp
  have hoξ : Fits F ξ (σ.vars output):=by unfold Fits; rw [hframe.2.2.1]; exact ho
  have ec : ξ.vars acc=σ.vars acc:=hframe.1 _ (hs acc (by simp))
  have ep : ξ.vars product=σ.vars product:=hframe.1 _ (hs product (by simp))
  have eo : ξ.vars output=σ.vars output:=hframe.1 _ (hs output (by simp))
  have eq : ξ.vars canonical.exp=σ.vars canonical.exp:=hframe.1 _ (by decide)
  have em : ξ.vars canonical.modBase=σ.vars canonical.modBase:=hframe.1 _ (by decide)
  have wc : σ.vars acc<B:=lt_of_le_of_lt (Nat.le_add_right _ _) (hc.trans_lt h.memory_word)
  have wo : σ.vars output<B:=lt_of_le_of_lt (Nat.le_add_right _ _) (ho.trans_lt h.memory_word)
  have hec : (Expr.var acc).evalB B ξ=some (σ.vars acc) := by
    simpa only [ec] using (evalB_var (by rw [ec]; exact wc) : (Expr.var acc).evalB B ξ=some (ξ.vars acc))
  have heprod : (Expr.var product).evalB B (ξ.setVar canonical.aBase (σ.vars acc))=some (σ.vars product) := by
    simpa [Expr.evalB,(hsafe product (by simp)).1,ep] using
      (evalB_var (by rw [ep]; exact wp) : (Expr.var product).evalB B ξ=some (ξ.vars product))
  have heout : (Expr.var output).evalB B
      ((ξ.setVar canonical.aBase (σ.vars acc)).setVar canonical.bBase (σ.vars product))=
      some (σ.vars output) := by
    simpa [Expr.evalB,(hsafe output (by simp)).1,(hsafe output (by simp)).2.1,eo] using
      (evalB_var (by rw [eo]; exact wo) : (Expr.var output).evalB B ξ=some (ξ.vars output))
  obtain ⟨τ,hr',hτ,hv',hm',hframe'⟩:=dynamic_call_run F (.point .add)
    (.var acc) (.var product) (.var output) hξ hec heprod heout hcξ hpξ hoξ hoc hop
    (by rw [em]; exact hom) (by rw [eq]; exact hex)
  refine ⟨τ,?_,hτ,hframe.trans hframe',?_,?_⟩
  · apply (hr.seq hr').mono
    simp only [Expr.size,Primitive.cost]
    omega
  · have he:=slice_frame_m0763 F hc hpc hm
    simpa only [Primitive.value,fieldValue,he,hv] using hv'
  · intro j hj hprod hout
    rw [hm' j (by rw [hframe.2.2.1]; exact hj) hout,hm j hj hprod]

/-- Zero initialization works even when the input matrix has no entries: the
immutable modulus slice supplies a valid field element to subtract from itself. -/
def zeroCode (acc : String) : Com :=
  call canonical (.var canonical.modBase) (.var canonical.modBase) (.var acc)
    (Primitive.point .sub).code

end Mathproof.Problem18IMPMatrixMultiplyAdd20261001
end

-- Module 814/1686: Mathproof.Meta.Problem18Claude.Problem18ProjectionDegree20261001
section
/-!
# Item 5: coordinate changes and the split form of Theorem A

Linear changes of coordinates and the splitting `L[x_1..x_{m+r}] ≅ (L[u_1..u_r])[x_1..x_m]`
transport the domain-level Theorem A of `Problem18ComponentBounds20261001` to systems over a
field `L`.
-/

attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1800000

namespace Mathproof.Problem18ProjectionDegree20261001

open MvPolynomial
open Mathproof.Problem18ComponentBounds20261001

section Degree

/-- An algebra map sending each variable to a polynomial of degree at most one does not
increase total degree. -/
theorem totalDegree_aeval_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (φ : σ → MvPolynomial τ S) (hφ : ∀ i, (φ i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval φ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.aeval_monomial]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hC : (algebraMap R (MvPolynomial τ S) (p.coeff s)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_apply]
    exact totalDegree_C _
  rw [hC, zero_add]
  change (∏ i ∈ s.support, (φ i) ^ (s i)).totalDegree ≤ _
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc
    ∑ i ∈ s.support, ((φ i) ^ (s i)).totalDegree ≤ ∑ i ∈ s.support, s i := by
      apply Finset.sum_le_sum
      intro i _
      exact (MvPolynomial.totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (hφ i)).trans (by rw [mul_one]))
    _ = s.sum fun _ e => e := rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

end Degree

section Split

variable (L : Type*) [Field L] (m r : Nat)

variable {L m r}

end Split

section Linear

variable {L : Type*} [Field L] {n : Nat}

/-- The linear substitution `X i ↦ Σ_j M i j X j`. -/
noncomputable def linSubst (M : Matrix (Fin n) (Fin n) L) :
    MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L :=
  aeval fun i => ∑ j, C (M i j) * X j

theorem linSubst_X (M : Matrix (Fin n) (Fin n) L) (i : Fin n) :
    linSubst M (X i) = ∑ j, C (M i j) * X j := aeval_X _ _

theorem linSubst_C (M : Matrix (Fin n) (Fin n) L) (a : L) : linSubst M (C a) = C a :=
  aeval_C _ _

theorem linSubst_comp (M N : Matrix (Fin n) (Fin n) L) :
    (linSubst M).comp (linSubst N) = linSubst (N * M) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, linSubst_X, linSubst_X, map_sum]
  simp only [map_mul, linSubst_C, linSubst_X, Finset.mul_sum, Matrix.mul_apply, map_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem linSubst_one : linSubst (1 : Matrix (Fin n) (Fin n) L) = AlgHom.id L _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [linSubst_X, AlgHom.id_apply]
  simp [Matrix.one_apply]

theorem linSubst_totalDegree_le (M : Matrix (Fin n) (Fin n) L) (p : MvPolynomial (Fin n) L) :
    (linSubst M p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_aeval_le
  intro i
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_X _).le

/-- An invertible linear substitution, as an algebra automorphism. -/
noncomputable def linEquiv (M : Matrix (Fin n) (Fin n) L) (hM : IsUnit M.det) :
    MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L :=
  AlgEquiv.ofAlgHom (linSubst M) (linSubst M⁻¹)
    (by rw [linSubst_comp, Matrix.nonsing_inv_mul _ hM, linSubst_one])
    (by rw [linSubst_comp, Matrix.mul_nonsing_inv _ hM, linSubst_one])

theorem linEquiv_apply (M : Matrix (Fin n) (Fin n) L) (hM : IsUnit M.det)
    (p : MvPolynomial (Fin n) L) : linEquiv M hM p = linSubst M p := rfl

theorem linEquiv_symm_apply (M : Matrix (Fin n) (Fin n) L) (hM : IsUnit M.det)
    (p : MvPolynomial (Fin n) L) : (linEquiv M hM).symm p = linSubst M⁻¹ p := rfl

theorem linEquiv_totalDegree (M : Matrix (Fin n) (Fin n) L) (hM : IsUnit M.det)
    (p : MvPolynomial (Fin n) L) : (linEquiv M hM p).totalDegree = p.totalDegree := by
  apply le_antisymm (linSubst_totalDegree_le M p)
  have h := linSubst_totalDegree_le M⁻¹ (linEquiv M hM p)
  rwa [← linEquiv_symm_apply M hM, AlgEquiv.symm_apply_apply] at h

/-- Evaluation after a linear substitution is evaluation at the transformed point. -/
theorem eval_linSubst (M : Matrix (Fin n) (Fin n) L) (p : MvPolynomial (Fin n) L)
    (x : Fin n → L) : eval x (linSubst M p) = eval (M.mulVec x) p := by
  have h : (eval x).comp (linSubst M : MvPolynomial (Fin n) L →+* MvPolynomial (Fin n) L) =
      eval (M.mulVec x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [linSubst_C]
    · intro i
      simp [linSubst_X, Matrix.mulVec, dotProduct]
  exact RingHom.congr_fun h p

end Linear

section Transcendence

variable {L : Type*} [Field L] {m r : ℕ}

/-- In a domain quotient of `L[u][x]` meeting `L[u]` trivially, transcendence degree at most
`r = #u` makes every element algebraic over `L[u]`. -/
theorem isAlgebraic_of_trdeg_le
    (P : Ideal (MvPolynomial (Fin m) (MvPolynomial (Fin r) L))) [P.IsPrime]
    (hbot : P.comap (C : MvPolynomial (Fin r) L →+* MvPolynomial (Fin m) (MvPolynomial (Fin r) L)) = ⊥)
    (htr : Algebra.trdeg L (MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P) ≤ r)
    (y : MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P) :
    IsAlgebraic (MvPolynomial (Fin r) L) y := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) L)
      (MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : a ∈ P.comap (C : MvPolynomial (Fin r) L →+* _) := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [hbot, Ideal.mem_bot] at hmem
    exact hmem
  set v : Fin r → MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P :=
    fun i => algebraMap (MvPolynomial (Fin r) L) _ (X i) with hv
  have haeval : ∀ a : MvPolynomial (Fin r) L,
      aeval v a = algebraMap (MvPolynomial (Fin r) L)
        (MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P) a := by
    intro a
    have hext : (aeval v : MvPolynomial (Fin r) L →ₐ[L] _) =
        IsScalarTower.toAlgHom L (MvPolynomial (Fin r) L)
          (MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X, IsScalarTower.coe_toAlgHom']
    rw [hext, IsScalarTower.coe_toAlgHom']
  have hind : AlgebraicIndependent L v := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro a b hab
    apply hinj
    rw [← haeval, ← haeval]
    exact hab
  have hbasis : IsTranscendenceBasis L v :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simpa using htr)
  have halgAll : Algebra.IsAlgebraic (MvPolynomial (Fin r) L)
      (MvPolynomial (Fin m) (MvPolynomial (Fin r) L) ⧸ P) :=
    (hbasis.isAlgebraic_iff (S := MvPolynomial (Fin r) L)).mpr fun i => isAlgebraic_algebraMap (X i)
  exact halgAll.isAlgebraic y

end Transcendence

section Coordinates

variable {L : Type*} [Field L] {n r : ℕ}

/-- An equivalence of `Fin n` with `Fin (n - r) ⊕ Fin r` sending `κ i` to `inr i`. -/
noncomputable def splitOf (κ : Fin r ↪ Fin n) : Fin n ≃ Fin (n - r) ⊕ Fin r := by
  classical
  have hcard : Fintype.card {a : Fin n // ¬ a ∈ Set.range κ} = n - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective κ.injective,
      Fintype.card_fin]
  exact (Equiv.sumCompl (fun a : Fin n => a ∈ Set.range κ)).symm.trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Fintype.equivFinOfCardEq hcard)
      (Equiv.ofInjective κ κ.injective).symm))

theorem splitOf_apply (κ : Fin r ↪ Fin n) (i : Fin r) : splitOf κ (κ i) = Sum.inr i := by
  classical
  unfold splitOf
  simp only [Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self i)]
  simp only [Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr]
  congr 1
  exact (Equiv.ofInjective_symm_apply κ.injective i)

/-- Coordinates `κ` become the coefficient variables. -/
noncomputable def coordSplit (κ : Fin r ↪ Fin n) :
    MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L) :=
  (MvPolynomial.renameEquiv L (splitOf κ)).trans (MvPolynomial.sumAlgEquiv L (Fin (n - r)) (Fin r))

theorem coordSplit_X_kappa (κ : Fin r ↪ Fin n) (i : Fin r) :
    coordSplit (L := L) κ (X (κ i)) = C (X i) := by
  simp [coordSplit, splitOf_apply]

theorem coordSplit_symm_comp_C (κ : Fin r ↪ Fin n) :
    ((coordSplit (L := L) κ).symm : MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L) →+*
        MvPolynomial (Fin n) L).comp C = (rename κ : MvPolynomial (Fin r) L →ₐ[L] _).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    show (coordSplit (L := L) κ).symm (C (C a)) = rename κ (C a)
    rw [AlgEquiv.symm_apply_eq, rename_C]
    simp [coordSplit]
  · intro i
    show (coordSplit (L := L) κ).symm (C (X i)) = rename κ (X i)
    rw [AlgEquiv.symm_apply_eq, rename_X, coordSplit_X_kappa]

theorem coordSplit_totalDegree_le (κ : Fin r ↪ Fin n) (p : MvPolynomial (Fin n) L) :
    (coordSplit (L := L) κ p).totalDegree ≤ p.totalDegree := by
  have hφ : (coordSplit (L := L) κ).toAlgHom = aeval fun i => coordSplit (L := L) κ (X i) :=
    MvPolynomial.aeval_unique _
  have hp : coordSplit (L := L) κ p = aeval (fun i => coordSplit (L := L) κ (X i)) p := by
    rw [← hφ]
    rfl
  rw [hp]
  apply totalDegree_aeval_le
  intro i
  simp only [coordSplit, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  rcases (splitOf κ i) with j | k
  · rw [sumAlgEquiv_X_inl]
    exact (totalDegree_X _).le
  · rw [sumAlgEquiv_X_inr, totalDegree_C]
    exact Nat.zero_le _

end Coordinates

section Transport

variable {L : Type*} [Field L] {n r : ℕ}

/-- Standing dimension hypothesis: every minimal prime of `G` avoiding `h` has transcendence
degree at most `r` over `L`. -/
def DimLE (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (r : ℕ) : Prop :=
  ∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes, h ∉ P →
    Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) ≤ r

/-- The coordinate split as a ring equivalence. -/
noncomputable abbrev csplit (κ : Fin r ↪ Fin n) :
    MvPolynomial (Fin n) L ≃+* MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L) :=
  (coordSplit (L := L) κ).toRingEquiv

/-- Reduction modulo `P` after renaming the coefficient variables is evaluation at the
corresponding residues. -/
theorem mk_rename_eq_aeval (κ : Fin r ↪ Fin n) (P : Ideal (MvPolynomial (Fin n) L))
    (a : MvPolynomial (Fin r) L) :
    Ideal.Quotient.mk P (rename κ a) =
      aeval (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) a := by
  have hext : (Ideal.Quotient.mkₐ L P).comp (rename κ) =
      aeval (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun hext a

theorem csplit_symm_C (κ : Fin r ↪ Fin n) (a : MvPolynomial (Fin r) L) :
    (csplit (L := L) κ).symm (C a) = rename κ a :=
  RingHom.congr_fun (coordSplit_symm_comp_C (L := L) κ) a

/-- Transport of the hypotheses of the domain-level theorems through the coordinate split. -/
theorem coordSplit_transport (κ : Fin r ↪ Fin n)
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (hdim : DimLE G h r)
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes) (hhP : h ∉ P)
    (hind : AlgebraicIndependent L
      (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L))) :
    P.comap (csplit (L := L) κ).symm ∈
        (Ideal.span ((csplit (L := L) κ) '' (G : Set (MvPolynomial (Fin n) L)))).minimalPrimes ∧
      csplit (L := L) κ h ∉ P.comap (csplit (L := L) κ).symm ∧
      (P.comap (csplit (L := L) κ).symm).comap
        (C : MvPolynomial (Fin r) L →+* MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L)) = ⊥ ∧
      Algebra.trdeg L (MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L) ⧸
        P.comap (csplit (L := L) κ).symm) ≤ r := by
  have hspan : (Ideal.span (G : Set (MvPolynomial (Fin n) L))).comap (csplit (L := L) κ).symm =
      Ideal.span ((csplit (L := L) κ) '' (G : Set (MvPolynomial (Fin n) L))) := by
    rw [Ideal.comap_symm, Ideal.map_span]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hspan]
    exact Ideal.minimalPrimes_comap_of_surjective (f := (csplit (L := L) κ).symm.toRingHom)
      (csplit (L := L) κ).symm.surjective hP
  · intro hmem
    rw [Ideal.mem_comap, RingEquiv.symm_apply_apply] at hmem
    exact hhP hmem
  · rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, csplit_symm_C, ← Ideal.Quotient.eq_zero_iff_mem,
      mk_rename_eq_aeval] at ha
    rw [Ideal.mem_bot]
    apply hind
    rw [ha, map_zero]
  · have hmapeq : P.comap (csplit (L := L) κ).symm = P.map (csplit (L := L) κ) :=
      Ideal.comap_symm _
    have hiso := Ideal.quotientEquivAlg P (P.comap (csplit (L := L) κ).symm)
      (coordSplit (L := L) κ) hmapeq
    rw [← hiso.trdeg_eq]
    exact hdim P hP hhP

end Transport

section CoordinateCorollaries

variable {L : Type*} [Field L] {n r : ℕ}

/-- The split system inherits degree bounds and the algebraicity hypothesis. -/
theorem coordSplit_away (κ : Fin r ↪ Fin n)
    [DecidableEq (MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L))]
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r) :
    (∀ g ∈ G.image (csplit (L := L) κ), g.totalDegree ≤ d) ∧
      (csplit (L := L) κ h).totalDegree ≤ e ∧
      AwayAlgebraic (G.image (csplit (L := L) κ)) (csplit (L := L) κ h) := by
  have hdegψ : ∀ p : MvPolynomial (Fin n) L, (csplit (L := L) κ p).totalDegree ≤ p.totalDegree :=
    fun p => coordSplit_totalDegree_le κ p
  refine ⟨?_, (hdegψ h).trans hh, ?_⟩
  · intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    exact (hdegψ g0).trans (hG g0 hg0)
  · intro Q hQ hhQ hbotQ
    haveI : Q.IsPrime := hQ.1.1
    have hspan : (Ideal.span ((G.image (csplit (L := L) κ) : Finset _) :
        Set (MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L)))).comap (csplit (L := L) κ) =
        Ideal.span (G : Set (MvPolynomial (Fin n) L)) := by
      rw [Finset.coe_image, ← Ideal.map_span,
        Ideal.comap_map_of_bijective _ (csplit (L := L) κ).bijective]
    have hQ0 : Q.comap (csplit (L := L) κ) ∈
        (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes := by
      rw [← hspan]
      exact Ideal.minimalPrimes_comap_of_surjective (f := (csplit (L := L) κ).toRingHom)
        (csplit (L := L) κ).surjective hQ
    have hhQ0 : h ∉ Q.comap (csplit (L := L) κ) := fun hm => hhQ hm
    have htr0 := hdim _ hQ0 hhQ0
    have hmapeq : Q = (Q.comap (csplit (L := L) κ)).map (csplit (L := L) κ) :=
      (Ideal.map_comap_of_surjective _ (csplit (L := L) κ).surjective Q).symm
    have hiso := Ideal.quotientEquivAlg (Q.comap (csplit (L := L) κ)) Q (coordSplit (L := L) κ)
      hmapeq
    have htr : Algebra.trdeg L (MvPolynomial (Fin (n - r)) (MvPolynomial (Fin r) L) ⧸ Q) ≤ r := by
      rw [← hiso.trdeg_eq]
      exact htr0
    intro i
    exact isAlgebraic_of_trdeg_le Q hbotQ htr _

/-- **Coordinate relation (component degree).** If the coordinates `κ` are algebraically
independent on a component `P` (avoiding `h`, in a system of dimension at most `r = #κ` away from
`h`), then every polynomial `f` satisfies a nonzero relation over `L[x_κ]` of degree at most
`fiberBound (n - r + 1) (max d (e+1))` modulo `P`. -/
theorem exists_coordinate_relation
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (κ : Fin r ↪ Fin n) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes) (hhP : h ∉ P)
    (hind : AlgebraicIndependent L
      (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)))
    (f : MvPolynomial (Fin n) L) :
    ∃ q : Polynomial (MvPolynomial (Fin r) L), q ≠ 0 ∧
      q.natDegree ≤ fiberBound (n - r + 1) (max d (e+1)) ∧
      Polynomial.eval₂ (rename κ : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom
        f q ∈ P := by
  classical
  obtain ⟨hP', hhP', hbot', htr'⟩ := coordSplit_transport κ G h hdim P hP hhP hind
  obtain ⟨hdeg, hh', halg⟩ := coordSplit_away κ G h d e hG hh hdim
  haveI : (P.comap (csplit (L := L) κ).symm).IsPrime := hP'.1.1
  have hy := isAlgebraic_of_trdeg_le (P.comap (csplit (L := L) κ).symm) hbot' htr'
    (Ideal.Quotient.mk _ (csplit (L := L) κ f))
  obtain ⟨q, hq0, hqdeg, hq⟩ := exists_relation_natDegree_le (G.image (csplit (L := L) κ))
    (csplit (L := L) κ h) d e hdeg hh' halg (P.comap (csplit (L := L) κ).symm)
    ⟨by rw [Finset.coe_image]; exact hP', hhP', hbot'⟩ _ hy
  refine ⟨q, hq0, hqdeg, ?_⟩
  have hmem : Polynomial.eval₂ C (csplit (L := L) κ f) q ∈ P.comap (csplit (L := L) κ).symm := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    rw [Polynomial.aeval_def] at hq
    exact hq
  rw [Ideal.mem_comap] at hmem
  have h1 := Polynomial.hom_eval₂ (p := q) (f := C) (g := (csplit (L := L) κ).symm.toRingHom)
    (csplit (L := L) κ f)
  have hc : (csplit (L := L) κ).symm.toRingHom.comp C =
      (rename κ : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom :=
    coordSplit_symm_comp_C (L := L) κ
  have hf : (csplit (L := L) κ).symm.toRingHom (csplit (L := L) κ f) = f :=
    (csplit (L := L) κ).symm_apply_apply f
  rw [hc, hf] at h1
  rw [← h1]
  exact hmem

/-- **Coordinate component count.** At most `fiberBound (n - r + 1) (max d (e+1))` components
avoiding `h` have the coordinates `κ` algebraically independent. -/
theorem card_coordinate_components_le
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (κ : Fin r ↪ Fin n) (S : Finset (Ideal (MvPolynomial (Fin n) L)))
    (hS : ∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes ∧ h ∉ P ∧
      AlgebraicIndependent L (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L))) :
    S.card ≤ fiberBound (n - r + 1) (max d (e+1)) := by
  classical
  obtain ⟨hdeg, hh', halg⟩ := coordSplit_away κ G h d e hG hh hdim
  have hinj : Set.InjOn (fun P : Ideal (MvPolynomial (Fin n) L) =>
      P.comap (csplit (L := L) κ).symm) (S : Set (Ideal (MvPolynomial (Fin n) L))) := by
    intro P _ P' _ heq
    exact Ideal.comap_injective_of_surjective _ (csplit (L := L) κ).symm.surjective heq
  rw [← Finset.card_image_of_injOn hinj]
  apply card_components_le (G.image (csplit (L := L) κ)) (csplit (L := L) κ h) d e hdeg hh' halg
  intro Q hQ
  rw [Finset.mem_image] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  obtain ⟨hPmin, hhP, hind⟩ := hS P hP
  obtain ⟨hP', hhP', hbot', _⟩ := coordSplit_transport κ G h hdim P hPmin hhP hind
  exact ⟨by rw [Finset.coe_image]; exact hP', hhP', hbot'⟩

end CoordinateCorollaries

section Relations

variable {L : Type*} [Field L] {n r : ℕ}

/-- Renaming along `ν : Fin (r+1) → Fin n` is evaluation of the `finSuccEquiv` presentation:
the coefficients are renamed along `ν ∘ succ` and the variable becomes `X (ν 0)`. -/
theorem rename_eq_evalTwo_finSuccEquiv (ν : Fin (r+1) → Fin n) (f : MvPolynomial (Fin (r+1)) L) :
    rename ν f = Polynomial.eval₂
      (rename (ν ∘ Fin.succ) : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom
      (X (ν 0)) (finSuccEquiv L r f) := by
  have h : (rename ν : MvPolynomial (Fin (r+1)) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom =
      (Polynomial.eval₂RingHom
        (rename (ν ∘ Fin.succ) : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom
        (X (ν 0))).comp (finSuccEquiv L r : MvPolynomial (Fin (r+1)) L →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [finSuccEquiv_apply]
    · intro i
      induction i using Fin.cases with
      | zero => simp [finSuccEquiv_X_zero]
      | succ k => simp [finSuccEquiv_X_succ]
  exact RingHom.congr_fun h f

/-- **Relation in `r+1` coordinates.** If the coordinates `ν 1, …, ν r` are algebraically
independent on the component `P`, some nonzero `g` in the variables `ν` lies in `P` and has
degree at most `fiberBound (n - r + 1) (max d (e+1))` in the variable `ν 0`. -/
theorem exists_T_relation
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (ν : Fin (r+1) ↪ Fin n) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes) (hhP : h ∉ P)
    (hind : AlgebraicIndependent L
      (fun i : Fin r => Ideal.Quotient.mk P (X (ν i.succ) : MvPolynomial (Fin n) L))) :
    ∃ g : MvPolynomial (Fin (r+1)) L, g ≠ 0 ∧
      degreeOf 0 g ≤ fiberBound (n - r + 1) (max d (e+1)) ∧ rename ν g ∈ P := by
  let κ : Fin r ↪ Fin n := ⟨fun i => ν i.succ, ν.injective.comp (Fin.succ_injective _)⟩
  obtain ⟨q, hq0, hqdeg, hqmem⟩ :=
    exists_coordinate_relation G h d e hG hh hdim κ P hP hhP hind (X (ν 0))
  refine ⟨(finSuccEquiv L r).symm q, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (finSuccEquiv L r).symm.injective).mpr hq0
  · rw [← natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply]
    exact hqdeg
  · rw [rename_eq_evalTwo_finSuccEquiv, AlgEquiv.apply_symm_apply]
    exact hqmem

/-- Total degree is at most the sum of the individual degrees. -/
theorem totalDegree_le_sum_degreeOf {σ R : Type*} [Fintype σ] [CommSemiring R]
    (f : MvPolynomial σ R) : f.totalDegree ≤ ∑ i, degreeOf i f := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun s hs => ?_
  calc (s.sum fun _ e => e) = ∑ i, s i := by
        rw [Finsupp.sum_fintype]
        intro i
        rfl
    _ ≤ ∑ i, degreeOf i f := Finset.sum_le_sum fun i _ => monomial_le_degreeOf i hs

/-- A renamed polynomial has degree zero in variables outside the range. -/
theorem degreeOf_rename_eq_zero {σ τ R : Type*} [CommSemiring R] (k : σ → τ) (j : τ)
    (hj : j ∉ Set.range k) (f : MvPolynomial σ R) : degreeOf j (rename k f) = 0 := by
  classical
  rw [degreeOf_def, Multiset.count_eq_zero]
  intro hmem
  have hmap := degrees_rename k f hmem
  rw [Multiset.mem_map] at hmap
  obtain ⟨a, _, rfl⟩ := hmap
  exact hj ⟨a, rfl⟩

end Relations

section GoodSeparation

variable {L : Type*} [Field L] {n r : ℕ}

/-- Reduction modulo `P` after renaming is evaluation at residues (function version). -/
theorem mk_rename_eq_aeval' {s : ℕ} (κ : Fin s → Fin n) (P : Ideal (MvPolynomial (Fin n) L))
    (a : MvPolynomial (Fin s) L) :
    Ideal.Quotient.mk P (rename κ a) =
      aeval (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) a := by
  have hext : (Ideal.Quotient.mkₐ L P).comp (rename κ) =
      aeval (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun hext a

/-- For every index of an `r+1`-tuple of coordinates there is a nonzero relation on the
component of degree at most `fiberBound` in that index. -/
theorem exists_index_relation
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (ν : Fin (r+1) ↪ Fin n) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes) (hhP : h ∉ P)
    (i : Fin (r+1)) :
    ∃ g : MvPolynomial (Fin (r+1)) L, g ≠ 0 ∧
      degreeOf i g ≤ fiberBound (n - r + 1) (max d (e+1)) ∧ rename ν g ∈ P := by
  classical
  let σ : Equiv.Perm (Fin (r+1)) := Equiv.swap 0 i
  let νi : Fin (r+1) ↪ Fin n := ⟨fun k => ν (σ k), ν.injective.comp σ.injective⟩
  by_cases hind : AlgebraicIndependent L
      (fun k : Fin r => Ideal.Quotient.mk P (X (νi k.succ) : MvPolynomial (Fin n) L))
  · obtain ⟨g, hg0, hgdeg, hgmem⟩ := exists_T_relation G h d e hG hh hdim νi P hP hhP hind
    refine ⟨rename σ g, (map_ne_zero_iff _ (rename_injective _ σ.injective)).mpr hg0, ?_, ?_⟩
    · have hσ : degreeOf (σ 0) (rename σ g) = degreeOf 0 g :=
        degreeOf_rename_of_injective σ.injective 0
      have h0 : σ 0 = i := Equiv.swap_apply_left 0 i
      rw [h0] at hσ
      rw [hσ]
      exact hgdeg
    · rw [rename_rename]
      exact hgmem
  · rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hind
    push Not at hind
    obtain ⟨a, ha, ha0⟩ := hind
    have hinj : Function.Injective (fun k : Fin r => σ k.succ) :=
      σ.injective.comp (Fin.succ_injective _)
    refine ⟨rename (fun k : Fin r => σ k.succ) a,
      (map_ne_zero_iff _ (rename_injective _ hinj)).mpr ha0, ?_, ?_⟩
    · rw [degreeOf_rename_eq_zero]
      · exact Nat.zero_le _
      · rintro ⟨k, hk⟩
        have hk' : k.succ = σ i := by
          rw [← hk]
          exact (Equiv.swap_apply_self 0 i k.succ).symm
        rw [Equiv.swap_apply_right] at hk'
        exact Fin.succ_ne_zero k hk'
    · rw [rename_rename, ← Ideal.Quotient.eq_zero_iff_mem, mk_rename_eq_aeval']
      exact ha

/-- Nullstellensatz: a proper ideal has a point. -/
theorem exists_point_of_ne_top [IsAlgClosed L] (J : Ideal (MvPolynomial (Fin n) L)) (hJ : J ≠ ⊤) :
    ∃ y : Fin n → L, ∀ f ∈ J, eval y f = 0 := by
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  rw [MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton] at hM
  obtain ⟨y, hy⟩ := hM
  refine ⟨y, fun f hf => ?_⟩
  have hfM := hJM hf
  rw [hy, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hfM
  simpa using hfM

set_option backward.isDefEq.respectTransparency false in
/-- **Separation in good coordinates.** Let `ν 1, …, ν r` be algebraically independent on the
component `P`, with every coordinate integral over them, and let the coordinate `ν 0` separate
the point `p` from the fiber of `P` over `p`. Then a polynomial of `P` of total degree at most
`(r+1) * fiberBound (n - r + 1) (max d (e+1))` does not vanish at `p`. -/
theorem exists_separator_good [IsAlgClosed L]
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes) (hhP : h ∉ P)
    (ν : Fin (r+1) ↪ Fin n)
    (hind : AlgebraicIndependent L
      (fun k : Fin r => Ideal.Quotient.mk P (X (ν k.succ) : MvPolynomial (Fin n) L)))
    (hint : ∀ j : Fin n, ∃ q : Polynomial (MvPolynomial (Fin r) L), q.Monic ∧
      Polynomial.eval₂ (rename (fun k : Fin r => ν k.succ) :
        MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom (X j) q ∈ P)
    (p : Fin n → L)
    (hsep : ∀ y : Fin n → L, (∀ f ∈ P, eval y f = 0) →
      (∀ k : Fin r, y (ν k.succ) = p (ν k.succ)) → y (ν 0) ≠ p (ν 0)) :
    ∃ s ∈ P, s.totalDegree ≤ (r + 1) * fiberBound (n - r + 1) (max d (e+1)) ∧ eval p s ≠ 0 := by
  classical
  haveI hPprime : P.IsPrime := hP.1.1
  set κ : Fin r → Fin n := fun k => ν k.succ with hκ
  letI : Algebra (MvPolynomial (Fin r) L) (MvPolynomial (Fin n) L ⧸ P) :=
    ((Ideal.Quotient.mk P).comp
      (rename κ : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom).toAlgebra
  have halgMap : ∀ a, algebraMap (MvPolynomial (Fin r) L) (MvPolynomial (Fin n) L ⧸ P) a =
      Ideal.Quotient.mk P (rename κ a) := fun a => rfl
  have hinjA : Function.Injective
      (algebraMap (MvPolynomial (Fin r) L) (MvPolynomial (Fin n) L ⧸ P)) := by
    intro a b hab
    rw [halgMap, halgMap, mk_rename_eq_aeval', mk_rename_eq_aeval'] at hab
    exact (algebraicIndependent_iff_injective_aeval.mp hind) hab
  haveI : Module.IsTorsionFree (MvPolynomial (Fin r) L) (MvPolynomial (Fin n) L ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinjA
  haveI : IsIntegrallyClosed (MvPolynomial (Fin r) L) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  -- integrality of every residue over `L[x_κ]`
  have hXint : ∀ j, IsIntegral (MvPolynomial (Fin r) L)
      (Ideal.Quotient.mk P (X j : MvPolynomial (Fin n) L)) := by
    intro j
    obtain ⟨q, hqm, hq⟩ := hint j
    refine ⟨q, hqm, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂] at hq
    exact hq
  have hallint : ∀ f : MvPolynomial (Fin n) L,
      IsIntegral (MvPolynomial (Fin r) L) (Ideal.Quotient.mk P f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : Ideal.Quotient.mk P (C a : MvPolynomial (Fin n) L) =
          algebraMap (MvPolynomial (Fin r) L) _ (C a) := by
        rw [halgMap, rename_C]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul]
      exact hp.mul (hXint j)
  set w := Ideal.Quotient.mk P (X (ν 0) : MvPolynomial (Fin n) L) with hw
  have hwint : IsIntegral (MvPolynomial (Fin r) L) w := hallint _
  set μ := minpoly (MvPolynomial (Fin r) L) w with hμ
  -- residues of renamed polynomials
  have hev : ∀ g : MvPolynomial (Fin (r+1)) L,
      Ideal.Quotient.mk P (rename ν g) = Polynomial.aeval w (finSuccEquiv L r g) := by
    intro g
    rw [rename_eq_evalTwo_finSuccEquiv, Polynomial.hom_eval₂, Polynomial.aeval_def]
    rfl
  have hdvd : ∀ g : MvPolynomial (Fin (r+1)) L, rename ν g ∈ P →
      (finSuccEquiv L r).symm μ ∣ g := by
    intro g hg
    have h0 : Polynomial.aeval w (finSuccEquiv L r g) = 0 := by
      rw [← hev, Ideal.Quotient.eq_zero_iff_mem]
      exact hg
    obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hwint h0
    refine ⟨(finSuccEquiv L r).symm c, ?_⟩
    apply (finSuccEquiv L r).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hc]
  have hμ0 : μ ≠ 0 := minpoly.ne_zero hwint
  set s' := (finSuccEquiv L r).symm μ with hs'
  have hs'0 : s' ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv L r).symm.injective).mpr hμ0
  have hdeg_i : ∀ i, degreeOf i s' ≤ fiberBound (n - r + 1) (max d (e+1)) := by
    intro i
    obtain ⟨g, hg0, hgdeg, hgmem⟩ := exists_index_relation G h d e hG hh hdim ν P hP hhP i
    obtain ⟨c, hc⟩ := hdvd g hgmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hg0 hc
    calc degreeOf i s' ≤ degreeOf i s' + degreeOf i c := Nat.le_add_right _ _
      _ = degreeOf i g := by rw [hc, degreeOf_mul_eq hs'0 hc0]
      _ ≤ _ := hgdeg
  have htot : s'.totalDegree ≤ (r + 1) * fiberBound (n - r + 1) (max d (e+1)) := by
    refine (totalDegree_le_sum_degreeOf s').trans ?_
    calc ∑ i, degreeOf i s' ≤ ∑ _i : Fin (r+1), fiberBound (n - r + 1) (max d (e+1)) :=
          Finset.sum_le_sum fun i _ => hdeg_i i
      _ = (r + 1) * fiberBound (n - r + 1) (max d (e+1)) := by simp
  have hsmem : rename ν s' ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hev, hs', AlgEquiv.apply_symm_apply]
    exact minpoly.aeval _ _
  refine ⟨rename ν s', hsmem, (totalDegree_rename_le _ _).trans htot, ?_⟩
  intro hzero
  rw [eval_rename] at hzero
  -- lying over through `L[t_0..t_r] → L[x]/P`
  letI alg2 : Algebra (MvPolynomial (Fin (r+1)) L) (MvPolynomial (Fin n) L ⧸ P) :=
    ((Ideal.Quotient.mk P).comp
      (rename ν : MvPolynomial (Fin (r+1)) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom).toAlgebra
  have halg2 : ∀ g, algebraMap (MvPolynomial (Fin (r+1)) L) (MvPolynomial (Fin n) L ⧸ P) g =
      Ideal.Quotient.mk P (rename ν g) := fun g => rfl
  haveI : Algebra.IsIntegral (MvPolynomial (Fin (r+1)) L) (MvPolynomial (Fin n) L ⧸ P) := by
    constructor
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hqm, hq⟩ := hallint f
    refine ⟨q.map (rename Fin.succ : MvPolynomial (Fin r) L →ₐ[L] _).toRingHom,
      hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (MvPolynomial (Fin (r+1)) L) (MvPolynomial (Fin n) L ⧸ P)).comp
        (rename Fin.succ : MvPolynomial (Fin r) L →ₐ[L] _).toRingHom =
        @algebraMap (MvPolynomial (Fin r) L) (MvPolynomial (Fin n) L ⧸ P) _ _
          (((Ideal.Quotient.mk P).comp
            (rename κ : MvPolynomial (Fin r) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom).toAlgebra) := by
      ext a
      · simp [halg2, RingHom.algebraMap_toAlgebra]
      · simp [halg2, RingHom.algebraMap_toAlgebra, hκ]
    rw [hcomp]
    exact hq
  set a : Fin (r+1) → L := fun k => p (ν k) with ha
  have hIP : (⊥ : Ideal (MvPolynomial (Fin n) L ⧸ P)).comap
      (algebraMap (MvPolynomial (Fin (r+1)) L) (MvPolynomial (Fin n) L ⧸ P)) ≤
      RingHom.ker (eval a) := by
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_bot, halg2, Ideal.Quotient.eq_zero_iff_mem] at hg
    obtain ⟨c, hc⟩ := hdvd g hg
    rw [RingHom.mem_ker, hc, map_mul]
    have hs'a : eval a s' = 0 := hzero
    rw [hs'a, zero_mul]
  haveI : (RingHom.ker (eval a : MvPolynomial (Fin (r+1)) L →+* L)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQprime, hQ⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker (eval a)) ⊥ hIP
  have hJ : Q.comap (Ideal.Quotient.mk P) ≠ ⊤ := by
    intro htop
    apply hQprime.ne_top
    rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : f ∈ Q.comap (Ideal.Quotient.mk P) := by rw [htop]; trivial
    exact hf
  obtain ⟨y, hy⟩ := exists_point_of_ne_top (Q.comap (Ideal.Quotient.mk P)) hJ
  have hyP : ∀ f ∈ P, eval y f = 0 := by
    intro f hf
    apply hy
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact Q.zero_mem
  have hycoord : ∀ k : Fin (r+1), y (ν k) = a k := by
    intro k
    have hmem : (X k - C (a k) : MvPolynomial (Fin (r+1)) L) ∈ RingHom.ker (eval a) := by
      rw [RingHom.mem_ker]
      simp
    rw [← hQ, Ideal.mem_comap, halg2] at hmem
    have hyk := hy _ hmem
    rw [map_sub, rename_X, rename_C] at hyk
    simp only [map_sub, eval_X, eval_C] at hyk
    exact sub_eq_zero.mp hyk
  exact hsep y hyP (fun k => by rw [hycoord k.succ]) (by rw [hycoord 0])

end GoodSeparation

section Shear

variable {L : Type*} [Field L] {k : ℕ}

/-- Products of powers of polynomials of degree at most one: degree and top coefficient. -/
theorem prod_pow_linear {R ι : Type*} [CommRing R] (t : Finset ι) (p : ι → Polynomial R)
    (e : ι → ℕ) (hp : ∀ j, (p j).natDegree ≤ 1) :
    (∏ j ∈ t, p j ^ e j).natDegree ≤ ∑ j ∈ t, e j ∧
      (∏ j ∈ t, p j ^ e j).coeff (∑ j ∈ t, e j) = ∏ j ∈ t, (p j).coeff 1 ^ e j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hpow : (p a ^ e a).natDegree ≤ e a :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (e a) (hp a))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hpow ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hpow ih.1, ih.2]
      congr 1
      have hc := Polynomial.coeff_pow_of_natDegree_le (p := p a) (m := e a) (hp a)
      simpa using hc

/-- The shear `X 0 ↦ v 0 • T`, `X (i+1) ↦ X i + v (i+1) • T`, valued in polynomials in `T`. -/
noncomputable def shearPoly (v : Fin (k+1) → L) :
    MvPolynomial (Fin (k+1)) L →ₐ[L] Polynomial (MvPolynomial (Fin k) L) :=
  aeval fun j => Fin.cases (motive := fun _ => Polynomial (MvPolynomial (Fin k) L))
    (Polynomial.C (C (v 0)) * Polynomial.X)
    (fun i => Polynomial.C (X i) + Polynomial.C (C (v i.succ)) * Polynomial.X) j

theorem shearPoly_X_zero (v : Fin (k+1) → L) :
    shearPoly v (X 0) = Polynomial.C (C (v 0)) * Polynomial.X := by
  simp [shearPoly]

theorem shearPoly_X_succ (v : Fin (k+1) → L) (i : Fin k) :
    shearPoly v (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (v i.succ)) * Polynomial.X := by
  simp [shearPoly]

theorem shearPoly_X_natDegree (v : Fin (k+1) → L) (j : Fin (k+1)) :
    (shearPoly v (X j)).natDegree ≤ 1 := by
  induction j using Fin.cases with
  | zero =>
    rw [shearPoly_X_zero]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  | succ i =>
    rw [shearPoly_X_succ]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))

theorem shearPoly_X_coeff (v : Fin (k+1) → L) (j : Fin (k+1)) :
    (shearPoly v (X j)).coeff 1 = C (v j) := by
  induction j using Fin.cases with
  | zero =>
    simp [shearPoly_X_zero]
  | succ i =>
    simp [shearPoly_X_succ]

theorem shearPoly_C (v : Fin (k+1) → L) (a : L) :
    shearPoly v (C a) = Polynomial.C (C a) := by
  rw [shearPoly, aeval_C]
  rfl

theorem shearPoly_monomial (v : Fin (k+1) → L) (s : Fin (k+1) →₀ ℕ) (a : L) :
    (shearPoly v (monomial s a)).natDegree ≤ s.degree ∧
      (shearPoly v (monomial s a)).coeff s.degree =
        C (a * s.prod fun j e => v j ^ e) := by
  classical
  have hdeg : s.degree = ∑ j ∈ s.support, s j := rfl
  have hlin := prod_pow_linear s.support (fun j => shearPoly v (X j)) (fun j => s j)
    (fun j => shearPoly_X_natDegree v j)
  have hmon : shearPoly v (monomial s a) =
      Polynomial.C (C a) * ∏ j ∈ s.support, shearPoly v (X j) ^ s j := by
    rw [monomial_eq, map_mul, shearPoly_C, Finsupp.prod, map_prod]
    simp only [map_pow]
  rw [hmon, hdeg]
  constructor
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hlin.1
  · rw [Polynomial.coeff_C_mul, hlin.2]
    simp only [shearPoly_X_coeff, Finsupp.prod, map_mul, map_prod, map_pow]

/-- **Leading coefficient of a shear.** The shear has `T`-degree at most the total degree,
with top coefficient the value of the top homogeneous component at `v`. -/
theorem shearPoly_top (v : Fin (k+1) → L) (F : MvPolynomial (Fin (k+1)) L) :
    (shearPoly v F).natDegree ≤ F.totalDegree ∧
      (shearPoly v F).coeff F.totalDegree =
        C (eval v (homogeneousComponent F.totalDegree F)) := by
  classical
  have key : shearPoly v F = ∑ s ∈ F.support, shearPoly v (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [key]
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (shearPoly_monomial v s (F.coeff s)).1.trans (le_totalDegree hs)
  · rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases hsd : s.degree = F.totalDegree
    · rw [if_pos hsd, ← hsd, (shearPoly_monomial v s (F.coeff s)).2, eval_monomial]
    · rw [if_neg hsd]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (shearPoly_monomial v s (F.coeff s)).1
        (lt_of_le_of_ne (le_totalDegree hs) hsd)

end Shear

section Noether

variable {L : Type*} [Field L] {n : ℕ}

/-- The linear form with coefficient vector `c`. -/
noncomputable def linForm (c : Fin n → L) : MvPolynomial (Fin n) L := ∑ j, C (c j) * X j

theorem linForm_add (c c' : Fin n → L) : linForm (c + c') = linForm c + linForm c' := by
  simp only [linForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem linForm_smul (a : L) (c : Fin n → L) : linForm (a • c) = C a * linForm c := by
  simp only [linForm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem linForm_single (j : Fin n) : linForm (Pi.single j (1 : L)) = X j := by
  classical
  rw [linForm, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem eval_linForm (c x : Fin n → L) : eval x (linForm c) = ∑ j, c j * x j := by
  simp [linForm]

/-- The algebra structure of `L[u_1..u_s]` on `L[x]/P` through the forms `c`. -/
noncomputable def formAlg (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ} (c : Fin s → Fin n → L) :
    Algebra (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) :=
  ((Ideal.Quotient.mk P).comp (aeval fun k => linForm (c k) :
    MvPolynomial (Fin s) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom).toAlgebra

/-- `f` is integral modulo `P` over the polynomial ring in the forms `c`. -/
def IntOver (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ} (c : Fin s → Fin n → L)
    (f : MvPolynomial (Fin n) L) : Prop :=
  ∃ q : Polynomial (MvPolynomial (Fin s) L), q.Monic ∧
    Polynomial.eval₂ (aeval fun k => linForm (c k) :
      MvPolynomial (Fin s) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom f q ∈ P

theorem intOver_iff (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ} (c : Fin s → Fin n → L)
    (f : MvPolynomial (Fin n) L) :
    IntOver P c f ↔ @IsIntegral (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) _ _
      (formAlg P c) (Ideal.Quotient.mk P f) := by
  letI := formAlg P c
  constructor
  · rintro ⟨q, hqm, hq⟩
    refine ⟨q, hqm, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂] at hq
    exact hq
  · rintro ⟨q, hqm, hq⟩
    refine ⟨q, hqm, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    exact hq

/-- Evaluating a shear at `w` with coefficients `y'` evaluates the original polynomial at the
sheared point. -/
theorem evalTwo_shearPoly {k : ℕ} {B : Type*} [CommRing B] [Algebra L B] (v : Fin (k+1) → L)
    (y' : Fin k → B) (w : B) (F : MvPolynomial (Fin (k+1)) L) :
    Polynomial.eval₂ (aeval y' : MvPolynomial (Fin k) L →ₐ[L] B).toRingHom w (shearPoly v F) =
      aeval (Fin.cases (motive := fun _ => B) (algebraMap L B (v 0) * w)
        (fun i => y' i + algebraMap L B (v i.succ) * w)) F := by
  have h : (Polynomial.eval₂RingHom (aeval y' : MvPolynomial (Fin k) L →ₐ[L] B).toRingHom w).comp
      (shearPoly v : MvPolynomial (Fin (k+1)) L →ₐ[L] _).toRingHom =
      (aeval (Fin.cases (motive := fun _ => B) (algebraMap L B (v 0) * w)
        (fun i => y' i + algebraMap L B (v i.succ) * w)) :
          MvPolynomial (Fin (k+1)) L →ₐ[L] B).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [shearPoly_C]
    · intro j
      induction j using Fin.cases with
      | zero => simp [shearPoly_X_zero]
      | succ i => simp [shearPoly_X_succ]
  exact RingHom.congr_fun h F

/-- A nonzero polynomial has a nonzero top homogeneous component. -/
theorem homogeneousComponent_totalDegree_ne_zero {σ : Type*} {F : MvPolynomial σ L} (hF : F ≠ 0) :
    homogeneousComponent F.totalDegree F ≠ 0 := by
  classical
  obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hF)
    (fun s => s.sum fun _ e => e)
  intro h0
  have hc := congrArg (fun q : MvPolynomial σ L => q.coeff s) h0
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_zero, if_pos] at hc
  · exact (mem_support_iff.mp hs) hc
  · rw [totalDegree, hsd]
    rfl

/-- A good shear direction exists over an infinite field. -/
theorem exists_good_direction [Infinite L] {k : ℕ} {F : MvPolynomial (Fin (k+1)) L} (hF : F ≠ 0) :
    ∃ v : Fin (k+1) → L, v 0 ≠ 0 ∧ eval v (homogeneousComponent F.totalDegree F) ≠ 0 := by
  have hH := homogeneousComponent_totalDegree_ne_zero hF
  have hprod : (X 0 * homogeneousComponent F.totalDegree F : MvPolynomial (Fin (k+1)) L) ≠ 0 :=
    mul_ne_zero (X_ne_zero 0) hH
  by_contra hall
  push Not at hall
  apply hprod
  apply MvPolynomial.funext
  intro v
  rw [map_mul, eval_X, map_zero]
  by_cases hv : v 0 = 0
  · rw [hv, zero_mul]
  · rw [hall v hv, mul_zero]

/-- A shear with nonzero top value is monic up to a unit. -/
theorem shear_monic {k : ℕ} (v : Fin (k+1) → L) {F : MvPolynomial (Fin (k+1)) L}
    (hu : eval v (homogeneousComponent F.totalDegree F) ≠ 0) :
    (Polynomial.C (C (eval v (homogeneousComponent F.totalDegree F))⁻¹) * shearPoly v F).Monic := by
  obtain ⟨hdeg, hcoeff⟩ := shearPoly_top v F
  have hne : (shearPoly v F).coeff F.totalDegree ≠ 0 := by
    rw [hcoeff]
    simpa using hu
  have hnat : (shearPoly v F).natDegree = F.totalDegree :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hne)
  have hunit : (C (eval v (homogeneousComponent F.totalDegree F))⁻¹ :
      MvPolynomial (Fin k) L) ≠ 0 := by simpa using hu
  rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul hunit, hnat,
    Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hu, map_one]

end Noether

section NoetherInduction

variable {L : Type*} [Field L] {n : ℕ}

theorem mk_C_eq_algebraMap (P : Ideal (MvPolynomial (Fin n) L)) (a : L) :
    Ideal.Quotient.mk P (C a) = algebraMap L (MvPolynomial (Fin n) L ⧸ P) a := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Linear Noether normalization** modulo a prime, in terms of linear forms: for any finite
family of linear forms there are algebraically independent linear forms over which every
member of the family is integral. -/
theorem noether_forms [Infinite L] (P : Ideal (MvPolynomial (Fin n) L)) [hP : P.IsPrime] :
    ∀ (m : ℕ) (y : Fin m → Fin n → L), ∃ (s : ℕ) (c : Fin s → Fin n → L),
      AlgebraicIndependent L (fun k => Ideal.Quotient.mk P (linForm (c k))) ∧
      ∀ i, IntOver P c (linForm (y i)) := by
  intro m
  induction m with
  | zero =>
    intro y
    refine ⟨0, Fin.elim0, ?_, fun i => i.elim0⟩
    haveI : Nontrivial (MvPolynomial (Fin n) L ⧸ P) := inferInstance
    exact algebraicIndependent_empty_type
  | succ m ih =>
    intro y
    by_cases hind : AlgebraicIndependent L (fun i => Ideal.Quotient.mk P (linForm (y i)))
    · refine ⟨m+1, y, hind, fun i => ⟨Polynomial.X - Polynomial.C (X i),
        Polynomial.monic_X_sub_C _, ?_⟩⟩
      simp
    · rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hind
      push Not at hind
      obtain ⟨F, hF, hF0⟩ := hind
      obtain ⟨v, hv0, hvu⟩ := exists_good_direction hF0
      set w0 : Fin n → L := (v 0)⁻¹ • y 0 with hw0
      set y' : Fin m → Fin n → L := fun i => y i.succ - v i.succ • w0 with hy'
      obtain ⟨s, c, hc, hint⟩ := ih y'
      refine ⟨s, c, hc, ?_⟩
      letI := formAlg P c
      have hmem : ∀ f, IntOver P c f ↔ Ideal.Quotient.mk P f ∈
          integralClosure (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) := by
        intro f
        rw [intOver_iff]
        rfl
      have hy'Int : ∀ i, Ideal.Quotient.mk P (linForm (y' i)) ∈
          integralClosure (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) :=
        fun i => (hmem _).mp (hint i)
      have hLInt : ∀ a : L, algebraMap L (MvPolynomial (Fin n) L ⧸ P) a ∈
          integralClosure (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) := by
        intro a
        have ha : algebraMap L (MvPolynomial (Fin n) L ⧸ P) a =
            algebraMap (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) (C a) := by
          show _ = Ideal.Quotient.mk P (aeval (fun k => linForm (c k)) (C a))
          rw [aeval_C]
          rfl
        rw [ha]
        exact Subalgebra.algebraMap_mem _ _
      -- the defining identities of the shear
      have hy0 : linForm (y 0) = C (v 0) * linForm w0 := by
        rw [← linForm_smul, hw0, smul_smul, mul_inv_cancel₀ hv0, one_smul]
      have hysucc : ∀ i : Fin m, linForm (y i.succ) = linForm (y' i) + C (v i.succ) * linForm w0 := by
        intro i
        rw [← linForm_smul, ← linForm_add, hy']
        simp
      have hfam : (Fin.cases (motive := fun _ => MvPolynomial (Fin n) L ⧸ P)
          (algebraMap L _ (v 0) * Ideal.Quotient.mk P (linForm w0))
          (fun i => Ideal.Quotient.mk P (linForm (y' i)) +
            algebraMap L _ (v i.succ) * Ideal.Quotient.mk P (linForm w0))) =
          fun j => Ideal.Quotient.mk P (linForm (y j)) := by
        funext j
        induction j using Fin.cases with
        | zero =>
          rw [Fin.cases_zero, hy0, map_mul]
          rfl
        | succ i =>
          rw [Fin.cases_succ, hysucc i, map_add, map_mul]
          rfl
      have hshear := evalTwo_shearPoly (B := MvPolynomial (Fin n) L ⧸ P) v
        (fun i => Ideal.Quotient.mk P (linForm (y' i))) (Ideal.Quotient.mk P (linForm w0)) F
      rw [hfam, hF] at hshear
      -- transitivity through the integral closure
      set Int := integralClosure (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P) with hInt
      let ψ : MvPolynomial (Fin m) L →+* Int :=
        MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin s) L) Int).comp C)
          (fun i => ⟨_, hy'Int i⟩)
      have hcompψ : (algebraMap Int (MvPolynomial (Fin n) L ⧸ P)).comp ψ =
          (aeval (fun i => Ideal.Quotient.mk P (linForm (y' i))) :
            MvPolynomial (Fin m) L →ₐ[L] MvPolynomial (Fin n) L ⧸ P).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          rw [RingHom.comp_apply, eval₂Hom_C, RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply]
          show Ideal.Quotient.mk P (aeval (fun k => linForm (c k)) (C a)) = _
          rw [aeval_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
          rfl
        · intro i
          rw [RingHom.comp_apply, eval₂Hom_X', AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            aeval_X]
          rfl
      have hwI : IsIntegral Int (Ideal.Quotient.mk P (linForm w0)) := by
        refine ⟨(Polynomial.C (C (eval v (homogeneousComponent F.totalDegree F))⁻¹) *
          shearPoly v F).map ψ, (shear_monic v hvu).map ψ, ?_⟩
        rw [Polynomial.eval₂_map, hcompψ, Polynomial.eval₂_mul, Polynomial.eval₂_C, hshear,
          mul_zero]
      have hwInt : Ideal.Quotient.mk P (linForm w0) ∈ Int :=
        isIntegral_trans (R := MvPolynomial (Fin s) L) (A := Int) _ hwI
      intro i
      rw [hmem]
      induction i using Fin.cases with
      | zero =>
        rw [hy0, map_mul, mk_C_eq_algebraMap]
        exact Subalgebra.mul_mem _ (hLInt _) hwInt
      | succ j =>
        rw [hysucc j, map_add, map_mul, mk_C_eq_algebraMap]
        exact Subalgebra.add_mem _ (hy'Int j) (Subalgebra.mul_mem _ (hLInt _) hwInt)

/-- Noether normalization of a prime: algebraically independent linear forms over which every
coordinate is integral. -/
theorem exists_noether_forms [Infinite L] (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] :
    ∃ (s : ℕ) (c : Fin s → Fin n → L),
      AlgebraicIndependent L (fun k => Ideal.Quotient.mk P (linForm (c k))) ∧
      ∀ j, IntOver P c (X j) := by
  classical
  obtain ⟨s, c, hc, hint⟩ := noether_forms P n (fun j => Pi.single j 1)
  exact ⟨s, c, hc, fun j => by simpa [linForm_single] using hint j⟩

end NoetherInduction

section EquivTransport

variable {L : Type*} [Field L] {n : ℕ}

/-- Minimal primes of a system transported by an automorphism. -/
theorem minimalPrime_comap_equiv (σ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L)
    (G : Set (MvPolynomial (Fin n) L)) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span G).minimalPrimes) :
    P.comap σ ∈ (Ideal.span (σ.symm '' G)).minimalPrimes := by
  have hspan : (Ideal.span G).comap σ = Ideal.span (σ.symm '' G) := by
    rw [← Ideal.map_span]
    exact (Ideal.map_symm (I := Ideal.span G) σ.toRingEquiv).symm
  rw [← hspan]
  exact Ideal.minimalPrimes_comap_of_surjective (f := σ.toRingEquiv.toRingHom) σ.surjective hP

theorem trdeg_comap_equiv (σ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L)
    (P : Ideal (MvPolynomial (Fin n) L)) :
    Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P.comap σ) =
      Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) := by
  have hmapeq : P = (P.comap σ).map σ :=
    (Ideal.map_comap_of_surjective _ σ.surjective P).symm
  exact (Ideal.quotientEquivAlg (P.comap σ) P σ hmapeq).trdeg_eq

/-- The dimension hypothesis is invariant under automorphisms. -/
theorem dimLE_equiv (σ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L)
    [DecidableEq (MvPolynomial (Fin n) L)]
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (r : ℕ)
    (hdim : DimLE G h r) : DimLE (G.image σ.symm) (σ.symm h) r := by
  intro Q hQ hhQ
  rw [Finset.coe_image] at hQ
  have hQ' := minimalPrime_comap_equiv σ.symm _ Q hQ
  have himg : σ.symm.symm '' (σ.symm '' (G : Set (MvPolynomial (Fin n) L))) = G := by
    ext f
    simp
  rw [himg] at hQ'
  have hh' : h ∉ Q.comap σ.symm := by
    intro hm
    rw [Ideal.mem_comap] at hm
    exact hhQ hm
  have := hdim _ hQ' hh'
  rwa [trdeg_comap_equiv] at this

end EquivTransport

section Coords

variable {L : Type*} [Field L] {n : ℕ}

/-- Linearly independent vectors are rows of an invertible matrix. -/
theorem exists_coords {s : ℕ} (b : Fin s → Fin n → L) (hb : LinearIndependent L b) :
    ∃ (M : Matrix (Fin n) (Fin n) L) (_ : IsUnit M.det) (ν : Fin s ↪ Fin n), ∀ k, M (ν k) = b k := by
  classical
  have hs := hb.linearIndepOn_id
  let B := Module.Basis.extend hs
  haveI : Finite (hs.extend (Set.subset_univ (Set.range b))) := Module.Finite.finite_basis B
  letI : Fintype (hs.extend (Set.subset_univ (Set.range b))) := Fintype.ofFinite _
  have hcard : Fintype.card (hs.extend (Set.subset_univ (Set.range b))) = n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let M : Matrix (Fin n) (Fin n) L := fun i => B (e.symm i)
  have hMli : LinearIndependent L M.row := by
    have : M.row = B ∘ e.symm := rfl
    rw [this]
    exact B.linearIndependent.comp _ e.symm.injective
  have hmem : ∀ k, b k ∈ hs.extend (Set.subset_univ (Set.range b)) :=
    fun k => Module.Basis.subset_extend hs (Set.mem_range_self k)
  refine ⟨M, (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hMli),
    ⟨fun k => e ⟨b k, hmem k⟩, fun a c hac => hb.injective (congrArg Subtype.val (e.injective hac))⟩,
    fun k => ?_⟩
  show B (e.symm (e ⟨b k, hmem k⟩)) = b k
  rw [Equiv.symm_apply_apply, Module.Basis.extend_apply_self]

end Coords

section Fibers

variable {L : Type*} [Field L] {n : ℕ}

/-- Constants are integral. -/
theorem intOver_C (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ} (c : Fin s → Fin n → L) (a : L) :
    IntOver P c (C a) :=
  ⟨Polynomial.X - Polynomial.C (C a), Polynomial.monic_X_sub_C _, by simp⟩

/-- Integrality of all coordinates gives integrality of every polynomial. -/
theorem intOver_all (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ} (c : Fin s → Fin n → L)
    (hX : ∀ j, IntOver P c (X j)) (f : MvPolynomial (Fin n) L) : IntOver P c f := by
  letI := formAlg P c
  rw [intOver_iff]
  show Ideal.Quotient.mk P f ∈ integralClosure (MvPolynomial (Fin s) L) (MvPolynomial (Fin n) L ⧸ P)
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (intOver_iff P c (C a)).mp (intOver_C P c a)
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p j hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp ((intOver_iff P c _).mp (hX j))

/-- Fibers of an integral linear projection are finite. -/
theorem fiber_finite (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ} (c : Fin s → Fin n → L)
    (hX : ∀ j, IntOver P c (X j)) (a : Fin s → L) :
    {y : Fin n → L | (∀ f ∈ P, eval y f = 0) ∧ ∀ k, eval y (linForm (c k)) = a k}.Finite := by
  classical
  choose q hqm hq using hX
  have hroot : ∀ j, ({t : L | (q j).map (eval a) |>.IsRoot t} : Set L).Finite := fun j =>
    Polynomial.finite_setOf_isRoot ((hqm j).map _).ne_zero
  refine (Set.Finite.pi (t := fun j => {t : L | ((q j).map (eval a)).IsRoot t}) hroot).subset ?_
  rintro y ⟨hyP, hya⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, true_implies]
  intro j
  have h0 := hyP _ (hq j)
  rw [Polynomial.hom_eval₂] at h0
  have hcomp : (eval y).comp (aeval (fun k => linForm (c k)) :
      MvPolynomial (Fin s) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom = eval a := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp
    · intro k
      simp [hya k]
  rw [hcomp, eval_X] at h0
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact h0

/-- A separating vector outside a proper span, distinguishing a point from finitely many
others. -/
theorem exists_separating_vector [Infinite L] {s : ℕ} (c : Fin s → Fin n → L) (hs : s < n)
    (p : Fin n → L) (S : Set (Fin n → L)) (hS : S.Finite) (hp : p ∉ S) :
    ∃ w : Fin n → L, w ∉ Submodule.span L (Set.range c) ∧
      ∀ y ∈ S, ∑ j, w j * y j ≠ ∑ j, w j * p j := by
  classical
  let φ : (Fin n → L) → (Fin n → L) →ₗ[L] L := fun y =>
    ∑ j, (y j - p j) • LinearMap.proj (R := L) (φ := fun _ : Fin n => L) j
  have hφ : ∀ y w, φ y w = ∑ j, (y j - p j) * w j := by
    intro y w
    simp [φ]
  let W : Option hS.toFinset → Submodule L (Fin n → L) := fun o =>
    match o with
    | none => Submodule.span L (Set.range c)
    | some y => LinearMap.ker (φ y.1)
  have hW : ∀ o, W o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro htop
      have hle := finrank_range_le_card (R := L) c
      have hfin : (Set.range c).finrank L = n := by
        show Module.finrank L (W none) = n
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rw [hfin, Fintype.card_fin] at hle
      omega
    | some y =>
      intro htop
      have hyp : y.1 ≠ p := by
        intro hyp
        apply hp
        rw [← hyp]
        exact hS.mem_toFinset.mp y.2
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hyp
      have hmem : (Pi.single j 1 : Fin n → L) ∈ W (some y) := by rw [htop]; trivial
      change Pi.single j 1 ∈ LinearMap.ker (φ y.1) at hmem
      rw [LinearMap.mem_ker, hφ, Finset.sum_eq_single j] at hmem
      · simp only [Pi.single_eq_same, mul_one] at hmem
        exact hj (sub_eq_zero.mp hmem)
      · intro b _ hb
        simp [Pi.single_apply, hb]
      · simp
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW
  refine ⟨w, hw none, fun y hy => ?_⟩
  have hwy := hw (some ⟨y, hS.mem_toFinset.mpr hy⟩)
  change w ∉ LinearMap.ker (φ y) at hwy
  rw [LinearMap.mem_ker, hφ] at hwy
  intro heq
  apply hwy
  rw [← sub_eq_zero] at heq
  rw [← heq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Fibers

section ComponentSeparator

variable {L : Type*} [Field L] {n : ℕ}

/-- Algebraically independent linear forms have linearly independent coefficient vectors. -/
theorem linearIndependent_of_algIndep (P : Ideal (MvPolynomial (Fin n) L)) {s : ℕ}
    (c : Fin s → Fin n → L)
    (hc : AlgebraicIndependent L (fun k => Ideal.Quotient.mk P (linForm (c k)))) :
    LinearIndependent L c := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  let g : MvPolynomial (Fin s) L := ∑ i, C (a i) * X i
  have hg : aeval (fun i => Ideal.Quotient.mk P (linForm (c i))) g = 0 := by
    have hlin : linForm (∑ i, a i • c i) = ∑ i, C (a i) * linForm (c i) := by
      simp only [linForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have h0 : Ideal.Quotient.mk P (linForm (∑ i, a i • c i)) = 0 := by
      rw [ha]
      simp [linForm]
    rw [hlin] at h0
    simp only [g, map_sum, map_mul, aeval_C, aeval_X]
    simpa [mk_C_eq_algebraMap] using h0
  have hg0 : g = 0 := hc (by rw [hg, map_zero])
  have hcoeff := congrArg (fun q : MvPolynomial (Fin s) L => q.coeff (Finsupp.single k 1)) hg0
  simp only [g, coeff_sum, coeff_C_mul, coeff_X, MvPolynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro b _ hb
    simp [Finsupp.single_left_inj one_ne_zero, hb]
  · simp

/-- Integral coordinates make the quotient algebraic over the subalgebra generated by the
forms. -/
theorem isAlgebraic_adjoin_of_intOver (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] {s : ℕ}
    (c : Fin s → Fin n → L) (hX : ∀ j, IntOver P c (X j)) :
    Algebra.IsAlgebraic (Algebra.adjoin L (Set.range fun k => Ideal.Quotient.mk P (linForm (c k))))
      (MvPolynomial (Fin n) L ⧸ P) := by
  set cb : Fin s → MvPolynomial (Fin n) L ⧸ P := fun k => Ideal.Quotient.mk P (linForm (c k))
    with hcb
  have hmem : ∀ a : MvPolynomial (Fin s) L, aeval cb a ∈ Algebra.adjoin L (Set.range cb) := by
    intro a
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a, rfl⟩
  let φ := (aeval cb : MvPolynomial (Fin s) L →ₐ[L] _).codRestrict _ hmem
  have hφ : ∀ a : MvPolynomial (Fin s) L, ((φ a : Algebra.adjoin L (Set.range cb)) : MvPolynomial (Fin n) L ⧸ P) =
      aeval cb a := fun a => rfl
  have hmk : ∀ a : MvPolynomial (Fin s) L,
      Ideal.Quotient.mk P (aeval (fun k => linForm (c k)) a) = aeval cb a := by
    intro a
    have h : (Ideal.Quotient.mkₐ L P).comp (aeval fun k => linForm (c k)) = aeval cb := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [hcb]
    exact AlgHom.congr_fun h a
  haveI : Nontrivial (Algebra.adjoin L (Set.range cb)) := inferInstance
  constructor
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hqm, hq⟩ := intOver_all P c hX f
  refine IsIntegral.isAlgebraic ⟨q.map (φ : MvPolynomial (Fin s) L →+* _), hqm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap (Algebra.adjoin L (Set.range cb)) (MvPolynomial (Fin n) L ⧸ P)).comp
      (φ : MvPolynomial (Fin s) L →+* _) =
      (Ideal.Quotient.mk P).comp (aeval fun k => linForm (c k) :
        MvPolynomial (Fin s) L →ₐ[L] MvPolynomial (Fin n) L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show ((φ (C a) : Algebra.adjoin L (Set.range cb)) : MvPolynomial (Fin n) L ⧸ P) =
        Ideal.Quotient.mk P (aeval (fun k => linForm (c k)) (C a))
      rw [hφ, hmk]
    · intro i
      show ((φ (X i) : Algebra.adjoin L (Set.range cb)) : MvPolynomial (Fin n) L ⧸ P) =
        Ideal.Quotient.mk P (aeval (fun k => linForm (c k)) (X i))
      rw [hφ, hmk]
  rw [hcomp, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  exact hq

end ComponentSeparator

section MainSeparator

variable {L : Type*} [Field L] {n : ℕ}

/-- If the transcendence degree of `L[x]/P` is at least the number of variables, `P = 0`. -/
theorem eq_bot_of_trdeg_ge (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime]
    (h : (n : Cardinal) ≤ Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P)) : P = ⊥ := by
  classical
  have hX : ∀ j, IntOver P (fun k : Fin n => (Pi.single k 1 : Fin n → L)) (X j) := by
    intro j
    refine ⟨Polynomial.X - Polynomial.C (X j), Polynomial.monic_X_sub_C _, ?_⟩
    simp [linForm_single]
  haveI := isAlgebraic_adjoin_of_intOver P _ hX
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := L)
    (fun k : Fin n => Ideal.Quotient.mk P (linForm (Pi.single k (1 : L))))
    (by simpa using h)
  have hind := hbasis.1
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  apply hind
  have hmk : aeval (fun k : Fin n => Ideal.Quotient.mk P (linForm (Pi.single k (1 : L)))) f =
      Ideal.Quotient.mk P f := by
    have hext : (aeval fun k : Fin n => Ideal.Quotient.mk P (linForm (Pi.single k (1 : L)))) =
        (Ideal.Quotient.mkₐ L P : MvPolynomial (Fin n) L →ₐ[L] _) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [linForm_single]
    rw [hext]
    rfl
  rw [hmk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hf

set_option backward.isDefEq.respectTransparency false in
/-- **Separation for a component (item 5 (c)).** Let `P` be a component avoiding `h` of
transcendence degree `r` in a system all of whose components avoiding `h` have transcendence
degree at most `r`. Every point off `P` is separated from it by a polynomial of `P` of total
degree at most `(r+1) * fiberBound (n - r + 1) (max d (e+1))`. -/
theorem exists_component_separator [IsAlgClosed L]
    (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L) (d e r : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes) (hhP : h ∉ P)
    (hr : (r : Cardinal) ≤ Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P))
    (p : Fin n → L) (f : MvPolynomial (Fin n) L) (hfP : f ∈ P) (hfp : eval p f ≠ 0) :
    ∃ s ∈ P, s.totalDegree ≤ (r + 1) * fiberBound (n - r + 1) (max d (e+1)) ∧ eval p s ≠ 0 := by
  classical
  haveI hPprime : P.IsPrime := hP.1.1
  obtain ⟨s', c, hc, hX⟩ := exists_noether_forms P
  -- the number of forms is the transcendence degree
  have hs'le : (s' : Cardinal) ≤ Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) := by
    simpa using hc.lift_cardinalMk_le_trdeg
  haveI := isAlgebraic_adjoin_of_intOver P c hX
  have htrle : Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) ≤ s' := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := L)
      (s := Set.range fun k : Fin s' => Ideal.Quotient.mk P (linForm (c k)))).trans ?_
    have := Cardinal.mk_range_le_lift (f := fun k : Fin s' => Ideal.Quotient.mk P (linForm (c k)))
    simpa using this
  have htrr := hdim P hP hhP
  have hs'r : s' = r := by
    have h1 : (s' : Cardinal) ≤ r := hs'le.trans htrr
    have h2 : (r : Cardinal) ≤ s' := hr.trans htrle
    exact le_antisymm (by exact_mod_cast h1) (by exact_mod_cast h2)
  subst hs'r
  -- fewer forms than variables
  have hfne : f ≠ 0 := by
    rintro rfl
    simp at hfp
  have hlt : s' < n := by
    by_contra hge
    push Not at hge
    have hbot := eq_bot_of_trdeg_ge P
      ((Nat.cast_le.mpr hge).trans hr)
    rw [hbot, Ideal.mem_bot] at hfP
    exact hfne hfP
  -- the fiber over `p` and a separating form
  set S := {y : Fin n → L | (∀ g ∈ P, eval y g = 0) ∧
    ∀ k, eval y (linForm (c k)) = eval p (linForm (c k))} with hS
  have hSfin : S.Finite := fiber_finite P c hX _
  have hpS : p ∉ S := fun hp => hfp (hp.1 f hfP)
  obtain ⟨w, hwspan, hwsep⟩ := exists_separating_vector c hlt p S hSfin hpS
  -- coordinates
  have hcli := linearIndependent_of_algIndep P c hc
  have hbli : LinearIndependent L (Fin.cons w c : Fin (s'+1) → Fin n → L) :=
    linearIndependent_finCons.mpr ⟨hcli, hwspan⟩
  obtain ⟨M, hM, ν, hMν⟩ := exists_coords _ hbli
  set σ := linEquiv M hM with hσ
  have hσX : ∀ i, σ (X i) = linForm (M i) := fun i => linSubst_X M i
  have hσν0 : σ (X (ν 0)) = linForm w := by rw [hσX, hMν]; rfl
  have hσνs : ∀ k : Fin s', σ (X (ν k.succ)) = linForm (c k) := by
    intro k
    rw [hσX, hMν]
    rfl
  set Q := P.comap σ with hQ
  haveI : Q.IsPrime := Ideal.IsPrime.comap σ
  have hQmin : Q ∈ (Ideal.span ((G.image σ.symm : Finset _) :
      Set (MvPolynomial (Fin n) L))).minimalPrimes := by
    rw [Finset.coe_image]
    exact minimalPrime_comap_equiv σ _ P hP
  have hhQ : σ.symm h ∉ Q := by
    intro hm
    rw [hQ, Ideal.mem_comap, AlgEquiv.apply_symm_apply] at hm
    exact hhP hm
  have hdegσ : ∀ g, (σ.symm g).totalDegree ≤ g.totalDegree := fun g =>
    linSubst_totalDegree_le M⁻¹ g
  have hG' : ∀ g ∈ G.image σ.symm, g.totalDegree ≤ d := by
    intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    exact (hdegσ g0).trans (hG g0 hg0)
  have hdim' := dimLE_equiv σ G h s' hdim
  -- the quotient isomorphism
  have hmapeq : P = Q.map σ := (Ideal.map_comap_of_surjective _ σ.surjective P).symm
  let ι := Ideal.quotientEquivAlg Q P σ hmapeq
  have hι : ∀ g, ι (Ideal.Quotient.mk Q g) = Ideal.Quotient.mk P (σ g) := fun g => rfl
  have hind : AlgebraicIndependent L
      (fun k : Fin s' => Ideal.Quotient.mk Q (X (ν k.succ) : MvPolynomial (Fin n) L)) := by
    have := hc.map' (f := ι.symm.toAlgHom) (fun a b hab => ι.symm.injective hab)
    convert this using 1
    all_goals first
      | rfl
      | (funext k
         simp only [Function.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_algHom]
         rw [AlgEquiv.eq_symm_apply, hι, hσνs])
  have hint : ∀ j : Fin n, ∃ q : Polynomial (MvPolynomial (Fin s') L), q.Monic ∧
      Polynomial.eval₂ (rename (fun k : Fin s' => ν k.succ) :
        MvPolynomial (Fin s') L →ₐ[L] MvPolynomial (Fin n) L).toRingHom (X j) q ∈ Q := by
    intro j
    obtain ⟨q, hqm, hq⟩ := intOver_all P c hX (σ (X j))
    refine ⟨q, hqm, ?_⟩
    rw [hQ, Ideal.mem_comap]
    have hcomp : (σ : MvPolynomial (Fin n) L →+* MvPolynomial (Fin n) L).comp
        (rename (fun k : Fin s' => ν k.succ) :
          MvPolynomial (Fin s') L →ₐ[L] MvPolynomial (Fin n) L).toRingHom =
        (aeval fun k => linForm (c k) :
          MvPolynomial (Fin s') L →ₐ[L] MvPolynomial (Fin n) L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        show σ (rename (fun k : Fin s' => ν k.succ) (C a)) = aeval (fun k => linForm (c k)) (C a)
        rw [rename_C, aeval_C]
        exact linSubst_C M a
      · intro k
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X,
          aeval_X]
        exact hσνs k
    have h1 := Polynomial.hom_eval₂ (p := q)
      (f := (rename (fun k : Fin s' => ν k.succ) :
        MvPolynomial (Fin s') L →ₐ[L] MvPolynomial (Fin n) L).toRingHom)
      (g := (σ : MvPolynomial (Fin n) L →+* MvPolynomial (Fin n) L)) (X j)
    rw [hcomp] at h1
    change (σ : MvPolynomial (Fin n) L →+* MvPolynomial (Fin n) L) _ ∈ P
    rw [h1]
    exact hq
  -- the transformed point and the separation hypothesis
  set p' : Fin n → L := M.mulVec p with hp'
  have hevalσ : ∀ (g : MvPolynomial (Fin n) L) (y : Fin n → L),
      eval y (σ g) = eval (M.mulVec y) g := fun g y => eval_linSubst M g y
  have hevalσs : ∀ (g : MvPolynomial (Fin n) L) (y : Fin n → L),
      eval y (σ.symm g) = eval (M⁻¹.mulVec y) g := fun g y => eval_linSubst M⁻¹ g y
  have hrow : ∀ (i : Fin n) (y : Fin n → L), M.mulVec y i = eval y (linForm (M i)) := by
    intro i y
    rw [eval_linForm]
    simp [Matrix.mulVec, dotProduct]
  have hsep : ∀ y' : Fin n → L, (∀ g ∈ Q, eval y' g = 0) →
      (∀ k : Fin s', y' (ν k.succ) = p' (ν k.succ)) → y' (ν 0) ≠ p' (ν 0) := by
    intro y' hy'Q hy'k
    set y := M⁻¹.mulVec y' with hy
    have hMy : M.mulVec y = y' := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
    have hyP : ∀ g ∈ P, eval y g = 0 := by
      intro g hg
      have hgQ : σ.symm g ∈ Q := by
        rw [hQ, Ideal.mem_comap, AlgEquiv.apply_symm_apply]
        exact hg
      have := hy'Q _ hgQ
      rwa [hevalσs] at this
    have hyS : y ∈ S := by
      refine ⟨hyP, fun k => ?_⟩
      have h1 := hy'k k
      rw [← hMy, hp', hrow, hrow, hMν] at h1
      simpa using h1
    have hne := hwsep y hyS
    rw [← hMy, hp', hrow, hrow, hMν]
    simpa [eval_linForm, Fin.cons_zero] using hne
  obtain ⟨st, hstQ, hstdeg, hstp⟩ := exists_separator_good (G.image σ.symm) (σ.symm h) d e
    hG' ((hdegσ h).trans hh) hdim' Q hQmin hhQ ν hind hint p' hsep
  refine ⟨σ st, hstQ, ?_, ?_⟩
  · rw [linEquiv_totalDegree]
    exact hstdeg
  · rw [hevalσ]
    exact hstp

end MainSeparator

section Peeling

variable {L : Type*} [Field L] {n : ℕ}

/-- The dimension of a component, as a natural number. -/
noncomputable def rk (P : Ideal (MvPolynomial (Fin n) L)) : ℕ :=
  (Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P)).toNat

theorem trdeg_le_n (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] :
    Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) ≤ n := by
  classical
  have hX : ∀ j, IntOver P (fun k : Fin n => (Pi.single k 1 : Fin n → L)) (X j) := by
    intro j
    refine ⟨Polynomial.X - Polynomial.C (X j), Polynomial.monic_X_sub_C _, ?_⟩
    simp [linForm_single]
  haveI := isAlgebraic_adjoin_of_intOver P _ hX
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := L)
    (s := Set.range fun k : Fin n => Ideal.Quotient.mk P (linForm (Pi.single k (1 : L))))).trans ?_
  have := Cardinal.mk_range_le_lift
    (f := fun k : Fin n => Ideal.Quotient.mk P (linForm (Pi.single k (1 : L))))
  simpa using this

theorem rk_cast (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] :
    ((rk P : ℕ) : Cardinal) = Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) := by
  rw [rk]
  exact Cardinal.cast_toNat_of_lt_aleph0 ((trdeg_le_n P).trans_lt Cardinal.natCast_lt_aleph0)

theorem rk_le (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] : rk P ≤ n := by
  have h := trdeg_le_n P
  rw [← rk_cast] at h
  exact_mod_cast h

/-- A component of dimension `r` has `r` coordinates algebraically independent on it. -/
theorem exists_coordinate_basis (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] (r : ℕ)
    (hr : rk P = r) :
    ∃ κ : Fin r ↪ Fin n,
      AlgebraicIndependent L (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) := by
  subst hr
  classical
  have hX : ∀ j, IntOver P (fun k : Fin n => (Pi.single k 1 : Fin n → L)) (X j) := by
    intro j
    refine ⟨Polynomial.X - Polynomial.C (X j), Polynomial.monic_X_sub_C _, ?_⟩
    simp [linForm_single]
  have hrange : (Set.range fun k : Fin n => Ideal.Quotient.mk P (linForm (Pi.single k (1 : L)))) =
      Set.range fun k : Fin n => Ideal.Quotient.mk P (X k : MvPolynomial (Fin n) L) := by
    simp [linForm_single]
  haveI halg := isAlgebraic_adjoin_of_intOver P _ hX
  rw [hrange] at halg
  haveI : Nontrivial (MvPolynomial (Fin n) L ⧸ P) := inferInstance
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := L)
    (Set.range fun k : Fin n => Ideal.Quotient.mk P (X k : MvPolynomial (Fin n) L))
  have htfin : t.Finite := (Set.finite_range _).subset hts
  haveI : Fintype t := htfin.fintype
  have hcard : Fintype.card t = rk P := by
    have h1 := htb.cardinalMk_eq_trdeg
    rw [← rk_cast, Cardinal.mk_fintype] at h1
    exact_mod_cast h1
  let e : Fin (rk P) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ τ : t, ∃ j : Fin n, Ideal.Quotient.mk P (X j : MvPolynomial (Fin n) L) = τ :=
    fun τ => hts τ.2
  choose J hJ using hpre
  refine ⟨⟨fun k => J (e k), fun a b hab => e.injective (Subtype.ext ?_)⟩, ?_⟩
  · have := congrArg (fun j => Ideal.Quotient.mk P (X j : MvPolynomial (Fin n) L)) hab
    simp only at this
    rw [hJ, hJ] at this
    exact this
  · have hli : AlgebraicIndependent L (fun k : Fin (rk P) => ((e k : t) : MvPolynomial (Fin n) L ⧸ P)) :=
      htb.1.comp _ e.injective
    convert hli using 1
    funext k
    exact hJ (e k)

/-- Count of the components of dimension exactly `r` avoiding `h`. -/
theorem card_level_le (G : Finset (MvPolynomial (Fin n) L)) (h : MvPolynomial (Fin n) L)
    (d e r : ℕ) (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (hdim : DimLE G h r)
    (S : Finset (Ideal (MvPolynomial (Fin n) L)))
    (hS : ∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes ∧ h ∉ P ∧
      rk P = r) :
    S.card ≤ n ^ r * fiberBound (n - r + 1) (max d (e+1)) := by
  classical
  have hcover : S ⊆ (Finset.univ : Finset (Fin r ↪ Fin n)).biUnion fun κ =>
      S.filter fun P => AlgebraicIndependent L
        (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) := by
    intro P hP
    obtain ⟨hPmin, _, hrk⟩ := hS P hP
    haveI : P.IsPrime := hPmin.1.1
    obtain ⟨κ, hκ⟩ := exists_coordinate_basis P r hrk
    rw [Finset.mem_biUnion]
    exact ⟨κ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hP, hκ⟩⟩
  calc S.card ≤ ∑ κ : Fin r ↪ Fin n, (S.filter fun P => AlgebraicIndependent L
        (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L))).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _κ : Fin r ↪ Fin n, fiberBound (n - r + 1) (max d (e+1)) := by
        refine Finset.sum_le_sum fun κ _ => ?_
        refine card_coordinate_components_le G h d e hG hh hdim κ _ fun P hP => ?_
        rw [Finset.mem_filter] at hP
        exact ⟨(hS P hP.1).1, (hS P hP.1).2.1, hP.2⟩
    _ = Fintype.card (Fin r ↪ Fin n) * fiberBound (n - r + 1) (max d (e+1)) := by simp
    _ ≤ n ^ r * fiberBound (n - r + 1) (max d (e+1)) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact Nat.descFactorial_le_pow n r

end Peeling

/-! ### Computable bounds and the mixed-dimension descent -/

/-- Accumulated (separator degree, component count, relation degree) after processing the
dimensions `n, n-1, …, n-k+1`. -/
def peelAcc (n d : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | k+1 =>
    let acc := peelAcc n d k
    let M := fiberBound (k + 1) (max d (acc.2.1 * acc.1 + 1))
    (max acc.1 ((n - k + 1) * M), acc.2.1 + n ^ (n - k) * M, max acc.2.2 M)

/-- Separator degree for all geometric components of systems of degree `≤ d` in `n` variables. -/
def componentSep (n d : ℕ) : ℕ := (peelAcc n d (n+1)).1

/-- Bound on the number of geometric components. -/
def componentCount (n d : ℕ) : ℕ := (peelAcc n d (n+1)).2.1

section Descent

variable {L : Type*} [Field L] [IsAlgClosed L] {n : ℕ}

/-- The descent invariant after `k` steps. -/
def PeelClaim (G : Finset (MvPolynomial (Fin n) L)) (d k : ℕ) : Prop :=
  (∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes, n < rk P + k →
      ∀ (p : Fin n → L) (f : MvPolynomial (Fin n) L), f ∈ P → eval p f ≠ 0 →
        ∃ s ∈ P, s.totalDegree ≤ (peelAcc n d k).1 ∧ eval p s ≠ 0) ∧
  (∀ S : Finset (Ideal (MvPolynomial (Fin n) L)),
      (∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes ∧ n < rk P + k) →
        S.card ≤ (peelAcc n d k).2.1) ∧
  (∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes, n < rk P + k →
      ∀ (κ : Fin (rk P) ↪ Fin n), AlgebraicIndependent L
        (fun i => Ideal.Quotient.mk P (X (κ i) : MvPolynomial (Fin n) L)) →
      ∀ f : MvPolynomial (Fin n) L, ∃ q : Polynomial (MvPolynomial (Fin (rk P)) L), q ≠ 0 ∧
        q.natDegree ≤ (peelAcc n d k).2.2 ∧
        Polynomial.eval₂ (rename κ : MvPolynomial (Fin (rk P)) L →ₐ[L] _).toRingHom f q ∈ P)

theorem peelClaim_zero (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ) : PeelClaim G d 0 := by
  refine ⟨fun P hP hlt => ?_, fun S hS => ?_, fun P hP hlt => ?_⟩
  · haveI : P.IsPrime := hP.1.1
    have := rk_le P
    omega
  · rcases S.eq_empty_or_nonempty with hS0 | ⟨P, hP⟩
    · simp [hS0]
    · obtain ⟨hPmin, hlt⟩ := hS P hP
      haveI : P.IsPrime := hPmin.1.1
      have := rk_le P
      omega
  · haveI : P.IsPrime := hP.1.1
    have := rk_le P
    omega

set_option maxHeartbeats 800000 in
theorem peelClaim_succ (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (k : ℕ) (hk : k ≤ n) (ih : PeelClaim G d k) :
    PeelClaim G d (k+1) := by
  classical
  obtain ⟨ihS, ihC, ihD⟩ := ih
  set acc := peelAcc n d k with hacc
  set r := n - k with hr
  have hnr : n - r + 1 = k + 1 := by omega
  set H := acc.2.1 * acc.1 with hH
  have hfinT := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) L)
    (Ideal.span (G : Set (MvPolynomial (Fin n) L)))
  set T := hfinT.toFinset with hT
  set W := T.filter fun Z => n < rk Z + k with hW
  set Lv := T.filter fun P => rk P = r with hLv
  have hWmem : ∀ Z ∈ W, Z ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes ∧
      n < rk Z + k := by
    intro Z hZ
    rw [hW, Finset.mem_filter, hT, Set.Finite.mem_toFinset] at hZ
    exact hZ
  have hWcard : W.card ≤ acc.2.1 := ihC W hWmem
  -- a low-degree element vanishing on every higher component but not on a given level component
  have hgP : ∀ P ∈ Lv, ∃ g : MvPolynomial (Fin n) L, g.totalDegree ≤ H ∧ (∀ Z ∈ W, g ∈ Z) ∧ g ∉ P := by
    intro P hP
    rw [hLv, Finset.mem_filter, hT, Set.Finite.mem_toFinset] at hP
    obtain ⟨hPmin, hPrk⟩ := hP
    haveI hPp : P.IsPrime := hPmin.1.1
    have hnotle : ¬ (∏ Z ∈ W, Z) ≤ P := by
      intro hle
      obtain ⟨Z, hZ, hZP⟩ := (Ideal.IsPrime.prod_le hPp).mp hle
      obtain ⟨hZmin, hZlt⟩ := hWmem Z hZ
      have hPZ : P ≤ Z := hPmin.2 ⟨hZmin.1.1, hZmin.1.2⟩ hZP
      have hEq : P = Z := le_antisymm hPZ hZP
      rw [hEq] at hPrk
      omega
    obtain ⟨g0, hg0, hg0P⟩ := Set.not_subset.mp hnotle
    -- a point of `P` where `g0` does not vanish
    have hrad : P = MvPolynomial.vanishingIdeal L (MvPolynomial.zeroLocus L P) := by
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hPp.radical]
    have hq : ∃ q ∈ MvPolynomial.zeroLocus L P, eval q g0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hg0P
      rw [hrad, SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
      intro q hq
      simpa using hall q hq
    obtain ⟨q, hqP, hqg⟩ := hq
    have hsepZ : ∀ Z ∈ W, ∃ s ∈ Z, s.totalDegree ≤ acc.1 ∧ eval q s ≠ 0 := by
      intro Z hZ
      obtain ⟨hZmin, hZlt⟩ := hWmem Z hZ
      have hg0Z : g0 ∈ Z := Ideal.prod_le_inf.trans (Finset.inf_le hZ) hg0
      exact ihS Z hZmin hZlt q g0 hg0Z hqg
    choose! s hsZ hsdeg hsq using hsepZ
    refine ⟨∏ Z ∈ W, s Z, ?_, ?_, ?_⟩
    · refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ Z ∈ W, (s Z).totalDegree ≤ ∑ _Z ∈ W, acc.1 := Finset.sum_le_sum fun Z hZ => hsdeg Z hZ
        _ = W.card * acc.1 := by simp
        _ ≤ H := Nat.mul_le_mul_right _ hWcard
    · intro Z hZ
      rw [← Finset.mul_prod_erase W s hZ]
      exact Ideal.mul_mem_right _ _ (hsZ Z hZ)
    · intro hmem
      have hz : eval q (∏ Z ∈ W, s Z) = 0 := by
        have hq0 := (MvPolynomial.mem_zeroLocus_iff.mp hqP) _ hmem
        simpa using hq0
      rw [map_prod] at hz
      obtain ⟨Z, hZ, hZ0⟩ := Finset.prod_eq_zero_iff.mp hz
      exact hsq Z hZ hZ0
  choose! gP hgPdeg hgPW hgPnot using hgP
  -- a single `h` avoiding every level component
  let V : Submodule L (MvPolynomial (Fin n) L) := Submodule.span L (gP '' (Lv : Set _))
  let WP : Lv → Submodule L V := fun P => (P.1.restrictScalars L).comap V.subtype
  have hWP : ∀ P, WP P ≠ ⊤ := by
    intro P htop
    have hmem : (⟨gP P.1, Submodule.subset_span ⟨P.1, P.2, rfl⟩⟩ : V) ∈ WP P := by
      rw [htop]
      trivial
    exact hgPnot P.1 P.2 hmem
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top WP hWP
  set h := (v : MvPolynomial (Fin n) L) with hhdef
  have hVle : V ≤ (⨅ Z ∈ W, Z.restrictScalars L) ⊓ restrictTotalDegree (Fin n) L H := by
    rw [Submodule.span_le]
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Submodule.restrictScalars_mem]
      intro Z hZ
      exact hgPW P hP Z hZ
    · rw [SetLike.mem_coe, mem_restrictTotalDegree]
      exact hgPdeg P hP
  have hhmem := hVle v.2
  have hhW : ∀ Z ∈ W, h ∈ Z := by
    intro Z hZ
    have h1 := (Submodule.mem_iInf _).mp hhmem.1 Z
    exact (Submodule.mem_iInf _).mp h1 hZ
  have hhdeg : h.totalDegree ≤ H := (mem_restrictTotalDegree _ _ _).mp hhmem.2
  have hhLv : ∀ P ∈ Lv, h ∉ P := fun P hP => hv ⟨P, hP⟩
  -- the dimension hypothesis at level `r`
  have hdim : DimLE G h r := by
    intro P hP hhP
    haveI : P.IsPrime := hP.1.1
    rw [← rk_cast P]
    by_contra hgt
    push Not at hgt
    have hlt : r < rk P := by exact_mod_cast hgt
    have hPW : P ∈ W := by
      rw [hW, Finset.mem_filter, hT, Set.Finite.mem_toFinset]
      exact ⟨hP, by omega⟩
    exact hhP (hhW P hPW)
  have hlevel : ∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes,
      n < rk P + (k+1) → ¬ n < rk P + k → P ∈ Lv := by
    intro P hP h1 h2
    rw [hLv, Finset.mem_filter, hT, Set.Finite.mem_toFinset]
    exact ⟨hP, by omega⟩
  have hacc1 : (peelAcc n d (k+1)).1 = max acc.1 ((r + 1) * fiberBound (n - r + 1) (max d (H + 1))) := by
    rw [hnr]
    rfl
  have hacc2 : (peelAcc n d (k+1)).2.1 = acc.2.1 + n ^ r * fiberBound (n - r + 1) (max d (H + 1)) := by
    rw [hnr]
    rfl
  have hacc3 : (peelAcc n d (k+1)).2.2 = max acc.2.2 (fiberBound (n - r + 1) (max d (H + 1))) := by
    rw [hnr]
    rfl
  refine ⟨fun P hP hlt p f hfP hfp => ?_, fun S hS => ?_, fun P hP hlt κ hκ f => ?_⟩
  · by_cases hold : n < rk P + k
    · obtain ⟨s, hs, hsdeg, hsp⟩ := ihS P hP hold p f hfP hfp
      exact ⟨s, hs, hsdeg.trans (by rw [hacc1]; exact le_max_left _ _), hsp⟩
    · have hPL := hlevel P hP hlt hold
      haveI : P.IsPrime := hP.1.1
      have hrkP : rk P = r := by
        rw [hLv, Finset.mem_filter] at hPL
        exact hPL.2
      have hrcard : (r : Cardinal) ≤ Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) := by
        rw [← rk_cast P, hrkP]
      obtain ⟨s, hs, hsdeg, hsp⟩ := exists_component_separator G h d H r hG hhdeg hdim P hP
        (hhLv P hPL) hrcard p f hfP hfp
      exact ⟨s, hs, hsdeg.trans (by rw [hacc1]; exact le_max_right _ _), hsp⟩
  · rw [hacc2]
    have hsplit : S ⊆ S.filter (fun P => n < rk P + k) ∪ S.filter (fun P => ¬ n < rk P + k) := by
      intro P hP
      by_cases hc : n < rk P + k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, hc⟩)
    refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_))
    · refine ihC _ fun P hP => ?_
      rw [Finset.mem_filter] at hP
      exact ⟨(hS P hP.1).1, hP.2⟩
    · refine card_level_le G h d H r hG hhdeg hdim _ fun P hP => ?_
      rw [Finset.mem_filter] at hP
      obtain ⟨hPmin, hlt⟩ := hS P hP.1
      have hPL := hlevel P hPmin hlt hP.2
      refine ⟨hPmin, hhLv P hPL, ?_⟩
      rw [hLv, Finset.mem_filter] at hPL
      exact hPL.2
  · by_cases hold : n < rk P + k
    · obtain ⟨q, hq0, hqdeg, hqmem⟩ := ihD P hP hold κ hκ f
      exact ⟨q, hq0, hqdeg.trans (by rw [hacc3]; exact le_max_left _ _), hqmem⟩
    · have hPL := hlevel P hP hlt hold
      have hrkP : rk P = r := by
        rw [hLv, Finset.mem_filter] at hPL
        exact hPL.2
      have hdim' : DimLE G h (rk P) := by rw [hrkP]; exact hdim
      obtain ⟨q, hq0, hqdeg, hqmem⟩ := exists_coordinate_relation G h d H hG hhdeg hdim' κ P hP
        (hhLv P hPL) hκ f
      refine ⟨q, hq0, hqdeg.trans ?_, hqmem⟩
      rw [hacc3, hrkP]
      exact le_max_right _ _

theorem peelClaim_all (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) : ∀ k, k ≤ n + 1 → PeelClaim G d k := by
  intro k
  induction k with
  | zero => intro _; exact peelClaim_zero G d
  | succ k ih =>
    intro hk
    exact peelClaim_succ G d hG k (by omega) (ih (by omega))

/-! ### Item 5 outputs -/

/-- **(c) Separation.** Every point off a geometric component is separated from it by a
polynomial of the component of degree at most `componentSep n d`. -/
theorem minimalPrime_separator (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (p : Fin n → L) (f : MvPolynomial (Fin n) L) (hfP : f ∈ P) (hfp : eval p f ≠ 0) :
    ∃ s ∈ P, s.totalDegree ≤ componentSep n d ∧ eval p s ≠ 0 :=
  (peelClaim_all G d hG (n+1) le_rfl).1 P hP (by omega) p f hfP hfp

/-- **(a) Component count.** -/
theorem minimalPrimes_ncard_le (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) :
    (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes.ncard ≤ componentCount n d := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) L)
    (Ideal.span (G : Set (MvPolynomial (Fin n) L)))
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine (peelClaim_all G d hG (n+1) le_rfl).2.1 _ fun P hP => ?_
  rw [Set.Finite.mem_toFinset] at hP
  exact ⟨hP, by omega⟩

end Descent

section Interface

variable {L : Type*} [Field L] [IsAlgClosed L] {n : ℕ}

/-- **(c) Separation, point form.** -/
theorem minimalPrime_separator' (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (p : Fin n → L) (hp : p ∉ MvPolynomial.zeroLocus L P) :
    ∃ s ∈ P, s.totalDegree ≤ componentSep n d ∧ eval p s ≠ 0 := by
  rw [MvPolynomial.mem_zeroLocus_iff] at hp
  push Not at hp
  obtain ⟨f, hfP, hfp⟩ := hp
  exact minimalPrime_separator G d hG P hP p f hfP (by simpa using hfp)

/-- **Unions of components** are cut out by products of separators. -/
theorem union_separator (G : Finset (MvPolynomial (Fin n) L)) (d : ℕ)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (S : Finset (Ideal (MvPolynomial (Fin n) L)))
    (hS : ∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (p : Fin n → L) (hp : ∀ P ∈ S, p ∉ MvPolynomial.zeroLocus L P) :
    ∃ s ∈ (⨅ P ∈ S, P), s.totalDegree ≤ S.card * componentSep n d ∧ eval p s ≠ 0 := by
  classical
  have hsep : ∀ P ∈ S, ∃ s ∈ P, s.totalDegree ≤ componentSep n d ∧ eval p s ≠ 0 :=
    fun P hP => minimalPrime_separator' G d hG P (hS P hP) p (hp P hP)
  choose! s hsP hsdeg hsp using hsep
  refine ⟨∏ P ∈ S, s P, ?_, ?_, ?_⟩
  · simp only [Submodule.mem_iInf]
    intro P hP
    rw [← Finset.mul_prod_erase S s hP]
    exact Ideal.mul_mem_right _ _ (hsP P hP)
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ P ∈ S, (s P).totalDegree ≤ ∑ _P ∈ S, componentSep n d :=
          Finset.sum_le_sum fun P hP => hsdeg P hP
      _ = S.card * componentSep n d := by simp
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun P hP => hsp P hP

end Interface

end Mathproof.Problem18ProjectionDegree20261001
end

