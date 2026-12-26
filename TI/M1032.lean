/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0973

@[expose] public section
set_option linter.all false

-- Module 1033/1686: Mathproof.Meta.Problem18P37HostBuild20261004
section
/-! Execution of the P37 build phase: the routed source record
`len :: routedSourceWords` is assembled in the host array `sA`. -/
set_option autoImplicit false
namespace Mathproof.Problem18P37HostBuild20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18P37Isolation20261004 Mathproof.Problem18P37HostProgram20261004
open Mathproof.Problem18P37HostParse20261004
open Mathproof.Problem18RootRetainedValidatorIMP20261001

/-- The certified router, run on a query-shaped tape. -/
theorem routeProg_run {W : Nat} (B : Nat) (extR : String → Nat)
    {L t u q p e a b c : Nat} {rest : List Nat}
    (hval : ∀ v ∈ L :: t :: u :: q :: p :: e :: a :: b :: c :: rest, v < W)
    (hB : B < W) (h5 : 5 < W) :
    ∃ τ, Run W (routeProg B) (initEnv extR (L :: t :: u :: q :: p :: e :: a :: b :: c :: rest))
      τ 52 ∧ τ.out = Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 a b c := by
  set Q := L :: t :: u :: q :: p :: e :: a :: b :: c :: rest with hQ
  have r1 := Mathproof.Problem18P34Input20261002Header.reads_run routeNames Q
    (initEnv extR Q) W (by simp [routeNames, Q]) rfl
  set σ1 := readEnv routeNames Q (initEnv extR Q) with hσ1
  have hW0 : 0 < W := by omega
  have r2 := Run.assign (B := W) (σ := σ1) (x := "tag") (evalB_lit' (n := 0) hW0)
  set σ2 := σ1.setVar "tag" 0 with hσ2
  have hm : ∀ v ∈ Q, v < W := hval
  have hvL := hm L (by simp [Q]); have hvt := hm t (by simp [Q]); have hvu := hm u (by simp [Q])
  have hvq := hm q (by simp [Q]); have hvp := hm p (by simp [Q]); have hve := hm e (by simp [Q])
  have hva := hm a (by simp [Q]); have hvb := hm b (by simp [Q]); have hvc := hm c (by simp [Q])
  have hv : ∀ x, σ2.vars x < W := by
    intro x
    simp only [σ2, σ1, Q, routeNames, readEnv, Env.setVar, initEnv]
    split_ifs <;> omega
  have r3 := Mathproof.Problem18IMPSourceDispatch20261001.routeCom_run B W σ2 h5 hB hv
  refine ⟨_, by simpa [routeProg, Expr.size, routeNames] using r1.seq (r2.seq r3), ?_⟩
  simp [σ2, σ1, Q, routeNames, readEnv, Env.setVar, initEnv]

theorem store_qw {W : Nat} {σ : Env} {idx k v : Nat} (hq : (σ.arrs qA)[k]? = some v)
    (hv : v < W) (hk : k < W) (hidx : idx < (σ.arrs sA).length) (hidxW : idx < W) :
    Run W (.store sA (.lit idx) (qw k)) σ (σ.setArr sA idx v) 4 := by
  have h1 : (Expr.lit idx).evalB W σ = some idx := evalB_lit' hidxW
  have h2 : (qw k).evalB W σ = some v := by
    simp [qw, Expr.evalB, fit, hk, hq, hv]
  simpa [qw, Expr.size] using Run.store (B := W) (a := sA) h1 h2 hidx

theorem header_run {W : Nat} {σ : Env} {L t u q p e a b c : Nat} {rest : List Nat}
    (hq : σ.arrs qA = L :: t :: u :: q :: p :: e :: a :: b :: c :: rest)
    (hs : σ.arrs sA = List.replicate (11 + (e + a*b*c*e)) 0)
    (hval : ∀ v ∈ L :: t :: u :: q :: p :: e :: a :: b :: c :: rest, v < W)
    (hNW : 11 + (e + a*b*c*e) < W) (he : 0 < e) (hc : 0 < c) :
    ∃ σ', Run W header σ σ' 60 ∧
      σ'.arrs sA = [10 + (e + a*b*c*e), 0, u, q, p, e, a, b, c] ++
        List.replicate (e + a*b*c*e + 2) 0 ∧
      (∀ y, y ≠ sA → σ'.arrs y = σ.arrs y) ∧ σ'.vars = σ.vars ∧
      σ'.inp = σ.inp ∧ σ'.out = σ.out := by
  set N := e + a*b*c*e with hN
  have hm : ∀ v ∈ L :: t :: u :: q :: p :: e :: a :: b :: c :: rest, v < W := hval
  have hvu := hm u (by simp); have hvq := hm q (by simp); have hvp := hm p (by simp)
  have hve := hm e (by simp); have hva := hm a (by simp); have hvb := hm b (by simp)
  have hvc := hm c (by simp)
  have hab : a*b ≤ N := by
    have : a*b ≤ a*b*c := Nat.le_mul_of_pos_right _ hc
    have : a*b*c ≤ a*b*c*e := Nat.le_mul_of_pos_right _ he
    omega
  have habc : a*b*c ≤ N := by
    have : a*b*c ≤ a*b*c*e := Nat.le_mul_of_pos_right _ he
    omega
  -- first store: s[0] := 10 + cells
  have hcells : cells.evalB W σ = some N := by
    simp [cells, qw, Expr.evalB, fit, hq, hva, hvb, hvc, hve, show 5 < W by omega,
      show 6 < W by omega, show 7 < W by omega, show 8 < W by omega,
      show a*b < W by omega, show a*b*c < W by omega, show a*b*c*e < W by omega,
      show e + a*b*c*e < W by omega, hN]
  have h0 : (Expr.add (.lit 10) cells).evalB W σ = some (10 + N) := by
    simp only [Expr.evalB, hcells]; simp [fit, show 10 < W by omega, show 10 + N < W by omega]
  have hlen0 : (σ.arrs sA).length = 11 + N := by simp [hs]
  have s0 : Run W (.store sA (.lit 0) (.add (.lit 10) cells)) σ (σ.setArr sA 0 (10+N))
      (1 + 1 + (Expr.add (.lit 10) cells).size) :=
    Run.store (evalB_lit' (by omega)) h0 (by omega)
  let σ0 := σ.setArr sA 0 (10+N)
  have q0 : σ0.arrs qA = σ.arrs qA := by simp [σ0, Env.setArr]
  have l0 : (σ0.arrs sA).length = 11 + N := by simp [σ0, Env.setArr, hlen0]
  have s2 := store_qw (σ := σ0) (idx := 2) (k := 2) (v := u) (by rw [q0, hq]; rfl) hvu (by omega)
    (by omega) (by omega)
  let σ2 := σ0.setArr sA 2 u
  have q2 : σ2.arrs qA = σ.arrs qA := by simp [σ2, σ0, Env.setArr]
  have l2 : (σ2.arrs sA).length = 11 + N := by simp [σ2, Env.setArr, l0]
  have s3 := store_qw (σ := σ2) (idx := 3) (k := 3) (v := q) (by rw [q2, hq]; rfl) hvq (by omega)
    (by omega) (by omega)
  let σ3 := σ2.setArr sA 3 q
  have q3 : σ3.arrs qA = σ.arrs qA := by simp [σ3, σ2, σ0, Env.setArr]
  have l3 : (σ3.arrs sA).length = 11 + N := by simp [σ3, Env.setArr, l2]
  have s4 := store_qw (σ := σ3) (idx := 4) (k := 4) (v := p) (by rw [q3, hq]; rfl) hvp (by omega)
    (by omega) (by omega)
  let σ4 := σ3.setArr sA 4 p
  have q4 : σ4.arrs qA = σ.arrs qA := by simp [σ4, σ3, σ2, σ0, Env.setArr]
  have l4 : (σ4.arrs sA).length = 11 + N := by simp [σ4, Env.setArr, l3]
  have s5 := store_qw (σ := σ4) (idx := 5) (k := 5) (v := e) (by rw [q4, hq]; rfl) hve (by omega)
    (by omega) (by omega)
  let σ5 := σ4.setArr sA 5 e
  have q5 : σ5.arrs qA = σ.arrs qA := by simp [σ5, σ4, σ3, σ2, σ0, Env.setArr]
  have l5 : (σ5.arrs sA).length = 11 + N := by simp [σ5, Env.setArr, l4]
  have s6 := store_qw (σ := σ5) (idx := 6) (k := 6) (v := a) (by rw [q5, hq]; rfl) hva (by omega)
    (by omega) (by omega)
  let σ6 := σ5.setArr sA 6 a
  have q6 : σ6.arrs qA = σ.arrs qA := by simp [σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr]
  have l6 : (σ6.arrs sA).length = 11 + N := by simp [σ6, Env.setArr, l5]
  have s7 := store_qw (σ := σ6) (idx := 7) (k := 7) (v := b) (by rw [q6, hq]; rfl) hvb (by omega)
    (by omega) (by omega)
  let σ7 := σ6.setArr sA 7 b
  have q7 : σ7.arrs qA = σ.arrs qA := by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr]
  have l7 : (σ7.arrs sA).length = 11 + N := by simp [σ7, Env.setArr, l6]
  have s8 := store_qw (σ := σ7) (idx := 8) (k := 8) (v := c) (by rw [q7, hq]; rfl) hvc (by omega)
    (by omega) (by omega)
  let σ8 := σ7.setArr sA 8 c
  refine ⟨σ8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := s0.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))
    exact this.mono (by simp [cells, qw, Expr.size])
  · simp only [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr, if_true, hs]
    rw [show 11 + N = (N + 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [List.replicate_succ]
  · intro y hy; simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr, hy]
  · simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr]
  · simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr]
  · simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ0, Env.setArr]

def CInv (N : Nat) (Q P : List Nat) (σ0 : Env) (σ : Env) : Prop :=
  ∃ j, j ≤ N ∧ σ.vars ri = j ∧ σ.vars rn = N ∧ σ.arrs qA = Q ∧
    σ.arrs sA = P ++ (Q.drop 9).take j ++ List.replicate (N - j) 0 ∧
    (∀ y, y ≠ ri → y ≠ rn → σ.vars y = σ0.vars y) ∧
    (∀ a, a ≠ sA → σ.arrs a = σ0.arrs a) ∧ σ.inp = σ0.inp ∧ σ.out = σ0.out

theorem copy_run {W N : Nat} {σ : Env} {Q P : List Nat}
    (hq : σ.arrs qA = Q) (hs : σ.arrs sA = P ++ List.replicate N 0) (hP : P.length = 11)
    (hQ : 9 + N ≤ Q.length) (hQW : Q.length + 12 < W) (hval : ∀ v ∈ Q, v < W)
    (hcells : cells.evalB W σ = some N) :
    ∃ σ', Run W copy σ σ' (20 * (N + 2) + 40) ∧
      σ'.arrs sA = P ++ (Q.drop 9).take N ∧
      (∀ y, y ≠ ri → y ≠ rn → σ'.vars y = σ.vars y) ∧
      (∀ a, a ≠ sA → σ'.arrs a = σ.arrs a) ∧ σ'.inp = σ.inp ∧ σ'.out = σ.out := by
  have hNW : N < W := by omega
  have r1 : Run W (.assign rn cells) σ (σ.setVar rn N) (1 + cells.size) := Run.assign hcells
  let σa := σ.setVar rn N
  have r2 : Run W (.assign ri (.lit 0)) σa (σa.setVar ri 0) (1 + 1) := by
    simpa [Expr.size] using Run.assign (B := W) (x := ri) (σ := σa) (evalB_lit' (n := 0) (by omega))
  let σb := σa.setVar ri 0
  have hI0 : CInv N Q P σ σb := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [σb, Env.setVar]
    · simp [σb, σa, Env.setVar]
    · simp [σb, σa, Env.setVar, hq]
    · simp [σb, σa, Env.setVar, hs]
    · intro y h1 h2; simp [σb, σa, Env.setVar, h1, h2]
    · intro a _; simp [σb, σa, Env.setVar]
    · simp [σb, σa, Env.setVar]
    · simp [σb, σa, Env.setVar]
  have hcond : ∀ τ : Env, τ.vars ri < W → τ.vars rn < W →
      copyCond.evalB W τ = some (decide (τ.vars ri < τ.vars rn)) := by
    intro τ h1 h2; simp [copyCond, Cond.evalB, Expr.evalB, fit, h1, h2]
  have hdef : ∀ τ, CInv N Q P σ τ → ∃ v, copyCond.evalB W τ = some v := by
    rintro τ ⟨j, hj, hi, hn, -⟩
    exact ⟨_, hcond τ (by omega) (by omega)⟩
  have hstep : ∀ τ, CInv N Q P σ τ → copyCond.evalB W τ = some true →
      ∃ τ', Run W copyBody τ τ' 12 ∧ CInv N Q P σ τ' ∧ N - τ'.vars ri < N - τ.vars ri := by
    rintro τ ⟨j, hj, hi, hn, hqa, hsa, hvars, harrs, hinp, hout⟩ hc
    rw [hcond τ (by omega) (by omega), hi, hn] at hc
    have hjN : j < N := by simpa using hc
    have hjQ : 9 + j < Q.length := by omega
    have hv : Q[9 + j] < W := hval _ (List.getElem_mem hjQ)
    have e1 : (Expr.add (.lit 11) (.var ri)).evalB W τ = some (11 + j) := by
      simp [Expr.evalB, fit, hi, show 11 < W by omega, show j < W by omega,
        show 11 + j < W by omega]
    have e2 : (Expr.get qA (.add (.lit 9) (.var ri))).evalB W τ = some Q[9 + j] := by
      simp [Expr.evalB, fit, hi, hqa, show 9 < W by omega, show j < W by omega,
        show 9 + j < W by omega, hjQ, hv]
    have hlen : 11 + j < (τ.arrs sA).length := by rw [hsa]; simp [hP]; omega
    have s1 := Run.store (B := W) (a := sA) e1 e2 hlen
    let τ1 := τ.setArr sA (11 + j) Q[9 + j]
    have hτ1i : τ1.vars ri = j := by simpa [τ1, Env.setArr] using hi
    have e3 : (Expr.add (.var ri) (.lit 1)).evalB W τ1 = some (j + 1) := by
      simp only [Expr.evalB, hτ1i]
      simp [fit, show j < W by omega, show 1 < W by omega, show j + 1 < W by omega]
    have s2 := Run.assign (B := W) (x := ri) e3
    refine ⟨τ1.setVar ri (j+1), (s1.seq s2).mono (by simp [Expr.size]), ?_, ?_⟩
    · refine ⟨j+1, by omega, by simp [Env.setVar], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [τ1, Env.setVar, Env.setArr, hn]
      · simp [τ1, Env.setVar, Env.setArr, hqa]
      · simp only [τ1, Env.setVar, Env.setArr, if_true]
        rw [hsa, show N - j = (N - (j+1)) + 1 by omega]
        have hl2 : (P ++ List.take j (List.drop 9 Q)).length = 11 + j := by
          simp [hP]; omega
        have hs2 := set_append_replicate (P ++ List.take j (List.drop 9 Q)) (N - (j+1)) Q[9 + j]
        rw [hl2] at hs2
        rw [hs2]
        have hjd : j < (List.drop 9 Q).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hjd]
        simp [List.append_assoc, Nat.add_comm]
      · intro y h1 h2; simp [τ1, Env.setVar, Env.setArr, h1, hvars y h1 h2]
      · intro a ha; simp [τ1, Env.setVar, Env.setArr, ha, harrs a ha]
      · simp [τ1, Env.setVar, Env.setArr, hinp]
      · simp [τ1, Env.setVar, Env.setArr, hout]
    · simp [Env.setVar, hi]; omega
  obtain ⟨σ1, hr, hI1, hf⟩ := Run.while_count (B := W) (CInv N Q P σ) (fun τ => N - τ.vars ri) 12
    hdef hstep hI0
  obtain ⟨j, hj, hi, hn, hqa, hsa, hvars, harrs, hinp, hout⟩ := hI1
  rw [hcond σ1 (by omega) (by omega), hi, hn] at hf
  have hjN : j = N := by simp at hf; omega
  subst hjN
  refine ⟨σ1, ?_, ?_, hvars, harrs, hinp, hout⟩
  · have := r1.seq (r2.seq hr)
    refine this.mono ?_
    have hb : σb.vars ri = 0 := by simp [σb, Env.setVar]
    simp only [hb, copyCond, Cond.size, Expr.size, cells, qw]
    omega
  · rw [hsa]; simp

theorem cells_evalB {W : Nat} {σ : Env} {L t u q p e a b c : Nat} {rest : List Nat}
    (hq : σ.arrs qA = L :: t :: u :: q :: p :: e :: a :: b :: c :: rest)
    (hval : ∀ v ∈ L :: t :: u :: q :: p :: e :: a :: b :: c :: rest, v < W)
    (hNW : 11 + (e + a*b*c*e) < W) (he : 0 < e) (hc : 0 < c) :
    cells.evalB W σ = some (e + a*b*c*e) := by
  have hm : ∀ v ∈ L :: t :: u :: q :: p :: e :: a :: b :: c :: rest, v < W := hval
  have hve := hm e (by simp); have hva := hm a (by simp); have hvb := hm b (by simp)
  have hvc := hm c (by simp)
  have h1 : a*b ≤ a*b*c := Nat.le_mul_of_pos_right _ hc
  have h2 : a*b*c ≤ a*b*c*e := Nat.le_mul_of_pos_right _ he
  simp [cells, qw, Expr.evalB, fit, hq, hva, hvb, hvc, hve, show 5 < W by omega,
    show 6 < W by omega, show 7 < W by omega, show 8 < W by omega,
    show a*b < W by omega, show a*b*c < W by omega, show a*b*c*e < W by omega,
    show e + a*b*c*e < W by omega]

theorem host_not_pre (s tag z : String) : "P37#" ++ s ≠ pre tag z :=
  fun h => pre_ne_host tag z s h.symm

theorem build_run {W B : Nat} {σ : Env} {L t u q p e a b c : Nat} {rest : List Nat}
    (extR : String → Nat)
    (hq : σ.arrs qA = L :: t :: u :: q :: p :: e :: a :: b :: c :: rest)
    (hs : σ.arrs sA = List.replicate (11 + (e + a*b*c*e)) 0)
    (hval : ∀ v ∈ L :: t :: u :: q :: p :: e :: a :: b :: c :: rest, v < W)
    (hQW : rest.length + 30 < W) (hN : e + a*b*c*e ≤ rest.length)
    (he : 0 < e) (hc : 0 < c) (hB : B < W)
    (hRv : ∀ y, σ.vars (pre "R" y) = 0)
    (hRa : ∀ y, σ.arrs (pre "R" y) = List.replicate (extR y) 0)
    (hrin : σ.vars "P37#rin" = 0) :
    ∃ σ', Run W (build B) σ σ' (20 * (rest.length + 2) + 500) ∧
      σ'.arrs sA = (10 + (e + a*b*c*e)) :: 0 :: u :: q :: p :: e :: a :: b :: c ::
        (Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 a b c ++
          rest.take (e + a*b*c*e)) ∧
      σ'.arrs qA = L :: t :: u :: q :: p :: e :: a :: b :: c :: rest ∧
      σ'.inp = σ.inp ∧ σ'.out = σ.out ∧
      (∀ y, y ≠ sA → y ≠ ri → y ≠ rn → y ≠ "P37#pr" → y ≠ "P37#rin" →
        (∀ z, y ≠ pre "R" z) → σ'.vars y = σ.vars y ∧ σ'.arrs y = σ.arrs y) := by
  set N := e + a*b*c*e with hNdef
  set Q := L :: t :: u :: q :: p :: e :: a :: b :: c :: rest with hQdef
  have hQl : Q.length = rest.length + 9 := by simp [Q]
  obtain ⟨σh, rh, hsh, harrh, hvarsh, hinph, houth⟩ :=
    header_run (W := W) hq hs hval (by omega) he hc
  have rp := Run.assign (B := W) (x := "P37#pr") (σ := σh) (evalB_lit' (n := 9) (by omega))
  let σp := σh.setVar "P37#pr" 9
  have hqp : σp.arrs qA = Q := by simp [σp, Env.setVar]; rw [harrh qA (by decide), hq]
  have hsp : σp.arrs sA = [10 + N, 0, u, q, p, e, a, b, c] ++ List.replicate (N + 2) 0 := by
    simp [σp, Env.setVar, hsh, hNdef]
  obtain ⟨τR, rR, hoR⟩ := routeProg_run (W := W) B extR hval hB (by omega)
  rw [← hQdef] at rR
  have hR := iso_run fresh_IR rR σp [10 + N, 0, u, q, p, e, a, b, c]
    ([10 + N, 0, u, q, p, e, a, b, c] ++ List.replicate (N + 2) 0)
    (fun y => by
      have : pre "R" y ≠ "P37#pr" := pre_ne_host "R" y "pr"
      simp [σp, Env.setVar, IR, this, hvarsh, hRv])
    (fun y => by
      have : pre "R" y ≠ sA := pre_ne_host "R" y "s"
      simp [σp, Env.setVar, IR]; rw [harrh _ this, hRa])
    (by simp [σp, Env.setVar, IR, hvarsh, hrin])
    ⟨[], by simp [IR, hqp]⟩
    (by simp [IR, hqp, hQl]; omega)
    (by simpa [IR, hqp] using hval)
    (fun h => by simp [IR] at h)
    (fun _ => by simp [σp, Env.setVar, IR])
    (fun _ => by simp [IR, hsp])
    (fun _ => by simp [IR, hsp])
    (fun _ => by simp; omega)
    (fun _ => by simp [IR, hsp])
    (fun _ => by
      simp [hoR, Mathproof.Problem18IMPSourceDispatch20261001.routeWords_source])
  obtain ⟨τ', rI, hinv, hfr⟩ := hR
  have hptr : τ'.vars "P37#pr" = 11 := by
    have := hinv.outPtr rfl
    simpa [IR, hoR, Mathproof.Problem18IMPSourceDispatch20261001.routeWords_source] using this
  have htake := hinv.outArr rfl
  have hdrop := hinv.outRest rfl
  simp only [IR] at htake hdrop
  rw [hptr] at htake hdrop
  have hsR : τ'.arrs sA = ([10 + N, 0, u, q, p, e, a, b, c] ++
      Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 a b c) ++
      List.replicate N 0 := by
    rw [← List.take_append_drop 11 (τ'.arrs sA), htake, hdrop, hoR]
    simp
  have hqR : τ'.arrs qA = Q := by
    rw [hfr.arrs qA (fun z => host_not_pre "q" "R" z) (by decide)]; exact hqp
  obtain ⟨σc, rc, hsc, hvc', harrc, hinpc, houtc⟩ := copy_run (W := W) (N := N) (σ := τ')
    (Q := Q) hqR hsR (by simp [Mathproof.Problem18IMPSourceDispatch20261001.routeWords_source])
    (by simp [Q]; omega) (by simp [Q]; omega) hval
    (by rw [hNdef]; exact cells_evalB hqR hval (by omega) he hc)
  refine ⟨σc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := rh.seq (rp.seq (rI.seq rc))
    exact this.mono (by simp [Expr.size]; omega)
  · rw [hsc]; simp [Q]
  · rw [harrc qA (by decide), hqR]
  · rw [hinpc, hfr.inp]; simp [σp, Env.setVar, hinph]
  · rw [houtc, hfr.out rfl]; simp [σp, Env.setVar, houth]
  · intro y h1 h2 h3 h4 h5 h6
    have hv1 := hvc' y h2 h3
    have hv2 := hfr.vars y (fun z => h6 z) h5 h4
    have ha1 := harrc y h1
    have ha2 := hfr.arrs y (fun z => h6 z) h1
    refine ⟨?_, ?_⟩
    · rw [hv1, hv2]; simp [σp, Env.setVar, h4, hvarsh]
    · rw [ha1, ha2]; simp [σp, Env.setVar]; exact harrh y h1

end Mathproof.Problem18P37HostBuild20261004
end

-- Module 1034/1686: Mathproof.Meta.Problem18P37HostRun20261004
section
/-! Whole-host execution of the P37 dispatcher from the given source-check run
and the selected branch run (both as ordinary initial-state runs). -/
set_option autoImplicit false
namespace Mathproof.Problem18P37HostRun20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18P37Isolation20261004 Mathproof.Problem18P37HostProgram20261004
open Mathproof.Problem18P37HostParse20261004 Mathproof.Problem18P37HostBuild20261004

theorem pre_P_ne_B (y y' : String) : pre "B" y ≠ pre "P" y' := by
  intro h; have := congrArg (fun t => t.toList.take 5) h; simp [pre, String.toList_append] at this
theorem pre_P_ne_L (y y' : String) : pre "L" y ≠ pre "P" y' := by
  intro h; have := congrArg (fun t => t.toList.take 5) h; simp [pre, String.toList_append] at this
theorem pre_B_ne_L (y y' : String) : pre "L" y ≠ pre "B" y' := by
  intro h; have := congrArg (fun t => t.toList.take 5) h; simp [pre, String.toList_append] at this

/-- Allocation assembled from the host extents and the four name spaces. -/
noncomputable def mkExt (base extS extP extB extL : String → Nat) : String → Nat := by
  classical
  exact fun y =>
    if h : ∃ z, y = pre "S" z then extS h.choose else
    if h : ∃ z, y = pre "P" z then extP h.choose else
    if h : ∃ z, y = pre "B" z then extB h.choose else
    if h : ∃ z, y = pre "L" z then extL h.choose else base y

section
variable (base extS extP extB extL : String → Nat)

theorem mkExt_S (z : String) : mkExt base extS extP extB extL (pre "S" z) = extS z := by
  have h : ∃ w, pre "S" z = pre "S" w := ⟨z, rfl⟩
  simp only [mkExt, dif_pos h]
  exact congrArg extS (pre_inj "S" h.choose_spec).symm

theorem mkExt_P (z : String) : mkExt base extS extP extB extL (pre "P" z) = extP z := by
  have h : ∃ w, pre "P" z = pre "P" w := ⟨z, rfl⟩
  have h0 : ¬ ∃ w, pre "P" z = pre "S" w := fun ⟨w, hw⟩ => pre_S_ne_P z w hw
  simp only [mkExt, dif_neg h0, dif_pos h]
  exact congrArg extP (pre_inj "P" h.choose_spec).symm

theorem mkExt_B (z : String) : mkExt base extS extP extB extL (pre "B" z) = extB z := by
  have h : ∃ w, pre "B" z = pre "B" w := ⟨z, rfl⟩
  have h0 : ¬ ∃ w, pre "B" z = pre "S" w := fun ⟨w, hw⟩ => pre_S_ne_B z w hw
  have h1 : ¬ ∃ w, pre "B" z = pre "P" w := fun ⟨w, hw⟩ => pre_P_ne_B z w hw
  simp only [mkExt, dif_neg h0, dif_neg h1, dif_pos h]
  exact congrArg extB (pre_inj "B" h.choose_spec).symm

theorem mkExt_L (z : String) : mkExt base extS extP extB extL (pre "L" z) = extL z := by
  have h : ∃ w, pre "L" z = pre "L" w := ⟨z, rfl⟩
  have h0 : ¬ ∃ w, pre "L" z = pre "S" w := fun ⟨w, hw⟩ => pre_S_ne_L z w hw
  have h1 : ¬ ∃ w, pre "L" z = pre "P" w := fun ⟨w, hw⟩ => pre_P_ne_L z w hw
  have h2 : ¬ ∃ w, pre "L" z = pre "B" w := fun ⟨w, hw⟩ => pre_B_ne_L z w hw
  simp only [mkExt, dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h]
  exact congrArg extL (pre_inj "L" h.choose_spec).symm

theorem mkExt_host (s : String) :
    mkExt base extS extP extB extL ("P37#" ++ s) = base ("P37#" ++ s) := by
  have h : ∀ t, ¬ ∃ w, "P37#" ++ s = pre t w := fun t ⟨w, hw⟩ => host_not_pre s t w hw
  simp only [mkExt, dif_neg (h "S"), dif_neg (h "P"), dif_neg (h "B"), dif_neg (h "L")]
end

/-- Static branch selection used in the analysis of `dispatch`. -/
def selectBranch (k : Nat) (p34 bnd lrg : Com) : Com :=
  if k = 1 then p34 else if k = 2 then bnd else lrg

theorem selectBranch_1 (p34 bnd lrg : Com) : selectBranch 1 p34 bnd lrg = p34 := rfl
theorem selectBranch_2 (p34 bnd lrg : Com) : selectBranch 2 p34 bnd lrg = bnd := rfl
theorem selectBranch_3 (p34 bnd lrg : Com) : selectBranch 3 p34 bnd lrg = lrg := rfl

def isoOf (k : Nat) : Iso := if k = 1 then IP else if k = 2 then IB else IL

theorem dispatch_false {W : Nat} (p34 bnd lrg : Com) {σ : Env}
    (hso : σ.arrs soA = [0]) (hW : 10 < W) :
    Run W (dispatch p34 bnd lrg) σ σ 10 := by
  have hc : (Cond.eq (.get soA (.lit 0)) (.lit 1)).evalB W σ = some false := by
    simp [Cond.evalB, Expr.evalB, fit, hso, show 0 < W by omega, show 1 < W by omega]
  have := Run.ite_false (c := .ite (.eq (.get sA (.lit 10)) (.lit 1)) (iso IP p34)
      (.ite (.eq (.get sA (.lit 10)) (.lit 2)) (iso IB bnd) (iso IL lrg))) hc Run.skip
  exact this.mono (by simp [Cond.size, Expr.size])

theorem dispatch_true {W : Nat} (p34 bnd lrg : Com) {σ τ : Env} {k T : Nat}
    (hso : σ.arrs soA = [1]) (hk : (σ.arrs sA)[10]? = some k) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hW : 10 < W)
    (hr : Run W (iso (isoOf k) (selectBranch k p34 bnd lrg)) σ τ T) :
    Run W (dispatch p34 bnd lrg) σ τ (T + 20) := by
  have hc : (Cond.eq (.get soA (.lit 0)) (.lit 1)).evalB W σ = some true := by
    simp [Cond.evalB, Expr.evalB, fit, hso, show 0 < W by omega, show 1 < W by omega]
  have hkW : k < W := by omega
  have hc1 : (Cond.eq (.get sA (.lit 10)) (.lit 1)).evalB W σ = some (k == 1) := by
    simp [Cond.evalB, Expr.evalB, fit, hk, hkW, show 10 < W by omega, show 1 < W by omega]
  have hc2 : (Cond.eq (.get sA (.lit 10)) (.lit 2)).evalB W σ = some (k == 2) := by
    simp [Cond.evalB, Expr.evalB, fit, hk, hkW, show 10 < W by omega, show 2 < W by omega]
  have hsz : (Cond.eq (.get soA (.lit 0)) (.lit 1)).size = 4 := rfl
  have hsz1 : (Cond.eq (.get sA (.lit 10)) (.lit 1)).size = 4 := rfl
  have hsz2 : (Cond.eq (.get sA (.lit 10)) (.lit 2)).size = 4 := rfl
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · have h1 := Run.ite_true (d := .ite (.eq (.get sA (.lit 10)) (.lit 2)) (iso IB bnd) (iso IL lrg))
      (hc1.trans rfl) (by simpa [isoOf, selectBranch] using hr)
    have h0 := Run.ite_true (d := Com.skip) hc h1
    exact h0.mono (by rw [hsz, hsz1]; omega)
  · have h2 := Run.ite_true (d := iso IL lrg) (hc2.trans rfl)
      (by simpa [isoOf, selectBranch] using hr)
    have h1 := Run.ite_false (c := iso IP p34) (hc1.trans rfl) h2
    have h0 := Run.ite_true (d := Com.skip) hc h1
    exact h0.mono (by rw [hsz, hsz1, hsz2]; omega)
  · have h2 := Run.ite_false (c := iso IB bnd) (hc2.trans rfl)
      (by simpa [isoOf, selectBranch] using hr)
    have h1 := Run.ite_false (c := iso IP p34) (hc1.trans rfl) h2
    have h0 := Run.ite_true (d := Com.skip) hc h1
    exact h0.mono (by rw [hsz, hsz1, hsz2]; omega)

theorem fresh_isoOf (k : Nat) : Fresh (isoOf k) := by
  unfold isoOf; split_ifs
  · exact fresh_IP
  · exact fresh_IB
  · exact fresh_IL

theorem isoOf_redirect (k : Nat) : (isoOf k).redirect = false := by
  unfold isoOf; split_ifs <;> rfl

theorem isoOf_tin (k : Nat) : (isoOf k).tin = qA := by
  unfold isoOf; split_ifs <;> rfl

/-- The tag of the name space used by branch `k`. -/
def tagOf (k : Nat) : String := if k = 1 then "P" else if k = 2 then "B" else "L"

theorem isoOf_ren (k : Nat) : (isoOf k).ren = pre (tagOf k) := by
  unfold isoOf tagOf; split_ifs <;> rfl

theorem isoOf_pin' (k : Nat) : ∃ s ∈ ["pP", "pB", "pL"], (isoOf k).pin = "P37#" ++ s := by
  unfold isoOf; split_ifs
  · exact ⟨"pP", by simp, rfl⟩
  · exact ⟨"pB", by simp, rfl⟩
  · exact ⟨"pL", by simp, rfl⟩

theorem tagOf_ne_S (k : Nat) (y z : String) : pre (tagOf k) y ≠ pre "S" z := by
  unfold tagOf; split_ifs
  · exact pre_S_ne_P y z
  · exact pre_S_ne_B y z
  · exact pre_S_ne_L y z

theorem tagOf_ne_R (k : Nat) (y z : String) : pre (tagOf k) y ≠ pre "R" z := by
  unfold tagOf; split_ifs
  · exact pre_R_ne_P y z
  · exact pre_R_ne_B y z
  · exact pre_R_ne_L y z

theorem mkExt_tag (base extS extX : String → Nat) (k : Nat) (z : String) :
    mkExt base extS extX extX extX (pre (tagOf k) z) = extX z := by
  unfold tagOf; split_ifs
  · exact mkExt_P _ _ _ _ _ z
  · exact mkExt_B _ _ _ _ _ z
  · exact mkExt_L _ _ _ _ _ z

theorem answerWords_some (r : Bool) :
    Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some r) = [if r then 1 else 0] := by
  cases r <;> rfl

/-- The whole host, from the source-check run and the selected branch run. -/
theorem host_run {W B : Nat} (p34 bnd lrg : Com) {u q p e a b c : Nat} {rest : List Nat}
    (hN : e + a*b*c*e ≤ rest.length) (he : 0 < e) (hc : 0 < c)
    (hval : ∀ v ∈ 1 :: u :: q :: p :: e :: a :: b :: c :: rest, v < W)
    (hW : rest.length + 40 < W) (hB : B < W)
    {extS : String → Nat} {τS : Env} {TS : Nat} {r : Bool}
    (hS : Run W Mathproof.Problem18P36RoutedAssembly20261003.program
      (initEnv extS ((10 + (e + a*b*c*e)) :: ([0,u,q,p,e,a,b,c] ++
        Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 a b c ++
        rest.take (e + a*b*c*e)))) τS TS)
    (hSout : τS.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some r))
    {extX : String → Nat} {τX : Env} {TX : Nat} {ans : List Nat}
    (hX : r = true → Run W (selectBranch (Mathproof.Problem18EncodedSourceCheck20261001.branch
        B a b c) p34 bnd lrg)
      (initEnv extX ((rest.length + 8) :: 1 :: u :: q :: p :: e :: a :: b :: c :: rest)) τX TX ∧
        τX.out = ans) :
    ∃ ext τ, Run W (host B p34 bnd lrg)
      (initEnv ext ((rest.length + 8) :: 1 :: u :: q :: p :: e :: a :: b :: c :: rest)) τ
      (40 * (rest.length + 10) + 700 + 7 * TS + 7 * TX) ∧
      τ.out = if r then ans else [] := by
  set N := e + a*b*c*e with hNdef
  set ws := 1 :: u :: q :: p :: e :: a :: b :: c :: rest with hws
  have hwl : ws.length = rest.length + 8 := by simp [ws]
  let base : String → Nat := fun y =>
    if y = qA then rest.length + 9 else if y = sA then 11 + N else if y = soA then 1 else 0
  let ext := mkExt base extS extX extX extX
  have eqA : ext qA = ws.length + 1 := by
    show mkExt base extS extX extX extX ("P37#" ++ "q") = _
    rw [mkExt_host]; simp [base, qA, hwl]
  have esA : ext sA = 11 + N := by
    show mkExt base extS extX extX extX ("P37#" ++ "s") = _
    rw [mkExt_host]; simp [base, qA, sA]
  have esoA : ext soA = 1 := by
    show mkExt base extS extX extX extX ("P37#" ++ "so") = _
    rw [mkExt_host]; simp [base, qA, sA, soA]
  -- parse
  obtain ⟨σ1, r1, hq1, hinp1, hout1, hv1, ha1⟩ := parse_run (W := W) ext ws eqA
    (by rw [hwl]; omega) hval
  rw [hwl] at r1 hq1
  -- build
  have hval' : ∀ v ∈ (rest.length + 8) :: 1 :: u :: q :: p :: e :: a :: b :: c :: rest, v < W := by
    intro v hv; rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · exact hval v hv
  have hhost1 : ∀ y, (∀ s, y ≠ "P37#" ++ s) → σ1.vars y = 0 ∧ σ1.arrs y = List.replicate (ext y) 0 :=
    fun y hy => ⟨hv1 y (hy "i") (hy "x") (hy "L"), ha1 y (hy "q")⟩
  have hs1 : σ1.arrs sA = List.replicate (11 + N) 0 := by rw [ha1 sA (by decide), esA]
  obtain ⟨σ2, r2, hs2, hq2, hinp2, hout2, hfr2⟩ := build_run (W := W) (B := B)
    (fun y => ext (pre "R" y)) hq1 hs1 hval' (by omega) hN he hc hB
    (fun y => (hhost1 _ (fun s => pre_ne_host "R" y s)).1)
    (fun y => (hhost1 _ (fun s => pre_ne_host "R" y s)).2)
    (hv1 _ (by decide) (by decide) (by decide))
  have hclean2 : ∀ y, (∀ s, y ≠ "P37#" ++ s) → (∀ z, y ≠ pre "R" z) →
      σ2.vars y = 0 ∧ σ2.arrs y = List.replicate (ext y) 0 := by
    intro y hy hR
    obtain ⟨h1, h2⟩ := hfr2 y (hy "s") (hy "i") (hy "n") (hy "pr") (hy "rin") hR
    rw [h1, h2]; exact hhost1 y hy
  have hhost2 : ∀ s, s ≠ "s" → s ≠ "i" → s ≠ "n" → s ≠ "pr" → s ≠ "rin" → s ≠ "x" → s ≠ "L" →
      s ≠ "q" → σ2.vars ("P37#" ++ s) = 0 ∧ σ2.arrs ("P37#" ++ s) =
        List.replicate (ext ("P37#" ++ s)) 0 := by
    intro s h1 h2 h3 h4 h5 h6 h7 h8
    have hne : ∀ t, t ≠ s → "P37#" ++ s ≠ "P37#" ++ t := by
      intro t ht h; apply ht
      have := congrArg String.toList h
      simp only [String.toList_append, List.append_cancel_left_eq] at this
      exact (String.toList_inj.mp this).symm
    obtain ⟨g1, g2⟩ := hfr2 ("P37#" ++ s) (hne "s" (Ne.symm h1)) (hne "i" (Ne.symm h2))
      (hne "n" (Ne.symm h3)) (hne "pr" (Ne.symm h4)) (hne "rin" (Ne.symm h5))
      (fun z => host_not_pre s "R" z)
    rw [g1, g2]
    exact ⟨hv1 _ (hne "i" (Ne.symm h2)) (hne "x" (Ne.symm h6)) (hne "L" (Ne.symm h7)),
      ha1 _ (hne "q" (Ne.symm h8))⟩
  -- check
  have hroute := Mathproof.Problem18IMPSourceDispatch20261001.routeWords_source B a b c
  have hord := Mathproof.Problem18IMPSourceDispatch20261001.orderCode_lt
    (Problem18TensorSorting20261001.sortOrder a b c)
  have hbr := Mathproof.Problem18EncodedSourceCheck20261001.branch_range B a b c
  have hNr : (rest.take N).length = N := by simp; omega
  have hrestW : ∀ v ∈ rest, v < W := fun v hv => hval v (by simp [ws, hv])
  have hmemT : ∀ v ∈ rest.take N, v < W := fun v hv => hrestW v (List.mem_of_mem_take hv)
  have hsoA2 : σ2.arrs soA = [0] := by
    show σ2.arrs ("P37#" ++ "so") = [0]
    rw [(hhost2 "so" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).2]
    show List.replicate (ext soA) 0 = [0]; rw [esoA]; rfl
  have hm : ∀ v ∈ ws, v < W := hval
  have hvu := hm u (by simp [ws]); have hvq := hm q (by simp [ws])
  have hvp := hm p (by simp [ws]); have hve := hm e (by simp [ws])
  have hva := hm a (by simp [ws]); have hvb := hm b (by simp [ws]); have hvc := hm c (by simp [ws])
  obtain ⟨σ3, r3, inv3, fr3⟩ := iso_run fresh_IS hS σ2 [] [0]
    (fun x => (hclean2 (pre "S" x) (pre_ne_host "S" x) (fun z => pre_R_ne_S x z)).1)
    (fun x => by
      show σ2.arrs (pre "S" x) = _
      rw [(hclean2 (pre "S" x) (pre_ne_host "S" x) (fun z => pre_R_ne_S x z)).2]
      show List.replicate (mkExt base extS extX extX extX (pre "S" x)) 0 = _
      rw [mkExt_S])
    ((hhost2 "ps" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1)
    ⟨[], by show σ2.arrs sA = _; rw [hs2]; simp [hroute, hNdef]⟩
    (by show (σ2.arrs sA).length < W; rw [hs2]; simp [hroute]; omega)
    (by
      show ∀ v ∈ σ2.arrs sA, v < W
      rw [hs2]; intro v hv
      simp only [hroute, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
      rcases hv with h | h | h | h | h | h | h | h | h | (h | h) | h
      all_goals first | (subst h; omega) | exact hmemT v h)
    (fun h => by simp [IS] at h)
    (fun _ => (hhost2 "pso" (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).1)
    (fun _ => by simp)
    (fun _ => by show (σ2.arrs soA).length = _; rw [hsoA2])
    (fun _ => by simp; omega)
    (fun _ => by show (σ2.arrs soA).drop 0 = _; rw [hsoA2]; rfl)
    (fun _ => by rw [hSout, answerWords_some]; simp)
  have hptr3 := inv3.outPtr rfl
  have harr3 := inv3.outArr rfl
  have hlen3 := inv3.outLen rfl
  simp only [IS] at hptr3 harr3 hlen3
  rw [hSout, answerWords_some] at hptr3 harr3
  simp at hptr3 harr3 hlen3
  have hso3 : σ3.arrs soA = [if r then 1 else 0] := by
    rw [hptr3] at harr3
    rw [← harr3, List.take_of_length_le (by omega)]
  have hsA3 : σ3.arrs sA = σ2.arrs sA :=
    fr3.arrs sA (fun z => host_not_pre "s" "S" z) (by decide)
  have hqA3 : σ3.arrs qA = σ2.arrs qA :=
    fr3.arrs qA (fun z => host_not_pre "q" "S" z) (by decide)
  have hout3 : σ3.out = [] := by
    rw [fr3.out rfl, hout2, hout1]
  have h10 : (σ3.arrs sA)[10]? =
      some (Mathproof.Problem18EncodedSourceCheck20261001.branch B a b c) := by
    rw [hsA3, hs2]; simp [hroute]
  have hrun3 : Run W (.seq parse (.seq (build B) check)) (initEnv ext ((rest.length + 8) :: ws))
      σ3 (20 * (rest.length + 8 + 2) + (20 * (rest.length + 2) + 500 + 7 * TS)) :=
    r1.seq (r2.seq r3)
  cases r with
  | false =>
      have hd := dispatch_false (W := W) p34 bnd lrg (σ := σ3) (by simpa using hso3) (by omega)
      refine ⟨ext, σ3, ?_, by simpa using hout3⟩
      have := r1.seq (r2.seq (r3.seq hd))
      exact this.mono (by omega)
  | true =>
      obtain ⟨hXr, hXo⟩ := hX rfl
      set k := Mathproof.Problem18EncodedSourceCheck20261001.branch B a b c with hk
      -- the selected name space is still clean after the check
      have hpins : ∀ s ∈ ["pP", "pB", "pL"], σ3.vars ("P37#" ++ s) = 0 := by
        intro s hs
        have hne : ∀ t, t ≠ s → "P37#" ++ s ≠ "P37#" ++ t := by
          intro t ht h; apply ht
          have := congrArg String.toList h
          simp only [String.toList_append, List.append_cancel_left_eq] at this
          exact (String.toList_inj.mp this).symm
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
        have hS1 : ∀ z, "P37#" ++ s ≠ pre "S" z := fun z => host_not_pre s "S" z
        rw [fr3.vars _ hS1 (hne "ps" (by rcases hs with rfl | rfl | rfl <;> decide))
          (hne "pso" (by rcases hs with rfl | rfl | rfl <;> decide))]
        rcases hs with rfl | rfl | rfl
        · exact (hhost2 "pP" (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).1
        · exact (hhost2 "pB" (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).1
        · exact (hhost2 "pL" (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).1
      have hcleanX : ∀ x, σ3.vars (pre (tagOf k) x) = 0 ∧
          σ3.arrs (pre (tagOf k) x) = List.replicate (extX x) 0 := by
        intro x
        have hS1 : ∀ z, pre (tagOf k) x ≠ pre "S" z := fun z => tagOf_ne_S k x z
        have g := hclean2 (pre (tagOf k) x) (pre_ne_host _ x) (fun z => tagOf_ne_R k x z)
        refine ⟨?_, ?_⟩
        · rw [fr3.vars _ hS1 (pre_ne_host _ x "ps") (pre_ne_host _ x "pso")]; exact g.1
        · rw [fr3.arrs _ hS1 (pre_ne_host _ x "so"), g.2]
          show List.replicate (mkExt base extS extX extX extX (pre (tagOf k) x)) 0 = _
          rw [mkExt_tag]
      have hqA3' : σ3.arrs qA = (rest.length + 8) :: ws := by rw [hqA3, hq2]
      obtain ⟨sp, hsp, hpin⟩ := isoOf_pin' k
      obtain ⟨σ4, r4, inv4, fr4⟩ := iso_run (fresh_isoOf k) hXr σ3 [] []
        (fun x => by rw [isoOf_ren]; exact (hcleanX x).1)
        (fun x => by rw [isoOf_ren]; exact (hcleanX x).2)
        (by rw [hpin]; exact hpins sp hsp)
        ⟨[], by rw [isoOf_tin, hqA3']; simp⟩
        (by rw [isoOf_tin, hqA3']; simp [ws]; omega)
        (by rw [isoOf_tin, hqA3']; exact hval')
        (fun _ => hout3)
        (fun h => by simp [isoOf_redirect] at h)
        (fun h => by simp [isoOf_redirect] at h)
        (fun h => by simp [isoOf_redirect] at h)
        (fun h => by simp [isoOf_redirect] at h)
        (fun h => by simp [isoOf_redirect] at h)
        (fun h => by simp [isoOf_redirect] at h)
      have hd := dispatch_true (W := W) p34 bnd lrg (σ := σ3) (k := k) (by simpa using hso3) h10
        hbr.1 hbr.2 (by omega) r4
      refine ⟨ext, σ4, ?_, ?_⟩
      · have := r1.seq (r2.seq (r3.seq hd))
        exact this.mono (by omega)
      · rw [inv4.outReal (isoOf_redirect k), hXo]; simp

end Mathproof.Problem18P37HostRun20261004
end

-- Module 1036/1686: Mathproof.Meta.Problem18P37DispatchBridge20261004
section
/-! P37 deterministic bridge: one literal IMP query program per cutoff, with
bounded `Run` executions on every valid serialized root query, compiles to the
frozen P37 machine via the certified P34 compiler (`compile_query`). The
program's output is the cutoff-`B` source decision followed by the exact pair
answer; the root's `requiredAnswer` is recovered from `EncodedRefines`.
This module proves the bridge only; supplying `QueryProgram B` is the
remaining dispatcher/branch work. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P37DispatchBridge20261004
open Mathproof.Problem18OperationalMachine20260930 Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18RAMUniformRootRuntime20261001
open Problem18OrthogonalAssembly (RectTensor)
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax51.BinaryWordEncoding
universe u

/-- A valid root query; the semantic data never reaches the machine. -/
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

def words (x : Query) : List Nat :=
  queryWords x.fieldData.presentation x.unitary x.q x.source x.target

/-- The answer a P37 program must print: `none` on rejected sources,
otherwise the exact equivalence bit. -/
noncomputable def sourceAnswer (B : Nat) (x : Query) : Option Bool := by
  classical
  letI : BEq x.fieldData.carrier := instBEqOfDecidableEq
  exact if Mathproof.Problem18TypedSourceCheck20261001.sourceCheck B x.unitary x.q x.source
    then some (decide (equivalent x.unitary x.q x.source x.target)) else none

/-- One literal deterministic query program for cutoff `B`. -/
structure QueryProgram (B : Nat) where
  layout : Lax13Proofs.Compile.Layout
  program : Com
  wordPolynomial : Polynomial Nat
  timePolynomial : Polynomial Nat
  ok : Lax13Proofs.Compile.Com.Ok layout program
  run : ∀ x : Query, ∃ (ext : String → Nat) (σ : Env),
    Run (2 ^ (wordPolynomial.eval (bitSize (words x)) + bitSize (words x) + 1))
      program (initEnv ext ((words x).length :: words x)) σ
      (timePolynomial.eval (bitSize (words x))) ∧
    σ.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (sourceAnswer B x)

theorem requiredAnswer_eq {B : Nat} {recognize : List Bool → Bool}
    (href : Mathproof.Problem18EncodedDensityClosure20261001.EncodedRefines B recognize)
    (x : Query) :
    requiredAnswer x.fieldData.presentation recognize x.unitary x.q x.source x.target =
      sourceAnswer B x := by
  classical
  let _ : BEq x.fieldData.carrier := instBEqOfDecidableEq
  have h := href x.fieldData.carrier x.fieldData.presentation x.unitary x.q x.a x.b x.c
    x.valid x.positiveA x.positiveB x.positiveC x.source
  unfold requiredAnswer sourceAnswer
  rw [h]

/-- The bridge: a query program for every cutoff `B ≥ 8` closes P37. -/
theorem p37_of_queryPrograms (prog : ∀ B, 8 ≤ B → QueryProgram B) :
    Mathproof.Problem18P37Frozen20261004.P37 := by
  intro B hB
  let p := prog B hB
  obtain ⟨M, Q, hdet, hM⟩ :=
    Mathproof.Problem18P34Machine20261002.compile_query (ι := Query) words (sourceAnswer B)
      p.layout p.program p.wordPolynomial p.timePolynomial p.ok p.run
  obtain ⟨C, d, _, _, hQ⟩ := polynomial_query_bound Q
  refine ⟨M, C, d, hdet, ?_⟩
  intro recognize href K _ _ F unitary q a b c hv ha hb hc A T
  let x : Query := ⟨⟨K, inferInstance, inferInstance, F⟩, unitary, q, a, b, c, hv,
    ha, hb, hc, A, T⟩
  have hx := hM x
  have hr := requiredAnswer_eq href x
  change ZeroError M (queryBits F unitary q A T) (sourceAnswer B x) ∧ _ at hx
  change requiredAnswer F recognize unitary q A T = sourceAnswer B x at hr
  rw [hr]
  refine ⟨hx.1, fun N => (hx.2 N).trans ?_⟩
  exact hQ K F unitary q a b c hv ha hb hc A T

/-- Pointwise form: a query program need only exist for each cutoff. -/
theorem p37_of_nonempty (prog : ∀ B, 8 ≤ B → Nonempty (QueryProgram B)) :
    Mathproof.Problem18P37Frozen20261004.P37 :=
  p37_of_queryPrograms (fun B hB => Classical.choice (prog B hB))

end Mathproof.Problem18P37DispatchBridge20261004
end

-- Module 1037/1686: Mathproof.Meta.Problem18P37BranchSlots20261004
section
/-! Exact premise slots for the two dimension-uniform pair-decision programs
consumed by the P37 dispatcher. Each is ONE literal `Com` per cutoff (no
profile index), run from a fresh `initEnv` on the serialized root query, under
the promise that the query routes to its branch and its source is accepted.
The dispatcher isolates each program in its own name space with a virtual
input tape, so no other state assumption is made. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P37BranchSlots20261004
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18P37DispatchBridge20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax51.BinaryWordEncoding

/-- The cutoff-`B` source decision on the semantic query. -/
noncomputable def accepted (B : Nat) (x : Query) : Bool := by
  classical
  letI : BEq x.fieldData.carrier := instBEqOfDecidableEq
  exact Mathproof.Problem18TypedSourceCheck20261001.sourceCheck B x.unitary x.q x.source

/-- The exact pair answer. -/
noncomputable def pairAnswer (x : Query) : Option Bool := by
  classical
  exact some (decide (equivalent x.unitary x.q x.source x.target))

theorem sourceAnswer_eq (B : Nat) (x : Query) :
    sourceAnswer B x = if accepted B x then pairAnswer x else none := rfl

/-- One literal program deciding every accepted query of route `route`
(2 = boundary, 3 = large) for cutoff `B`. -/
structure PairProgram (B route : Nat) where
  program : Com
  wordPolynomial : Polynomial Nat
  timePolynomial : Polynomial Nat
  run : ∀ x : Query,
    Mathproof.Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = route →
    accepted B x = true →
    ∃ (ext : String → Nat) (σ : Env),
      Run (2 ^ (wordPolynomial.eval (bitSize (words x)) + bitSize (words x) + 1))
        program (initEnv ext ((words x).length :: words x)) σ
        (timePolynomial.eval (bitSize (words x))) ∧
      σ.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (pairAnswer x)

/-- The two remaining branch inputs to `p37_closed`. -/
structure BranchPrograms where
  boundary : ∀ B : Nat, 8 ≤ B → PairProgram B 2
  large : ∀ B : Nat, 8 ≤ B → PairProgram B 3

end Mathproof.Problem18P37BranchSlots20261004
end

-- Module 1038/1686: Mathproof.Meta.Problem18P36BoundaryCost20261004
section
/-!
# Explicit polynomial cost and word bounds for the routed boundary controller

`boundaryControllerCost` (the certified operation ceiling of the fixed routed
boundary controller) is bounded by `10^40 * X^20` whenever `X ≥ 1` dominates the
two sorted dimensions, the field degree, the bit length of the characteristic,
and the bit length of the unitary exponent.  The proof unfolds every cost
definition of the controller (gram lanes, modulus copy, gather, native sweep,
annihilator, squarefree decision) to arithmetic in these quantities and bounds
it monomial by monomial.  Nothing here assumes a cost bound.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Mathproof.Problem18P36BoundaryCost20261004

open Mathproof.Problem18P36BoundaryRoutedController20261003
open Mathproof.Problem18IMPBoundarySizeExpressions20261002

/-! ## Monomial-bound combinators -/

theorem pb_add {X a b c₁ c₂ d₁ d₂ : Nat} (hX : 1 ≤ X) (ha : a ≤ c₁*X^d₁)
    (hb : b ≤ c₂*X^d₂) : a+b ≤ (c₁+c₂)*X^(max d₁ d₂) := by
  have h1 : X^d₁ ≤ X^(max d₁ d₂) := Nat.pow_le_pow_right hX (le_max_left _ _)
  have h2 : X^d₂ ≤ X^(max d₁ d₂) := Nat.pow_le_pow_right hX (le_max_right _ _)
  calc a+b ≤ c₁*X^d₁+c₂*X^d₂ := Nat.add_le_add ha hb
    _ ≤ c₁*X^(max d₁ d₂)+c₂*X^(max d₁ d₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = _ := by rw [Nat.add_mul]

theorem pb_mul {X a b c₁ c₂ d₁ d₂ : Nat} (ha : a ≤ c₁*X^d₁) (hb : b ≤ c₂*X^d₂) :
    a*b ≤ (c₁*c₂)*X^(d₁+d₂) := by
  calc a*b ≤ (c₁*X^d₁)*(c₂*X^d₂) := Nat.mul_le_mul ha hb
    _ = _ := by rw [Nat.pow_add]; ac_rfl

theorem pb_pow {X a c d : Nat} (k : Nat) (ha : a ≤ c*X^d) : a^k ≤ c^k*X^(d*k) := by
  calc a^k ≤ (c*X^d)^k := Nat.pow_le_pow_left ha k
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]

theorem pb_lit (k X : Nat) : k ≤ k*X^0 := by simp

theorem pb_var {X v : Nat} (h : v ≤ X) : v ≤ 1*X^1 := by simpa using h

theorem pb_close {X a c d C D : Nat} (hX : 1 ≤ X) (h : a ≤ c*X^d) (hc : c ≤ C)
    (hd : d ≤ D) : a ≤ C*X^D :=
  h.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right hX hd))

/-- Structural monomial bound: sums, products and powers are split, atoms are
closed by a hypothesis `atom ≤ X`, and literals are kept as constants. -/
syntax "pbound" : tactic
macro_rules
  | `(tactic| pbound) => `(tactic| first
      | ((with_reducible apply pb_add (by assumption)) <;> pbound)
      | ((with_reducible apply pb_mul) <;> pbound)
      | ((with_reducible apply pb_pow) <;> pbound)
      | (with_reducible assumption)
      | (with_reducible apply pb_var; with_reducible assumption)
      | (with_reducible apply pb_lit))

/-! ## The controller ceiling -/

theorem boundaryControllerCost_le {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : Mathproof.Problem18AllFormatRoot20260930.FieldPresentation K) (q a b c X : Nat)
    (hX : 1 ≤ X) (hn : boundaryWidth a b c ≤ X) (hd : boundaryHeight a b c ≤ X)
    (he : F.e ≤ X) (hp : F.p.size ≤ X) (hq : q.size ≤ X)
    (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) :
    boundaryControllerCost F q a b c ≤ 10^40*X^20 := by
  apply pb_close hX
  · simp only [Mathproof.Problem18P36BoundaryRoutedController20261003.boundaryControllerCost,
      Mathproof.Problem18P35BoundaryCompleteNative20261003.cost,
      Mathproof.Problem18P36BoundaryDecision20261002.cost,
      Mathproof.Problem18ClaudePolyExprCom20261001.constCostE,
      Mathproof.Problem18P36BoundarySquarefree20261002.cost,
      Mathproof.Problem18IMPConcreteEliminationBounds20261001.macroBudget,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.capacity,
      Mathproof.Problem18ClaudeIMPCopy20261001.copyCost,
      Mathproof.Problem18ClaudeIMPCopy20261001.copyStep,
      Mathproof.Problem18P36BoundarySquarefree20261002.configureCost,
      Mathproof.Problem18IMPAssignments20261002.cost,
      Mathproof.Problem18P36BoundaryAnnihilator20261002.cost,
      Mathproof.Problem18IMPBoundaryAnnihilatorPhase20261002.cost,
      Mathproof.Problem18IMPBoundaryAnnihilator20261002.cost,
      Mathproof.Problem18IMPBoundaryDependence20261001.scanBudget,
      Mathproof.Problem18IMPBoundaryDependence20261001.bodyBudget,
      Mathproof.Problem18IMPBoundaryDependence20261001.maxLength,
      Mathproof.Problem18ClaudeIMPPivot20261001.rowStart,
      Mathproof.Problem18IMPBoundaryBanks20261002.routineCost,
      Mathproof.Problem18IMPBoundaryBanks20261002.bodyCost,
      Mathproof.Problem18ClaudeIMPBankLoad20261001.loadCost,
      Mathproof.Problem18ClaudeIMPBankLoad20261001.rowCost,
      Mathproof.Problem18ClaudeIMPBankLoad20261001.rowStep,
      Mathproof.Problem18ClaudeIMPBankLoad20261001.fillCost,
      Mathproof.Problem18ClaudeIMPBankLoad20261001.fillStep,
      Mathproof.Problem18IMPBoundaryKrylov20261001.loopCost,
      Mathproof.Problem18IMPBoundaryKrylov20261001.stepCost,
      Mathproof.Problem18IMPMatrixProductLoop20261001.cost,
      Mathproof.Problem18IMPBoundaryAnnihilatorPreparation20261002.cost,
      Mathproof.Problem18P36BoundaryAnnihilator20261002.copyCost,
      Mathproof.Problem18P36BoundarySweep20261002.cost,
      Mathproof.Problem18P36BoundarySweep20261002.loopCost,
      Mathproof.Problem18IMPBoundarySweepStep20261002.cost,
      Mathproof.Problem18IMPBoundaryUpdateTail20261002.cost,
      Mathproof.Problem18IMPBoundaryProductPhase20261002.cost,
      Mathproof.Problem18IMPPolynomialMultiply20261002.budget,
      Mathproof.Problem18ClaudeIMPRevCopy20261002.rcopyCost,
      Mathproof.Problem18ClaudeIMPRevCopy20261002.rcopyStep,
      Mathproof.Problem18IMPPolynomialMultiplyAscending20261002.budget,
      Mathproof.Problem18ClaudeIMPToeplitzBank20261002.toeplitzCost,
      Mathproof.Problem18ClaudeIMPToeplitzBank20261002.rowsCost,
      Mathproof.Problem18ClaudeIMPToeplitzBank20261002.rowStepT,
      Mathproof.Problem18IMPBoundaryActionPhase20261002.cost,
      Mathproof.Problem18IMPBoundaryActionAdd20261002.cost,
      Mathproof.Problem18IMPBoundaryVectorAdd20261002.cost,
      Mathproof.Problem18IMPBoundaryHorner20261002.finishCost,
      Mathproof.Problem18IMPBoundaryHornerController20261002.bodyCost,
      Mathproof.Problem18IMPBoundaryActionPreparation20261002.cost,
      Mathproof.Problem18IMPBoundaryFactorPhase20261002.cost,
      Mathproof.Problem18IMPBoundaryNewFactor20261002.cost,
      Mathproof.Problem18IMPPolynomialExactQuotient20261002.budget,
      Mathproof.Problem18IMPPolynomialReverseNegate20261002.reverseNegateCost,
      Mathproof.Problem18IMPPolynomialReverseNegate20261002.reverseNegateStep,
      Mathproof.Problem18IMPBoundaryGCDCall20261002.cost,
      Mathproof.Problem18IMPPolynomialGCD20261001.budget,
      Mathproof.Problem18IMPPolynomialMonicSetup20261001.routineBudget,
      Mathproof.Problem18IMPPolynomialMonicSetup20261001.activeBudget,
      Mathproof.Problem18IMPPolynomialMonic20261001.budget,
      Mathproof.Problem18IMPPolynomialShift20261001.budget,
      Mathproof.Problem18IMPPolynomialMonicSetup20261001.prepareBudget,
      Mathproof.Problem18IMPPolynomialEuclidStep20261001.budget,
      Mathproof.Problem18IMPPolynomialSwap20261001.budget,
      Mathproof.Problem18IMPPolynomialRemainderSetup20261001.routineBudget,
      Mathproof.Problem18IMPPolynomialRemainderControl20261001.bodyBudget,
      Mathproof.Problem18IMPPolynomialRemainderControl20261001.branchBudget,
      Mathproof.Problem18IMPPolynomialCancel20261001.budget,
      Mathproof.Problem18IMPBoundaryGCDCall20261002.loadCost,
      Mathproof.Problem18IMPBoundarySeedPhase20261002.cost,
      Mathproof.Problem18IMPBoundaryBasisVector20261002.cost,
      Mathproof.Problem18IMPBoundarySweepState20261002.initializeCost,
      Mathproof.Problem18IMPBoundaryInitialization20261002.cost,
      Mathproof.Problem18IMPBoundaryInitialization20261002.setupCost,
      Mathproof.Problem18P36BoundaryRoutedController20261003.boundaryGramCost,
      Mathproof.Problem18P36BoundaryRoutedController20261003.unitaryBoundaryGramCost,
      Mathproof.Problem18IMPMatrixPowerMap20261001.stepCost,
      Mathproof.Problem18P34AssemblyMatrixGram20261003.cost,
      Mathproof.Problem18P36BoundaryRoutedController20261003.boundaryLayoutCost,
      Mathproof.Problem18P36BoundaryRoutedController20261003.ordinaryBoundaryGramCost,
      Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros]
    try simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow]
    pbound
  · decide +kernel
  · decide +kernel

/-! ## Size-expression majorants -/

/-- Polynomial degree of a size expression. -/
def sdeg : SizeExpr → Nat
  | .lit _ => 0
  | .dim => 1
  | .degree => 1
  | .add a b => max (sdeg a) (sdeg b)
  | .mul a b => sdeg a+sdeg b

theorem majorant_le (s : SizeExpr) {n e X : Nat} (hX : 1 ≤ X) (hn : n+1 ≤ X)
    (he : e+1 ≤ X) : majorant s n e ≤ majorant s 0 0*X^(sdeg s) := by
  induction s with
  | lit c => simp [majorant,sdeg]
  | dim => simpa [majorant,sdeg] using hn
  | degree => simpa [majorant,sdeg] using he
  | add a b iha ihb => exact pb_add hX iha ihb
  | mul a b iha ihb => exact pb_mul iha ihb

/-! ## Polynomial quantities fit in the canonical word -/

theorem succ_le_two_pow (N : Nat) : N+1 ≤ 2^N := Nat.lt_two_pow_self

/-- Any quantity bounded by `c*(N+1)^d` with `c ≤ 2^400`, `d ≤ 100` is a word
for the canonical routed word bound `2^(10^9*(N+1)^10+N+1)`. -/
theorem lt_word {Q c d N : Nat} (h : Q ≤ c*(N+1)^d) (hc : c ≤ 2^400) (hd : d ≤ 100) :
    Q < 2^(1000000000*(N+1)^10+N+1) := by
  have hX : (N+1)^d ≤ 2^(N*d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (succ_le_two_pow N) d
  have h1 : Q ≤ 2^(400+N*d) := by
    rw [Nat.pow_add]
    exact h.trans (Nat.mul_le_mul hc hX)
  have h10 : N+1 ≤ (N+1)^10 := by
    calc N+1 = (N+1)^1 := (Nat.pow_one _).symm
      _ ≤ (N+1)^10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hexp : 400+N*d < 1000000000*(N+1)^10+N+1 := by
    have : N*d ≤ N*100 := Nat.mul_le_mul_left _ hd
    nlinarith
  exact h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) hexp)

end Mathproof.Problem18P36BoundaryCost20261004
end

-- Module 1039/1686: Mathproof.Meta.Problem18P36LargeGather20261004
section
/-!
# P36 sorted-tensor gather run

Execution of the literal `sortedTensorProgram` (stable-order dispatch, the
eleven-assignment gather installer, and the memory-to-memory gather routine)
from any state holding the routed tensor coordinates in the external `memory`
bank.  The final state is explicit: the installer's register values, then the
gather routine's `index` sweep.  It serves both gathers of the large route.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P36LargeGather20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Mathproof.Problem18P36RoutedAssembly20261003
open Classical

/-- Values installed by the gather installer, as a function of the source
dimensions, the field degree and the destination address. -/
noncomputable def installedValue (a b c e d : Nat) : Expr → Nat := fun x =>
  if x = .lit 0 then 0
  else if x = .var canonical.e then e
  else if x = .var "a" then a
  else if x = .var "b" then b
  else if x = .var "c" then c
  else if x = .mul (.mul (.var "a") (.var "b")) (.var canonical.e) then a*b*e
  else if x = .mul (.var "b") (.var canonical.e) then b*e
  else d

theorem installedValue_spec (a b c e d : Nat) :
    installedValue a b c e d (.lit 0) = 0 ∧
    installedValue a b c e d (.var canonical.e) = e ∧
    installedValue a b c e d (.var "a") = a ∧
    installedValue a b c e d (.var "b") = b ∧
    installedValue a b c e d (.var "c") = c ∧
    installedValue a b c e d (.mul (.mul (.var "a") (.var "b")) (.var canonical.e)) = a*b*e ∧
    installedValue a b c e d (.mul (.var "b") (.var canonical.e)) = b*e ∧
    installedValue a b c e d sortedBase = d := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [installedValue, sortedBase, physicalSlot, sortedSlot, algebraPrefix,
      candidateEnd, capFlat, capGen, dimSum,
      canonical]

/-- The installer is read-independent for every stable order. -/
theorem gatherBindings_independent (o : Order) :
    Mathproof.Problem18IMPAssignments20261002.Independent (gatherBindings o) := by
  cases o <;>
    simp [Mathproof.Problem18IMPAssignments20261002.Independent, gatherBindings,
      sortedAxes, sortedStrides, Problem18ClaudeIMPSlots20261001.NoVar, sortedBase,
      physicalSlot, sortedSlot, algebraPrefix, candidateEnd, capFlat, capGen, dimSum,
      canonical,
      Problem18IMPTensorGather20261002.base, degree, rows, cols, strideK, strideI,
      strideJ, Problem18IMPTensorGatherStore20261002.dest,
      Problem18P36LargeCovariantController20261003.dimA,
      Problem18P36LargeCovariantController20261003.dimB,
      Problem18P36LargeCovariantController20261003.dimC]

/-- State after the gather installer. -/
noncomputable def installedState (o : Order) (a b c e d : Nat) (sigma : Env) : Env :=
  Mathproof.Problem18IMPAssignments20261002.applyValues (gatherBindings o)
    (installedValue a b c e d) sigma

theorem installer_run {B a b c e d : Nat} (o : Order) (sigma : Env)
    (ha : sigma.vars "a" = a) (hb : sigma.vars "b" = b) (hc : sigma.vars "c" = c)
    (he : sigma.vars canonical.e = e)
    (hapos : 0 < a) (hbpos : 0 < b) (hcpos : 0 < c) (hepos : 0 < e)
    (hN : a*b*c*e < B) (hd : sortedBase.evalB B sigma = some d) :
    Run B (configureGather o) sigma (installedState o a b c e d sigma)
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings o)) := by
  have hb' := cell_factor_bounds hapos hbpos hcpos hepos
  have hbe : b*e ≤ a*b*c*e := by
    have h1 : b*e ≤ a*b*e := by
      have := Nat.le_mul_of_pos_left (b*e) hapos
      calc b*e ≤ a*(b*e) := this
        _ = a*b*e := by ring
    have h2 : a*b*e ≤ a*b*c*e := by
      have := Nat.le_mul_of_pos_left (a*b*e) hcpos
      calc a*b*e ≤ c*(a*b*e) := this
        _ = a*b*c*e := by ring
    omega
  have habe : a*b*e ≤ a*b*c*e := by
    have := Nat.le_mul_of_pos_left (a*b*e) hcpos
    calc a*b*e ≤ c*(a*b*e) := this
      _ = a*b*c*e := by ring
  have ev (x : String) (n : Nat) (h : sigma.vars x = n) (hn : n < B) :
      (Expr.var x).evalB B sigma = some n := by
    simpa only [h] using (evalB_var (σ:=sigma) (x:=x) (by rw [h]; exact hn))
  have e0 : (Expr.lit 0).evalB B sigma = some 0 := evalB_lit (by omega)
  have ea := ev "a" a ha (by omega)
  have eb := ev "b" b hb (by omega)
  have ec := ev "c" c hc (by omega)
  have ee := ev canonical.e e he (by omega)
  have eab : (Expr.mul (.var "a") (.var "b")).evalB B sigma = some (a*b) :=
    evalB_bin (op:=Bop.mul) ea eb (by show a*b < B; omega)
  have eabe : (Expr.mul (.mul (.var "a") (.var "b")) (.var canonical.e)).evalB B sigma =
      some (a*b*e) := evalB_bin (op:=Bop.mul) eab ee (by show a*b*e < B; omega)
  have ebe : (Expr.mul (.var "b") (.var canonical.e)).evalB B sigma = some (b*e) :=
    evalB_bin (op:=Bop.mul) eb ee (by show b*e < B; omega)
  obtain ⟨s0,se,sa,sb,sc,sabe,sbe,sd⟩ := installedValue_spec a b c e d
  apply Mathproof.Problem18IMPAssignments20261002.run_assignments _ _ sigma _
    (gatherBindings_independent o)
  intro p hp
  cases o <;>
    simp only [gatherBindings, sortedAxes, sortedStrides, List.mem_cons,
      List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [s0,se,sa,sb,sc,sabe,sbe,sd,e0,ee,ea,eb,ec,eabe,ebe,hd]

/-- Register facts of the installed state. -/
theorem installedState_loaded {a b c e d : Nat} (o : Order) (sigma : Env) :
    (parameters 0 o a b c e).loaded (installedState o a b c e d sigma) ∧
    (installedState o a b c e d sigma).vars Problem18IMPTensorGatherStore20261002.dest = d ∧
    (installedState o a b c e d sigma).vars
        Problem18P36LargeCovariantController20261003.dimA = (shape o a b c).1 ∧
    (installedState o a b c e d sigma).vars
        Problem18P36LargeCovariantController20261003.dimB = (shape o a b c).2.1 ∧
    (installedState o a b c e d sigma).vars
        Problem18P36LargeCovariantController20261003.dimC = (shape o a b c).2.2 := by
  obtain ⟨s0,se,sa,sb,sc,sabe,sbe,sd⟩ := installedValue_spec a b c e d
  cases o <;>
    simp [installedState, gatherBindings, sortedAxes, sortedStrides,
      Parameters.loaded, parameters, shape, strides, Env.setVar,
      s0,se,sa,sb,sc,sabe,sbe,sd,
      Problem18IMPTensorGather20261002.base, degree, rows, cols, strideK, strideI,
      strideJ, Problem18IMPTensorGatherStore20261002.dest,
      Problem18P36LargeCovariantController20261003.dimA,
      Problem18P36LargeCovariantController20261003.dimB,
      Problem18P36LargeCovariantController20261003.dimC]

/-- Registers outside the installer bindings are untouched by it. -/
theorem installedState_frame {a b c e d : Nat} (o : Order) (sigma : Env) (x : String)
    (hx : x ∉ (gatherBindings o).map Prod.fst) :
    (installedState o a b c e d sigma).vars x = sigma.vars x :=
  Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx

/-- Every scalar register the gather may write. -/
def gatherWrites : List String :=
  [Problem18IMPTensorGather20261002.index,
   Problem18IMPTensorGather20261002.base, degree, rows, cols, strideK, strideI,
   strideJ, Problem18IMPTensorGatherStore20261002.dest,
   Problem18P36LargeCovariantController20261003.dimA,
   Problem18P36LargeCovariantController20261003.dimB,
   Problem18P36LargeCovariantController20261003.dimC]

theorem gatherBindings_names (o : Order) :
    (gatherBindings o).map Prod.fst = gatherWrites.tail := by
  cases o <;> rfl

/-- Final explicit state of the sorted tensor gather. -/
noncomputable def gatheredState (o : Order) (a b c e d : Nat) (sigma : Env) : Env :=
  Problem18IMPTensorGatherStore20261002.state (parameters 0 o a b c e)
    (installedState o a b c e d sigma) (a*b*c*e)

/-- Complete execution of the literal sorted-tensor gather. -/
theorem sortedTensorProgram_run {K : Type} [Field K] (F : FieldPresentation K)
    {B a b c d : Nat} (sigma : Env) (A : RectTensor a b c K)
    (ha : sigma.vars "a" = a) (hb : sigma.vars "b" = b) (hc : sigma.vars "c" = c)
    (he : sigma.vars canonical.e = F.e)
    (hapos : 0 < a) (hbpos : 0 < b) (hcpos : 0 < c)
    (hN : a*b*c*F.e < B)
    (htotal : sigma.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e)
    (hd : sortedBase.evalB B sigma = some d)
    (hdest : d + a*b*c*F.e ≤ (sigma.arrs canonical.mem).length)
    (hdestWord : (sigma.arrs canonical.mem).length < B)
    (hfit : a*b*c*F.e ≤ (sigma.arrs memory).length)
    (hsourceWord : (sigma.arrs memory).length < B)
    (hv : ∀ x < (sigma.arrs memory).length, (sigma.arrs memory).getD x 0 < B)
    (hmem : ∀ x < a*b*c*F.e,
      (sigma.arrs memory).getD x 0 = (tensorCoordinates F A).getD x 0) :
    let o := sortOrder a b c
    let tau := gatheredState o a b c F.e d sigma
    Run B sortedTensorProgram sigma tau
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings o) + 12 +
        210*(a*b*c*F.e+1)) ∧
    (∀ j < a*b*c*F.e,
      (tau.arrs canonical.mem).getD (d+j) 0 =
        (tensorCoordinates F (tensorEquiv o A)).getD j 0) ∧
    tau.arrs memory = sigma.arrs memory ∧
    (∀ x, x ≠ canonical.mem → tau.arrs x = sigma.arrs x) ∧
    (∀ j, (j < d ∨ d + a*b*c*F.e ≤ j) →
      (tau.arrs canonical.mem).getD j 0 = (sigma.arrs canonical.mem).getD j 0) ∧
    (∀ arr, (tau.arrs arr).length = (sigma.arrs arr).length) ∧
    (∀ x, x ≠ Problem18IMPTensorGather20261002.index →
      tau.vars x = (installedState o a b c F.e d sigma).vars x) ∧
    (∀ x, x ∉ gatherWrites → tau.vars x = sigma.vars x) ∧
    tau.inp = sigma.inp ∧ tau.out = sigma.out := by
  intro o tau
  have hbnd := cell_factor_bounds hapos hbpos hcpos F.degree_pos
  let s1 := installedState o a b c F.e d sigma
  have hinst : Run B (configureGather o) sigma s1
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings o)) :=
    installer_run o sigma ha hb hc he hapos hbpos hcpos F.degree_pos hN hd
  have hsort : Run B (sortCom configureGather) sigma s1
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings o) + 12) := by
    apply sortCom_run B sigma s1 configureGather _
      (by rw [ha]; omega) (by rw [hb]; omega) (by rw [hc]; omega)
    rw [ha, hb, hc]
    exact hinst
  obtain ⟨hl,hdst,_,_,_⟩ := installedState_loaded (a:=a) (b:=b) (c:=c) (e:=F.e) (d:=d) o sigma
  have hnotTotal : Problem18IMPTensorGather20261002.total ∉ (gatherBindings o).map Prod.fst := by
    cases o <;> simp [gatherBindings, Problem18IMPTensorGather20261002.total,
      Problem18IMPTensorGather20261002.base, degree, rows, cols, strideK, strideI,
      strideJ, Problem18IMPTensorGatherStore20261002.dest,
      Problem18P36LargeCovariantController20261003.dimA,
      Problem18P36LargeCovariantController20261003.dimB,
      Problem18P36LargeCovariantController20261003.dimC]
  have hs1total : s1.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e :=
    (installedState_frame o sigma _ hnotTotal).trans htotal
  have hs1arrs : s1.arrs = sigma.arrs :=
    Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have hp : (parameters 0 o a b c F.e).bounded B :=
    parameters_bounded o hapos hbpos hcpos F.degree_pos (by omega)
  obtain ⟨hr,hcells,hsource,hother,hi,ho⟩ :=
    Problem18IMPTensorGatherStore20261002.routine_run (parameters 0 o a b c F.e) s1
      hl hp hN hs1total
      (by rw [hdst, hs1arrs]; exact hdest)
      (fun x hx => (parameters_at_lt 0 o hapos hbpos hcpos F.degree_pos hx).trans_le
        (by rw [hs1arrs]; omega))
      (by rw [hs1arrs]; exact hsourceWord) (by rw [hs1arrs]; exact hdestWord)
      (by rw [hs1arrs]; exact hv)
  have hrun : Run B sortedTensorProgram sigma tau
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings o) + 12 +
        210*(a*b*c*F.e+1)) := hsort.seq hr
  have hmem1 : ∀ x < a*b*c*F.e,
      (s1.arrs memory).getD (0+x) 0 = (tensorCoordinates F A).getD x 0 := by
    intro x hx
    rw [hs1arrs, Nat.zero_add]
    exact hmem x hx
  have hcoords := cells_tensorCoordinates
    F s1 0 o hapos hbpos hcpos A hmem1
  have htau : tau = Problem18IMPTensorGatherStore20261002.state
      (parameters 0 o a b c F.e) s1 (a*b*c*F.e) := rfl
  have hmemLen : (tau.arrs canonical.mem).length = (sigma.arrs canonical.mem).length := by
    rw [htau]
    change (Problem18IMPFieldAddition20261001.writeValues (s1.arrs canonical.mem)
      (s1.vars Problem18IMPTensorGatherStore20261002.dest)
      (Problem18IMPTensorGatherStore20261002.value (parameters 0 o a b c F.e) s1)
      (a*b*c*F.e)).length = _
    rw [Problem18IMPFieldAddition20261001.writeValues_length, hs1arrs]
  have hvars : ∀ x, x ≠ Problem18IMPTensorGather20261002.index →
      tau.vars x = s1.vars x := by
    intro x hx
    rw [htau]
    simp [Problem18IMPTensorGatherStore20261002.state,
      Problem18IMPFieldAddition20261001.pointState,
      Problem18IMPTensorGatherStore20261002.names, hx]
  refine ⟨hrun,?_,?_,?_,?_,?_,hvars,?_,?_,?_⟩
  · intro j hj
    rw [htau, ←hdst, hcells j hj]
    unfold Problem18IMPTensorGatherStore20261002.value
    rw [←cells_getD _ s1 (a*b*c*F.e) j hj, hcoords]
  · rw [htau, hsource, hs1arrs]
  · intro x hx
    rw [htau, hother x hx, hs1arrs]
  · intro j hj
    by_cases hjl : j < (sigma.arrs canonical.mem).length
    · rw [htau]
      change (Problem18IMPFieldAddition20261001.writeValues (s1.arrs canonical.mem)
        (s1.vars Problem18IMPTensorGatherStore20261002.dest)
        (Problem18IMPTensorGatherStore20261002.value (parameters 0 o a b c F.e) s1)
        (a*b*c*F.e)).getD j 0 = _
      rw [hdst, hs1arrs]
      exact Problem18IMPFieldAddition20261001.writeValues_outside _ _ _ _ _ hjl hj
    · have h1 : (sigma.arrs canonical.mem).length ≤ j := Nat.le_of_not_lt hjl
      have h2 : (tau.arrs canonical.mem).length ≤ j := hmemLen ▸ h1
      rw [List.getD_eq_default _ _ h2, List.getD_eq_default _ _ h1]
  · intro arr
    by_cases harr : arr = canonical.mem
    · subst harr; exact hmemLen
    · rw [htau, hother arr harr, hs1arrs]
  · intro x hx
    have hxi : x ≠ Problem18IMPTensorGather20261002.index := by
      intro h; exact hx (h ▸ List.mem_cons_self)
    rw [hvars x hxi]
    apply installedState_frame
    rw [gatherBindings_names]
    exact fun h => hx (List.mem_cons_of_mem _ h)
  · rw [htau, hi]
    exact Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _
  · rw [htau, ho]
    exact Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _

end Mathproof.Problem18P36LargeGather20261004
end

-- Module 1040/1686: Mathproof.Meta.Problem18P36BoundarySourceRun20261004
section
/-!
# Canonical execution of the routed boundary source branch (route code 2)

From the canonical allocation of a genuine boundary source record, the fixed
routed program reads the header, loads the modulus and the tensor payload,
installs the sorted gather registers, and runs the certified boundary
controller.  The written bit is the typed source predicate, and the operation
count is at most `boundaryTimeBound (bitSize words)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18P36BoundarySourceRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (BoundaryInput boundaryWidth boundaryHeight boundaryControllerCost workBank tensorBank
    externalState bankSwap)

/-- Explicit time bound of the boundary route. -/
def boundaryTimeConstant : Nat := 10^41
def boundaryTimeDegree : Nat := 20
def boundaryTimeBound (n : Nat) : Nat := boundaryTimeConstant * (n+1) ^ boundaryTimeDegree

theorem boundaryTimeBound_eq (n : Nat) :
    boundaryTimeBound n = boundaryTimeConstant * (n+1) ^ boundaryTimeDegree := rfl

/-! ## Sizes of a routed source record -/

section sizes
variable {K : Type} [Field K] [Fintype K]

theorem bitSize_facts (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    10+F.e+a*b*c*F.e ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) ∧
    F.p.size+1 ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) ∧
    q.size+1 ≤ Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A) ∧
    F.p ∈ routedSourceWords F cutoff u q A ∧ q ∈ routedSourceWords F cutoff u q A := by
  have hlen := Lax51Proofs.Encoding.length_le_bitSize (routedSourceWords F cutoff u q A)
  rw [routedSourceWords_length] at hlen
  have hpm : F.p ∈ routedSourceWords F cutoff u q A := by simp [routedSourceWords]
  have hqm : q ∈ routedSourceWords F cutoff u q A := by simp [routedSourceWords]
  have hp := Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem hpm
  have hq := Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem hqm
  rw [Nat.size_eq_bits_len] at hp hq
  exact ⟨hlen,hp,hq,hpm,hqm⟩

theorem shape_le (o : Order) (a b c M : Nat) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    (shape o a b c).1 ≤ M ∧ (shape o a b c).2.1 ≤ M ∧ (shape o a b c).2.2 ≤ M := by
  cases o <;> simp [shape] <;> omega

theorem shape_pos (o : Order) {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (shape o a b c).1 ∧ 0 < (shape o a b c).2.1 ∧ 0 < (shape o a b c).2.2 := by
  cases o <;> simp [shape] <;> omega

theorem shape_prod (o : Order) (a b c : Nat) :
    (shape o a b c).1*(shape o a b c).2.1*(shape o a b c).2.2 = a*b*c := by
  cases o <;> simp only [shape] <;> ring

end sizes

/-! ## The loaded payload state -/

section payload
variable {K : Type} [Field K] [Fintype K]

theorem readEnv_vars_not_mem (ns : List String) (ws : List Nat) (sigma : Env) (x : String)
    (hx : x ∉ ns) :
    (Problem18RootRetainedValidatorIMP20261001.readEnv ns ws sigma).vars x = sigma.vars x := by
  induction ns generalizing ws sigma with
  | nil => cases ws <;> rfl
  | cons y ys ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [List.mem_cons,not_or] at hx
      simp only [Problem18RootRetainedValidatorIMP20261001.readEnv]
      rw [ih ws _ hx.2]
      simp [Env.setVar,hx.1]

theorem readEnv_arrs (ns : List String) (ws : List Nat) (sigma : Env) :
    (Problem18RootRetainedValidatorIMP20261001.readEnv ns ws sigma).arrs = sigma.arrs := by
  induction ns generalizing ws sigma with
  | nil => cases ws <;> rfl
  | cons y ys ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [Problem18RootRetainedValidatorIMP20261001.readEnv]
      rw [ih ws _]
      rfl

theorem header_other (ext : String → Nat) (words : List Nat) (x : String)
    (hx : x ∉ routedHeaderNames) (hl : x ≠ lengthReg) :
    (afterRoutedHeader ext words).vars x = 0 := by
  unfold afterRoutedHeader
  rw [readEnv_vars_not_mem _ _ _ _ hx]
  simp [afterLength,initEnv,Env.setVar,hl]

theorem header_arrs (ext : String → Nat) (words : List Nat) (x : String) :
    (afterRoutedHeader ext words).arrs x = List.replicate (ext x) 0 := by
  unfold afterRoutedHeader
  rw [readEnv_arrs]
  simp [afterLength,initEnv,Env.setVar]

theorem readState_arrs (r : Names) (sigma : Env) (xs rest : List Nat) (j : Nat) (x : String) :
    (readState r sigma xs rest j).arrs x =
      if x = r.array then
        Problem18IMPFieldAddition20261001.writeValues (sigma.arrs r.array) (sigma.vars r.base)
          (fun k => xs.getD k 0) j
      else sigma.arrs x := by
  by_cases h : x = r.array
  · subst h; simp [readState,Problem18IMPFieldAddition20261001.pointState,Names.point]
  · simp [readState,Problem18IMPFieldAddition20261001.pointState,Names.point,h]

/-- Exact native bank after the payload loader. -/
theorem payload_mem (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    (sourcePayloadLoaded F ext words A).arrs canonical.mem =
      Problem18IMPFieldAddition20261001.writeValues (List.replicate (ext canonical.mem) 0) 0
        (fun k => ((List.finRange F.e).map (fun i => (F.modulus i).val)).getD k 0) F.e := by
  rw [sourcePayloadLoaded,readState_arrs]
  rw [if_neg (by decide)]
  simp only [sourcePayloadPrepared,sourceModLoaded,Env.setVar]
  rw [readState_arrs,if_pos (by rfl)]
  simp [sourceModPrepared,Env.setVar,header_arrs,Problem18P34Input20261002Payload.modIO]

/-- Exact gather bank after the payload loader. -/
theorem payload_memory (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    (sourcePayloadLoaded F ext words A).arrs Problem18IMPTensorGather20261002.memory =
      Problem18IMPFieldAddition20261001.writeValues
        (List.replicate (ext Problem18IMPTensorGather20261002.memory) 0) 0
        (fun k => (tensorCoordinates F A).getD k 0) (a*b*c*F.e) := by
  rw [sourcePayloadLoaded,readState_arrs,if_pos (by rfl)]
  simp only [sourcePayloadPrepared,sourceModLoaded,Env.setVar]
  rw [readState_arrs,if_neg (by decide)]
  simp [sourceModPrepared,Env.setVar,header_arrs,Problem18IMPRoutedPayloadLoader20261002.loadNames,
    Problem18IMPTensorGather20261002.base,Problem18IMPTensorGather20261002.total]

/-- Every other bank is still the canonical zero allocation. -/
theorem payload_other (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) (x : String) (h1 : x ≠ canonical.mem)
    (h2 : x ≠ Problem18IMPTensorGather20261002.memory) :
    (sourcePayloadLoaded F ext words A).arrs x = List.replicate (ext x) 0 := by
  rw [sourcePayloadLoaded,readState_arrs,if_neg (by simpa [Problem18IMPRoutedPayloadLoader20261002.loadNames] using h2)]
  simp only [sourcePayloadPrepared,sourceModLoaded,Env.setVar]
  rw [readState_arrs,if_neg (by simpa [Problem18P34Input20261002Payload.modIO] using h1)]
  simp [sourceModPrepared,Env.setVar,header_arrs]

/-- Scalar registers untouched by the loader keep their header values. -/
theorem payload_vars (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) (x : String)
    (h1 : x ≠ Problem18IMPRoutedPayloadLoader20261002.loadIndex)
    (h2 : x ≠ Problem18IMPRoutedPayloadLoader20261002.loadValue)
    (h5 : x ≠ canonical.modBase) (h6 : x ≠ Problem18IMPTensorGather20261002.base)
    (h7 : x ≠ Problem18IMPTensorGather20261002.total) :
    (sourcePayloadLoaded F ext words A).vars x = (afterRoutedHeader ext words).vars x := by
  rw [sourcePayloadLoaded,readState_vars _ _ _ _ _ _ h1 h2]
  simp only [sourcePayloadPrepared,sourceModLoaded,Env.setVar]
  simp only [h6,h7,if_false]
  rw [readState_vars _ _ _ _ _ _ h1 h2]
  simp [sourceModPrepared,Env.setVar,h5]

theorem payload_modBase (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    (sourcePayloadLoaded F ext words A).vars canonical.modBase = 0 := by
  rw [sourcePayloadLoaded,readState_vars _ _ _ _ _ _ (by decide) (by decide)]
  simp only [sourcePayloadPrepared,sourceModLoaded,Env.setVar]
  simp (config := {decide := true}) only [if_false]
  rw [readState_vars _ _ _ _ _ _ (by decide) (by decide)]
  simp [sourceModPrepared,Env.setVar]

theorem payload_total (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    (sourcePayloadLoaded F ext words A).vars Problem18IMPTensorGather20261002.total =
      a*b*c*F.e := by
  rw [sourcePayloadLoaded,readState_vars _ _ _ _ _ _ (by decide) (by decide)]
  simp [sourcePayloadPrepared,Env.setVar]

end payload

/-! ## Bounded evaluation of the fixed gather configuration -/

section config

/-- Expressions built from literals, bounded registers, addition and product. -/
def Good (M : Nat) (σ : Env) : Expr → Prop
  | .lit _ => True
  | .var x => σ.vars x ≤ M
  | .bin .add e f => Good M σ e ∧ Good M σ f
  | .bin .mul e f => Good M σ e ∧ Good M σ f
  | _ => False

/-- Value majorant of a good expression (always positive). -/
def pmaj (M : Nat) : Expr → Nat
  | .lit n => n+1
  | .var _ => M+1
  | .bin .add e f => pmaj M e+pmaj M f
  | .bin .mul e f => pmaj M e*pmaj M f
  | _ => 1

theorem pmaj_pos (M : Nat) : ∀ e : Expr, 0 < pmaj M e
  | .lit n => by simp [pmaj]
  | .var _ => by simp [pmaj]
  | .get _ _ => by simp [pmaj]
  | .bin op e f => by
      have he := pmaj_pos M e
      have hf := pmaj_pos M f
      cases op <;> simp [pmaj] <;> first | exact Nat.mul_pos he hf | omega

theorem good_eval {B M : Nat} {σ : Env} :
    ∀ e : Expr, Good M σ e → pmaj M e < B → ∃ v, e.evalB B σ = some v ∧ v+1 ≤ pmaj M e
  | .lit n, _, h => ⟨n, evalB_lit (by simp [pmaj] at h; omega), by simp [pmaj]⟩
  | .var x, hg, h => by
      simp only [Good] at hg
      simp only [pmaj] at h
      exact ⟨_, evalB_var (by omega), by simp [pmaj]; omega⟩
  | .get _ _, hg, _ => by simp [Good] at hg
  | .bin op e f, hg, h => by
      cases op with
      | add =>
        simp only [Good] at hg
        simp only [pmaj] at h
        obtain ⟨m,hm,hmb⟩ := good_eval (B:=B) (M:=M) (σ:=σ) e hg.1 (by omega)
        obtain ⟨n,hn,hnb⟩ := good_eval (B:=B) (M:=M) (σ:=σ) f hg.2 (by omega)
        exact ⟨_, evalB_bin hm hn (by simp [Bop.apply]; omega), by simp [Bop.apply,pmaj]; omega⟩
      | mul =>
        simp only [Good] at hg
        simp only [pmaj] at h
        have pe := pmaj_pos M e
        have pf := pmaj_pos M f
        have hle : pmaj M e ≤ pmaj M e*pmaj M f := Nat.le_mul_of_pos_right _ pf
        have hlf : pmaj M f ≤ pmaj M e*pmaj M f := Nat.le_mul_of_pos_left _ pe
        obtain ⟨m,hm,hmb⟩ := good_eval (B:=B) (M:=M) (σ:=σ) e hg.1 (by omega)
        obtain ⟨n,hn,hnb⟩ := good_eval (B:=B) (M:=M) (σ:=σ) f hg.2 (by omega)
        have hprod : (m+1)*(n+1) ≤ pmaj M e*pmaj M f := Nat.mul_le_mul hmb hnb
        have hmn : m*n+1 ≤ (m+1)*(n+1) := by nlinarith
        exact ⟨_, evalB_bin hm hn (by simp [Bop.apply]; omega), by simp [Bop.apply,pmaj]; omega⟩
      | _ => simp [Good] at hg

/-- The canonical valuation used for the gather assignments. -/
def gval (W : Nat) (σ : Env) (e : Expr) : Nat := (e.evalB W σ).getD 0

theorem sortedBase_eval (M W : Nat) (σ : Env)
    (ha : σ.vars "a" ≤ M) (hb : σ.vars "b" ≤ M) (hc : σ.vars "c" ≤ M)
    (he : σ.vars canonical.e ≤ M)
    (hW : 1000000000000*(M+1)^8 < W) :
    ∃ d, sortedBase.evalB W σ = some d := by
  have hg : Good M σ sortedBase := by
    simp [sortedBase,physicalSlot,sortedSlot,algebraPrefix,candidateEnd,dimSum,capFlat,capGen,capSq,Good]
    omega
  have hle : pmaj M sortedBase ≤ 1000000000000*(M+1)^8 := by
    have hM1 : 1 ≤ M+1 := by omega
    have hMM : M ≤ M+1 := by omega
    simp only [sortedBase,physicalSlot,sortedSlot,algebraPrefix,candidateEnd,dimSum,capFlat,capGen,capSq,
      Expr.add,Expr.mul,pmaj]
    apply pb_close hM1
    · pbound
    · decide +kernel
    · decide +kernel
  obtain ⟨d,hd,-⟩ := good_eval (B:=W) (M:=M) (σ:=σ) sortedBase hg (by omega)
  exact ⟨d,hd⟩

end config

/-! ## Word-size and coefficient lemmas -/

section bounds

theorem lt_cap {Q c d N : Nat} (h : Q ≤ c*(N+1)^d) (hc : c ≤ 2^400) (hd : d ≤ 100) :
    Q < 2^(1000000000*(N+1)^10) := by
  have hX : (N+1)^d ≤ 2^(N*d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (succ_le_two_pow N) d
  have h1 : Q ≤ 2^(400+N*d) := by
    rw [Nat.pow_add]
    exact h.trans (Nat.mul_le_mul hc hX)
  have h10 : N+1 ≤ (N+1)^10 := by
    calc N+1 = (N+1)^1 := (Nat.pow_one _).symm
      _ ≤ (N+1)^10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hexp : 400+N*d < 1000000000*(N+1)^10 := by
    have : N*d ≤ N*100 := Nat.mul_le_mul_left _ hd
    nlinarith
  exact h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) hexp)

/-- A polynomially bounded quantity fits both the canonical routed word and the
common bank capacity. -/
theorem poly_fits {Q N : Nat} (h : Q ≤ 10^60*(N+1)^60) :
    Q < 2^(sourceWordPolynomial.eval N+N+1) ∧ Q < 2^(sourceWordPolynomial.eval N+N) := by
  have hq := lt_cap (c:=10^60) (d:=60) h (by decide +kernel) (by norm_num)
  rw [sourceWordPolynomial_eval]
  constructor
  · exact hq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact hq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The field-power word bound `(p+1)^(e+1)` fits the routed word. -/
theorem prime_power_fits {p e N : Nat} (hp : p.size ≤ N) (he : e ≤ N) :
    (p+1)^(e+1) < 2^(sourceWordPolynomial.eval N+N+1) := by
  have h1 : p+1 ≤ 2^p.size := Nat.lt_size_self p
  have h2 : (p+1)^(e+1) ≤ 2^(N*(N+1)) := by
    rw [Nat.pow_mul]
    calc (p+1)^(e+1) ≤ (2^p.size)^(e+1) := Nat.pow_le_pow_left h1 _
      _ ≤ (2^N)^(e+1) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hp) _
      _ ≤ (2^N)^(N+1) := Nat.pow_le_pow_right (Nat.one_le_two_pow) (by omega)
  have h10 : N+1 ≤ (N+1)^10 := by
    calc N+1 = (N+1)^1 := (Nat.pow_one _).symm
      _ ≤ (N+1)^10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : N*(N+1) < 1000000000*(N+1)^10+N+1 := by
    have : N*(N+1) ≤ (N+1)*(N+1) := Nat.mul_le_mul_right _ (by omega)
    have h11 : (N+1)*(N+1) ≤ (N+1)^10 := by
      calc (N+1)*(N+1) = (N+1)^2 := by ring
        _ ≤ (N+1)^10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  rw [sourceWordPolynomial_eval]
  exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) h3)

theorem getD_lt_of_forall {l : List Nat} {P k : Nat} (hP : 0 < P) (h : ∀ v ∈ l, v < P) :
    l.getD k 0 < P := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hP
  | some v => simpa using h v (List.mem_of_getElem? hk)

theorem writeValues_lt (xs : List Nat) (base : Nat) (f : Nat → Nat) (P : Nat)
    (hxs : ∀ j < xs.length, xs.getD j 0 < P) (hf : ∀ k, f k < P) :
    ∀ n j, j < xs.length →
      (Problem18IMPFieldAddition20261001.writeValues xs base f n).getD j 0 < P := by
  intro n
  induction n with
  | zero => intro j hj; exact hxs j hj
  | succ n ih =>
    intro j hj
    simp only [Problem18IMPFieldAddition20261001.writeValues]
    have hlen := Problem18IMPFieldAddition20261001.writeValues_length xs base f n
    by_cases hb : base+n = j
    · subst hb
      rw [Problem18IMPFieldAddition20261001.getD_set_same _ _ _ (by omega)]
      exact hf n
    · rw [Problem18IMPFieldAddition20261001.getD_set_other _ _ _ _ (by omega) hb]
      exact ih j hj

theorem majorant_fits (sz : Mathproof.Problem18IMPBoundarySizeExpressions20261002.SizeExpr)
    {n e N : Nat} (hn : n ≤ N) (he : e ≤ N)
    (hc : Mathproof.Problem18IMPBoundarySizeExpressions20261002.majorant sz 0 0 ≤ 10^60)
    (hd : sdeg sz ≤ 60) :
    Mathproof.Problem18IMPBoundarySizeExpressions20261002.majorant sz n e <
      2^(sourceWordPolynomial.eval N+N+1) := by
  have h := majorant_le sz (n:=n) (e:=e) (X:=N+1) (by omega) (by omega) (by omega)
  exact (poly_fits (h.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)))).1

/-- Polynomial goal `Q ≤ 10^60*X^60` for the cyclic-layout quantities. -/
macro "polyfit" : tactic => `(tactic| (
  apply pb_close (by assumption)
  · try simp only [Mathproof.Problem18P36BoundaryRoutedController20261003.rectangularCells,
      Mathproof.Problem18P36BoundaryRoutedController20261003.plainBase,
      Mathproof.Problem18P36BoundaryRoutedController20261003.poweredBase,
      Mathproof.Problem18P36BoundaryRoutedController20261003.gatheredBase,
      Mathproof.Problem18P36BoundaryRoutedController20261003.gramBase,
      Mathproof.Problem18P36BoundaryRoutedController20261003.gramScratchBase,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.slots,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.orbitWork,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.orbit,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.productWork,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.product,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.temp,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.action,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.matrix,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.seed,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.candidate,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.divisor,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.factor,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.first,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.scratchEnd,
      Mathproof.Problem18IMPBoundaryCyclicLayout20261002.capacity,
      Mathproof.Problem18IMPBoundaryDependence20261001.maxLength,
      Mathproof.Problem18ClaudeIMPPivot20261001.rowStart]
    try simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow]
    pbound
  · decide +kernel
  · decide +kernel))

end bounds

/-! ## The boundary controller input at the configured state -/

section input
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Problem18ClaudeIMPSlots20261001 in
theorem boundary_input (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 2) (d : Nat) :
    BoundaryInput F
      (2^(sourceWordPolynomial.eval
          (Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)) +
        Lax51.BinaryWordEncoding.bitSize (routedSourceWords F cutoff u q A)+1)) a b c u q A
      ((Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c) a b c F.e d
        (sourcePayloadLoaded F
          (canonicalExtent sourceWordPolynomial (routedSourceWords F cutoff u q A))
          (routedSourceWords F cutoff u q A) A)).setVar
        Problem18IMPBoundaryPhaseState20261002.workspaceName (F.e+1)) := by
  -- header facts, before abstracting the word list
  have hf := routedSourceHeader_fields F cutoff u q A
    (canonicalExtent sourceWordPolynomial (routedSourceWords F cutoff u q A))
  dsimp only at hf
  obtain ⟨-,hfu,hfq,hfp,hfe,hfa,hfb,hfc,-,-,-,-,-⟩ := hf
  have hmemExt := canonicalExtent_boundary_mem F cutoff u q A sourceWordPolynomial hbranch
  obtain ⟨hlenN,hpN,hqN,hpm,hqm⟩ := bitSize_facts F cutoff u q A
  generalize hwords : routedSourceWords F cutoff u q A = words at *
  generalize hNdef : Lax51.BinaryWordEncoding.bitSize words = N at *
  have hepos := F.degree_pos
  obtain ⟨caN,cbN,ccN,ceN,-,-⟩ := Mathproof.Problem18P36RoutedAssembly20261003.cell_factor_bounds
    ha hb hc hepos
  have haN : a ≤ N := by omega
  have hbN : b ≤ N := by omega
  have hcN : c ≤ N := by omega
  have heN : F.e ≤ N := by omega
  have habceN : a*b*c*F.e ≤ N := by omega
  obtain ⟨s1,s2,s3⟩ := shape_le (sortOrder a b c) a b c N haN hbN hcN
  obtain ⟨p1,p2,p3⟩ := shape_pos (sortOrder a b c) ha hb hc
  have hprod := shape_prod (sortOrder a b c) a b c
  have hfirst : (shape (sortOrder a b c) a b c).1 = 1 := by
    have hmiddle : ¬(shape (sortOrder a b c) a b c).2.1 < cutoff := by
      intro hm
      simp [Problem18EncodedSourceCheck20261001.branch,hm] at hbranch
    by_contra hf
    simp [Problem18EncodedSourceCheck20261001.branch,hmiddle,hf] at hbranch
  have hX1 : 1 ≤ N+1 := by omega
  have xn : boundaryWidth a b c ≤ N+1 := by unfold boundaryWidth; omega
  have xh : boundaryHeight a b c ≤ N+1 := by unfold boundaryHeight; omega
  have xe : F.e ≤ N+1 := by omega
  have xa : a ≤ N+1 := by omega
  have xb : b ≤ N+1 := by omega
  have xc : c ≤ N+1 := by omega
  -- word sizes
  have fits : ∀ Q, Q ≤ 10^60*(N+1)^60 →
      Q < 2^(sourceWordPolynomial.eval N+N+1) ∧ Q < 2^(sourceWordPolynomial.eval N+N) :=
    fun Q hQ => poly_fits hQ
  have hpow := prime_power_fits (p:=F.p) (e:=F.e) (N:=N) (by omega) heN
  have hp2 : 2 ≤ F.p := F.prime.two_le
  have harith : (F.p+1)^2 < 2^(sourceWordPolynomial.eval N+N+1) := by
    have : (F.p+1)^2 ≤ (F.p+1)^(F.e+1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcapW : 2^(sourceWordPolynomial.eval N+N) < 2^(sourceWordPolynomial.eval N+N+1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hNcap : N+1 ≤ 2^(sourceWordPolynomial.eval N+N) :=
    (succ_le_two_pow N).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the state
  set W := 2^(sourceWordPolynomial.eval N+N+1) with hW
  set cap := 2^(sourceWordPolynomial.eval N+N) with hcap
  set ext := canonicalExtent sourceWordPolynomial words with hext
  set tau0 := sourcePayloadLoaded F ext words A with htau0
  set o := sortOrder a b c with ho
  have hextOther : ∀ x, x ≠ canonical.mem → ext x = cap := by
    intro x hx
    rw [hext,canonicalExtent_other hx]
    simp only [uniformCapacity,hNdef,hcap]
  have hmemLen : ext canonical.mem = F.e+1+
      Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)*F.e := hmemExt
  -- registers
  have hvar : ∀ x, x ≠ Problem18IMPBoundaryPhaseState20261002.workspaceName →
      x ∉ Mathproof.Problem18P36LargeGather20261004.gatherWrites.tail →
      x ≠ Problem18IMPRoutedPayloadLoader20261002.loadIndex →
      x ≠ Problem18IMPRoutedPayloadLoader20261002.loadValue →
      x ≠ canonical.modBase → x ≠ Problem18IMPTensorGather20261002.base →
      x ≠ Problem18IMPTensorGather20261002.total →
      ((Mathproof.Problem18P36LargeGather20261004.installedState o a b c F.e d tau0).setVar
        Problem18IMPBoundaryPhaseState20261002.workspaceName (F.e+1)).vars x =
        (afterRoutedHeader ext words).vars x := by
    intro x h0 h1 h2 h3 h4 h5 h6
    rw [vars_setVar,if_neg h0,Mathproof.Problem18P36LargeGather20261004.installedState_frame
      _ _ _ (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; exact h1)]
    exact payload_vars F ext words A x h2 h3 h4 h5 h6
  set sigma := (Mathproof.Problem18P36LargeGather20261004.installedState o a b c F.e d tau0).setVar
    Problem18IMPBoundaryPhaseState20261002.workspaceName (F.e+1) with hsigma
  have hE : sigma.vars canonical.e = F.e :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hfe
  have hP : sigma.vars canonical.p = F.p :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hfp
  have hU : sigma.vars "u" = u.toNat :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hfu
  have hQ : sigma.vars "q" = q :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hfq
  have hExp : sigma.vars canonical.exp = 0 :=
    (hvar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (header_other ext words _ (by decide) (by decide))
  have hMod : sigma.vars canonical.modBase = 0 := by
    rw [hsigma,vars_setVar,if_neg (by decide),
      Mathproof.Problem18P36LargeGather20261004.installedState_frame _ _ _
        (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; decide)]
    exact payload_modBase F ext words A
  have hTot : sigma.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e := by
    rw [hsigma,vars_setVar,if_neg (by decide),
      Mathproof.Problem18P36LargeGather20261004.installedState_frame _ _ _
        (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; decide)]
    exact payload_total F ext words A
  have hWs : sigma.vars Problem18IMPBoundaryPhaseState20261002.workspaceName = F.e+1 := by
    rw [hsigma,vars_setVar,if_pos rfl]
  obtain ⟨hLoaded,-,-,-,hDimC⟩ :=
    Mathproof.Problem18P36LargeGather20261004.installedState_loaded (a:=a) (b:=b) (c:=c)
      (e:=F.e) (d:=d) o tau0
  have hLoadedS : (Problem18TensorGatherRefinement20261002.parameters 0 o a b c F.e).loaded sigma := by
    simp only [Problem18IMPTensorGather20261002.Parameters.loaded] at hLoaded ⊢
    obtain ⟨l1,l2,l3,l4,l5,l6,l7⟩ := hLoaded
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      rw [hsigma,vars_setVar,if_neg (by decide)] <;> assumption
  have hCols : sigma.vars Problem18IMPTensorGather20261002.cols = boundaryWidth a b c := by
    have := hLoadedS.2.2.2.1
    simpa [Problem18TensorGatherRefinement20261002.parameters,boundaryWidth] using this
  have hDimCS : sigma.vars Problem18P36LargeCovariantController20261003.dimC =
      boundaryHeight a b c := by
    rw [hsigma,vars_setVar,if_neg (by decide)]
    simpa [boundaryHeight] using hDimC
  -- arrays
  have harr : ∀ y, sigma.arrs y = tau0.arrs y := by
    intro y
    simp [hsigma,Mathproof.Problem18P36LargeGather20261004.installedState]
  have hMemArr : sigma.arrs canonical.mem =
      Problem18IMPFieldAddition20261001.writeValues (List.replicate (ext canonical.mem) 0) 0
        (fun k => ((List.finRange F.e).map (fun i => (F.modulus i).val)).getD k 0) F.e :=
    (harr _).trans (payload_mem F ext words A)
  have hMemoryArr : sigma.arrs Problem18IMPTensorGather20261002.memory =
      Problem18IMPFieldAddition20261001.writeValues (List.replicate cap 0) 0
        (fun k => (tensorCoordinates F A).getD k 0) (a*b*c*F.e) := by
    rw [harr,payload_memory,hextOther _ (by decide)]
  have hWorkArr : sigma.arrs workBank = List.replicate cap 0 := by
    rw [harr,payload_other F ext words A _ (by decide) (by decide),hextOther _ (by decide)]
  have hScrArr : sigma.arrs canonical.scratch = List.replicate cap 0 := by
    rw [harr,payload_other F ext words A _ (by decide) (by decide),hextOther _ (by decide)]
  have hMemLen : (sigma.arrs canonical.mem).length = F.e+1+
      Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)*F.e := by
    rw [hMemArr,Problem18IMPFieldAddition20261001.writeValues_length,List.length_replicate,hmemLen]
  have hMemoryLen : (sigma.arrs Problem18IMPTensorGather20261002.memory).length = cap := by
    rw [hMemoryArr,Problem18IMPFieldAddition20261001.writeValues_length,List.length_replicate]
  have hpPos : 0 < F.p := by omega
  have hModLt : ∀ v ∈ (List.finRange F.e).map (fun i => (F.modulus i).val), v < F.p := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hv
    exact (F.modulus i).isLt
  have hCoordLt : ∀ v ∈ tensorCoordinates F A, v < F.p := by
    intro v hv
    simp only [tensorCoordinates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hv
    obtain ⟨k,i,j,t,rfl⟩ := hv
    exact (F.coordinate _ t).isLt
  have hMemCoef : ∀ j < (sigma.arrs canonical.mem).length,
      (sigma.arrs canonical.mem).getD j 0 < F.p := by
    rw [hMemArr]
    intro j hj
    rw [Problem18IMPFieldAddition20261001.writeValues_length] at hj
    exact writeValues_lt _ _ _ _ (by intro j _; simp [hpPos])
      (fun k => getD_lt_of_forall hpPos hModLt) _ _ hj
  have hMemoryCoef : ∀ j < (sigma.arrs Problem18IMPTensorGather20261002.memory).length,
      (sigma.arrs Problem18IMPTensorGather20261002.memory).getD j 0 < F.p := by
    rw [hMemoryArr]
    intro j hj
    rw [Problem18IMPFieldAddition20261001.writeValues_length] at hj
    exact writeValues_lt _ _ _ _ (by intro j _; simp [hpPos])
      (fun k => getD_lt_of_forall hpPos hCoordLt) _ _ hj
  have hModVal : ∀ i : Fin F.e,
      (sigma.arrs canonical.mem).getD (0+i.val) 0 = (F.modulus i).val := by
    intro i
    rw [hMemArr,Problem18IMPFieldAddition20261001.writeValues_inside _ _ _ _ _
      (by rw [List.length_replicate,hmemLen]; omega) i.isLt]
    simp [List.getD_eq_getElem?_getD]
  have hTensorVal : ∀ x < a*b*c*F.e,
      (sigma.arrs Problem18IMPTensorGather20261002.memory).getD x 0 =
        (tensorCoordinates F A).getD x 0 := by
    intro x hx
    have := Problem18IMPFieldAddition20261001.writeValues_inside (List.replicate cap 0) 0
      (a*b*c*F.e) x (fun k => (tensorCoordinates F A).getD k 0)
      (by rw [List.length_replicate]; omega) hx
    rw [hMemoryArr]
    simpa using this
  have nN : boundaryWidth a b c ≤ N := by unfold boundaryWidth; omega
  have hTB : ∀ t, t ≠ canonical.mem → t ≠ workBank →
      (externalState sigma).arrs t = sigma.arrs t := by
    intro t h1 h2
    show sigma.arrs (bankSwap.symm t) = sigma.arrs t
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
    gather_bounded := Problem18TensorGatherRefinement20261002.parameters_bounded o ha hb hc hepos
      (by have := (fits (a*b*c*F.e) (by polyfit)).1; omega)
    tensor_fit := by rw [hTBm,hMemoryLen]; exact (fits _ (by polyfit)).2.le
    tensor_word := by rw [hTBm,hMemoryLen]; exact hcapW
    tensor_coefficients := by rw [hTBm]; exact hMemoryCoef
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

end input

/-! ## The boundary lane with its explicit cost -/

section lane
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The fixed boundary lane writes the certified decision bit, within the explicit
controller ceiling plus the final write. -/
theorem boundaryLane_run_cost (F : FieldPresentation K)
    {B a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c u q A sigma) :
    ∃ xi t, t ≤ boundaryControllerCost F q a b c ∧ Run B boundaryLane sigma xi (t+2) ∧
      xi.out = sigma.out ++
        [if Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
          (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
            (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
              (sortOrder a b c) A h.first)) then 1 else 0] ∧
      xi.inp = sigma.inp := by
  obtain ⟨tau,t,ht,hr,hresult,hbit,hbound,hin,hout⟩ :=
    Mathproof.Problem18P36BoundaryRoutedController20261003.boundaryController_run_cost F sigma h
  let decision := Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
    (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A h.first))
  have hvalue : tau.vars Problem18P36BoundaryDecision20261002.resultReg =
      (if decision then 1 else 0) := by
    rcases hbit with hzero | hone
    · have hd : decision = false := by
        cases hdec : decision with
        | false => rfl
        | true =>
            have := hresult.mpr hdec
            omega
      rw [hd, hzero]
      rfl
    · have hd : decision = true := hresult.mp hone
      rw [hd, hone]
      rfl
  let xi : Env := {tau with
    out := tau.out ++ [tau.vars Problem18P36BoundaryDecision20261002.resultReg]}
  have hw : Run B (.write (.var Problem18P36BoundaryDecision20261002.resultReg))
      tau xi 2 := Run.write (evalB_var hbound)
  refine ⟨xi,t,ht,?_,?_,?_⟩
  · simpa [boundaryLane] using hr.seq hw
  · simp only [xi,hout,hvalue]
    rfl
  · simpa [xi] using hin

theorem cast_eq_subst {s : Nat × Nat × Nat} (T : RectTensor s.1 s.2.1 s.2.2 K) (h : s.1 = 1) :
    (by rw [← h]; exact T : RectTensor 1 s.2.1 s.2.2 K) = h ▸ T := by
  obtain ⟨s1,s2,s3⟩ := s
  simp only at h T ⊢
  subst h
  rfl

theorem sortedBoundaryTensor_eq {a b c : Nat} (A : RectTensor a b c K)
    (h : (shape (sortOrder a b c) a b c).1 = 1) :
    Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor (sortOrder a b c) A h =
      h ▸ tensorEquiv (sortOrder a b c) A :=
  cast_eq_subst (s:=shape (sortOrder a b c) a b c) (tensorEquiv (sortOrder a b c) A) h

end lane

/-! ## Gather installation cost -/

theorem gather_cost_le (o : Order) :
    Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings o) ≤ 1000 := by
  cases o <;> decide +kernel

/-! ## The canonical boundary source run -/

theorem canonical_boundary_source_run {K : Type} [Field K] [Fintype K] [BEq K]
    [LawfulBEq K] [DecidableEq K] (F : FieldPresentation K) (cutoff : Nat) (u : Bool)
    (q : Nat) {a b c : Nat} (A : RectTensor a b c K) (timePolynomial : Polynomial Nat)
    (hv : validSize K u q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 2)
    (htime : ∀ n, boundaryTimeBound n ≤ timePolynomial.eval n) :
    ∃ result, CanonicalOneBitRun program sourceWordPolynomial timePolynomial
        (routedSourceWords F cutoff u q A) result ∧
      result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A := by
  obtain ⟨hfirst,hcheck⟩ := sourceCheck_of_boundary_branch cutoff u q A hbranch
  rw [← boundary_guarded_eq_firstCheck u q A hfirst] at hcheck
  obtain rfl : ‹BEq K› = instBEqOfDecidableEq := lawful_beq_subsingleton _ _
  obtain ⟨hlenN,hpN,hqN,hpm,hqm⟩ := bitSize_facts F cutoff u q A
  have hmemExt := canonicalExtent_boundary_mem F cutoff u q A sourceWordPolynomial hbranch
  have hlen := routedSourceWords_length F cutoff u q A
  have hf := routedSourceHeader_fields F cutoff u q A
    (canonicalExtent sourceWordPolynomial (routedSourceWords F cutoff u q A))
  dsimp only at hf
  have hhdr : routedHeaderNames.length ≤ (routedSourceWords F cutoff u q A).length := by
    rw [hlen]; simp [routedHeaderNames]; omega
  -- canonical parameters
  set words := routedSourceWords F cutoff u q A with hwords
  set N := Lax51.BinaryWordEncoding.bitSize words with hN
  set W := 2^(sourceWordPolynomial.eval N+N+1) with hW
  set ext := canonicalExtent sourceWordPolynomial words with hext
  have hepos := F.degree_pos
  obtain ⟨caN,cbN,ccN,ceN,-,-⟩ := Mathproof.Problem18P36RoutedAssembly20261003.cell_factor_bounds
    ha hb hc hepos
  have haN : a ≤ N := by omega
  have hbN : b ≤ N := by omega
  have hcN : c ≤ N := by omega
  have heN : F.e ≤ N := by omega
  have habceN : a*b*c*F.e ≤ N := by omega
  have fits : ∀ Q, Q ≤ 10^60*(N+1)^60 →
      Q < 2^(sourceWordPolynomial.eval N+N+1) ∧ Q < 2^(sourceWordPolynomial.eval N+N) :=
    fun Q hQ => poly_fits hQ
  have hNW : N+1 < W := (fits (N+1) (by
    calc N+1 = 1*(N+1)^1 := by ring
      _ ≤ 10^60*(N+1)^60 := Nat.mul_le_mul (by norm_num)
          (Nat.pow_le_pow_right (by omega) (by norm_num)))).1
  have hcapW : 2^(sourceWordPolynomial.eval N+N) < W :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpW : F.p < W := by
    have h1 : F.p < 2^F.p.size := Nat.lt_size_self _
    have h2 : 2^F.p.size ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmemoryExt : ext Problem18IMPTensorGather20261002.memory =
      2^(sourceWordPolynomial.eval N+N) := by
    rw [hext,canonicalExtent_other (by decide)]
    rfl
  have hX1 : 1 ≤ N+1 := by omega
  have xn : boundaryWidth a b c ≤ N+1 := by
    have := (shape_le (sortOrder a b c) a b c N haN hbN hcN).2.1
    unfold boundaryWidth; omega
  have xh : boundaryHeight a b c ≤ N+1 := by
    have := (shape_le (sortOrder a b c) a b c N haN hbN hcN).2.2
    unfold boundaryHeight; omega
  have xe : F.e ≤ N+1 := by omega
  have xa : a ≤ N+1 := by omega
  have xb : b ≤ N+1 := by omega
  have xc : c ≤ N+1 := by omega
  have xp : F.p.size ≤ N+1 := by omega
  have xq : q.size ≤ N+1 := by omega
  have hmemW : ext canonical.mem < W := by
    rw [hmemExt]
    exact (fits _ (by polyfit)).1
  -- header
  obtain ⟨htag,hfu,hfq,hfp,hfe,hfa,hfb,hfc,-,hfbranch,-,-,hfout⟩ := hf
  -- payload
  obtain ⟨hpay,-,-,hpayOut⟩ := sourcePayloadProgram_run F cutoff u q A ext ha hb hc
    (W:=W) (by omega) hpW (by rw [hmemExt]; omega) hmemW
    (by rw [hmemoryExt]; exact (fits _ (by polyfit)).2.le)
    (by rw [hmemoryExt]; exact hcapW)
  set tau0 := sourcePayloadLoaded F ext words A with htau0
  have t0 : ∀ x, x ≠ Problem18IMPRoutedPayloadLoader20261002.loadIndex →
      x ≠ Problem18IMPRoutedPayloadLoader20261002.loadValue →
      x ≠ canonical.modBase → x ≠ Problem18IMPTensorGather20261002.base →
      x ≠ Problem18IMPTensorGather20261002.total →
      tau0.vars x = (afterRoutedHeader ext words).vars x :=
    fun x h1 h2 h3 h4 h5 => payload_vars F ext words A x h1 h2 h3 h4 h5
  have ta : tau0.vars "a" = a :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfa
  have tb : tau0.vars "b" = b :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfb
  have tc : tau0.vars "c" = c :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfc
  have te : tau0.vars canonical.e = F.e :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfe
  -- gather installation
  have hNN : N ≤ N+1 := by omega
  obtain ⟨d,hd⟩ := sortedBase_eval N W tau0 (by omega) (by omega) (by omega) (by omega)
    (fits _ (by
      apply pb_close hX1
      · pbound
      · decide +kernel
      · decide +kernel)).1
  have hinst := Mathproof.Problem18P36LargeGather20261004.installer_run (B:=W)
    (sortOrder a b c) tau0 ta tb tc te ha hb hc hepos (by omega) hd
  have hsort : Run W (sortCom configureGather) tau0
      (Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c) a b c F.e d tau0)
      (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c))+12) := by
    apply sortCom_run W tau0 _ configureGather _ (by omega) (by omega) (by omega)
    rw [ta,tb,tc]
    exact hinst
  set sigma1 := (Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c)
      a b c F.e d tau0).setVar Problem18IMPBoundaryPhaseState20261002.workspaceName (F.e+1)
    with hsigma1
  have hws : Run W (.assign Problem18IMPBoundaryPhaseState20261002.workspaceName
      (.add (.var canonical.e) (.lit 1)))
      (Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c) a b c F.e d tau0)
      sigma1 (1+(Expr.add (.var canonical.e) (.lit 1)).size) := by
    have he1 : (Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c)
        a b c F.e d tau0).vars canonical.e = F.e := by
      rw [Mathproof.Problem18P36LargeGather20261004.installedState_frame _ _ _
        (by rw [Mathproof.Problem18P36LargeGather20261004.gatherBindings_names]; decide)]
      exact te
    have hev : (Expr.add (.var canonical.e) (.lit 1)).evalB W
        (Mathproof.Problem18P36LargeGather20261004.installedState (sortOrder a b c)
          a b c F.e d tau0) = some (F.e+1) := by
      have h1 := evalB_var (B:=W) (σ:=Mathproof.Problem18P36LargeGather20261004.installedState
        (sortOrder a b c) a b c F.e d tau0) (x:=canonical.e) (by rw [he1]; omega)
      rw [he1] at h1
      exact evalB_bin (op:=.add) h1 (evalB_lit (by omega)) (by simp [Bop.apply]; omega)
    exact Run.assign hev
  have hcfg : Run W configureBoundaryInput tau0 sigma1
      ((Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c))+12)+
        (1+(Expr.add (.var canonical.e) (.lit 1)).size)) := by
    simpa [configureBoundaryInput] using hsort.seq hws
  -- the boundary controller
  have hinput := boundary_input F cutoff u q A ha hb hc hbranch d
  obtain ⟨xi,t,ht,hlane,hxout,-⟩ := boundaryLane_run_cost F sigma1 hinput
  have htail := hpay.seq (hcfg.seq hlane)
  have hbranch2 : (afterRoutedHeader ext words).vars branchReg = 2 := hfbranch.trans hbranch
  have hroute := routedBranch_boundary_run hbranch2 (by omega) (by omega) htail
  have hguard := guardedBody_run_of_sourceTail hhdr htag (by omega) hroute
  have hfull := program_run_of_guardedBody (by rw [hlen]; omega) (by omega)
    (by rw [hlen]; omega) hguard
  -- cost
  have hctrl := boundaryControllerCost_le F q a b c (N+1) hX1 xn xh xe xp xq xa xb xc
  have hgc := gather_cost_le (sortOrder a b c)
  have hsize : (Expr.add (.var canonical.e) (.lit 1)).size = 3 := rfl
  have hpow : (N+1)^0 ≤ (N+1)^20 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hpow1 : (N+1)^1 ≤ (N+1)^20 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hcost : 100*(F.e+a*b*c*F.e+1) +
      ((Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c))+12)+
        (1+(Expr.add (.var canonical.e) (.lit 1)).size) + (t+2)) + 20 + 20 + 10 ≤
      boundaryTimeBound N := by
    rw [boundaryTimeBound_eq,boundaryTimeConstant,boundaryTimeDegree,hsize]
    have h1 : t ≤ 10^40*(N+1)^20 := ht.trans hctrl
    have h2 : 100*(F.e+a*b*c*F.e+1) ≤ 300*(N+1)^20 := by
      have : F.e+a*b*c*F.e+1 ≤ 3*(N+1) := by omega
      simp only [pow_one] at hpow1
      omega
    have h3 : 1100 ≤ 1100*(N+1)^20 := by
      simp only [pow_zero] at hpow
      omega
    omega
  -- result
  refine ⟨Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A hinput.first)),⟨xi,_,(hcost.trans (htime N)),?_,?_⟩,?_⟩
  · simpa [W,N,ext] using hfull
  · rw [hxout]
    have : sigma1.out = [] := by
      rw [hsigma1]
      simp [Mathproof.Problem18P36LargeGather20261004.installedState]
      exact hpayOut
    rw [this]
    cases Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
        (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
          (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
            (sortOrder a b c) A hinput.first)) <;> rfl
  · rw [sortedBoundaryTensor_eq]
    exact hcheck.symm

end Mathproof.Problem18P36BoundarySourceRun20261004
end

-- Module 1041/1686: Mathproof.Meta.Problem18P36LargeCoreRuns20261004
section
/-! # P36 large-branch certified cores

Execution theorems for the two P33-backed covariant cores of the large route,
split out of `Problem18P36RoutedAssembly20261003` (same namespace, unchanged
names) so the routed controller compiles independently of this proof layer. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P36RoutedAssembly20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Problem18IMPTensorGather20261002 Problem18IMPRoutedPayloadLoader20261002

/-! ## Shared P33 allocation adapter -/

/-- Exact low-level allocation facts left after the scalar ABI assignments.
Unlike `Ready`, this records the two routed dimensions explicitly and is shared
by both covariant families. -/
structure AlgebraAllocation {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (B Sn n m : Nat) (gamma : Env) : Prop where
  slots : Problem18ClaudeIMPSlots20261001.Slots F canonical
    Problem18IMPAlgebraProductAppend20261002.q.WS Sn B gamma
  modulus : gamma.vars canonical.modBase = 0
  workspace : gamma.vars Problem18IMPAlgebraProductAppend20261002.q.WS = F.e+1
  length : (gamma.arrs canonical.mem).length = F.e+1+Sn*F.e
  size : gamma.vars Problem18IMPAlgebraProductCall20261002.sizeReg = n
  square : gamma.vars Problem18IMPAlgebraProductAppend20261002.q.N = n*n
  basis_zero : gamma.vars Problem18IMPAlgebraCandidateStep20261002.basisCount = 0
  generators : gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorCount = m
  generators_word : m < B
  generation_word : m+1 < B
  candidates_before :
    Problem18ClaudeIMPLoad20261001.inStart (n*n) ((n*n)*(m+1)) ≤
      gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase
  generators_before :
    gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase + m*(n*n) ≤
      gamma.vars Problem18IMPAlgebraProductCall20261002.rightReg
  right_before :
    gamma.vars Problem18IMPAlgebraProductCall20261002.rightReg + n*n ≤
      gamma.vars Problem18IMPAlgebraProductCall20261002.outputReg
  output_before :
    gamma.vars Problem18IMPAlgebraProductCall20261002.outputReg + n*n ≤
      gamma.vars Problem18IMPAlgebraProductCall20261002.scratchReg
  fit : gamma.vars Problem18IMPAlgebraProductCall20261002.scratchReg + 3 ≤ Sn

/-- The shared routed allocation facts instantiate P33's existing `Ready`
interface; no execution or algebra premise is introduced. -/
theorem AlgebraAllocation.ready {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) {B Sn n m : Nat} {gamma : Env}
    (h : AlgebraAllocation F B Sn n m gamma) :
    Problem18IMPAlgebraFlatStep20261002.Ready F B Sn gamma := by
  refine ⟨h.slots,h.modulus,h.workspace,h.length,?_,?_,?_,?_,?_,?_,?_,h.fit⟩
  · rw [h.square,h.size]
  · rw [h.basis_zero,h.square]
    omega
  · rw [h.generators]
    exact h.generators_word
  · simpa [h.square,h.generators] using h.candidates_before
  · simpa [h.generators,h.square] using h.generators_before
  · simpa [h.square] using h.right_before
  · simpa [h.square] using h.output_before
/-! ## Certified large-second/P33 composition

The direct raw-second loop and P33 are already closed separately.  The following
contract exposes the only genuine seam between them: the concrete scalar
assignment state must be a P33 `Ready` state, and the contiguous family just
proved by the direct loop must be the generator family at that state.  The
contract contains no execution trace or algorithm callback. -/

/-- Pure address/allocation half of the direct raw-second loop constructor.
The only evaluation field describes the literal scalar installer.  The complete
`MatrixDot.Input` and output-copy contracts are derived from fixed allocation
facts below. -/
structure SecondAddressFacts {K : Type} [Field K]
    (F : FieldPresentation K) (B a b c : Nat) (sigma : Env) : Prop where
  valid : ValidMemory F B sigma
  a_pos : 0 < a
  b_pos : 0 < b
  dims : sigma.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
    sigma.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
    sigma.vars Problem18P36LargeCovariantController20261003.dimC = c
  cursor_zero : sigma.vars Problem18P36LargeCovariantController20261003.cursor = 0
  limit_eq : sigma.vars Problem18P36LargeCovariantController20261003.limit = b*b*a*a
  limit_word : b*b*a*a < B
  count_word : c < B
  stride_word : a*b < B
  exponent_word : sigma.vars canonical.exp < B
  family_fit : sigma.vars Problem18P36LargeCovariantController20261003.familyBase +
      F.e*(b*b*a*a) ≤ (sigma.arrs canonical.mem).length
  family_before_work :
    sigma.vars Problem18P36LargeCovariantController20261003.familyBase +
      F.e*(b*b*a*a) ≤
        sigma.vars Problem18P36LargeCovariantController20261003.scratchBase
  scratch_fit : sigma.vars Problem18P36LargeCovariantController20261003.scratchBase +
      3*F.e ≤ (sigma.arrs canonical.mem).length
  source_word : sigma.vars Problem18P36LargeCovariantController20261003.sourceBase < B
  powered_word : sigma.vars Problem18P36LargeCovariantController20261003.poweredBase < B
  family_word : sigma.vars Problem18P36LargeCovariantController20261003.familyBase < B
  scratch_word : sigma.vars Problem18P36LargeCovariantController20261003.scratchBase < B
  left_word : ∀ t < b*b*a*a,
    Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b t < B
  right_word : ∀ t < b*b*a*a,
    Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b t < B
  left_fit : ∀ t < b*b*a*a, ∀ k < c,
    Fits F sigma
      (Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b t +
        F.e*(k*Problem18P36LargeSecondRuntime20261004.strideAt a b))
  right_fit : ∀ t < b*b*a*a, ∀ k < c,
    Fits F sigma
      (Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b t +
        F.e*(k*Problem18P36LargeSecondRuntime20261004.strideAt a b))
  left_work : ∀ t < b*b*a*a, ∀ k < c, ∀ z < 3,
    Disjoint F
      (sigma.vars Problem18P36LargeCovariantController20261003.scratchBase + z*F.e)
      (Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b t +
        F.e*(k*Problem18P36LargeSecondRuntime20261004.strideAt a b))
  right_work : ∀ t < b*b*a*a, ∀ k < c, ∀ z < 3,
    Disjoint F
      (sigma.vars Problem18P36LargeCovariantController20261003.scratchBase + z*F.e)
      (Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b t +
        F.e*(k*Problem18P36LargeSecondRuntime20261004.strideAt a b))
  work_modulus : ∀ z < 3,
    Disjoint F
      (sigma.vars Problem18P36LargeCovariantController20261003.scratchBase + z*F.e)
      (sigma.vars canonical.modBase)
  output_modulus : ∀ t < b*b*a*a,
    Disjoint F (Problem18P36LargeSecondRuntime20261004.outputAt F sigma t)
      (sigma.vars canonical.modBase)

/-- The fixed scalar installer is forced by the routed dimensions, cursor and
base registers.  This removes the last per-iteration evaluation premise. -/
theorem SecondAddressFacts.installable {K : Type} [Field K]
    (F : FieldPresentation K) {B a b c : Nat} {sigma rho : Env}
    (h : SecondAddressFacts F B a b c sigma)
    (hframe : Problem18P36LargeSecondRuntime20261004.Frame sigma rho)
    (ht : rho.vars Problem18P36LargeCovariantController20261003.cursor < b*b*a*a) :
    Problem18P36LargeSecondRuntime20261004.Installable B rho c
      (Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
        (rho.vars Problem18P36LargeCovariantController20261003.cursor))
      (Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
        (rho.vars Problem18P36LargeCovariantController20261003.cursor))
      (Problem18P36LargeSecondRuntime20261004.strideAt a b)
      (Problem18P36LargeSecondRuntime20261004.scratchAt sigma)
      (Problem18P36LargeSecondRuntime20261004.scratchAt sigma + F.e)
      (Problem18P36LargeSecondRuntime20261004.scratchAt sigma + 2*F.e)
      (Problem18P36LargeSecondRuntime20261004.outputAt F sigma
        (rho.vars Problem18P36LargeCovariantController20261003.cursor)) := by
  let t := rho.vars Problem18P36LargeCovariantController20261003.cursor
  have haeq : rho.vars Problem18P36LargeCovariantController20261003.dimA = a :=
    (Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])).trans h.dims.1
  have hbeq : rho.vars Problem18P36LargeCovariantController20261003.dimB = b :=
    (Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])).trans h.dims.2.1
  have hceq : rho.vars Problem18P36LargeCovariantController20261003.dimC = c :=
    (Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])).trans h.dims.2.2
  have hseq : rho.vars Problem18P36LargeCovariantController20261003.sourceBase =
      sigma.vars Problem18P36LargeCovariantController20261003.sourceBase :=
    Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])
  have hpeq : rho.vars Problem18P36LargeCovariantController20261003.poweredBase =
      sigma.vars Problem18P36LargeCovariantController20261003.poweredBase :=
    Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])
  have hfeq : rho.vars Problem18P36LargeCovariantController20261003.familyBase =
      sigma.vars Problem18P36LargeCovariantController20261003.familyBase :=
    Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])
  have hwseq : rho.vars Problem18P36LargeCovariantController20261003.scratchBase =
      sigma.vars Problem18P36LargeCovariantController20261003.scratchBase :=
    Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])
  have heq : rho.vars canonical.e = F.e := by
    rw [hframe.1 canonical.e (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])]
    exact h.valid.degree
  have htB : t < B := ht.trans h.limit_word
  have haB : a < B := by nlinarith [h.stride_word,h.a_pos,h.b_pos]
  have hbB : b < B := by nlinarith [h.stride_word,h.a_pos,h.b_pos]
  have haaB : a*a < B := by
    have hb1 : 1 ≤ b*b := by nlinarith [h.b_pos]
    have hle : 1*(a*a) ≤ b*b*(a*a) := Nat.mul_le_mul_right (a*a) hb1
    have heq : b*b*a*a = b*b*(a*a) := by ring
    have hlim := h.limit_word
    rw [heq] at hlim
    omega
  have hbaaB : b*(a*a) < B := by
    have hb1 : 1 ≤ b := by have := h.b_pos; omega
    have hle : 1*(b*(a*a)) ≤ b*(b*(a*a)) := Nat.mul_le_mul_right (b*(a*a)) hb1
    have heq : b*b*a*a = b*(b*(a*a)) := by ring
    have hlim := h.limit_word
    rw [heq] at hlim
    omega
  have et : Problem18P36LargeCovariantController20261003.exT.evalB B rho = some t := by
    exact evalB_var htB
  have ea : Problem18P36LargeCovariantController20261003.exA.evalB B rho = some a := by
    simpa [Problem18P36LargeCovariantController20261003.exA,haeq] using
      (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.dimA < B by
        rw [haeq]; exact haB))
  have eb : Problem18P36LargeCovariantController20261003.exB.evalB B rho = some b := by
    simpa [Problem18P36LargeCovariantController20261003.exB,hbeq] using
      (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.dimB < B by
        rw [hbeq]; exact hbB))
  have ec : Problem18P36LargeCovariantController20261003.exC.evalB B rho = some c := by
    simpa [Problem18P36LargeCovariantController20261003.exC,hceq] using
      (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.dimC < B by
        rw [hceq]; exact h.count_word))
  have eda : (Expr.div Problem18P36LargeCovariantController20261003.exT
      Problem18P36LargeCovariantController20261003.exA).evalB B rho = some (t/a) :=
    evalB_bin et ea ((Nat.div_le_self t a).trans_lt htB)
  have eaa : (Expr.mul Problem18P36LargeCovariantController20261003.exA
      Problem18P36LargeCovariantController20261003.exA).evalB B rho = some (a*a) :=
    evalB_bin ea ea haaB
  have edaa : (Expr.div Problem18P36LargeCovariantController20261003.exT
      (.mul Problem18P36LargeCovariantController20261003.exA
        Problem18P36LargeCovariantController20261003.exA)).evalB B rho = some (t/(a*a)) :=
    evalB_bin et eaa ((Nat.div_le_self t (a*a)).trans_lt htB)
  have ebaa : (Expr.mul Problem18P36LargeCovariantController20261003.exB
      (.mul Problem18P36LargeCovariantController20261003.exA
        Problem18P36LargeCovariantController20261003.exA)).evalB B rho = some (b*(a*a)) :=
    evalB_bin eb eaa hbaaB
  have ej : Problem18P36LargeCovariantController20261003.jExpr.evalB B rho = some (t%a) := by
    simpa [Problem18P36LargeCovariantController20261003.jExpr,
      Problem18P36LargeCovariantController20261003.remExpr,
      Problem18IMPModularArithmetic20261001.modExpr] using
      (Problem18IMPModularArithmetic20261001.modExpr_evalB et ea)
  have ei : Problem18P36LargeCovariantController20261003.iExpr.evalB B rho = some ((t/a)%a) := by
    simpa [Problem18P36LargeCovariantController20261003.iExpr,
      Problem18P36LargeCovariantController20261003.remExpr,
      Problem18IMPModularArithmetic20261001.modExpr] using
      (Problem18IMPModularArithmetic20261001.modExpr_evalB eda ea)
  have em : Problem18P36LargeCovariantController20261003.mExpr.evalB B rho = some ((t/(a*a))%b) := by
    simpa [Problem18P36LargeCovariantController20261003.mExpr,
      Problem18P36LargeCovariantController20261003.remExpr,
      Problem18IMPModularArithmetic20261001.modExpr] using
      (Problem18IMPModularArithmetic20261001.modExpr_evalB edaa eb)
  have el : Problem18P36LargeCovariantController20261003.lExpr.evalB B rho = some (t/(b*(a*a))) := by
    simpa [Problem18P36LargeCovariantController20261003.lExpr] using
      evalB_bin (op:=Bop.div) et ebaa ((Nat.div_le_self t (b*(a*a))).trans_lt htB)
  have he : (Expr.var canonical.e).evalB B rho = some F.e := by
    simpa [heq] using (evalB_var (show rho.vars canonical.e < B by
      rw [heq]; exact h.valid.degree_word))
  have hli := h.left_word t ht
  have hri := h.right_word t ht
  have hleftIndex : ((t/a)%a)*b + t/(b*(a*a)) < B := by
    unfold Problem18P36LargeSecondRuntime20261004.leftAt at hli
    have hepos := F.degree_pos
    nlinarith
  have hrightIndex : (t%a)*b + (t/(a*a))%b < B := by
    unfold Problem18P36LargeSecondRuntime20261004.rightAt at hri
    have hepos := F.degree_pos
    nlinarith
  have eil : (Expr.add (.mul Problem18P36LargeCovariantController20261003.iExpr
      Problem18P36LargeCovariantController20261003.exB)
      Problem18P36LargeCovariantController20261003.lExpr).evalB B rho =
      some (((t/a)%a)*b + t/(b*(a*a))) := by
    exact evalB_bin (evalB_bin ei eb (lt_of_le_of_lt (Nat.le_add_right _ _) hleftIndex)) el hleftIndex
  have ejm : (Expr.add (.mul Problem18P36LargeCovariantController20261003.jExpr
      Problem18P36LargeCovariantController20261003.exB)
      Problem18P36LargeCovariantController20261003.mExpr).evalB B rho =
      some ((t%a)*b + (t/(a*a))%b) := by
    exact evalB_bin (evalB_bin ej eb (lt_of_le_of_lt (Nat.le_add_right _ _) hrightIndex)) em hrightIndex
  have esrc : (Expr.var Problem18P36LargeCovariantController20261003.sourceBase).evalB B rho =
      some (sigma.vars Problem18P36LargeCovariantController20261003.sourceBase) := by
    simpa [hseq] using (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.sourceBase < B by
      rw [hseq]; exact h.source_word))
  have epow : (Expr.var Problem18P36LargeCovariantController20261003.poweredBase).evalB B rho =
      some (sigma.vars Problem18P36LargeCovariantController20261003.poweredBase) := by
    simpa [hpeq] using (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.poweredBase < B by
      rw [hpeq]; exact h.powered_word))
  have eleft : (Problem18P36LargeCovariantController20261003.tensorEntry
      Problem18P36LargeCovariantController20261003.sourceBase
      Problem18P36LargeCovariantController20261003.iExpr
      Problem18P36LargeCovariantController20261003.lExpr).evalB B rho =
      some (Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b t) := by
    unfold Problem18P36LargeCovariantController20261003.tensorEntry
    unfold Problem18P36LargeSecondRuntime20261004.leftAt
    exact evalB_bin esrc (evalB_bin he eil (lt_of_le_of_lt (Nat.le_add_left _ _) hli)) hli
  have eright : (Problem18P36LargeCovariantController20261003.tensorEntry
      Problem18P36LargeCovariantController20261003.poweredBase
      Problem18P36LargeCovariantController20261003.jExpr
      Problem18P36LargeCovariantController20261003.mExpr).evalB B rho =
      some (Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b t) := by
    unfold Problem18P36LargeCovariantController20261003.tensorEntry
    unfold Problem18P36LargeSecondRuntime20261004.rightAt
    exact evalB_bin epow (evalB_bin he ejm (lt_of_le_of_lt (Nat.le_add_left _ _) hri)) hri
  have estride : Problem18P36LargeCovariantController20261003.strideExpr.evalB B rho = some (a*b) := by
    exact evalB_bin ea eb h.stride_word
  have escratch : (Expr.var Problem18P36LargeCovariantController20261003.scratchBase).evalB B rho =
      some (sigma.vars Problem18P36LargeCovariantController20261003.scratchBase) := by
    simpa [hwseq] using (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.scratchBase < B by
      rw [hwseq]; exact h.scratch_word))
  have hs1 : sigma.vars Problem18P36LargeCovariantController20261003.scratchBase + F.e < B := by
    have := h.scratch_fit; have := h.valid.memory_word; omega
  have hs2 : sigma.vars Problem18P36LargeCovariantController20261003.scratchBase + 2*F.e < B := by
    have := h.scratch_fit; have := h.valid.memory_word; omega
  have eprod := evalB_bin (op:=Bop.add) escratch he hs1
  have etwo : (Expr.lit 2).evalB B rho = some 2 := evalB_lit (by
    have hp := F.prime.two_le
    have hw := h.valid.arithmetic_word
    nlinarith)
  have etwoe : (Expr.mul (.lit 2) (.var canonical.e)).evalB B rho = some (2*F.e) :=
    evalB_bin (op:=Bop.mul) etwo he (by show 2 * F.e < B; omega)
  have enext := evalB_bin (op:=Bop.add) escratch etwoe hs2
  have houtB : Problem18P36LargeSecondRuntime20261004.outputAt F sigma t < B := by
    unfold Problem18P36LargeSecondRuntime20261004.outputAt
    have hepos := F.degree_pos
    exact lt_of_le_of_lt (Nat.le_add_right _ F.e)
      (lt_of_le_of_lt (by nlinarith [h.family_fit]) h.valid.memory_word)
  have efam : (Expr.var Problem18P36LargeCovariantController20261003.familyBase).evalB B rho =
      some (sigma.vars Problem18P36LargeCovariantController20261003.familyBase) := by
    simpa [hfeq] using (evalB_var (show rho.vars Problem18P36LargeCovariantController20261003.familyBase < B by
      rw [hfeq]; exact h.family_word))
  have eout : Problem18P36LargeCovariantController20261003.outputEntry.evalB B rho =
      some (Problem18P36LargeSecondRuntime20261004.outputAt F sigma t) := by
    unfold Problem18P36LargeCovariantController20261003.outputEntry
    unfold Problem18P36LargeSecondRuntime20261004.outputAt
    exact evalB_bin (op:=Bop.add) efam (evalB_bin (op:=Bop.mul) he et (lt_of_le_of_lt (Nat.le_add_left _ _) houtB)) houtB
  refine ⟨ec,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact eleft
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact eright
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact estride
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact estride
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact escratch
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact eprod
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact enext
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
  · simp only [Problem18P36LargeSecondRuntime20261004.installed,Problem18P36LargeSecondRuntime20261004.s7,Problem18P36LargeSecondRuntime20261004.s6,Problem18P36LargeSecondRuntime20261004.s5,Problem18P36LargeSecondRuntime20261004.s4,Problem18P36LargeSecondRuntime20261004.s3,Problem18P36LargeSecondRuntime20261004.s2,Problem18P36LargeSecondRuntime20261004.s1]
    repeat rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    all_goals first
      | exact eout
      | (simp [Problem18ClaudeIMPSlots20261001.NoVar,Problem18P36LargeCovariantController20261003.tensorEntry,Problem18P36LargeCovariantController20261003.iExpr,Problem18P36LargeCovariantController20261003.lExpr,Problem18P36LargeCovariantController20261003.jExpr,Problem18P36LargeCovariantController20261003.mExpr,Problem18P36LargeCovariantController20261003.exA,Problem18P36LargeCovariantController20261003.exB,Problem18P36LargeCovariantController20261003.exC,Problem18P36LargeCovariantController20261003.exT,Problem18P36LargeCovariantController20261003.remExpr,Problem18IMPModularArithmetic20261001.modExpr,Problem18P36LargeCovariantController20261003.strideExpr,Problem18P36LargeCovariantController20261003.outputEntry,Problem18P36LargeCovariantController20261003.sourceBase,Problem18P36LargeCovariantController20261003.poweredBase,Problem18P36LargeCovariantController20261003.scratchBase,Problem18P36LargeCovariantController20261003.familyBase,Problem18P36LargeCovariantController20261003.cursor,Problem18P36LargeCovariantController20261003.dimA,Problem18P36LargeCovariantController20261003.dimB,Problem18P36LargeCovariantController20261003.dimC,Problem18IMPMatrixDot20261001.count,Problem18IMPMatrixDot20261001.baseA,Problem18IMPMatrixDot20261001.baseB,Problem18IMPMatrixDot20261001.strideA,Problem18IMPMatrixDot20261001.strideB,Problem18IMPMatrixDot20261001.acc,Problem18IMPMatrixDot20261001.prod,Problem18IMPMatrixDot20261001.next]; try decide)
/-- Numeric allocation facts produce the complete per-entry contract expected
by the already audited direct-dot loop, at every framed state. -/
theorem SecondAddressFacts.entryInput {K : Type} [Field K]
    (F : FieldPresentation K) {B a b c : Nat} {sigma rho : Env}
    (h : SecondAddressFacts F B a b c sigma)
    (hrho : ValidMemory F B rho)
    (hframe : Problem18P36LargeSecondRuntime20261004.Frame sigma rho)
    (ht : rho.vars Problem18P36LargeCovariantController20261003.cursor < b*b*a*a) :
    Problem18P36LargeSecondRuntime20261004.EntryInput F B rho c
      (Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
        (rho.vars Problem18P36LargeCovariantController20261003.cursor))
      (Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
        (rho.vars Problem18P36LargeCovariantController20261003.cursor))
      (Problem18P36LargeSecondRuntime20261004.strideAt a b)
      (Problem18P36LargeSecondRuntime20261004.scratchAt sigma)
      (Problem18P36LargeSecondRuntime20261004.scratchAt sigma + F.e)
      (Problem18P36LargeSecondRuntime20261004.scratchAt sigma + 2*F.e)
      (Problem18P36LargeSecondRuntime20261004.outputAt F sigma
        (rho.vars Problem18P36LargeCovariantController20261003.cursor)) := by
  let t := rho.vars Problem18P36LargeCovariantController20261003.cursor
  let left := Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b t
  let right := Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b t
  let stride := Problem18P36LargeSecondRuntime20261004.strideAt a b
  let scratch := Problem18P36LargeSecondRuntime20261004.scratchAt sigma
  let pi := Problem18P36LargeSecondRuntime20261004.installed rho c left right stride
    scratch (scratch+F.e) (scratch+2*F.e)
  have hlen : (rho.arrs canonical.mem).length = (sigma.arrs canonical.mem).length :=
    hframe.2.2.1 canonical.mem
  have hmod : rho.vars canonical.modBase = sigma.vars canonical.modBase :=
    Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])
  have hexp : rho.vars canonical.exp = sigma.vars canonical.exp :=
    Problem18P36LargeSecondRuntime20261004.outer_frame_register hframe _
      (by simp [Problem18P36LargeSecondRuntime20261004.protectedRegs])
  have hpilen : (pi.arrs canonical.mem).length = (sigma.arrs canonical.mem).length := by
    rw [show (pi.arrs canonical.mem).length = (rho.arrs canonical.mem).length by
      simp [pi,Problem18P36LargeSecondRuntime20261004.installed,
        Problem18P36LargeSecondRuntime20261004.s7,
        Problem18P36LargeSecondRuntime20261004.s6,
        Problem18P36LargeSecondRuntime20261004.s5,
        Problem18P36LargeSecondRuntime20261004.s4,
        Problem18P36LargeSecondRuntime20261004.s3,
        Problem18P36LargeSecondRuntime20261004.s2,
        Problem18P36LargeSecondRuntime20261004.s1,Env.setVar], hlen]
  have hfits (z : Nat) (hz : z < 3) : Fits F pi (scratch+z*F.e) := by
    unfold Fits
    rw [hpilen]
    dsimp [scratch,Problem18P36LargeSecondRuntime20261004.scratchAt]
    nlinarith [h.scratch_fit,F.degree_pos]
  have hpivars : ∀ x, x ∉ [Problem18IMPMatrixDot20261001.count,
      Problem18IMPMatrixDot20261001.baseA, Problem18IMPMatrixDot20261001.baseB,
      Problem18IMPMatrixDot20261001.strideA, Problem18IMPMatrixDot20261001.strideB,
      Problem18IMPMatrixDot20261001.acc, Problem18IMPMatrixDot20261001.prod,
      Problem18IMPMatrixDot20261001.next] → pi.vars x = rho.vars x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hx
    simp [pi, Problem18P36LargeSecondRuntime20261004.installed,
      Problem18P36LargeSecondRuntime20261004.s7,
      Problem18P36LargeSecondRuntime20261004.s6,
      Problem18P36LargeSecondRuntime20261004.s5,
      Problem18P36LargeSecondRuntime20261004.s4,
      Problem18P36LargeSecondRuntime20261004.s3,
      Problem18P36LargeSecondRuntime20261004.s2,
      Problem18P36LargeSecondRuntime20261004.s1, Env.setVar,
      h1, h2, h3, h4, h5, h6, h7, h8]
  have hpiexp : pi.vars canonical.exp = rho.vars canonical.exp := hpivars _ (by decide)
  have hpimod : pi.vars canonical.modBase = rho.vars canonical.modBase :=
    hpivars _ (by decide)
  have hacc : pi.vars Problem18IMPMatrixDot20261001.acc = scratch := by simp [pi]
  have hprod : pi.vars Problem18IMPMatrixDot20261001.prod = scratch + F.e := by simp [pi]
  have hnext : pi.vars Problem18IMPMatrixDot20261001.next = scratch + 2*F.e := by simp [pi]
  have hcount : pi.vars Problem18IMPMatrixDot20261001.count = c := by simp [pi]
  have hbA : pi.vars Problem18IMPMatrixDot20261001.baseA = left := by simp [pi]
  have hbB : pi.vars Problem18IMPMatrixDot20261001.baseB = right := by simp [pi]
  have hsA : pi.vars Problem18IMPMatrixDot20261001.strideA = stride := by simp [pi]
  have hsB : pi.vars Problem18IMPMatrixDot20261001.strideB = stride := by simp [pi]
  have hscr : scratch = sigma.vars Problem18P36LargeCovariantController20261003.scratchBase := rfl
  have hdot : Problem18IMPMatrixDot20261001.Input F B pi := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
      exact hrho
      all_goals decide
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · rw [hcount]; exact h.count_word
      · rw [hbA]; exact h.left_word t ht
      · rw [hbB]; exact h.right_word t ht
      · rw [hsA]; exact h.stride_word
      · rw [hsB]; exact h.stride_word
    · rw [hpiexp, hexp]; exact h.exponent_word
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · rw [hacc]; simpa using hfits 0 (by omega)
      · rw [hprod]; simpa using hfits 1 (by omega)
      · rw [hnext]; exact hfits 2 (by omega)
    · rw [hacc, hprod, hnext]
      exact ⟨Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rw [hpimod, hmod]
      rcases hx with rfl|rfl|rfl
      · rw [hacc, hscr]; simpa using h.work_modulus 0 (by omega)
      · rw [hprod, hscr]; simpa using h.work_modulus 1 (by omega)
      · rw [hnext, hscr]; exact h.work_modulus 2 (by omega)
    · intro k hk
      rw [hcount] at hk
      unfold Fits Problem18IMPMatrixDot20261001.address
      rw [hpilen, hbA, hsA]
      exact h.left_fit t ht k hk
    · intro k hk
      rw [hcount] at hk
      unfold Fits Problem18IMPMatrixDot20261001.address
      rw [hpilen, hbB, hsB]
      exact h.right_fit t ht k hk
    · intro k hk x hx
      rw [hcount] at hk
      unfold Problem18IMPMatrixDot20261001.address
      rw [hbA, hsA]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · rw [hacc, hscr]; simpa using h.left_work t ht k hk 0 (by omega)
      · rw [hprod, hscr]; simpa using h.left_work t ht k hk 1 (by omega)
      · rw [hnext, hscr]; exact h.left_work t ht k hk 2 (by omega)
    · intro k hk x hx
      rw [hcount] at hk
      unfold Problem18IMPMatrixDot20261001.address
      rw [hbB, hsB]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · rw [hacc, hscr]; simpa using h.right_work t ht k hk 0 (by omega)
      · rw [hprod, hscr]; simpa using h.right_work t ht k hk 1 (by omega)
      · rw [hnext, hscr]; exact h.right_work t ht k hk 2 (by omega)
  have htlt : t < b*b*a*a := ht
  have hfam := h.family_fit
  have hfamw := h.family_before_work
  have hepos := F.degree_pos
  have hout_le : Problem18P36LargeSecondRuntime20261004.outputAt F sigma
      (rho.vars Problem18P36LargeCovariantController20261003.cursor) + F.e ≤
      sigma.vars Problem18P36LargeCovariantController20261003.familyBase +
        F.e*(b*b*a*a) := by
    unfold Problem18P36LargeSecondRuntime20261004.outputAt
    have : F.e*(rho.vars Problem18P36LargeCovariantController20261003.cursor) + F.e ≤
        F.e*(b*b*a*a) := by
      have h1 : rho.vars Problem18P36LargeCovariantController20261003.cursor + 1 ≤
          b*b*a*a := ht
      calc F.e*(rho.vars Problem18P36LargeCovariantController20261003.cursor) + F.e =
            F.e*(rho.vars Problem18P36LargeCovariantController20261003.cursor+1) := by ring
        _ ≤ F.e*(b*b*a*a) := Nat.mul_le_mul_left _ h1
    omega
  refine ⟨SecondAddressFacts.installable F h hframe ht,hdot,?_,?_,?_⟩
  · unfold Fits
    rw [hpilen]
    omega
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · show _ ∨ _
      left
      rw [hacc, hscr]; omega
    · show _ ∨ _
      left
      rw [hprod, hscr]; omega
    · show _ ∨ _
      left
      rw [hnext, hscr]; omega
  · rw [hpimod, hmod]
    exact h.output_modulus t ht
/-- Source-only value half of the raw-second `LoopInput` constructor.  It names
only the two loaded buffers, their fits, and their separation from the family
and scratch write regions. -/
structure SecondValueFacts {K : Type} [Field K]
    (F : FieldPresentation K) (a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (sigma : Env) : Prop where
  left_fit : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
    Fits F sigma
      (Mathproof.Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
        (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b))
  right_fit : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
    Fits F sigma
      (Mathproof.Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
        (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b))
  left_outside : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c) (z : Fin F.e),
    Mathproof.Problem18P36LargeSecondRuntime20261004.Outside F sigma (b*b*a*a)
      (Mathproof.Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
        (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b) + z.val)
  right_outside : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c) (z : Fin F.e),
    Mathproof.Problem18P36LargeSecondRuntime20261004.Outside F sigma (b*b*a*a)
      (Mathproof.Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
        (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b) + z.val)
  left_loaded : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
    decode F (slice F sigma canonical
      (Mathproof.Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
        (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b))) =
      A k (i,l)
  right_loaded : ∀ (l m : Fin b) (i j : Fin a) (k : Fin c),
    decode F (slice F sigma canonical
      (Mathproof.Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
        (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
        F.e*(k.val*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b))) =
      if u then A k (j,m)^q else A k (j,m)

/-- The loaded raw tensor survives every preceding family-loop iteration. -/
theorem SecondValueFacts.left_value {K : Type} [Field K]
    (F : FieldPresentation K) {a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma rho : Env}
    (h : SecondValueFacts F a b c u q A sigma)
    (_hframe : Mathproof.Problem18P36LargeSecondRuntime20261004.Frame sigma rho)
    (hmemory : Mathproof.Problem18P36LargeSecondRuntime20261004.MemoryFrame
      F sigma rho (b*b*a*a))
    (l m : Fin b) (i j : Fin a)
    (_hcursor : Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j =
      rho.vars Problem18P36LargeCovariantController20261003.cursor)
    (k : Nat) (hk : k<c) :
    decode F (slice F rho canonical
      (Mathproof.Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
        (rho.vars Problem18P36LargeCovariantController20261003.cursor) +
        F.e*(k*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b))) =
      A ⟨k,hk⟩ (i,l) := by
  rw [← _hcursor]
  let kf : Fin c := ⟨k,hk⟩
  let addr := Mathproof.Problem18P36LargeSecondRuntime20261004.leftAt F sigma a b
      (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
    F.e*(k*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b)
  have hs : slice F rho canonical addr = slice F sigma canonical addr := by
    funext z
    apply hmemory (addr+z.val)
    · have hf := h.left_fit l m i j kf
      unfold Fits at hf
      have hf' : addr + F.e ≤ (sigma.arrs canonical.mem).length := by
        simpa [addr,kf] using hf
      have hz := z.isLt
      omega
    · simpa [addr,kf] using h.left_outside l m i j kf z
  rw [hs]
  simpa [addr,kf] using h.left_loaded l m i j kf

/-- The prepared adjoint buffer survives every preceding family-loop iteration. -/
theorem SecondValueFacts.right_value {K : Type} [Field K]
    (F : FieldPresentation K) {a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma rho : Env}
    (h : SecondValueFacts F a b c u q A sigma)
    (_hframe : Mathproof.Problem18P36LargeSecondRuntime20261004.Frame sigma rho)
    (hmemory : Mathproof.Problem18P36LargeSecondRuntime20261004.MemoryFrame
      F sigma rho (b*b*a*a))
    (l m : Fin b) (i j : Fin a)
    (_hcursor : Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j =
      rho.vars Problem18P36LargeCovariantController20261003.cursor)
    (k : Nat) (hk : k<c) :
    decode F (slice F rho canonical
      (Mathproof.Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
        (rho.vars Problem18P36LargeCovariantController20261003.cursor) +
        F.e*(k*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b))) =
      if u then A ⟨k,hk⟩ (j,m)^q else A ⟨k,hk⟩ (j,m) := by
  rw [← _hcursor]
  let kf : Fin c := ⟨k,hk⟩
  let addr := Mathproof.Problem18P36LargeSecondRuntime20261004.rightAt F sigma a b
      (Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex l m i j) +
    F.e*(k*Mathproof.Problem18P36LargeSecondRuntime20261004.strideAt a b)
  have hs : slice F rho canonical addr = slice F sigma canonical addr := by
    funext z
    apply hmemory (addr+z.val)
    · have hf := h.right_fit l m i j kf
      unfold Fits at hf
      have hf' : addr + F.e ≤ (sigma.arrs canonical.mem).length := by
        simpa [addr,kf] using hf
      have hz := z.isLt
      omega
    · simpa [addr,kf] using h.right_outside l m i j kf z
  rw [hs]
  simpa [addr,kf] using h.right_loaded l m i j kf
/-- The address and value halves assemble the exact direct-loop interface; no
execution witness, callback, oracle, or assumed output family appears. -/
theorem secondLoopInput {K : Type} [Field K]
    (F : FieldPresentation K) {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (ha : SecondAddressFacts F B a b c sigma)
    (hv : SecondValueFacts F a b c u q A sigma) :
    Problem18P36LargeSecondRuntime20261004.LoopInput F B a b c u q A sigma := by
  refine ⟨ha.valid,ha.a_pos,ha.b_pos,ha.dims,ha.cursor_zero,ha.limit_eq,
    ha.limit_word,ha.family_fit,ha.family_before_work,?_,?_,?_⟩
  · intro rho hrho hframe ht
    exact ha.entryInput F hrho hframe ht
  · intro rho hframe hmemory l m i j hcursor k hk
    exact hv.left_value F hframe hmemory l m i j hcursor k hk
  · intro rho hframe hmemory l m i j hcursor k hk
    exact hv.right_value F hframe hmemory l m i j hcursor k hk
/-- Final literal-program constructor for the direct raw-second controller. -/
theorem secondProgramInput {K : Type} [Field K]
    (F : FieldPresentation K) {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (hlimit : Problem18P36LargeSecondRuntime20261004.limitExpr.evalB B
      (Problem18P36LargeSecondRuntime20261004.start1 sigma) = some (b*b*a*a))
    (ha : SecondAddressFacts F B a b c
      (Problem18P36LargeSecondRuntime20261004.loopStart sigma (b*b*a*a)))
    (hv : SecondValueFacts F a b c u q A
      (Problem18P36LargeSecondRuntime20261004.loopStart sigma (b*b*a*a))) :
    Problem18P36LargeSecondRuntime20261004.ProgramInput F B a b c u q A sigma :=
  ⟨hlimit,secondLoopInput F ha hv⟩
structure SecondAlgebraSeam {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)
    (B Sn a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K)
    (S : Fin (b*b) → Mathproof.Problem18CoordinateAlgebra20261002.Mat F.e a a)
    (sigma : Env) : Prop where
  direct : Mathproof.Problem18P36LargeSecondRuntime20261004.ProgramInput
    F B a b c u q A sigma
  algebra : ∀ rho : Env,
    ValidMemory F B rho →
    (∀ (l m : Fin b) (i j : Fin a),
      decode F (slice F rho canonical
        ((Mathproof.Problem18P36LargeSecondRuntime20261004.loopStart
            sigma (b*b*a*a)).vars
              Problem18P36LargeCovariantController20261003.familyBase +
          F.e * Mathproof.Problem18P36LargeSecondRuntime20261004.flatIndex
            l m i j)) =
        Problem18LargeRootPredicate20261001.rawSecond u q A (l,m) i j) →
    Mathproof.Problem18P36LargeSecondRuntime20261004.Frame
      (Mathproof.Problem18P36LargeSecondRuntime20261004.loopStart
        sigma (b*b*a*a)) rho →
    Mathproof.Problem18P36LargeSecondRuntime20261004.MemoryFrame F
      (Mathproof.Problem18P36LargeSecondRuntime20261004.loopStart
        sigma (b*b*a*a)) rho (b*b*a*a) →
    ∃ v : Expr → Nat,
      (∀ p ∈ algebraBindings secondSize secondGenerators secondFamilySlot
          secondRightSlot secondOutputSlot secondScratchSlot,
        p.2.evalB B rho = some (v p.2)) ∧
      Mathproof.Problem18IMPAssignments20261002.Independent
        (algebraBindings secondSize secondGenerators secondFamilySlot
          secondRightSlot secondOutputSlot secondScratchSlot) ∧
      let gamma := Mathproof.Problem18IMPAssignments20261002.applyValues
        (algebraBindings secondSize secondGenerators secondFamilySlot
          secondRightSlot secondOutputSlot secondScratchSlot) v rho
      AlgebraAllocation F B Sn a (b*b) gamma ∧
      ∀ i : Fin (b*b),
        Mathproof.Problem18IMPAlgebraSlotProduct20261002.slotMatrix F
          Problem18IMPAlgebraProductAppend20261002.q.WS gamma
          (gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase +
            i.val*(a*a)) a =
          Mathproof.Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)

/-! ## Certified large-first/P33 composition -/

noncomputable def firstCertifiedCore : Com :=
  .seq Problem18P36LargeFirstController20261003.fullProgram <|
  .seq configureFirstAlgebra algebraCore

/-! ## PowerInvariant-to-trace value adapter -/

/-- Pure allocation/installer half of the raw-first trace loop.  Its `entry`
field is the already audited, execution-free MatrixDot contract at each framed
cursor; semantic values are supplied separately from `PowerInvariant`. -/
structure FirstTraceAddressFacts {K : Type} [Field K]
    (F : FieldPresentation K) (B a b c : Nat) (loop : Env) : Prop where
  valid : ValidMemory F B loop
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  dims : loop.vars Problem18P36LargeFirstController20261003.dimA = a ∧
    loop.vars Problem18P36LargeFirstController20261003.dimB = b ∧
    loop.vars Problem18P36LargeFirstController20261003.dimC = c
  cursor_zero : loop.vars Problem18P36LargeFirstController20261003.cursor = 0
  limit_eq : loop.vars Problem18P36LargeFirstController20261003.limit = c*b*b
  limit_word : c*b*b < B
  family_fit : loop.vars Problem18P36LargeFirstController20261003.familyBase +
    F.e*(c*b*b) ≤ (loop.arrs canonical.mem).length
  family_before_work :
    loop.vars Problem18P36LargeFirstController20261003.familyBase + F.e*(c*b*b) ≤
      loop.vars Problem18P36LargeFirstController20261003.scratchBase
  entry : ∀ (rho : Env), ValidMemory F B rho →
    Problem18P36LargeFirstFullExecution20261004.Frame loop rho →
    rho.vars Problem18P36LargeFirstController20261003.cursor < c*b*b →
    Problem18P36LargeFirstFullExecution20261004.EntryInput F B rho a
      (Problem18P36LargeFirstFullExecution20261004.traceAt F loop a b
        (rho.vars Problem18P36LargeFirstController20261003.cursor))
      (Problem18P36LargeFirstFullExecution20261004.oneAt loop)
      (Problem18P36LargeFirstFullExecution20261004.strideAt a b)
      (Problem18P36LargeFirstFullExecution20261004.scratchAt loop)
      (Problem18P36LargeFirstFullExecution20261004.scratchAt loop+F.e)
      (Problem18P36LargeFirstFullExecution20261004.scratchAt loop+2*F.e)
      (Problem18P36LargeFirstFullExecution20261004.outputAt F loop
        (rho.vars Problem18P36LargeFirstController20261003.cursor))
/-- Reindexing a square matrix along an equivalence commutes with powers. -/
theorem pow_submatrix_equiv {K : Type} [Field K] {l m : Type} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (M : Matrix l l K) (e : m ≃ l) (k : Nat) :
    (M.submatrix e e)^k = (M^k).submatrix e e := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]

/-- Row-major flattening `(i,s) ↦ i*b+s` of the `(a*b)`-square Gram index. -/
def gramIndex {n a b : Nat} (hn : n = a*b) : Fin n ≃ Fin a × Fin b :=
  (finCongr hn).trans finProdFinEquiv.symm

theorem gramIndex_apply {n a b : Nat} (hn : n = a*b) (i : Fin a) (s : Fin b)
    (h : i.val*b+s.val < n) :
    gramIndex hn ⟨i.val*b+s.val, h⟩ = (i,s) := by
  unfold gramIndex
  rw [Equiv.trans_apply, Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv]
  ring

structure FirstTraceValueFacts {K : Type} [Field K]
    (F : FieldPresentation K)
    (B a b c n gram base : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (G : Matrix (Fin n) (Fin n) K)
    (pre loop : Env) : Prop where
  loop_eq : loop = Problem18P36LargeFirstFullExecution20261004.loopStart pre (c*b*b)
  n_eq : n = a*b
  power : Problem18P36LargeFirstLayout20261003.PowerInvariant F B n base gram c G pre
  gram_semantics : ∀ x y : Fin n, G x y =
    (Problem18LargeRootPredicate20261001.rawAdjoint u q A * A)
      (gramIndex n_eq x) (gramIndex n_eq y)
  trace_address : ∀ (t : Fin c) (r s : Fin b) (i : Fin a),
    Problem18P36LargeFirstFullExecution20261004.traceAt F loop a b
        (Problem18P36LargeFirstFullExecution20261004.flatIndex t r s) +
      F.e*(i.val*Problem18P36LargeFirstFullExecution20261004.strideAt a b) =
    Problem18IMPMatrixMemory20261001.address F
      (Problem18P36LargeFirstLayout20261003.powerAt F base n t.val) n
      (i.val*b+s.val) (i.val*b+r.val)
  trace_fit : ∀ (t : Fin c) (r s : Fin b) (i : Fin a),
    Fits F loop
      (Problem18P36LargeFirstFullExecution20261004.traceAt F loop a b
          (Problem18P36LargeFirstFullExecution20261004.flatIndex t r s) +
        F.e*(i.val*Problem18P36LargeFirstFullExecution20261004.strideAt a b))
  trace_outside : ∀ (t : Fin c) (r s : Fin b) (i : Fin a) (z : Fin F.e),
    Problem18P36LargeFirstFullExecution20261004.Outside F loop (c*b*b)
      (Problem18P36LargeFirstFullExecution20261004.traceAt F loop a b
          (Problem18P36LargeFirstFullExecution20261004.flatIndex t r s) +
        F.e*(i.val*Problem18P36LargeFirstFullExecution20261004.strideAt a b) + z.val)
  one_fit : Fits F loop (Problem18P36LargeFirstFullExecution20261004.oneAt loop)
  one_outside : ∀ z : Fin F.e,
    Problem18P36LargeFirstFullExecution20261004.Outside F loop (c*b*b)
      (Problem18P36LargeFirstFullExecution20261004.oneAt loop + z.val)
  one_loaded : decode F (slice F loop canonical
    (Problem18P36LargeFirstFullExecution20261004.oneAt loop)) = 1

/-- Every trace-loop read is the corresponding diagonal entry of the certified
power matrix, transported through preceding loop iterations by its memory
frame. -/
theorem FirstTraceValueFacts.left_value {K : Type} [Field K]
    (F : FieldPresentation K)
    {B a b c n gram base : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {G : Matrix (Fin n) (Fin n) K}
    {pre loop rho : Env}
    (h : FirstTraceValueFacts F B a b c n gram base u q A G pre loop)
    (_hframe : Problem18P36LargeFirstFullExecution20261004.Frame loop rho)
    (hmemory : Problem18P36LargeFirstFullExecution20261004.MemoryFrame
      F loop rho (c*b*b))
    (t : Fin c) (r s : Fin b)
    (_hcursor : Problem18P36LargeFirstFullExecution20261004.flatIndex t r s =
      rho.vars Problem18P36LargeFirstController20261003.cursor)
    (i : Nat) (hi : i<a) :
    decode F (slice F rho canonical
      (Problem18P36LargeFirstFullExecution20261004.traceAt F loop a b
          (rho.vars Problem18P36LargeFirstController20261003.cursor) +
        F.e*(i*Problem18P36LargeFirstFullExecution20261004.strideAt a b))) =
      ((Problem18LargeRootPredicate20261001.rawAdjoint u q A*A)^(t.val+1))
        (⟨i,hi⟩,s) (⟨i,hi⟩,r) := by
  rw [← _hcursor]
  let ii : Fin a := ⟨i,hi⟩
  have hrow : i*b+s.val < n := by
    rw [h.n_eq]
    calc
      i*b+s.val < i*b+b := Nat.add_lt_add_left s.isLt _
      _ = (i+1)*b := by ring
      _ ≤ a*b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
  have hcol : i*b+r.val < n := by
    rw [h.n_eq]
    calc
      i*b+r.val < i*b+b := Nat.add_lt_add_left r.isLt _
      _ = (i+1)*b := by ring
      _ ≤ a*b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
  let row : Fin n := ⟨i*b+s.val, hrow⟩
  let col : Fin n := ⟨i*b+r.val, hcol⟩
  let addr := Problem18P36LargeFirstFullExecution20261004.traceAt F loop a b
      (Problem18P36LargeFirstFullExecution20261004.flatIndex t r s) +
    F.e*(i*Problem18P36LargeFirstFullExecution20261004.strideAt a b)
  have hslices : slice F rho canonical addr = slice F loop canonical addr := by
    funext z
    apply hmemory (addr+z.val)
    · have hf := h.trace_fit t r s ii
      unfold Fits at hf
      have hz := z.isLt
      dsimp [addr]
      dsimp [ii] at hf
      omega
    · simpa [addr,ii] using h.trace_outside t r s ii z
  rw [hslices]
  have hG : G = (Problem18LargeRootPredicate20261001.rawAdjoint u q A * A).submatrix
      (gramIndex h.n_eq) (gramIndex h.n_eq) := by
    ext x y
    exact h.gram_semantics x y
  have hp := congrFun (congrFun (h.power.powers t.val t.isLt) row) col
  rw [hG, pow_submatrix_equiv] at hp
  simp only [Matrix.submatrix_apply] at hp
  rw [show row = (⟨ii.val*b+s.val, hrow⟩ : Fin n) from rfl,
    show col = (⟨ii.val*b+r.val, hcol⟩ : Fin n) from rfl,
    gramIndex_apply, gramIndex_apply] at hp
  unfold Problem18P36LargeFirstLayout20261003.powerMatrix at hp
  unfold Problem18IMPMatrixMemory20261001.matrix at hp
  have haddr := h.trace_address t r s ii
  have harr : slice F loop canonical addr =
      slice F pre canonical
        (Problem18IMPMatrixMemory20261001.address F
          (Problem18P36LargeFirstLayout20261003.powerAt F base n t.val) n
          row.val col.val) := by
    rw [show addr = Problem18IMPMatrixMemory20261001.address F
      (Problem18P36LargeFirstLayout20261003.powerAt F base n t.val) n
      row.val col.val by simpa [addr,ii,row,col] using haddr]
    rw [h.loop_eq]
    rfl
  rw [harr]
  exact hp

/-- The installed field-one cell is preserved through every trace iteration. -/
theorem FirstTraceValueFacts.right_value {K : Type} [Field K]
    (F : FieldPresentation K)
    {B a b c n gram base : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {G : Matrix (Fin n) (Fin n) K}
    {pre loop rho : Env}
    (h : FirstTraceValueFacts F B a b c n gram base u q A G pre loop)
    (_hframe : Problem18P36LargeFirstFullExecution20261004.Frame loop rho)
    (hmemory : Problem18P36LargeFirstFullExecution20261004.MemoryFrame
      F loop rho (c*b*b)) :
    decode F (slice F rho canonical
      (Problem18P36LargeFirstFullExecution20261004.oneAt loop)) = 1 := by
  have hs : slice F rho canonical
      (Problem18P36LargeFirstFullExecution20261004.oneAt loop) =
      slice F loop canonical
        (Problem18P36LargeFirstFullExecution20261004.oneAt loop) := by
    funext z
    apply hmemory (Problem18P36LargeFirstFullExecution20261004.oneAt loop + z.val)
    · have hf := h.one_fit
      unfold Fits at hf
      omega
    · exact h.one_outside z
  rw [hs]
  exact h.one_loaded
/-- The runtime-power value bridge and pure address contract instantiate the
exact raw-first loop interface. -/
theorem firstLoopInput {K : Type} [Field K]
    (F : FieldPresentation K)
    {B a b c n gram base : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {G : Matrix (Fin n) (Fin n) K}
    {pre loop : Env}
    (ha : FirstTraceAddressFacts F B a b c loop)
    (hv : FirstTraceValueFacts F B a b c n gram base u q A G pre loop) :
    Problem18P36LargeFirstFullExecution20261004.LoopInput
      F B a b c u q A loop := by
  refine ⟨ha.valid,ha.a_pos,ha.b_pos,ha.c_pos,ha.dims,ha.cursor_zero,
    ha.limit_eq,ha.limit_word,ha.family_fit,ha.family_before_work,ha.entry,?_,?_⟩
  · intro rho hframe hmemory t r s hcursor i hi
    exact hv.left_value F hframe hmemory t r s hcursor i hi
  · intro rho hframe hmemory
    exact hv.right_value F hframe hmemory

/-- Final literal-program constructor for the raw-first trace suffix. -/
theorem firstProgramInput {K : Type} [Field K]
    (F : FieldPresentation K)
    {B a b c n gram base : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {G : Matrix (Fin n) (Fin n) K}
    {pre sigma : Env}
    (hlimit : Problem18P36LargeFirstFullExecution20261004.limitExpr.evalB B
      (Problem18P36LargeFirstFullExecution20261004.start1 sigma) = some (c*b*b))
    (ha : FirstTraceAddressFacts F B a b c
      (Problem18P36LargeFirstFullExecution20261004.loopStart sigma (c*b*b)))
    (hv : FirstTraceValueFacts F B a b c n gram base u q A G pre
      (Problem18P36LargeFirstFullExecution20261004.loopStart sigma (c*b*b))) :
    Problem18P36LargeFirstFullExecution20261004.ProgramInput
      F B a b c u q A sigma :=
  ⟨hlimit,firstLoopInput F ha hv⟩
structure FirstAlgebraSeam {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)
    (B Sn a b c n gram base work : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (G : Matrix (Fin n) (Fin n) K)
    (S : Fin c → Mathproof.Problem18CoordinateAlgebra20261002.Mat F.e b b)
    (sigma : Env) : Prop where
  full : Mathproof.Problem18P36LargeFirstFullExecution20261004.FullProgramInput
    F B a b c n gram base work u q A G sigma
  algebra : ∀ rho : Env,
    ValidMemory F B rho →
    (∀ (t : Fin c) (r s : Fin b),
      decode F (slice F rho canonical
        (rho.vars Problem18P36LargeFirstController20261003.familyBase +
          F.e * Mathproof.Problem18P36LargeFirstFullExecution20261004.flatIndex
            t r s)) =
        Problem18LargeRootPredicate20261001.rawFirst u q A t r s) →
    ∃ v : Expr → Nat,
      (∀ p ∈ algebraBindings firstSize firstGenerators firstFamilySlot
          firstRightSlot firstOutputSlot firstAlgebraScratchSlot,
        p.2.evalB B rho = some (v p.2)) ∧
      Mathproof.Problem18IMPAssignments20261002.Independent
        (algebraBindings firstSize firstGenerators firstFamilySlot
          firstRightSlot firstOutputSlot firstAlgebraScratchSlot) ∧
      let gamma := Mathproof.Problem18IMPAssignments20261002.applyValues
        (algebraBindings firstSize firstGenerators firstFamilySlot
          firstRightSlot firstOutputSlot firstAlgebraScratchSlot) v rho
      AlgebraAllocation F B Sn b c gamma ∧
      ∀ i : Fin c,
        Mathproof.Problem18IMPAlgebraSlotProduct20261002.slotMatrix F
          Problem18IMPAlgebraProductAppend20261002.q.WS gamma
          (gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase +
            i.val*(b*b)) b =
          Mathproof.Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)

end Mathproof.Problem18P36RoutedAssembly20261003
end

-- Module 1042/1686: Mathproof.Meta.Problem18P36LargeState20261004
section
/-!
# P36 large route: shared phase-boundary state predicates

`a b c` are always the SORTED dimensions (the values of the dim registers
installed by the gather) and `A` the sorted tensor.  The numeric slot mirrors
below are the values of the RoutedAssembly layout expressions once those read
the sorted dim registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36LargeState20261004

open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001

/-! ## Numeric slot layout (field-slot indices) -/

def candEndN (flat gens : Nat) : Nat := 5 + flat + flat*flat + flat*(gens+1)*flat
def tensorN (a b c : Nat) : Nat := a*b*c
/-- Symmetric header bound `S = a+b+c` (permutation invariant). -/
def dimSumN (a b c : Nat) : Nat := a+b+c
def capFlatN (a b c : Nat) : Nat := dimSumN a b c * dimSumN a b c
def capGenN (a b c : Nat) : Nat := dimSumN a b c * dimSumN a b c
def capSqN (a b c : Nat) : Nat := capFlatN a b c * capFlatN a b c
def prefixN (a b c : Nat) : Nat :=
  candEndN (capFlatN a b c) (capGenN a b c) + candEndN (capFlatN a b c) (capGenN a b c)
def sortedN (a b c : Nat) : Nat := prefixN a b c
def poweredN (a b c : Nat) : Nat := sortedN a b c + tensorN a b c
def transposedN (a b c : Nat) : Nat := poweredN a b c + tensorN a b c
def secondFamilyN (a b c : Nat) : Nat := transposedN a b c + tensorN a b c
def secondRightN (a b c : Nat) : Nat := secondFamilyN a b c + capGenN a b c * capFlatN a b c
def secondOutputN (a b c : Nat) : Nat := secondRightN a b c + capFlatN a b c
def secondScratchN (a b c : Nat) : Nat := secondOutputN a b c + capFlatN a b c
def firstGramN (a b c : Nat) : Nat := transposedN a b c + tensorN a b c
def firstPowerN (a b c : Nat) : Nat := firstGramN a b c + capSqN a b c
def firstPowerCapN (a b c : Nat) : Nat := (2*dimSumN a b c)*capSqN a b c
def firstProductWorkN (a b c : Nat) : Nat := firstPowerN a b c + firstPowerCapN a b c
def firstOneN (a b c : Nat) : Nat := firstProductWorkN a b c + 3
def firstFamilyN (a b c : Nat) : Nat := firstOneN a b c + 1
def firstScratchN (a b c : Nat) : Nat := firstFamilyN a b c + capGenN a b c * capFlatN a b c
def firstRightN (a b c : Nat) : Nat := firstScratchN a b c + 3
def firstOutputN (a b c : Nat) : Nat := firstRightN a b c + capFlatN a b c
def firstAlgScratchN (a b c : Nat) : Nat := firstOutputN a b c + capFlatN a b c

/-- Physical word address of field slot `s` (`WS = e+1`). -/
def physN (e s : Nat) : Nat := e + 1 + s*e

/-- Every slot used by either lane lies below `firstAlgScratchN + 3`. -/
def layoutEndN (a b c : Nat) : Nat := firstAlgScratchN a b c + 3

/-! ## State after payload load and the first gather -/

/-- The state entering the second covariant lane: valid native memory of
exact P33 length, sorted dims installed, header scalars intact, and the sorted
tensor stored at the sorted slot. -/
structure PostGather {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (W Sn a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (sigma : Env) : Prop where
  valid : ValidMemory F W sigma
  length : (sigma.arrs canonical.mem).length = F.e + 1 + Sn*F.e
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  fit : layoutEndN a b c ≤ Sn
  scratch_len : 16*(F.e+1) ≤ (sigma.arrs canonical.scratch).length
  sn_word : Sn < W
  q_word : q < W
  dims : sigma.vars Problem18P36LargeCovariantController20261003.dimA = a ∧
    sigma.vars Problem18P36LargeCovariantController20261003.dimB = b ∧
    sigma.vars Problem18P36LargeCovariantController20261003.dimC = c
  hdr_pos : 0 < sigma.vars "a" ∧ 0 < sigma.vars "b" ∧ 0 < sigma.vars "c"
  hdr_prod : sigma.vars "a" * sigma.vars "b" * sigma.vars "c" = a*b*c
  hdr_sum : sigma.vars "a" + sigma.vars "b" + sigma.vars "c" = a+b+c
  u_reg : sigma.vars "u" = u.toNat
  q_reg : sigma.vars "q" = q
  modBase : sigma.vars canonical.modBase = 0
  sorted : ∀ j < a*b*c*F.e,
    (sigma.arrs canonical.mem).getD (physN F.e (sortedN a b c) + j) 0 =
      (tensorCoordinates F A).getD j 0

/-! ## The external gather bank (needed by both gathers) -/

/-- The untouched routed source tensor in the external gather bank, with the
unsorted header dimensions `a0 b0 c0`. -/
structure GatherSource {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (W a0 b0 c0 : Nat) (A0 : RectTensor a0 b0 c0 K)
    (sigma : Env) : Prop where
  hdr_a : sigma.vars "a" = a0
  hdr_b : sigma.vars "b" = b0
  hdr_c : sigma.vars "c" = c0
  e_reg : sigma.vars canonical.e = F.e
  total : sigma.vars Problem18IMPTensorGather20261002.total = a0*b0*c0*F.e
  fit : a0*b0*c0*F.e ≤ (sigma.arrs Problem18IMPTensorGather20261002.memory).length
  word : (sigma.arrs Problem18IMPTensorGather20261002.memory).length < W
  values : ∀ x < (sigma.arrs Problem18IMPTensorGather20261002.memory).length,
    (sigma.arrs Problem18IMPTensorGather20261002.memory).getD x 0 < W
  coords : ∀ x < a0*b0*c0*F.e,
    (sigma.arrs Problem18IMPTensorGather20261002.memory).getD x 0 =
      (tensorCoordinates F A0).getD x 0

end Mathproof.Problem18P36LargeState20261004
end

-- Module 1043/1686: Mathproof.Meta.Problem18P36PosEval20261004
section
/-!
# Bounded evaluation of positive address expressions

Address and capacity expressions of the P36 layout are built from positive
literals, registers holding positive values, `+` and `*`.  Every subterm of
such an expression is bounded by the whole, so one word bound on the final
nominal value already discharges every intermediate word check of `evalB`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18P36PosEval20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning

/-- Bound-free nominal value of an additive/multiplicative expression. -/
def nom (σ : Env) : Expr → Nat
  | .lit n => n
  | .var x => σ.vars x
  | .bin .add e f => nom σ e + nom σ f
  | .bin .mul e f => nom σ e * nom σ f
  | _ => 0

/-- Positive additive/multiplicative expressions over positive registers. -/
def Pos (σ : Env) : Expr → Prop
  | .lit n => 1 ≤ n
  | .var x => 1 ≤ σ.vars x
  | .bin .add e f => Pos σ e ∧ Pos σ f
  | .bin .mul e f => Pos σ e ∧ Pos σ f
  | _ => False

theorem one_le_nom (σ : Env) : ∀ e : Expr, Pos σ e → 1 ≤ nom σ e
  | .lit n, h => h
  | .var x, h => h
  | .bin .add e f, h => by
      have := one_le_nom σ e h.1
      simp only [nom]; omega
  | .bin .mul e f, h => by
      have h1 := one_le_nom σ e h.1
      have h2 := one_le_nom σ f h.2
      simp only [nom]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  | .bin .sub _ _, h => h.elim
  | .bin .div _ _, h => h.elim
  | .bin .and _ _, h => h.elim
  | .bin .or _ _, h => h.elim
  | .bin .xor _ _, h => h.elim
  | .bin .shiftl _ _, h => h.elim
  | .bin .shiftr _ _, h => h.elim
  | .get _ _, h => h.elim

/-- One bound on the nominal value evaluates the whole expression. -/
theorem evalB_pos {B : Nat} (σ : Env) :
    ∀ e : Expr, Pos σ e → nom σ e < B → e.evalB B σ = some (nom σ e)
  | .lit n, _, hB => evalB_lit hB
  | .var x, _, hB => evalB_var hB
  | .bin .add e f, h, hB => by
      have he := one_le_nom σ e h.1
      have hf := one_le_nom σ f h.2
      simp only [nom] at hB ⊢
      exact evalB_bin (op:=Bop.add) (evalB_pos σ e h.1 (by omega))
        (evalB_pos σ f h.2 (by omega)) hB
  | .bin .mul e f, h, hB => by
      have he := one_le_nom σ e h.1
      have hf := one_le_nom σ f h.2
      simp only [nom] at hB ⊢
      have hle1 : nom σ e ≤ nom σ e * nom σ f := Nat.le_mul_of_pos_right _ hf
      have hle2 : nom σ f ≤ nom σ e * nom σ f := Nat.le_mul_of_pos_left _ he
      exact evalB_bin (op:=Bop.mul) (evalB_pos σ e h.1 (by omega))
        (evalB_pos σ f h.2 (by omega)) hB
  | .bin .sub _ _, h, _ => h.elim
  | .bin .div _ _, h, _ => h.elim
  | .bin .and _ _, h, _ => h.elim
  | .bin .or _ _, h, _ => h.elim
  | .bin .xor _ _, h, _ => h.elim
  | .bin .shiftl _ _, h, _ => h.elim
  | .bin .shiftr _ _, h, _ => h.elim
  | .get _ _, h, _ => h.elim

end Mathproof.Problem18P36PosEval20261004
end

-- Module 1044/1686: Mathproof.Meta.Problem18P36LargeLayoutEval20261004
section
/-!
# P36 large route: evaluation of every layout expression

Under the register facts `LayoutRegs` (degree, sorted dims, and the symmetric
header sum/product), each literal layout expression of RoutedAssembly has the
nominal value given by its numeric mirror in `LargeState`, and evaluates to
it below any word bound exceeding that value.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36LargeLayoutEval20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36PosEval20261004

/-- Register facts fixing every layout expression. -/
structure LayoutRegs (σ : Env) (e a b c : Nat) : Prop where
  e_eq : σ.vars canonical.e = e
  e_pos : 0 < e
  dimA : σ.vars Problem18P36LargeCovariantController20261003.dimA = a
  dimB : σ.vars Problem18P36LargeCovariantController20261003.dimB = b
  dimC : σ.vars Problem18P36LargeCovariantController20261003.dimC = c
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ha_pos : 0 < σ.vars "a"
  hb_pos : 0 < σ.vars "b"
  hc_pos : 0 < σ.vars "c"
  hdr_sum : σ.vars "a" + σ.vars "b" + σ.vars "c" = a+b+c
  hdr_prod : σ.vars "a" * σ.vars "b" * σ.vars "c" = a*b*c

section
variable {σ : Env} {e a b c : Nat} (h : LayoutRegs σ e a b c)
include h

theorem pos_dimSum : Pos σ dimSum := by
  have := h.ha_pos; have := h.hb_pos; have := h.hc_pos
  simp only [Pos, dimSum]; omega

theorem nom_dimSum : nom σ dimSum = dimSumN a b c := by
  simp only [nom, dimSum, dimSumN, h.hdr_sum]

theorem pos_tensorSlots : Pos σ tensorSlots := by
  have := h.ha_pos; have := h.hb_pos; have := h.hc_pos
  simp only [Pos, tensorSlots]; omega

theorem nom_tensorSlots : nom σ tensorSlots = tensorN a b c := by
  simp only [nom, tensorSlots, tensorN, h.hdr_prod]

theorem pos_capFlat : Pos σ capFlat := ⟨pos_dimSum h, pos_dimSum h⟩
theorem nom_capFlat : nom σ capFlat = capFlatN a b c := by
  simp only [capFlat, nom, capFlatN]; rw [nom_dimSum h]
theorem pos_capGen : Pos σ capGen := ⟨pos_dimSum h, pos_dimSum h⟩
theorem nom_capGen : nom σ capGen = capGenN a b c := by
  simp only [capGen, nom, capGenN]; rw [nom_dimSum h]
theorem pos_capSq : Pos σ capSq := ⟨pos_capFlat h, pos_capFlat h⟩
theorem nom_capSq : nom σ capSq = capSqN a b c := by
  simp only [capSq, nom, capSqN]; rw [nom_capFlat h]

theorem pos_candidateEnd {x y : Expr} (hx : Pos σ x) (hy : Pos σ y) :
    Pos σ (candidateEnd x y) := by
  simp only [candidateEnd, Pos]
  exact ⟨⟨⟨by omega, hx⟩, hx, hx⟩, ⟨hx, hy, by omega⟩, hx⟩

theorem nom_candidateEnd (x y : Expr) :
    nom σ (candidateEnd x y) = candEndN (nom σ x) (nom σ y) := by
  simp only [candidateEnd, nom, candEndN]

theorem pos_sortedSlot : Pos σ sortedSlot :=
  ⟨pos_candidateEnd h (pos_capFlat h) (pos_capGen h),
   pos_candidateEnd h (pos_capFlat h) (pos_capGen h)⟩
theorem nom_sortedSlot : nom σ sortedSlot = sortedN a b c := by
  simp only [sortedSlot, algebraPrefix, nom, sortedN, prefixN]
  rw [nom_candidateEnd h, nom_capFlat h, nom_capGen h]

theorem pos_poweredSlot : Pos σ poweredSlot := ⟨pos_sortedSlot h, pos_tensorSlots h⟩
theorem nom_poweredSlot : nom σ poweredSlot = poweredN a b c := by
  simp only [poweredSlot, nom]; rw [nom_sortedSlot h, nom_tensorSlots h]; rfl
theorem pos_transposedSlot : Pos σ transposedSlot := ⟨pos_poweredSlot h, pos_tensorSlots h⟩
theorem nom_transposedSlot : nom σ transposedSlot = transposedN a b c := by
  simp only [transposedSlot, nom]; rw [nom_poweredSlot h, nom_tensorSlots h]; rfl
theorem pos_secondFamilySlot : Pos σ secondFamilySlot :=
  ⟨pos_transposedSlot h, pos_tensorSlots h⟩
theorem nom_secondFamilySlot : nom σ secondFamilySlot = secondFamilyN a b c := by
  simp only [secondFamilySlot, nom]; rw [nom_transposedSlot h, nom_tensorSlots h]; rfl
theorem pos_secondRightSlot : Pos σ secondRightSlot :=
  ⟨pos_secondFamilySlot h, pos_capGen h, pos_capFlat h⟩
theorem nom_secondRightSlot : nom σ secondRightSlot = secondRightN a b c := by
  simp only [secondRightSlot, nom]
  rw [nom_secondFamilySlot h, nom_capGen h, nom_capFlat h]; rfl
theorem pos_secondOutputSlot : Pos σ secondOutputSlot :=
  ⟨pos_secondRightSlot h, pos_capFlat h⟩
theorem nom_secondOutputSlot : nom σ secondOutputSlot = secondOutputN a b c := by
  simp only [secondOutputSlot, nom]; rw [nom_secondRightSlot h, nom_capFlat h]; rfl
theorem pos_secondScratchSlot : Pos σ secondScratchSlot :=
  ⟨pos_secondOutputSlot h, pos_capFlat h⟩
theorem nom_secondScratchSlot : nom σ secondScratchSlot = secondScratchN a b c := by
  simp only [secondScratchSlot, nom]; rw [nom_secondOutputSlot h, nom_capFlat h]; rfl
theorem pos_firstGramSlot : Pos σ firstGramSlot := ⟨pos_transposedSlot h, pos_tensorSlots h⟩
theorem nom_firstGramSlot : nom σ firstGramSlot = firstGramN a b c := by
  simp only [firstGramSlot, nom]; rw [nom_transposedSlot h, nom_tensorSlots h]; rfl
theorem pos_firstPowerSlot : Pos σ firstPowerSlot := ⟨pos_firstGramSlot h, pos_capSq h⟩
theorem nom_firstPowerSlot : nom σ firstPowerSlot = firstPowerN a b c := by
  simp only [firstPowerSlot, nom]; rw [nom_firstGramSlot h, nom_capSq h]; rfl
theorem pos_firstPowerCapacity : Pos σ firstPowerCapacity :=
  ⟨⟨by simp [Pos], pos_dimSum h⟩, pos_capSq h⟩
theorem nom_firstPowerCapacity : nom σ firstPowerCapacity = firstPowerCapN a b c := by
  simp only [firstPowerCapacity, nom]; rw [nom_dimSum h, nom_capSq h]; rfl
theorem pos_firstProductWorkSlot : Pos σ firstProductWorkSlot :=
  ⟨pos_firstPowerSlot h, pos_firstPowerCapacity h⟩
theorem nom_firstProductWorkSlot : nom σ firstProductWorkSlot = firstProductWorkN a b c := by
  simp only [firstProductWorkSlot, nom]
  rw [nom_firstPowerSlot h, nom_firstPowerCapacity h]; rfl
theorem pos_firstOneSlot : Pos σ firstOneSlot :=
  ⟨pos_firstProductWorkSlot h, by simp [Pos]⟩
theorem nom_firstOneSlot : nom σ firstOneSlot = firstOneN a b c := by
  simp only [firstOneSlot, nom]; rw [nom_firstProductWorkSlot h]; rfl
theorem pos_firstFamilySlot : Pos σ firstFamilySlot :=
  ⟨pos_firstOneSlot h, by simp [Pos]⟩
theorem nom_firstFamilySlot : nom σ firstFamilySlot = firstFamilyN a b c := by
  simp only [firstFamilySlot, nom]; rw [nom_firstOneSlot h]; rfl
theorem pos_firstScratchSlot : Pos σ firstScratchSlot :=
  ⟨pos_firstFamilySlot h, pos_capGen h, pos_capFlat h⟩
theorem nom_firstScratchSlot : nom σ firstScratchSlot = firstScratchN a b c := by
  simp only [firstScratchSlot, nom]
  rw [nom_firstFamilySlot h, nom_capGen h, nom_capFlat h]; rfl
theorem pos_firstRightSlot : Pos σ firstRightSlot :=
  ⟨pos_firstScratchSlot h, by simp [Pos]⟩
theorem nom_firstRightSlot : nom σ firstRightSlot = firstRightN a b c := by
  simp only [firstRightSlot, nom]; rw [nom_firstScratchSlot h]; rfl
theorem pos_firstOutputSlot : Pos σ firstOutputSlot :=
  ⟨pos_firstRightSlot h, pos_capFlat h⟩
theorem nom_firstOutputSlot : nom σ firstOutputSlot = firstOutputN a b c := by
  simp only [firstOutputSlot, nom]; rw [nom_firstRightSlot h, nom_capFlat h]; rfl
theorem pos_firstAlgebraScratchSlot : Pos σ firstAlgebraScratchSlot :=
  ⟨pos_firstOutputSlot h, pos_capFlat h⟩
theorem nom_firstAlgebraScratchSlot :
    nom σ firstAlgebraScratchSlot = firstAlgScratchN a b c := by
  simp only [firstAlgebraScratchSlot, nom]; rw [nom_firstOutputSlot h, nom_capFlat h]; rfl

/-- Physical addresses. -/
theorem pos_physicalSlot {x : Expr} (hx : Pos σ x) : Pos σ (physicalSlot x) := by
  have := h.e_pos
  simp only [physicalSlot, Pos, h.e_eq]
  exact ⟨⟨by omega, by omega⟩, hx, by omega⟩

theorem nom_physicalSlot (x : Expr) :
    nom σ (physicalSlot x) = physN e (nom σ x) := by
  simp only [physicalSlot, nom, physN, h.e_eq]

end

end Mathproof.Problem18P36LargeLayoutEval20261004
end

-- Module 1045/1686: Mathproof.Meta.Problem18P36LargeFirstCore20261004
section
/-!
# P36 large route: the raw-first certified core with an explicit cost

From the state left by the raw-first preparation (`PostGather` together with
`FullProgramInputF`), the literal `firstCertifiedCore`
(`fullProgram ; configureFirstAlgebra ; algebraCore`) runs with the explicit
polynomial cost `firstCoreCost` and leaves exactly the P33 rank bit of the
coordinate raw-first family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Mathproof.Problem18P36LargeFirstCore20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36LargeLayoutEval20261004
open Mathproof.Problem18P36PosEval20261004

/-! ## Generic assignment-block facts -/

/-- Lookup in a sequential assignment block with distinct targets. -/
theorem applyValues_lookup (xs : List (String × Expr)) (v : Expr → Nat) (σ : Env)
    (hnd : (xs.map Prod.fst).Nodup) {x : String} {e : Expr} (hx : (x,e) ∈ xs) :
    (Mathproof.Problem18IMPAssignments20261002.applyValues xs v σ).vars x = v e := by
  induction xs generalizing σ with
  | nil => simp at hx
  | cons p xs ih =>
    rw [Mathproof.Problem18IMPAssignments20261002.applyValues_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with h | h
    · subst h
      rw [Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ hnd.1]
      simp [Env.setVar]
    · exact ih _ hnd.2 h

/-- An assignment block avoiding the field registers preserves `ValidMemory`. -/
theorem validMemory_applyValues {K : Type} [Field K] (F : FieldPresentation K) {B : Nat}
    (xs : List (String × Expr)) (v : Expr → Nat) (σ : Env) (hv : ValidMemory F B σ)
    (he : canonical.e ∉ xs.map Prod.fst) (hp : canonical.p ∉ xs.map Prod.fst)
    (hm : canonical.modBase ∉ xs.map Prod.fst) :
    ValidMemory F B (Mathproof.Problem18IMPAssignments20261002.applyValues xs v σ) := by
  have harr := Mathproof.Problem18IMPAssignments20261002.applyValues_arrs xs v σ
  have hve := Mathproof.Problem18IMPAssignments20261002.applyValues_vars xs v σ _ he
  have hvp := Mathproof.Problem18IMPAssignments20261002.applyValues_vars xs v σ _ hp
  have hvm := Mathproof.Problem18IMPAssignments20261002.applyValues_vars xs v σ _ hm
  refine {
    degree := by rw [hve]; exact hv.degree
    prime := by rw [hvp]; exact hv.prime
    arithmetic_word := hv.arithmetic_word
    inverse_word := hv.inverse_word
    memory_word := by rw [harr]; exact hv.memory_word
    scratch_word := by rw [harr]; exact hv.scratch_word
    scratch_fit := by rw [harr]; exact hv.scratch_fit
    modulus_fit := by rw [harr, hvm]; exact hv.modulus_fit
    modulus_value := ?_
    coefficients := by rw [harr]; exact hv.coefficients }
  intro i
  unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
  rw [harr, hvm]
  exact hv.modulus_value i

/-! ## The raw-first P33 ABI -/

def firstBindings : List (String × Expr) :=
  algebraBindings firstSize firstGenerators firstFamilySlot
    firstRightSlot firstOutputSlot firstAlgebraScratchSlot

theorem firstBindings_names_nodup : (firstBindings.map Prod.fst).Nodup := by decide

theorem firstBindings_avoid :
    canonical.e ∉ firstBindings.map Prod.fst ∧
    canonical.p ∉ firstBindings.map Prod.fst ∧
    canonical.modBase ∉ firstBindings.map Prod.fst := by decide

theorem firstBindings_independent :
    Mathproof.Problem18IMPAssignments20261002.Independent firstBindings := by
  simp [Mathproof.Problem18IMPAssignments20261002.Independent, firstBindings,
    algebraBindings, Problem18ClaudeIMPSlots20261001.NoVar, firstSize, firstGenerators,
    firstFamilySlot, firstRightSlot, firstOutputSlot, firstAlgebraScratchSlot,
    firstScratchSlot, firstOneSlot, firstProductWorkSlot, firstPowerSlot,
    firstPowerCapacity, firstGramSlot, transposedSlot, poweredSlot, sortedSlot,
    algebraPrefix, candidateEnd, capFlat, capGen, capSq, dimSum, tensorSlots,
    dA, dB, dC, canonical,
    Problem18IMPAlgebraProductAppend20261002.q,
    Problem18IMPAlgebraProductCall20261002.sizeReg,
    Problem18IMPAlgebraProductCall20261002.rightReg,
    Problem18IMPAlgebraProductCall20261002.outputReg,
    Problem18IMPAlgebraProductCall20261002.scratchReg,
    Problem18IMPAlgebraCandidateStep20261002.basisCount,
    Problem18IMPAlgebraCandidateStep20261002.generatorCount,
    Problem18IMPAlgebraCandidateStep20261002.generatorBase,
    Problem18P36LargeCovariantController20261003.dimA,
    Problem18P36LargeCovariantController20261003.dimB,
    Problem18P36LargeCovariantController20261003.dimC]

/-! ## Numeric layout inequalities -/

theorem candidate_le_prefix {a b c : Nat} (hb : 0 < b) (hc : 0 < c) :
    Problem18ClaudeIMPLoad20261001.inStart (b*b) ((b*b)*(c+1)) ≤ prefixN a b c := by
  have hbS : b ≤ dimSumN a b c := by unfold dimSumN; omega
  have hcS : c ≤ dimSumN a b c := by unfold dimSumN; omega
  have hS1 : 1 ≤ dimSumN a b c := by unfold dimSumN; omega
  have hN : b*b ≤ capFlatN a b c := by
    unfold capFlatN; exact Nat.mul_le_mul hbS hbS
  have hG : c ≤ capGenN a b c := by
    unfold capGenN
    calc c ≤ dimSumN a b c := hcS
      _ = dimSumN a b c * 1 := by ring
      _ ≤ dimSumN a b c * dimSumN a b c := Nat.mul_le_mul_left _ hS1
  have hN2 : (b*b)*(b*b) ≤ capFlatN a b c * capFlatN a b c := Nat.mul_le_mul hN hN
  have hN3 : (b*b)*(c+1)*(b*b) ≤ capFlatN a b c * (capGenN a b c + 1) * capFlatN a b c :=
    Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) hN
  unfold Problem18ClaudeIMPLoad20261001.inStart Problem18ClaudeIMPPivot20261001.rowStart
    prefixN candEndN
  nlinarith

theorem prefix_le_firstFamily (a b c : Nat) : prefixN a b c ≤ firstFamilyN a b c := by
  unfold firstFamilyN firstOneN firstProductWorkN firstPowerN firstGramN
    transposedN poweredN sortedN
  omega

theorem first_generators_fit {a b c : Nat} (hb : 0 < b) (hc : 0 < c) :
    c*(b*b) ≤ capGenN a b c * capFlatN a b c ∧ b*b ≤ capFlatN a b c := by
  have hbS : b ≤ dimSumN a b c := by unfold dimSumN; omega
  have hcS : c ≤ dimSumN a b c := by unfold dimSumN; omega
  have hS1 : 1 ≤ dimSumN a b c := by unfold dimSumN; omega
  have hN : b*b ≤ capFlatN a b c := by
    unfold capFlatN; exact Nat.mul_le_mul hbS hbS
  have hG : c ≤ capGenN a b c := by
    unfold capGenN
    calc c ≤ dimSumN a b c := hcS
      _ = dimSumN a b c * 1 := by ring
      _ ≤ dimSumN a b c * dimSumN a b c := Nat.mul_le_mul_left _ hS1
  exact ⟨Nat.mul_le_mul hG hN, hN⟩

/-! ## Transposed generators generate the same algebra -/

theorem adjoin_top_of_transpose {K : Type} [Field K] {n m : Nat}
    (S : Fin m → Matrix (Fin n) (Fin n) K)
    (h : Algebra.adjoin K (Set.range (fun i => (S i).transpose)) = ⊤) :
    Algebra.adjoin K (Set.range S) = ⊤ := by
  let A := Algebra.adjoin K (Set.range S)
  let T : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {x | x.transpose ∈ A}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_setOf_eq, Matrix.transpose_mul] at hx hy ⊢
        exact A.mul_mem hy hx
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_setOf_eq, Matrix.transpose_add] at hx hy ⊢
        exact A.add_mem hx hy
      algebraMap_mem' := by
        intro r
        simp only [Set.mem_setOf_eq]
        rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one]
        exact A.smul_mem A.one_mem r }
  have hle : Algebra.adjoin K (Set.range (fun i => (S i).transpose)) ≤ T := by
    apply Algebra.adjoin_le
    rintro x ⟨i, rfl⟩
    show (S i).transpose.transpose ∈ A
    rw [Matrix.transpose_transpose]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  rw [h] at hle
  rw [eq_top_iff]
  intro y _
  have hy : y.transpose ∈ T := hle Algebra.mem_top
  have hy' : y.transpose.transpose ∈ A := hy
  rwa [Matrix.transpose_transpose] at hy'

theorem adjoin_transpose_top_iff {K : Type} [Field K] {n m : Nat}
    (S : Fin m → Matrix (Fin n) (Fin n) K) :
    Algebra.adjoin K (Set.range (fun i => (S i).transpose)) = ⊤ ↔
      Algebra.adjoin K (Set.range S) = ⊤ := by
  constructor
  · exact adjoin_top_of_transpose S
  · intro h
    apply adjoin_top_of_transpose (fun i => (S i).transpose)
    simpa [Matrix.transpose_transpose] using h

/-! ## The core run -/

noncomputable def firstCoreCost {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K) (a b c : Nat) : Nat :=
  Problem18P36LargeFirstFullExecution20261004.fullProgramCost F a b c (a*b) +
    Mathproof.Problem18IMPAssignments20261002.cost firstBindings +
    Problem18IMPAlgebraDenseGeneration20261002.budget F b c

def firstProtected : List String :=
  [canonical.e, canonical.p, canonical.modBase, canonical.exp,
   Problem18P36LargeCovariantController20261003.dimA,
   Problem18P36LargeCovariantController20261003.dimB,
   Problem18P36LargeCovariantController20261003.dimC, "a", "b", "c",
   Problem18P36LargeFirstController20261003.familyBase]

theorem firstProtected_not_written :
    ∀ x ∈ firstProtected,
      x ∉ scalarWrites Problem18P36LargeFirstController20261003.fullProgram := by
  decide

theorem first_core_run {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)
    {W Sn a b c gram base work : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    {G : Matrix (Fin (a*b)) (Fin (a*b)) K} {sigma : Env}
    (hpg : PostGather F W Sn a b c u q A sigma)
    (hfam : sigma.vars Problem18P36LargeFirstController20261003.familyBase =
      physN F.e (firstFamilyN a b c))
    (hexp : sigma.vars canonical.exp < W)
    (hfull : Problem18P36LargeFirstFullExecution20261004.FullProgramInputF
      F W a b c (a*b) gram base work u q A G sigma) :
    ∃ tau, Run W firstCertifiedCore sigma tau (firstCoreCost F a b c) ∧
      tau.vars Problem18IMPAlgebraGeneration20261002.result =
        (if Problem18CoordinateAlgebra20261002.rankCheck F.p
            (Problem18CoordinateArithmetic20261002.modulusVector F)
            (Problem18CoordinateCovariants20261002.first F.p
              (Problem18CoordinateArithmetic20261002.modulusVector F) u q
              (Problem18CoordinateCovariants20261002.tensor F.e a b c
                (tensorCoordinates F A)))
          then 1 else 0) ∧
      tau.inp = sigma.inp ∧ tau.out = sigma.out := by
  obtain ⟨rho,hr,hvalid,hfamily⟩ :=
    Problem18P36LargeFirstFullExecution20261004.fullProgram_run_costF F hfull
  have hfr := run_frame hr
  have hreg : ∀ x ∈ firstProtected, rho.vars x = sigma.vars x :=
    fun x hx => hfr.1 x (firstProtected_not_written x hx)
  have hlen : (rho.arrs canonical.mem).length = (sigma.arrs canonical.mem).length :=
    hfr.2.2.1 _
  have hslen : (rho.arrs canonical.scratch).length =
      (sigma.arrs canonical.scratch).length := hfr.2.2.1 _
  have he := F.degree_pos
  have hrho_e : rho.vars canonical.e = F.e := hvalid.degree
  have hlay : LayoutRegs rho F.e a b c := {
    e_eq := hrho_e
    e_pos := he
    dimA := by rw [hreg _ (by simp [firstProtected])]; exact hpg.dims.1
    dimB := by rw [hreg _ (by simp [firstProtected])]; exact hpg.dims.2.1
    dimC := by rw [hreg _ (by simp [firstProtected])]; exact hpg.dims.2.2
    a_pos := hpg.a_pos
    b_pos := hpg.b_pos
    c_pos := hpg.c_pos
    ha_pos := by rw [hreg "a" (by simp [firstProtected])]; exact hpg.hdr_pos.1
    hb_pos := by rw [hreg "b" (by simp [firstProtected])]; exact hpg.hdr_pos.2.1
    hc_pos := by rw [hreg "c" (by simp [firstProtected])]; exact hpg.hdr_pos.2.2
    hdr_sum := by
      rw [hreg "a" (by simp [firstProtected]), hreg "b" (by simp [firstProtected]),
        hreg "c" (by simp [firstProtected])]
      exact hpg.hdr_sum
    hdr_prod := by
      rw [hreg "a" (by simp [firstProtected]), hreg "b" (by simp [firstProtected]),
        hreg "c" (by simp [firstProtected])]
      exact hpg.hdr_prod }
  have hmodr : rho.vars canonical.modBase = 0 := by
    rw [hreg _ (by simp [firstProtected])]; exact hpg.modBase
  have hexpr : rho.vars canonical.exp < W := by
    rw [hreg _ (by simp [firstProtected])]; exact hexp
  have hfamr : rho.vars Problem18P36LargeFirstController20261003.familyBase =
      physN F.e (firstFamilyN a b c) := by
    rw [hreg _ (by simp [firstProtected])]; exact hfam
  -- word bounds
  have hfit := hpg.fit
  have hsnW := hpg.sn_word
  have hendS : firstAlgScratchN a b c + 3 ≤ Sn := hfit
  have hlenW : (rho.arrs canonical.mem).length < W := hvalid.memory_word
  have hlenEq : (rho.arrs canonical.mem).length = F.e + 1 + Sn*F.e := by
    rw [hlen]; exact hpg.length
  have hgen := first_generators_fit (a := a) hpg.b_pos hpg.c_pos
  have hbS : b ≤ dimSumN a b c := by unfold dimSumN; omega
  have hcS : c ≤ dimSumN a b c := by unfold dimSumN; omega
  have hfamOut : firstFamilyN a b c ≤ firstAlgScratchN a b c := by
    unfold firstAlgScratchN firstOutputN firstRightN firstScratchN; omega
  have hcW : c + 1 < W := by
    have hc1 : c ≤ c*(b*b) := Nat.le_mul_of_pos_right c (Nat.mul_pos hpg.b_pos hpg.b_pos)
    have h1 := hgen.1
    have : c ≤ firstAlgScratchN a b c := by
      unfold firstAlgScratchN firstOutputN firstRightN firstScratchN; omega
    omega
  have hbbW : b*b < W := by
    have : b*b ≤ firstAlgScratchN a b c := by
      have := hgen.2
      unfold firstAlgScratchN; omega
    omega
  have heW : F.e + 1 < W := by
    have : F.e + 1 ≤ F.e + 1 + Sn*F.e := Nat.le_add_right _ _
    omega
  -- assignment block
  let v : Expr → Nat := nom rho
  have heval : ∀ p ∈ firstBindings, p.2.evalB W rho = some (v p.2) := by
    intro p hp
    simp only [firstBindings, algebraBindings, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply evalB_pos rho _ (by simp [Pos, hrho_e]; omega)
      simp [nom, hrho_e]; exact heW
    · apply evalB_pos rho _ (by
        simp only [Pos, firstSize, dB, hlay.dimB]; exact ⟨hpg.b_pos, hpg.b_pos⟩)
      simp only [nom, firstSize, dB, hlay.dimB]; exact hbbW
    · apply evalB_pos rho _ (by simp only [Pos, firstSize, dB, hlay.dimB]; exact hpg.b_pos)
      simp only [nom, firstSize, dB, hlay.dimB]
      have : b ≤ b*b := Nat.le_mul_of_pos_left b hpg.b_pos
      omega
    · exact evalB_lit (by omega)
    · apply evalB_pos rho _ (by simp only [Pos, firstGenerators, dC, hlay.dimC]; exact hpg.c_pos)
      simp only [nom, firstGenerators, dC, hlay.dimC]; omega
    · exact evalB_pos rho _ (pos_firstFamilySlot hlay) (by
        rw [nom_firstFamilySlot hlay]; omega)
    · exact evalB_pos rho _ (pos_firstRightSlot hlay) (by
        rw [nom_firstRightSlot hlay]
        unfold firstAlgScratchN firstOutputN at hendS; omega)
    · exact evalB_pos rho _ (pos_firstOutputSlot hlay) (by
        rw [nom_firstOutputSlot hlay]
        unfold firstAlgScratchN at hendS; omega)
    · exact evalB_pos rho _ (pos_firstAlgebraScratchSlot hlay) (by
        rw [nom_firstAlgebraScratchSlot hlay]; omega)
  let gamma := Mathproof.Problem18IMPAssignments20261002.applyValues firstBindings v rho
  have hconfigure : Run W configureFirstAlgebra rho gamma
      (Mathproof.Problem18IMPAssignments20261002.cost firstBindings) :=
    configureAlgebra_run rho firstSize firstGenerators firstFamilySlot
      firstRightSlot firstOutputSlot firstAlgebraScratchSlot v heval
      firstBindings_independent
  have hlook : ∀ {x : String} {e : Expr}, (x,e) ∈ firstBindings → gamma.vars x = v e :=
    fun hx => applyValues_lookup firstBindings v rho firstBindings_names_nodup hx
  have hWS : gamma.vars Problem18IMPAlgebraProductAppend20261002.q.WS = F.e + 1 := by
    rw [hlook (e := (.add (.var canonical.e) (.lit 1))) (by simp [firstBindings, algebraBindings])]
    simp [v, nom, hrho_e]
  have hN : gamma.vars Problem18IMPAlgebraProductAppend20261002.q.N = b*b := by
    rw [hlook (e := (.mul firstSize firstSize)) (by simp [firstBindings, algebraBindings])]
    simp [v, nom, firstSize, dB, hlay.dimB]
  have hsize : gamma.vars Problem18IMPAlgebraProductCall20261002.sizeReg = b := by
    rw [hlook (e := firstSize) (by simp [firstBindings, algebraBindings])]
    simp [v, nom, firstSize, dB, hlay.dimB]
  have hbasis : gamma.vars Problem18IMPAlgebraCandidateStep20261002.basisCount = 0 := by
    rw [hlook (e := (.lit 0)) (by simp [firstBindings, algebraBindings])]
    simp [v, nom]
  have hgens : gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorCount = c := by
    rw [hlook (e := firstGenerators) (by simp [firstBindings, algebraBindings])]
    simp [v, nom, firstGenerators, dC, hlay.dimC]
  have hgbase : gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase =
      firstFamilyN a b c := by
    rw [hlook (e := firstFamilySlot) (by simp [firstBindings, algebraBindings])]
    exact nom_firstFamilySlot hlay
  have hright : gamma.vars Problem18IMPAlgebraProductCall20261002.rightReg =
      firstRightN a b c := by
    rw [hlook (e := firstRightSlot) (by simp [firstBindings, algebraBindings])]
    exact nom_firstRightSlot hlay
  have houtput : gamma.vars Problem18IMPAlgebraProductCall20261002.outputReg =
      firstOutputN a b c := by
    rw [hlook (e := firstOutputSlot) (by simp [firstBindings, algebraBindings])]
    exact nom_firstOutputSlot hlay
  have hscratch : gamma.vars Problem18IMPAlgebraProductCall20261002.scratchReg =
      firstAlgScratchN a b c := by
    rw [hlook (e := firstAlgebraScratchSlot) (by simp [firstBindings, algebraBindings])]
    exact nom_firstAlgebraScratchSlot hlay
  have harr : gamma.arrs = rho.arrs :=
    Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have hvalidG : ValidMemory F W gamma :=
    validMemory_applyValues F firstBindings v rho hvalid
      firstBindings_avoid.1 firstBindings_avoid.2.1 firstBindings_avoid.2.2
  have hmodG : gamma.vars canonical.modBase = 0 := by
    rw [Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ _
      firstBindings_avoid.2.2]
    exact hmodr
  have hexpG : gamma.vars canonical.exp = rho.vars canonical.exp :=
    Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ (by decide)
  have hbase : Problem18ClaudeIMPSlots20261001.Base F canonical W gamma := by
    refine ⟨Problem18IMPFieldLayout20261001.canonical_valid, hvalidG.degree, hvalidG.prime, hvalidG.arithmetic_word,
      hvalidG.inverse_word, hvalidG.memory_word, hvalidG.scratch_word, ?_, ?_, ?_, ?_,
      by decide⟩
    · rw [harr, hslen]; exact hpg.scratch_len
    · rw [hmodG, harr, hlenEq]; omega
    · exact hvalidG.modulus_value
    · rw [hexpG]; exact hexpr
  have hslots : Problem18ClaudeIMPSlots20261001.Slots F canonical
      Problem18IMPAlgebraProductAppend20261002.q.WS Sn W gamma := by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hvalidG hbase (by decide)
    · rw [hWS, harr, hlenEq]
    · left; rw [hmodG, hWS]; omega
    · exact hsnW
  have halloc : AlgebraAllocation F W Sn b c gamma := {
    slots := hslots
    modulus := hmodG
    workspace := hWS
    length := by rw [harr, hlenEq]
    size := hsize
    square := hN
    basis_zero := hbasis
    generators := hgens
    generators_word := by omega
    generation_word := hcW
    candidates_before := by
      rw [hgbase]
      exact (candidate_le_prefix hpg.b_pos hpg.c_pos).trans (prefix_le_firstFamily a b c)
    generators_before := by
      rw [hgbase, hright]; unfold firstRightN firstScratchN; omega
    right_before := by
      rw [hright, houtput]; unfold firstOutputN; omega
    output_before := by
      rw [houtput, hscratch]; unfold firstAlgScratchN; omega
    fit := by rw [hscratch]; exact hendS }
  -- loaded generator family
  let S := Problem18CoordinateCovariants20261002.first F.p
    (Problem18CoordinateArithmetic20261002.modulusVector F) u q
    (Problem18CoordinateCovariants20261002.tensor F.e a b c (tensorCoordinates F A))
  have hloaded : ∀ i : Fin c,
      Problem18IMPAlgebraSlotProduct20261002.slotMatrix F
        Problem18IMPAlgebraProductAppend20261002.q.WS gamma
        (gamma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase +
          i.val*(b*b)) b =
        (Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)).transpose := by
    intro i
    ext r s
    rw [Matrix.transpose_apply]
    have hdec := congrFun (congrFun
      (Problem18CoordinateCovariants20261002.first_decode F u q
        (Problem18CoordinateCovariants20261002.tensor F.e a b c (tensorCoordinates F A)) i)
      s) r
    rw [Problem18CoordinateCovariants20261002.tensor_decode F A] at hdec
    rw [hdec, ← hfamily i s r]
    unfold Problem18IMPAlgebraSlotProduct20261002.slotMatrix
      Problem18ClaudeIMPSlots20261001.val
    congr 1
    funext z
    change (gamma.arrs canonical.mem).getD _ 0 = (rho.arrs canonical.mem).getD _ 0
    rw [harr, hWS, hgbase, hfamr]
    congr 1
    unfold physN Problem18P36LargeFirstFullExecution20261004.flatIndex
    ring
  obtain ⟨tau,hcore,_hslots,hresult,hin,hout⟩ :=
    Problem18IMPAlgebraDenseGeneration20261002.dense_generation_run
      F halloc.ready halloc.size halloc.generators halloc.generation_word
      (fun i => (Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)).transpose) hloaded
  refine ⟨tau,?_,?_,?_,?_⟩
  · have hall := hr.seq (hconfigure.seq hcore)
    simpa [firstCertifiedCore, algebraCore, firstCoreCost, firstBindings, Nat.add_assoc]
      using hall
  · have hgc : Problem18ExecutableAlgebra20261001.generationCheck
        (fun i => (Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)).transpose) =
        Problem18ExecutableAlgebra20261001.generationCheck
          (fun i => Problem18CoordinateAlgebra20261002.decodeMatrix F (S i)) := by
      apply Bool.eq_iff_iff.mpr
      rw [Problem18ExecutableAlgebra20261001.generationCheck_correct,
        Problem18ExecutableAlgebra20261001.generationCheck_correct]
      exact adjoin_transpose_top_iff _
    rw [hresult, hgc,
      Mathproof.Problem18P36LargeAlgebraController20261003.generationCheck_eq_rankCheck F S]
  · rw [hin, Mathproof.Problem18IMPAssignments20261002.applyValues_inp]
    exact hfr.2.2.2.1 (by repeat constructor)
  · rw [hout, Mathproof.Problem18IMPAssignments20261002.applyValues_out]
    exact hfr.2.2.2.2 (by repeat constructor)

end Mathproof.Problem18P36LargeFirstCore20261004
end

-- Module 1046/1686: Mathproof.Meta.Problem18P36LargePolyBound20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 large route: a tiny polynomial-envelope calculus

`PB N x K d` says `1 ≤ N` and `x ≤ K * N^d`.  The closure rules below let a
cost expression built from `+`, `*`, `^`, truncated `-`, `/`, numerals and
atoms bounded by `N` be bounded structurally; `pb_solve hN` applies them.
The resulting `K` and `d` are closed numerals, checked by `decide`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18P36LargePolyBound20261004

/-- `x` is bounded by the monomial `K * N^d`, with `N ≥ 1`. -/
def PB (N x K d : Nat) : Prop := 1 ≤ N ∧ x ≤ K * N ^ d

theorem PB.lit {N : Nat} (n : Nat) (hN : 1 ≤ N) : PB N n n 0 :=
  ⟨hN, by simp⟩

theorem PB.var {N x : Nat} (hN : 1 ≤ N) (h : x ≤ N) : PB N x 1 1 :=
  ⟨hN, by simpa using h⟩

theorem PB.raise {N x K d d' : Nat} (h : PB N x K d) (hd : d ≤ d') : PB N x K d' := by
  refine ⟨h.1, h.2.trans ?_⟩
  exact Nat.mul_le_mul_left K (Nat.pow_le_pow_right h.1 hd)

theorem PB.add {N x y K1 K2 d1 d2 : Nat} (hx : PB N x K1 d1) (hy : PB N y K2 d2) :
    PB N (x + y) (K1 + K2) (max d1 d2) := by
  have hx' := hx.raise (le_max_left d1 d2)
  have hy' := hy.raise (le_max_right d1 d2)
  refine ⟨hx.1, ?_⟩
  have := Nat.add_le_add hx'.2 hy'.2
  simpa [Nat.add_mul] using this

theorem PB.mul {N x y K1 K2 d1 d2 : Nat} (hx : PB N x K1 d1) (hy : PB N y K2 d2) :
    PB N (x * y) (K1 * K2) (d1 + d2) := by
  refine ⟨hx.1, ?_⟩
  calc x * y ≤ (K1 * N ^ d1) * (K2 * N ^ d2) := Nat.mul_le_mul hx.2 hy.2
    _ = K1 * K2 * N ^ (d1 + d2) := by rw [pow_add]; ring

theorem PB.pow {N x K d : Nat} (k : Nat) (hx : PB N x K d) :
    PB N (x ^ k) (K ^ k) (d * k) := by
  refine ⟨hx.1, ?_⟩
  calc x ^ k ≤ (K * N ^ d) ^ k := Nat.pow_le_pow_left hx.2 k
    _ = K ^ k * N ^ (d * k) := by rw [mul_pow, ← pow_mul]

theorem PB.sub {N x K d : Nat} (y : Nat) (hx : PB N x K d) : PB N (x - y) K d :=
  ⟨hx.1, (Nat.sub_le x y).trans hx.2⟩

theorem PB.div {N x K d : Nat} (y : Nat) (hx : PB N x K d) : PB N (x / y) K d :=
  ⟨hx.1, (Nat.div_le_self x y).trans hx.2⟩

/-- Final envelope comparison. -/
theorem PB.bound {N x K d C D : Nat} (hx : PB N x K d) (hK : K ≤ C) (hd : d ≤ D) :
    x ≤ C * N ^ D :=
  hx.2.trans (Nat.mul_le_mul hK (Nat.pow_le_pow_right hx.1 hd))

/-- Structural envelope search.  Atoms must be bounded by a hypothesis
`atom ≤ N` in context; every other leaf becomes a constant. -/
syntax "pb_solve " term : tactic
macro_rules
  | `(tactic| pb_solve $hN) =>
    `(tactic| repeat (first
        | with_reducible assumption
        | with_reducible apply PB.add
        | with_reducible apply PB.mul
        | with_reducible apply PB.pow
        | with_reducible apply PB.sub
        | with_reducible apply PB.div
        | (with_reducible apply PB.var $hN; with_reducible assumption)
        | with_reducible exact PB.lit _ $hN))

end Mathproof.Problem18P36LargePolyBound20261004
end

-- Module 1047/1686: Mathproof.Meta.Problem18P36LargeCostBounds20261004
section
/-!
# P36 large route: polynomial envelopes of the certified phase costs

Every bound is in one variable `N ≥ 1` dominating the presentation degree
`F.e`, the prime bit length `F.p.size`, the exponent bit length and the three
sorted tensor dimensions.  All envelopes are `10^40 * N^40`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18P36LargeCostBounds20261004

open Lax13Proofs.Imp
open Mathproof.Problem18P36LargePolyBound20261004
open Problem18AllFormatRoot20260930

/-- Uniform per-phase envelope. -/
def phaseBound (N : Nat) : Nat := 10 ^ 40 * N ^ 40

section
variable {K : Type} [Field K] [Fintype K]

theorem costPoint_eq (F : FieldPresentation K) :
    (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F).costPoint =
      1000*(F.e+1) := rfl

theorem point_cost_eq (F : FieldPresentation K)
    (op : Problem18IMPFieldAddition20261001.PointOp) (x : Nat) :
    (Problem18IMPFieldPrimitives20261001.Primitive.point op).cost F x = 1000*(F.e+1) := rfl

end

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- P33 dense generation on `n×n` matrices with `m` generators, for the two
instances used by the large lane, packaged by its unfolded formula. -/
theorem dense_budget_le (F : FieldPresentation K)
    {N n m : Nat} (hN : 1 ≤ N) (he : F.e ≤ N) (hs : F.p.size ≤ N)
    (hn : n ≤ N) (hm : m ≤ N) :
    Problem18IMPAlgebraDenseGeneration20261002.budget F n (m*m) ≤ phaseBound N ∧
    Problem18IMPAlgebraDenseGeneration20261002.budget F n m ≤ phaseBound N := by
  unfold phaseBound
  simp only [Problem18IMPAlgebraDenseGeneration20261002.budget,
    Problem18IMPAlgebraInitialization20261002.budget,
    Problem18IMPAlgebraGeneration20261002.cost,
    Problem18IMPAlgebraRound20261002.budget,
    Problem18IMPAlgebraRound20261002.candidatesCost,
    Problem18IMPAlgebraProductTable20261002.cost,
    Problem18IMPAlgebraFlatStep20261002.cost,
    Problem18IMPAlgebraProductAppend20261002.cost,
    Problem18IMPMatrixProductLoop20261001.cost,
    Problem18ClaudeIMPCopy20261001.copyCost,
    Problem18ClaudeIMPCopy20261001.copyStep,
    Problem18ClaudeIMPChosenPrefix20261002.chosenCost,
    Problem18ClaudeIMPChosenPrefix20261002.chosenStep,
    Problem18ClaudeIMPIdentitySeed20261002.seedCost,
    Problem18ClaudeIMPIdentitySeed20261002.seedStep,
    Problem18ClaudeIMPConst20261001.constCost,
    Problem18IMPConcreteEliminationBounds20261001.macroBudget,
    costPoint_eq]
  exact ⟨PB.bound (by pb_solve hN) (by decide) (by decide),
    PB.bound (by pb_solve hN) (by decide) (by decide)⟩

end

section
variable {K : Type} [Field K]

/-- Direct raw-second controller. -/
theorem second_program_cost_le (F : FieldPresentation K)
    {N a b c : Nat} (hN : 1 ≤ N) (he : F.e ≤ N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    Problem18P36LargeSecondRuntime20261004.programCost F a b c ≤ phaseBound N := by
  unfold phaseBound
  simp only [Problem18P36LargeSecondRuntime20261004.programCost,
    Problem18P36LargeSecondRuntime20261004.bodyCost,
    Problem18P36LargeSecondRuntime20261004.entryCost, point_cost_eq]
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

/-- Complete raw-first power and trace controller. -/
theorem first_full_cost_le (F : FieldPresentation K)
    {N a b c : Nat} (hN : 1 ≤ N) (he : F.e ≤ N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    Problem18P36LargeFirstFullExecution20261004.fullProgramCost F a b c (a*b) ≤
      phaseBound N := by
  unfold phaseBound
  simp only [Problem18P36LargeFirstFullExecution20261004.fullProgramCost,
    Problem18P36LargeFirstFullExecution20261004.programCost,
    Problem18P36LargeFirstFullExecution20261004.bodyCost,
    Problem18P36LargeFirstFullExecution20261004.entryCost, point_cost_eq,
    Problem18P36LargeFirstExecution20261004.powerProgramCost,
    Problem18P36LargeFirstExecution20261004.powerInitialCost,
    Problem18P36LargeFirstExecution20261004.powerStepCost,
    Problem18P36LargeFirstExecution20261004.powerCopyCost,
    Problem18P36LargeFirstLayout20261003.blockWords,
    Problem18IMPMatrixProductLoop20261001.cost]
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

/-- Runtime power map over `count` coefficients with exponent `x`. -/
theorem power_map_cost_le {N e x count : Nat} (hN : 1 ≤ N) (he : e ≤ N)
    (hx : x.size ≤ N) (hcount : count ≤ N*N*N) :
    10 + (Problem18IMPMatrixPowerMap20261001.stepCost e x + 4) * count + 6 ≤
      phaseBound N := by
  unfold phaseBound
  have hP : PB N count 1 3 := ⟨hN, by simpa [pow_succ] using hcount⟩
  simp only [Problem18IMPMatrixPowerMap20261001.stepCost]
  refine PB.bound (C := 10^40) (D := 40) (PB.add (PB.add (PB.lit 10 hN)
    (PB.mul (PB.add (PB.add (PB.mul (PB.mul (PB.lit _ hN)
      (PB.pow 2 (PB.add (PB.var hN he) (PB.lit 1 hN))))
        (PB.add (PB.var hN hx) (PB.lit 1 hN))) (PB.lit _ hN)) (PB.lit 4 hN)) hP))
    (PB.lit 6 hN)) (by decide) (by decide)

/-- Matrix product loop with square output `n×n` and inner length `k`. -/
theorem product_loop_cost_le {N e n k : Nat} (hN : 1 ≤ N) (he : e ≤ N)
    (hn : n ≤ N*N) (hk : k ≤ N) :
    18 + Problem18IMPMatrixProductLoop20261001.cost e n k n ≤ phaseBound N := by
  unfold phaseBound
  have hP : PB N n 1 2 := ⟨hN, by simpa [pow_succ] using hn⟩
  simp only [Problem18IMPMatrixProductLoop20261001.cost]
  exact PB.bound (by pb_solve hN) (by decide) (by decide)

/-- Runtime transpose of `e*(m*n)` words. -/
theorem transpose_cost_le {N e m n : Nat} (hN : 1 ≤ N) (he : e ≤ N)
    (hm : m ≤ N) (hn : n ≤ N*N) :
    1010*(e*(m*n)+1) ≤ phaseBound N := by
  unfold phaseBound
  have hP : PB N n 1 2 := ⟨hN, by simpa [pow_succ] using hn⟩
  exact PB.bound (C := 10^40) (D := 40)
    (PB.mul (PB.lit _ hN) (PB.add (PB.mul (PB.var hN he)
      (PB.mul (PB.var hN hm) hP)) (PB.lit _ hN))) (by decide) (by decide)

end

end Mathproof.Problem18P36LargeCostBounds20261004
end

-- Module 1048/1686: Mathproof.Meta.Problem18P36NativeSlots20261004
section
/-!
# P33 slot interface from valid native memory

A valid native bank of exact length `e + 1 + Sn*e`, with the modulus at word 0
and the P33 workspace register at `e + 1`, satisfies the complete P33 `Slots`
interface over all `Sn` slots.
-/

set_option autoImplicit false

namespace Mathproof.Problem18P36NativeSlots20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001

theorem slots_of_valid {K : Type} [Field K] (F : FieldPresentation K) {W Sn : Nat}
    {σ : Env} (hv : ValidMemory F W σ)
    (hlen : (σ.arrs canonical.mem).length = F.e + 1 + Sn*F.e)
    (hws : σ.vars Problem18IMPAlgebraProductAppend20261002.q.WS = F.e + 1)
    (hmod : σ.vars canonical.modBase = 0)
    (hscr : 16*(F.e+1) ≤ (σ.arrs canonical.scratch).length)
    (hexp : σ.vars canonical.exp < W) (hSn : Sn < W) :
    Slots F canonical Problem18IMPAlgebraProductAppend20261002.q.WS Sn W σ := by
  refine ⟨⟨canonical_valid, hv.degree, hv.prime, hv.arithmetic_word, hv.inverse_word,
    hv.memory_word, hv.scratch_word, hscr, ?_, ?_, hexp, ?_⟩, ?_, ?_, ?_, ?_, hSn⟩
  · rw [hmod, hlen]; have := Nat.zero_le (Sn*F.e); omega
  · intro i
    have := hv.modulus_value i
    simpa [Problem18IMPFieldMultiplication20261001.sourceCoeff, hmod] using this
  · decide
  · decide
  · rw [hws, hlen]
  · left; rw [hmod, hws]; omega
  · intro s hs i
    show (σ.arrs canonical.mem).getD (σ.vars Problem18IMPAlgebraProductAppend20261002.q.WS +
      s*F.e + i.val) 0 < F.p
    apply hv.coefficients
    rw [hws, hlen]
    have h1 : (s+1)*F.e ≤ Sn*F.e := Nat.mul_le_mul_right _ hs
    have h2 : (s+1)*F.e = s*F.e + F.e := by ring
    have := i.isLt
    omega

end Mathproof.Problem18P36NativeSlots20261004
end

-- Module 1049/1686: Mathproof.Meta.Problem18P36LargePrefix20261004
section
/-!
# P36 large route: payload load and first sorted gather

From the canonical allocation of a genuine large-route source record, the
literal loader and sorted-tensor gather establish `PostGather` (valid native
memory of exact P33 length with the sorted tensor at the sorted slot) together
with `GatherSource` (the untouched routed tensor in the external gather bank),
within the explicit cost `largePrefixCost`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18P36LargePrefix20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18P36BoundarySourceRun20261004

/-- Exact operation count of the payload loader followed by the sorted gather. -/
def largePrefixCost {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (a b c : Nat) : Nat :=
  100*(F.e+a*b*c*F.e+1) +
    (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c)) + 12 +
      210*(a*b*c*F.e+1))

theorem largePrefixCost_le {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (a b c N : Nat) (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (he : F.e ≤ N) :
    largePrefixCost F a b c ≤ 10^41 * N^40 := by
  unfold largePrefixCost
  have hg := gather_cost_le (sortOrder a b c)
  have h4 : a*b*c*F.e ≤ N^4 := by
    calc a*b*c*F.e ≤ N*N*N*N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he
      _ = N^4 := by ring
  have h1 : 1 ≤ N^4 := Nat.one_le_pow _ _ hN
  have h40 : N^4 ≤ N^40 := Nat.pow_le_pow_right hN (by norm_num)
  have hN4 : N ≤ N^4 := by
    calc N = N^1 := (Nat.pow_one N).symm
      _ ≤ N^4 := Nat.pow_le_pow_right hN (by norm_num)
  have hbig : 10000 ≤ 10^41 := by norm_num
  have : 100*(F.e+a*b*c*F.e+1) + (1000 + 12 + 210*(a*b*c*F.e+1)) ≤ 2000*N^40 := by omega
  calc _ ≤ 100*(F.e+a*b*c*F.e+1) + (1000 + 12 + 210*(a*b*c*F.e+1)) := by omega
    _ ≤ 2000*N^40 := this
    _ ≤ 10^41*N^40 := Nat.mul_le_mul_right _ (by norm_num)

theorem shape_sum (o : Order) (a b c : Nat) :
    (shape o a b c).1+(shape o a b c).2.1+(shape o a b c).2.2 = a+b+c := by
  cases o <;> simp only [shape] <;> omega

theorem sortedN_shape (o : Order) (a b c : Nat) :
    sortedN (shape o a b c).1 (shape o a b c).2.1 (shape o a b c).2.2 = sortedN a b c := by
  simp only [sortedN,prefixN,capFlatN,capGenN,dimSumN,shape_sum]

theorem layoutEndN_le (a b c N : Nat) (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    layoutEndN a b c ≤ 10^20*N^20 := by
  apply pb_close hN
  · simp only [layoutEndN,firstAlgScratchN,firstOutputN,firstRightN,firstFamilyN,
      firstScratchN,firstOneN,firstProductWorkN,firstPowerN,firstPowerCapN,firstGramN,
      transposedN,poweredN,sortedN,prefixN,candEndN,tensorN,dimSumN,capFlatN,capGenN,capSqN]
    pbound
  · decide +kernel
  · decide +kernel

section run
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem large_prefix_run (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3) :
    let words := routedSourceWords F cutoff u q A
    let n := Lax51.BinaryWordEncoding.bitSize words
    let W := 2^(sourceWordPolynomial.eval n + n + 1)
    let ext := canonicalExtent sourceWordPolynomial words
    ∃ tau, Run W (.seq loadPayloadProgram sortedTensorProgram) (afterRoutedHeader ext words)
        tau (largePrefixCost F a b c) ∧
      PostGather F W (nativeSlotCount sourceWordPolynomial words)
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
        (shape (sortOrder a b c) a b c).2.2 u q (tensorEquiv (sortOrder a b c) A) tau ∧
      GatherSource F W a b c A tau ∧ tau.inp = [] ∧ tau.out = [] := by
  intro words n W ext
  -- facts about the record, before abstraction
  obtain ⟨hlenN,hpN,hqN,hpm,hqm⟩ := bitSize_facts F cutoff u q A
  have hf := routedSourceHeader_fields F cutoff u q A ext
  dsimp only at hf
  obtain ⟨-,hfu,hfq,hfp,hfe,hfa,hfb,hfc,-,-,-,-,-⟩ := hf
  have hw4 : words.getD 4 0 = F.e := by
    simp [words,routedSourceWords,Problem18IMPSourceDispatch20261001.routeWords_source]
  have hw9 : words.getD 9 0 ≠ 2 := by
    simp [words,routedSourceWords,Problem18IMPSourceDispatch20261001.routeWords_source,hbranch]
  have hmemExt : ext canonical.mem = F.e+1+nativeSlotCount sourceWordPolynomial words*F.e := by
    have := canonicalExtent_nonboundary_mem (wordPolynomial:=sourceWordPolynomial) hw9
    rw [hw4] at this
    exact this
  have hwdef : words = routedSourceWords F cutoff u q A := rfl
  have hndef : n = Lax51.BinaryWordEncoding.bitSize words := rfl
  have hWdef : W = 2^(sourceWordPolynomial.eval n+n+1) := rfl
  have hextdef : ext = canonicalExtent sourceWordPolynomial words := rfl
  rw [← hwdef, ← hndef] at hlenN hpN hqN
  rw [← hwdef] at hfu hfq hfp hfe hfa hfb hfc
  clear_value words n W ext
  have hSnDef : nativeSlotCount sourceWordPolynomial words =
      2^(sourceWordPolynomial.eval n+n)/(F.e+1) := by
    simp only [nativeSlotCount,uniformCapacity,hw4,← hndef]
  have hcapExt : ∀ x, x ≠ canonical.mem → ext x = 2^(sourceWordPolynomial.eval n+n) := by
    intro x hx
    rw [hextdef,canonicalExtent_other hx]
    simp only [uniformCapacity,← hndef]
  set Sn := nativeSlotCount sourceWordPolynomial words with hSn
  set cap := 2^(sourceWordPolynomial.eval n+n) with hcap
  -- sizes
  have hepos := F.degree_pos
  obtain ⟨caN,cbN,ccN,ceN,-,-⟩ := Mathproof.Problem18P36RoutedAssembly20261003.cell_factor_bounds
    ha hb hc hepos
  have haN : a ≤ n := by omega
  have hbN : b ≤ n := by omega
  have hcN : c ≤ n := by omega
  have heN : F.e ≤ n := by omega
  have hX1 : 1 ≤ n+1 := by omega
  have xe : F.e ≤ n+1 := by omega
  have xa : a ≤ n+1 := by omega
  have xb : b ≤ n+1 := by omega
  have xc : c ≤ n+1 := by omega
  have fits : ∀ Q, Q ≤ 10^60*(n+1)^60 →
      Q < W ∧ Q < cap :=
    fun Q hQ => hWdef ▸ poly_fits hQ
  have hcapW : cap < W := by rw [hWdef]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hncap : n+1 < cap := (fits (n+1) (by
    calc n+1 = 1*(n+1)^1 := by ring
      _ ≤ 10^60*(n+1)^60 := Nat.mul_le_mul (by norm_num)
          (Nat.pow_le_pow_right (by omega) (by norm_num)))).2
  have hpW : F.p < W := by
    have h1 : F.p < 2^F.p.size := Nat.lt_size_self _
    have h2 : 2^F.p.size ≤ W := by rw [hWdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hqW : q < W := by
    have h1 : q < 2^q.size := Nat.lt_size_self _
    have h2 : 2^q.size ≤ W := by rw [hWdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- slot count
  have hSnMul : Sn*(F.e+1) ≤ cap := by rw [hSnDef]; exact Nat.div_mul_le_self _ _
  have hSnW : Sn < W := by
    have : Sn ≤ Sn*(F.e+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hmemLe : ext canonical.mem ≤ cap + (F.e+1) := by
    rw [hmemExt]
    have : Sn*F.e ≤ Sn*(F.e+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmemW : ext canonical.mem < W := by omega
  have hfitSn : layoutEndN a b c ≤ Sn := by
    rw [hSnDef,Nat.le_div_iff_mul_le (by omega)]
    have h1 := layoutEndN_le a b c (n+1) hX1 xa xb xc
    have h2 : layoutEndN a b c*(F.e+1) ≤ 10^20*(n+1)^20*(n+1) := Nat.mul_le_mul h1 (by omega)
    have h3 : 10^20*(n+1)^20*(n+1) ≤ 10^60*(n+1)^60 := by
      rw [mul_assoc,← pow_succ]
      exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hX1 (by norm_num))
    exact ((fits _ (h2.trans h3)).2).le
  -- payload
  obtain ⟨hpay,-,hpayIn,hpayOut⟩ := sourcePayloadProgram_run F cutoff u q A ext ha hb hc
    (W:=W) (by have := (fits (a*b*c*F.e) (by polyfit)).1; omega) hpW
    (by rw [hmemExt]; omega) hmemW
    (by rw [hcapExt _ (by decide)]; exact (fits _ (by polyfit)).2.le)
    (by rw [hcapExt _ (by decide)]; exact hcapW)
  simp only [← hwdef] at hpay hpayIn hpayOut
  set tau0 := sourcePayloadLoaded F ext words A with htau0
  have t0 : ∀ x, x ≠ Problem18IMPRoutedPayloadLoader20261002.loadIndex →
      x ≠ Problem18IMPRoutedPayloadLoader20261002.loadValue →
      x ≠ canonical.modBase → x ≠ Problem18IMPTensorGather20261002.base →
      x ≠ Problem18IMPTensorGather20261002.total →
      tau0.vars x = (afterRoutedHeader ext words).vars x :=
    fun x h1 h2 h3 h4 h5 => payload_vars F ext words A x h1 h2 h3 h4 h5
  have ta : tau0.vars "a" = a :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfa
  have tb : tau0.vars "b" = b :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfb
  have tc : tau0.vars "c" = c :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfc
  have te : tau0.vars canonical.e = F.e :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfe
  have tp : tau0.vars canonical.p = F.p :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfp
  have tu : tau0.vars "u" = u.toNat :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfu
  have tq : tau0.vars "q" = q :=
    (t0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfq
  have tmod : tau0.vars canonical.modBase = 0 := payload_modBase F ext words A
  have ttot : tau0.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e :=
    payload_total F ext words A
  -- arrays after the payload
  have hpPos : 0 < F.p := by have := F.prime.two_le; omega
  have hMemArr := payload_mem F ext words A
  have hMemoryArr := payload_memory F ext words A
  rw [← htau0] at hMemArr hMemoryArr
  rw [hcapExt _ (by decide)] at hMemoryArr
  have hScr : tau0.arrs canonical.scratch = List.replicate cap 0 := by
    rw [htau0,payload_other F ext words A _ (by decide) (by decide),hcapExt _ (by decide)]
  have hMemLen0 : (tau0.arrs canonical.mem).length = F.e+1+Sn*F.e := by
    rw [hMemArr,Problem18IMPFieldAddition20261001.writeValues_length,List.length_replicate,
      hmemExt]
  have hMemoryLen : (tau0.arrs Problem18IMPTensorGather20261002.memory).length = cap := by
    rw [hMemoryArr,Problem18IMPFieldAddition20261001.writeValues_length,List.length_replicate]
  have hModLt : ∀ v ∈ (List.finRange F.e).map (fun i => (F.modulus i).val), v < F.p := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hv
    exact (F.modulus i).isLt
  have hCoordLt : ∀ {a' b' c' : Nat} (A' : RectTensor a' b' c' K),
      ∀ v ∈ tensorCoordinates F A', v < F.p := by
    intro a' b' c' A' v hv
    simp only [tensorCoordinates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hv
    obtain ⟨k,i,j,t,rfl⟩ := hv
    exact (F.coordinate _ t).isLt
  have hMemCoef0 : ∀ j < (tau0.arrs canonical.mem).length,
      (tau0.arrs canonical.mem).getD j 0 < F.p := by
    rw [hMemArr]
    intro j hj
    rw [Problem18IMPFieldAddition20261001.writeValues_length] at hj
    exact writeValues_lt _ _ _ _ (by intro j _; simp [hpPos])
      (fun k => getD_lt_of_forall hpPos hModLt) _ _ hj
  have hMemoryCoef : ∀ j < (tau0.arrs Problem18IMPTensorGather20261002.memory).length,
      (tau0.arrs Problem18IMPTensorGather20261002.memory).getD j 0 < F.p := by
    rw [hMemoryArr]
    intro j hj
    rw [Problem18IMPFieldAddition20261001.writeValues_length] at hj
    exact writeValues_lt _ _ _ _ (by intro j _; simp [hpPos])
      (fun k => getD_lt_of_forall hpPos (hCoordLt A)) _ _ hj
  have hModVal0 : ∀ i : Fin F.e, (tau0.arrs canonical.mem).getD (0+i.val) 0 = (F.modulus i).val := by
    intro i
    rw [hMemArr,Problem18IMPFieldAddition20261001.writeValues_inside _ _ _ _ _
      (by rw [List.length_replicate,hmemExt]; omega) i.isLt]
    simp [List.getD_eq_getElem?_getD]
  have hTensorVal : ∀ x < a*b*c*F.e,
      (tau0.arrs Problem18IMPTensorGather20261002.memory).getD x 0 =
        (tensorCoordinates F A).getD x 0 := by
    intro x hx
    have := Problem18IMPFieldAddition20261001.writeValues_inside (List.replicate cap 0) 0
      (a*b*c*F.e) x (fun k => (tensorCoordinates F A).getD k 0)
      (by rw [List.length_replicate]; have := (fits (a*b*c*F.e) (by polyfit)).2; omega) hx
    rw [hMemoryArr]
    simpa using this
  -- the sorted base
  set d := physN F.e (sortedN a b c) with hd
  have hdEval : sortedBase.evalB W tau0 = some d := by
    have hpos : Mathproof.Problem18P36PosEval20261004.Pos tau0 sortedBase := by
      simp [Mathproof.Problem18P36PosEval20261004.Pos,sortedBase,physicalSlot,sortedSlot,
        algebraPrefix,candidateEnd,capFlat,capGen,dimSum,ta,tb,tc,te]
      omega
    have hnom : Mathproof.Problem18P36PosEval20261004.nom tau0 sortedBase = d := by
      simp only [Mathproof.Problem18P36PosEval20261004.nom,sortedBase,physicalSlot,sortedSlot,
        algebraPrefix,candidateEnd,capFlat,capGen,dimSum,ta,tb,tc,te,hd,physN,sortedN,prefixN,
        candEndN,capFlatN,capGenN,dimSumN,Expr.add,Expr.mul]
      try ring
    rw [← hnom]
    apply Mathproof.Problem18P36PosEval20261004.evalB_pos _ _ hpos
    rw [hnom,hd]
    exact (fits _ (by
      simp only [physN,sortedN,prefixN,candEndN,capFlatN,capGenN,dimSumN]
      polyfit)).1
  have hdEnd : d + a*b*c*F.e ≤ F.e+1+layoutEndN a b c*F.e := by
    have h1 : sortedN a b c + a*b*c ≤ layoutEndN a b c := by
      simp only [layoutEndN, firstAlgScratchN, firstOutputN, firstRightN, firstScratchN,
        firstFamilyN, firstOneN, firstProductWorkN, firstPowerN, firstGramN, transposedN,
        poweredN, tensorN]
      omega
    have h2 := Nat.mul_le_mul_right F.e h1
    rw [Nat.add_mul] at h2
    rw [hd]
    unfold physN
    omega
  have hdLen : d + a*b*c*F.e ≤ (tau0.arrs canonical.mem).length := by
    rw [hMemLen0]
    have : layoutEndN a b c*F.e ≤ Sn*F.e := Nat.mul_le_mul_right _ hfitSn
    omega
  -- the gather
  obtain ⟨hgrun,hgcells,hgmemory,hgother,hgout,hglen,hgvars,hgframe,hgi,hgo⟩ :=
    Mathproof.Problem18P36LargeGather20261004.sortedTensorProgram_run F (B:=W) tau0 A
      ta tb tc te ha hb hc (by have := (fits (a*b*c*F.e) (by polyfit)).1; omega) ttot hdEval
      hdLen (by rw [hMemLen0]; have := hmemW; rw [hmemExt] at this; exact this)
      (by rw [hMemoryLen]; exact (fits _ (by polyfit)).2.le)
      (by rw [hMemoryLen]; exact hcapW)
      (fun x hx => (hMemoryCoef x hx).trans hpW) hTensorVal
  set tau := Mathproof.Problem18P36LargeGather20261004.gatheredState (sortOrder a b c) a b c
    F.e d tau0 with htau
  have frame : ∀ x, x ∉ Mathproof.Problem18P36LargeGather20261004.gatherWrites →
      tau.vars x = tau0.vars x := hgframe
  obtain ⟨-,-,hdA,hdB,hdC⟩ :=
    Mathproof.Problem18P36LargeGather20261004.installedState_loaded (a:=a) (b:=b) (c:=c)
      (e:=F.e) (d:=d) (sortOrder a b c) tau0
  have dimsA := (hgvars _ (by decide)).trans hdA
  have dimsB := (hgvars _ (by decide)).trans hdB
  have dimsC := (hgvars _ (by decide)).trans hdC
  have xa' : tau.vars "a" = a := (frame _ (by decide)).trans ta
  have xb' : tau.vars "b" = b := (frame _ (by decide)).trans tb
  have xc' : tau.vars "c" = c := (frame _ (by decide)).trans tc
  have xe' : tau.vars canonical.e = F.e := (frame _ (by decide)).trans te
  have xp' : tau.vars canonical.p = F.p := (frame _ (by decide)).trans tp
  have xu' : tau.vars "u" = u.toNat := (frame _ (by decide)).trans tu
  have xq' : tau.vars "q" = q := (frame _ (by decide)).trans tq
  have xmod : tau.vars canonical.modBase = 0 := (frame _ (by decide)).trans tmod
  have xtot : tau.vars Problem18IMPTensorGather20261002.total = a*b*c*F.e :=
    (frame _ (by decide)).trans ttot
  have xMemLen : (tau.arrs canonical.mem).length = F.e+1+Sn*F.e := (hglen _).trans hMemLen0
  have xScr : tau.arrs canonical.scratch = List.replicate cap 0 :=
    (hgother _ (by decide)).trans hScr
  have xMem : ∀ j < (tau.arrs canonical.mem).length, (tau.arrs canonical.mem).getD j 0 < F.p := by
    intro j hj
    by_cases hin : d ≤ j ∧ j < d + a*b*c*F.e
    · obtain ⟨k,rfl⟩ : ∃ k, j = d+k := ⟨j-d,by omega⟩
      rw [hgcells k (by omega)]
      exact getD_lt_of_forall hpPos (hCoordLt _)
    · rw [hgout j (by omega)]
      exact hMemCoef0 j (by rw [← hglen]; exact hj)
  have hprod := shape_prod (sortOrder a b c) a b c
  have hsum := shape_sum (sortOrder a b c) a b c
  refine ⟨tau,?_,?_,?_,?_,?_⟩
  · simpa [largePrefixCost] using hpay.seq hgrun
  · exact {
      valid := {
        degree := xe'
        prime := xp'
        arithmetic_word := by
          have := hWdef ▸ prime_power_fits (p:=F.p) (e:=F.e) (N:=n) (by omega) heN
          have h2 : (F.p+1)^2 ≤ (F.p+1)^(F.e+1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        inverse_word := hWdef ▸ prime_power_fits (p:=F.p) (e:=F.e) (N:=n) (by omega) heN
        memory_word := by rw [xMemLen]; rw [hmemExt] at hmemW; exact hmemW
        scratch_word := by rw [xScr,List.length_replicate]; exact hcapW
        scratch_fit := by rw [xScr,List.length_replicate]; exact (fits _ (by polyfit)).2.le
        modulus_fit := by rw [xmod,xMemLen]; omega
        modulus_value := by
          intro i
          simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff]
          rw [xmod,hgout _ (Or.inl (by rw [hd]; unfold physN; have := i.isLt; omega))]
          exact hModVal0 i
        coefficients := xMem }
      length := xMemLen
      a_pos := (shape_pos (sortOrder a b c) ha hb hc).1
      b_pos := (shape_pos (sortOrder a b c) ha hb hc).2.1
      c_pos := (shape_pos (sortOrder a b c) ha hb hc).2.2
      fit := by
        have : layoutEndN (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1
            (shape (sortOrder a b c) a b c).2.2 = layoutEndN a b c := by
          simp only [layoutEndN,firstAlgScratchN,firstOutputN,firstRightN,firstFamilyN,
            firstScratchN,firstOneN,firstProductWorkN,firstPowerN,firstPowerCapN,firstGramN,
            transposedN,poweredN,sortedN_shape,tensorN,capFlatN,capGenN,capSqN,dimSumN,shape_sum]
          rw [← hprod]
        rw [this]; exact hfitSn
      scratch_len := by rw [xScr,List.length_replicate]; exact (fits _ (by polyfit)).2.le
      sn_word := hSnW
      q_word := hqW
      dims := ⟨dimsA,dimsB,dimsC⟩
      hdr_pos := by rw [xa',xb',xc']; exact ⟨ha,hb,hc⟩
      hdr_prod := by rw [xa',xb',xc',hprod]
      hdr_sum := by rw [xa',xb',xc',hsum]
      u_reg := xu'
      q_reg := xq'
      modBase := xmod
      sorted := by
        intro j hj
        rw [sortedN_shape,← hd]
        exact hgcells j (by rw [← hprod]; exact hj) }
  · exact {
      hdr_a := xa'
      hdr_b := xb'
      hdr_c := xc'
      e_reg := xe'
      total := xtot
      fit := by rw [hgmemory,hMemoryLen]; exact (fits _ (by polyfit)).2.le
      word := by rw [hgmemory,hMemoryLen]; exact hcapW
      values := by
        rw [hgmemory]
        intro x hx
        exact (hMemoryCoef x hx).trans hpW
      coords := by rw [hgmemory]; exact hTensorVal }
  · rw [hgi]; exact hpayIn
  · rw [hgo]; exact hpayOut

end run

/-! ## A sorted gather from any valid native state -/

section regather
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem layoutEndN_congr {a b c a' b' c' : Nat} (hs : a+b+c = a'+b'+c')
    (hp : a*b*c = a'*b'*c') : layoutEndN a b c = layoutEndN a' b' c' := by
  simp only [layoutEndN,firstAlgScratchN,firstOutputN,firstRightN,firstFamilyN,
    firstScratchN,firstOneN,firstProductWorkN,firstPowerN,firstPowerCapN,firstGramN,
    transposedN,poweredN,sortedN,prefixN,tensorN,capFlatN,capGenN,capSqN,dimSumN,hs,hp]

theorem sortedN_congr {a b c a' b' c' : Nat} (hs : a+b+c = a'+b'+c') :
    sortedN a b c = sortedN a' b' c' := by
  simp only [sortedN,prefixN,capFlatN,capGenN,dimSumN,hs]

/-- Replace the sorted tensor of a `PostGather` by one with the same coordinates. -/
theorem PostGather.of_coords {F : FieldPresentation K} {W Sn a b c : Nat} {u : Bool} {q : Nat}
    {A A' : RectTensor a b c K} {sigma : Env}
    (h : PostGather F W Sn a b c u q A' sigma)
    (hA : tensorCoordinates F A = tensorCoordinates F A') :
    PostGather F W Sn a b c u q A sigma :=
  { h with sorted := by rw [hA]; exact h.sorted }

theorem savedSecond_not_gather :
    savedSecond ∉ Mathproof.Problem18P36LargeGather20261004.gatherWrites := by decide

/-- The literal sorted-tensor gather from any valid native state holding the
routed source tensor in the external gather bank. -/
theorem gather_post (F : FieldPresentation K) {W Sn a0 b0 c0 : Nat} {u : Bool} {q : Nat}
    {A0 : RectTensor a0 b0 c0 K} {sigma : Env}
    (ha : 0 < a0) (hb : 0 < b0) (hc : 0 < c0)
    (hv : ValidMemory F W sigma)
    (hlen : (sigma.arrs canonical.mem).length = F.e+1+Sn*F.e)
    (hscr : 16*(F.e+1) ≤ (sigma.arrs canonical.scratch).length)
    (hSnW : Sn < W) (hqW : q < W) (hfit : layoutEndN a0 b0 c0 ≤ Sn)
    (hu : sigma.vars "u" = u.toNat) (hq : sigma.vars "q" = q)
    (hmod : sigma.vars canonical.modBase = 0)
    (hsrc : GatherSource F W a0 b0 c0 A0 sigma) :
    ∃ tau, Run W sortedTensorProgram sigma tau
        (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a0 b0 c0)) +
          12 + 210*(a0*b0*c0*F.e+1)) ∧
      PostGather F W Sn (shape (sortOrder a0 b0 c0) a0 b0 c0).1
        (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1 (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2
        u q (tensorEquiv (sortOrder a0 b0 c0) A0) tau ∧
      GatherSource F W a0 b0 c0 A0 tau ∧
      tau.vars savedSecond = sigma.vars savedSecond ∧
      tau.inp = sigma.inp ∧ tau.out = sigma.out := by
  have hepos := F.degree_pos
  have hpPos : 0 < F.p := by have := F.prime.two_le; omega
  have hCoordLt : ∀ {a' b' c' : Nat} (A' : RectTensor a' b' c' K),
      ∀ v ∈ tensorCoordinates F A', v < F.p := by
    intro a' b' c' A' v hv
    simp only [tensorCoordinates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hv
    obtain ⟨k,i,j,t,rfl⟩ := hv
    exact (F.coordinate _ t).isLt
  have hNW : a0*b0*c0*F.e < W := lt_of_le_of_lt hsrc.fit hsrc.word
  have hmemW := hv.memory_word
  set d := physN F.e (sortedN a0 b0 c0) with hd
  have hdEnd : d + a0*b0*c0*F.e ≤ F.e+1+layoutEndN a0 b0 c0*F.e := by
    have h1 : sortedN a0 b0 c0 + a0*b0*c0 ≤ layoutEndN a0 b0 c0 := by
      simp only [layoutEndN, firstAlgScratchN, firstOutputN, firstRightN, firstScratchN,
        firstFamilyN, firstOneN, firstProductWorkN, firstPowerN, firstGramN, transposedN,
        poweredN, tensorN]
      omega
    have h2 := Nat.mul_le_mul_right F.e h1
    rw [Nat.add_mul] at h2
    rw [hd]
    unfold physN
    omega
  have hdLen : d + a0*b0*c0*F.e ≤ (sigma.arrs canonical.mem).length := by
    rw [hlen]
    have : layoutEndN a0 b0 c0*F.e ≤ Sn*F.e := Nat.mul_le_mul_right _ hfit
    omega
  have hdEval : sortedBase.evalB W sigma = some d := by
    have hpos : Mathproof.Problem18P36PosEval20261004.Pos sigma sortedBase := by
      simp [Mathproof.Problem18P36PosEval20261004.Pos,sortedBase,physicalSlot,sortedSlot,
        algebraPrefix,candidateEnd,capFlat,capGen,dimSum,hsrc.hdr_a,hsrc.hdr_b,hsrc.hdr_c,
        hsrc.e_reg]
      omega
    have hnom : Mathproof.Problem18P36PosEval20261004.nom sigma sortedBase = d := by
      simp only [Mathproof.Problem18P36PosEval20261004.nom,sortedBase,physicalSlot,sortedSlot,
        algebraPrefix,candidateEnd,capFlat,capGen,dimSum,hsrc.hdr_a,hsrc.hdr_b,hsrc.hdr_c,
        hsrc.e_reg,hd,physN,sortedN,prefixN,candEndN,capFlatN,capGenN,dimSumN,Expr.add,Expr.mul]
      try ring
    rw [← hnom]
    apply Mathproof.Problem18P36PosEval20261004.evalB_pos _ _ hpos
    rw [hnom]
    omega
  obtain ⟨hgrun,hgcells,hgmemory,hgother,hgout,hglen,hgvars,hgframe,hgi,hgo⟩ :=
    Mathproof.Problem18P36LargeGather20261004.sortedTensorProgram_run F (B:=W) sigma A0
      hsrc.hdr_a hsrc.hdr_b hsrc.hdr_c hsrc.e_reg ha hb hc hNW hsrc.total hdEval
      hdLen hmemW hsrc.fit hsrc.word hsrc.values hsrc.coords
  set tau := Mathproof.Problem18P36LargeGather20261004.gatheredState (sortOrder a0 b0 c0) a0 b0 c0
    F.e d sigma with htau
  have frame : ∀ x, x ∉ Mathproof.Problem18P36LargeGather20261004.gatherWrites →
      tau.vars x = sigma.vars x := hgframe
  obtain ⟨-,-,hdA,hdB,hdC⟩ :=
    Mathproof.Problem18P36LargeGather20261004.installedState_loaded (a:=a0) (b:=b0) (c:=c0)
      (e:=F.e) (d:=d) (sortOrder a0 b0 c0) sigma
  have xa' : tau.vars "a" = a0 := (frame _ (by decide)).trans hsrc.hdr_a
  have xb' : tau.vars "b" = b0 := (frame _ (by decide)).trans hsrc.hdr_b
  have xc' : tau.vars "c" = c0 := (frame _ (by decide)).trans hsrc.hdr_c
  have xe' : tau.vars canonical.e = F.e := (frame _ (by decide)).trans hsrc.e_reg
  have xp' : tau.vars canonical.p = F.p := (frame _ (by decide)).trans hv.prime
  have xmod : tau.vars canonical.modBase = 0 := (frame _ (by decide)).trans hmod
  have xMemLen : (tau.arrs canonical.mem).length = F.e+1+Sn*F.e := (hglen _).trans hlen
  have xScr : tau.arrs canonical.scratch = sigma.arrs canonical.scratch := hgother _ (by decide)
  have xMem : ∀ j < (tau.arrs canonical.mem).length,
      (tau.arrs canonical.mem).getD j 0 < F.p := by
    intro j hj
    by_cases hin : d ≤ j ∧ j < d + a0*b0*c0*F.e
    · obtain ⟨k,rfl⟩ : ∃ k, j = d+k := ⟨j-d,by omega⟩
      rw [hgcells k (by omega)]
      exact getD_lt_of_forall hpPos (hCoordLt _)
    · rw [hgout j (by omega)]
      exact hv.coefficients j (by rw [← hglen]; exact hj)
  have hprod := shape_prod (sortOrder a0 b0 c0) a0 b0 c0
  have hsum := shape_sum (sortOrder a0 b0 c0) a0 b0 c0
  refine ⟨tau,hgrun,?_,?_,(frame _ savedSecond_not_gather),hgi,hgo⟩
  · exact {
      valid := {
        degree := xe'
        prime := xp'
        arithmetic_word := hv.arithmetic_word
        inverse_word := hv.inverse_word
        memory_word := by rw [xMemLen,← hlen]; exact hmemW
        scratch_word := by rw [xScr]; exact hv.scratch_word
        scratch_fit := by rw [xScr]; exact hv.scratch_fit
        modulus_fit := by rw [xmod,xMemLen]; omega
        modulus_value := by
          intro i
          simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff]
          rw [xmod,hgout _ (Or.inl (by rw [hd]; unfold physN; have := i.isLt; omega))]
          have := hv.modulus_value i
          simpa only [Problem18IMPFieldMultiplication20261001.sourceCoeff,hmod] using this
        coefficients := xMem }
      length := xMemLen
      a_pos := (shape_pos (sortOrder a0 b0 c0) ha hb hc).1
      b_pos := (shape_pos (sortOrder a0 b0 c0) ha hb hc).2.1
      c_pos := (shape_pos (sortOrder a0 b0 c0) ha hb hc).2.2
      fit := by rw [layoutEndN_congr hsum hprod]; exact hfit
      scratch_len := by rw [xScr]; exact hscr
      sn_word := hSnW
      q_word := hqW
      dims := ⟨(hgvars _ (by decide)).trans hdA,(hgvars _ (by decide)).trans hdB,
        (hgvars _ (by decide)).trans hdC⟩
      hdr_pos := by rw [xa',xb',xc']; exact ⟨ha,hb,hc⟩
      hdr_prod := by rw [xa',xb',xc',hprod]
      hdr_sum := by rw [xa',xb',xc',hsum]
      u_reg := (frame _ (by decide)).trans hu
      q_reg := (frame _ (by decide)).trans hq
      modBase := xmod
      sorted := by
        intro j hj
        rw [sortedN_congr hsum,← hd]
        exact hgcells j (by rw [← hprod]; exact hj) }
  · exact {
      hdr_a := xa'
      hdr_b := xb'
      hdr_c := xc'
      e_reg := xe'
      total := (frame _ (by decide)).trans hsrc.total
      fit := by rw [hgmemory]; exact hsrc.fit
      word := by rw [hgmemory]; exact hsrc.word
      values := by rw [hgmemory]; exact hsrc.values
      coords := by rw [hgmemory]; exact hsrc.coords }

/-! ## Frames of the second covariant lane -/

def laneProtected : List String :=
  ["a","b","c","u","q",canonical.e,canonical.modBase,Problem18IMPTensorGather20261002.total]

theorem laneProtected_not_written :
    ∀ x ∈ laneProtected, x ∉ scalarWrites
      (.seq secondCovariantLane
        (.assign savedSecond (.var Problem18IMPAlgebraGeneration20261002.result))) := by
  decide

theorem lane_memory_not_written :
    Problem18IMPTensorGather20261002.memory ∉ arrayWrites
      (.seq secondCovariantLane
        (.assign savedSecond (.var Problem18IMPAlgebraGeneration20261002.result))) := by
  decide

theorem family_e_not_written : canonical.e ∉ scalarWrites secondFamilyProgram := by decide

theorem ws_not_written_core :
    Problem18IMPAlgebraProductAppend20261002.q.WS ∉ scalarWrites algebraCore := by decide

theorem ws_not_written_tail :
    Problem18IMPAlgebraProductAppend20261002.q.WS ∉ scalarWrites
      (Mathproof.Problem18IMPAssignments20261002.program
        (algebraBindings secondSize secondGenerators secondFamilySlot
          secondRightSlot secondOutputSlot secondScratchSlot).tail) := by decide

/-- The second lane leaves the P33 workspace register at `e+1`. -/
theorem lane_ws {W t : Nat} {sigma0 sigma1 : Env}
    (hrun : Run W (.seq secondCovariantLane
      (.assign savedSecond (.var Problem18IMPAlgebraGeneration20261002.result))) sigma0 sigma1 t) :
    sigma1.vars Problem18IMPAlgebraProductAppend20261002.q.WS = sigma0.vars canonical.e + 1 := by
  obtain ⟨k,-,hb⟩ := hrun
  cases hb with
  | seq hlane hsave =>
    unfold secondCovariantLane at hlane
    cases hlane with
    | seq hfam hrest =>
      cases hrest with
      | seq hcfg hcore =>
        unfold configureSecondAlgebra configureAlgebra at hcfg
        simp only [algebraBindings,seqAssignments,Mathproof.Problem18IMPAssignments20261002.program]
          at hcfg
        cases hcfg with
        | seq hasg htail =>
          cases hasg with
          | assign hev =>
            have he : (Expr.add (.var canonical.e) (.lit 1)).evalB W _ = some _ := hev
            rw [Expr.add_def,evalB_bin_iff] at he
            obtain ⟨m,n,hm,hn,hv,-⟩ := he
            rw [evalB_var_iff] at hm
            rw [evalB_lit_iff] at hn
            have hfamE := (run_frame (Run.of_bigStepB hfam)).1 canonical.e family_e_not_written
            have htailW := (run_frame (Run.of_bigStepB htail)).1 _ (by
              simpa [algebraBindings,Mathproof.Problem18IMPAssignments20261002.program] using
                ws_not_written_tail)
            have hcoreW := (run_frame (Run.of_bigStepB hcore)).1 _ ws_not_written_core
            have hsaveW := (run_frame (Run.of_bigStepB hsave)).1
              Problem18IMPAlgebraProductAppend20261002.q.WS (by decide)
            rw [hsaveW,hcoreW,htailW,vars_setVar,if_pos rfl,hv,hm.1,hn.1,hfamE]
            rfl

/-- Cost of the native gap reset and the second sorted gather. -/
def regatherCost {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (a b c : Nat) : Nat :=
  3 + (1000 + 12 + 210*(a*b*c*F.e+1))

theorem regatherCost_le (F : FieldPresentation K)
    (a b c N : Nat) (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (he : F.e ≤ N) :
    regatherCost F a b c ≤ 10^41 * N^40 := by
  unfold regatherCost
  have h4 : a*b*c*F.e ≤ N^4 := by
    calc a*b*c*F.e ≤ N*N*N*N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he
      _ = N^4 := by ring
  have h1 : 1 ≤ N^4 := Nat.one_le_pow _ _ hN
  have h40 : N^4 ≤ N^40 := Nat.pow_le_pow_right hN (by norm_num)
  have : 3 + (1000 + 12 + 210*(a*b*c*F.e+1)) ≤ 2000*N^40 := by omega
  exact this.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem regather_run (F : FieldPresentation K) {W Sn a b c a0 b0 c0 t : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {A0 : RectTensor a0 b0 c0 K} {sigma0 sigma1 : Env}
    (hpg : PostGather F W Sn a b c u q A sigma0) (hsrc : GatherSource F W a0 b0 c0 A0 sigma0)
    (hs1 : (shape (sortOrder a0 b0 c0) a0 b0 c0).1 = a)
    (hs2 : (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1 = b)
    (hs3 : (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2 = c)
    (hA : tensorCoordinates F A =
      tensorCoordinates F (tensorEquiv (sortOrder a0 b0 c0) A0))
    (hrun : Run W (.seq secondCovariantLane
      (.assign savedSecond (.var Problem18IMPAlgebraGeneration20261002.result))) sigma0 sigma1 t)
    (hslots : Problem18ClaudeIMPSlots20261001.Slots F canonical
      Problem18IMPAlgebraProductAppend20261002.q.WS Sn W sigma1) :
    ∃ tau, Run W (.seq Problem18P36LargeNativeReset20261004.gapClear sortedTensorProgram)
        sigma1 tau (regatherCost F a b c) ∧
      PostGather F W Sn a b c u q A tau ∧ GatherSource F W a0 b0 c0 A0 tau ∧
      tau.vars savedSecond = sigma1.vars savedSecond ∧ tau.inp = sigma1.inp ∧
      tau.out = sigma1.out := by
  have hf := run_frame hrun
  have keep : ∀ x ∈ laneProtected, sigma1.vars x = sigma0.vars x :=
    fun x hx => hf.1 x (laneProtected_not_written x hx)
  have hmemory : sigma1.arrs Problem18IMPTensorGather20261002.memory =
      sigma0.arrs Problem18IMPTensorGather20261002.memory :=
    hf.2.1 _ lane_memory_not_written
  have hws : sigma1.vars Problem18IMPAlgebraProductAppend20261002.q.WS = F.e+1 := by
    rw [lane_ws hrun,hpg.valid.degree]
  have hmod1 : sigma1.vars canonical.modBase = 0 :=
    (keep _ (by decide)).trans hpg.modBase
  have hlen1 : (sigma1.arrs canonical.mem).length = F.e+1+Sn*F.e :=
    (hf.2.2.1 _).trans hpg.length
  obtain ⟨sigma2,hreset,hvalid2,-,-,hvars2,hi2,ho2⟩ :=
    Problem18IMPSlotsMemory20261001.reset_run F hslots hmod1 hws hlen1
  have hreset' : Run W Problem18P36LargeNativeReset20261004.gapClear sigma1 sigma2 3 := hreset
  have hf2 := run_frame hreset'
  have harr2 : ∀ x, x ≠ canonical.mem → sigma2.arrs x = sigma1.arrs x :=
    fun x hx => hf2.2.1 x (by simpa [Problem18P36LargeNativeReset20261004.gapClear,arrayWrites] using hx)
  have k2 : ∀ x ∈ laneProtected, sigma2.vars x = sigma0.vars x :=
    fun x hx => (hvars2 x).trans (keep x hx)
  have hsrc2 : GatherSource F W a0 b0 c0 A0 sigma2 := {
    hdr_a := (k2 _ (by decide)).trans hsrc.hdr_a
    hdr_b := (k2 _ (by decide)).trans hsrc.hdr_b
    hdr_c := (k2 _ (by decide)).trans hsrc.hdr_c
    e_reg := (k2 _ (by decide)).trans hsrc.e_reg
    total := (k2 _ (by decide)).trans hsrc.total
    fit := by rw [harr2 _ (by decide),hmemory]; exact hsrc.fit
    word := by rw [harr2 _ (by decide),hmemory]; exact hsrc.word
    values := by rw [harr2 _ (by decide),hmemory]; exact hsrc.values
    coords := by rw [harr2 _ (by decide),hmemory]; exact hsrc.coords }
  have hsum0 : a0+b0+c0 = a+b+c := by
    rw [← hsrc.hdr_a,← hsrc.hdr_b,← hsrc.hdr_c]; exact hpg.hdr_sum
  have hprod0 : a0*b0*c0 = a*b*c := by
    rw [← hsrc.hdr_a,← hsrc.hdr_b,← hsrc.hdr_c]; exact hpg.hdr_prod
  obtain ⟨tau,hgrun,hpost,hsrcT,hsaved,hiT,hoT⟩ := gather_post F (W:=W) (Sn:=Sn) (u:=u) (q:=q)
    (A0:=A0) (sigma:=sigma2)
    (by have := hprod0 ▸ Nat.mul_pos (Nat.mul_pos hpg.a_pos hpg.b_pos) hpg.c_pos
        exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right this))
    (by have := hprod0 ▸ Nat.mul_pos (Nat.mul_pos hpg.a_pos hpg.b_pos) hpg.c_pos
        exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right this))
    (by have := hprod0 ▸ Nat.mul_pos (Nat.mul_pos hpg.a_pos hpg.b_pos) hpg.c_pos
        exact Nat.pos_of_mul_pos_left this)
    hvalid2 ((hf2.2.2.1 _).trans hlen1)
    (by rw [hf2.2.2.1,hf.2.2.1]; exact hpg.scratch_len)
    hpg.sn_word hpg.q_word (by rw [layoutEndN_congr hsum0 hprod0]; exact hpg.fit)
    ((k2 _ (by decide)).trans hpg.u_reg) ((k2 _ (by decide)).trans hpg.q_reg)
    ((k2 _ (by decide)).trans hpg.modBase) hsrc2
  refine ⟨tau,?_,?_,hsrcT,?_,?_,?_⟩
  · refine (hreset'.seq hgrun).mono ?_
    unfold regatherCost
    have := gather_cost_le (sortOrder a0 b0 c0)
    rw [hprod0]
    omega
  · subst hs1 hs2 hs3
    exact PostGather.of_coords hpost hA
  · rw [hsaved,hvars2]
  · rw [hiT,hi2]
  · rw [hoT,ho2]

end regather

end Mathproof.Problem18P36LargePrefix20261004
end

