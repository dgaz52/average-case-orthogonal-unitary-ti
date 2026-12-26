/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1640

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1656/1686: Mathproof.Meta.Problem18PairBoundaryPrefixFacts20261004
section
/-!
# Pair boundary prefix: facts for the assembly

* `tensor_value`, `tensor_len`: tensorBank after the prefix (re-exported from `PrefixOut`).
* Array frame: `prefixProgram` writes neither `modeMem` nor `spanMem`, so their
  contents are unchanged by any prefix run.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryPrefixFacts20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001
open Problem18TensorSorting20261001
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18PairBoundaryModeC2Base20261004 (modeMem spanMem)
open Mathproof.Problem18P36BoundaryRoutedController20261003
  (boundaryWidth boundaryHeight tensorBank)

theorem prefix_writes_not_modeMem : modeMem ∉ arrayWrites prefixProgram := by decide

theorem prefix_not_modeMem : Mathproof.Problem18PairBoundaryModeC2Base20261004.modeMem ∉
    Problem18IMPFieldLayout20261001.arrayWrites
      Mathproof.Problem18PairBoundaryPrefixFull20261004.prefixProgram :=
  prefix_writes_not_modeMem

variable {K : Type} [Field K] [DecidableEq K]

theorem tensor_value (F : FieldPresentation K) {B a b c : Nat} {u : Bool} {q : Nat}
    {A T : RectTensor a b c K} {σ τ : Env} {hfirst : (shape (sortOrder a b c) a b c).1 = 1}
    (hpo : PrefixOut F B a b c u q A T σ τ hfirst) :
    ∀ x < a*b*c*F.e, (τ.arrs tensorBank).getD x 0 = (tensorCoordinates F T).getD x 0 :=
  hpo.tensor_value

theorem tensor_len (F : FieldPresentation K) {B a b c : Nat} {u : Bool} {q : Nat}
    {A T : RectTensor a b c K} {σ τ : Env} {hfirst : (shape (sortOrder a b c) a b c).1 = 1}
    (hpo : PrefixOut F B a b c u q A T σ τ hfirst) :
    (τ.arrs tensorBank).length = (σ.arrs tensorBank).length :=
  hpo.tensor_len

end Mathproof.Problem18PairBoundaryPrefixFacts20261004
end

-- Module 1657/1686: Mathproof.Meta.Problem18PairBoundaryAsmMain20261004
section
/-!
# Boundary pair assembly: the whole program, odd tail as a parameter

`programWith odd` = setup ; PAIR-BOUNDARY prefix ; three-way dispatch on
`u` and `p`. `run_with` proves the P37 contract for every accepted route-2
query, given `OddHyp odd oc` (the odd tail's run at a prefix state).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryAsmMain20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax51.BinaryWordEncoding
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18TensorSorting20261001 Problem18TensorGatherRefinement20261002
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36BoundarySourceRun20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18PairBoundaryModeUnitary20261004
open Mathproof.Problem18PairBoundarySemantics20261004
open Mathproof.Problem18PairBoundaryAsmSemantic20261004
open Mathproof.Problem18PairBoundaryAsmSetup20261004
open Mathproof.Problem18PairBoundaryAsmSetupRun20261004
open Mathproof.Problem18PairBoundaryAsmLegs20261004
open Mathproof.Problem18PairBoundaryAsmLegTwo20261004
open Mathproof.Problem18PairBoundaryAsmLegOdd20261004
open Mathproof.Problem18PairBoundaryModeC2Base20261004 (modeMem spanMem charTwoMemLen charTwoSpanLen)
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth boundaryHeight tensorBank)
open Mathproof.Problem18RAMUniformRootRuntime20261001
open Mathproof.Problem18P37DispatchBridge20261004 Mathproof.Problem18P37BranchSlots20261004

noncomputable section

def oddFlagName : String := "P18.pairBoundary.odd.flag"

theorem oddFlag_fresh : oddFlagName ∉ unitaryRegs := by decide

def dispatch (odd : Com) : Com :=
  .ite (.eq (.var "u") (.lit 1)) uLeg
    (.ite (.eq (.var canonical.p) (.lit 2)) twoLeg (oddLeg odd oddFlagName))

def programWith (odd : Com) : Com := .seq setupProgram (.seq prefixProgram (dispatch odd))

/-- The canonical word size of the routed boundary branch. -/
def wordOf (N : Nat) : Nat := 2^(sourceWordPolynomial.eval N + N + 1)

/-- The odd tail, as consumed by the assembly. -/
def OddHyp (odd : Com) (oc : Nat → Nat) : Prop :=
  ∀ {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
    {N a b c q : Nat} {A T : RectTensor a b c K} {σ τ : Env}
    (hpi : PairInput F (wordOf N) a b c false q A T σ)
    (_hpo : PrefixOut F (wordOf N) a b c false q A T σ τ hpi.src.first),
    F.e ≤ N → a ≤ N → b ≤ N → c ≤ N → F.p.size + 1 ≤ N → q.size + 1 ≤ N → F.p ≠ 2 →
    Problem18BoundaryRawChecks20261001.firstCheck false q (sorted A hpi.src.first) = true →
    ∃ τ1 t, Run (wordOf N) odd τ τ1 t ∧ t ≤ oc N ∧
      (τ1.vars oddFlagName = 0 ∨ τ1.vars oddFlagName = 1) ∧
      (τ1.vars oddFlagName = 1 ↔ rankAll q (stageGram false q A hpi.src.first)
        (stageGram false q T hpi.src.first) = true) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ1.arrs a = τ.arrs a) ∧
      (∀ x ∈ stageProtected ++ [Problem18P36BoundaryDecision20261002.resultReg, modeResult],
        τ1.vars x = τ.vars x) ∧
      τ1.inp = τ.inp ∧ τ1.out = τ.out

theorem answerWords_bit (r : Bool) :
    Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some r) = [if r then 1 else 0] := by
  cases r <;> rfl

/-- `(12 S^3 + 6)^120` fits the routed word. -/
theorem c2_fits {S N : Nat} (hS : S ≤ 3*N+4) :
    (12*S^3 + 6)^120 < wordOf N := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  have h3 : S^3 ≤ 2^(3*S) := by
    rw [Nat.pow_mul']; exact Nat.pow_le_pow_left h1.le 3
  have hm : 12*S^3 + 6 ≤ 2^(3*S+5) := by
    have : 2^(3*S+5) = 32 * 2^(3*S) := by rw [Nat.pow_add]; ring
    have hp := Nat.one_le_two_pow (n := 3*S)
    omega
  have hm' : (12*S^3 + 6)^120 ≤ 2^(120*(3*S+5)) := by
    rw [Nat.pow_mul']; exact Nat.pow_le_pow_left hm 120
  have hN : 120*(3*S+5) < sourceWordPolynomial.eval N + N + 1 := by
    rw [sourceWordPolynomial_eval]
    have : N+1 ≤ (N+1)^10 := Nat.le_self_pow (by norm_num) _
    omega
  exact lt_of_le_of_lt hm' (Nat.pow_lt_pow_right (by norm_num) hN)

theorem unitaryConst_le : Mathproof.Problem18PairBoundaryModeCost20261004.unitaryConst ≤ 1000000 := by
  decide +kernel

/-- The polynomial part of the running time on a query of bit size `N`. -/
def baseTime (N : Nat) : Nat :=
  10^62*(N+1)^60 + 781250000000000*(6*(N+1))^21 + 1003000*(6*(N+1))^7 + 400*(N+1) + 3000

theorem run_with (odd : Com) (oc : Nat → Nat) (hodd : OddHyp odd oc) (B : Nat) (x : Query)
    (hbr : Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 2)
    (hacc : accepted B x = true) :
    ∃ (ext : String → Nat) (σ : Env) (t : Nat),
      Run (wordOf (bitSize (words x))) (programWith odd)
        (initEnv ext ((words x).length :: words x)) σ t ∧
      t ≤ baseTime (bitSize (words x)) + oc (bitSize (words x)) ∧
      σ.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (pairAnswer x) := by
  classical
  obtain ⟨hfirst, hfc, hans⟩ := pairAnswer_eq_mode x hbr hacc
  obtain ⟨fd, u, q, a, b, c, hv, ha, hb, hc, A, T⟩ := x
  unfold firstOK at hfc
  unfold modeBit at hans
  simp only at hfirst hfc hans hbr ⊢
  set F := fd.presentation with hF
  have hwq : words ⟨fd, u, q, a, b, c, hv, ha, hb, hc, A, T⟩ = queryWords F u q A T := rfl
  rw [hwq, hans, answerWords_bit]
  obtain ⟨heN, haN, hbN, hcN, habceN, hpN, hqN, -⟩ :=
    Mathproof.Problem18PairLargeBoundWords20261004.queryWords_bounds F u q A T ha hb hc
  obtain ⟨σ3, hrun3, hpi, hin3, hout3, hoth3⟩ := setup_run F u q A T ha hb hc hfirst
  generalize hNdef : bitSize (queryWords F u q A T) = N at *
  have hWdef : 2^(sourceWordPolynomial.eval N + N + 1) = wordOf N := rfl
  rw [hWdef] at hrun3 hpi
  set W := wordOf N with hW
  set cap := 2^(sourceWordPolynomial.eval N + N) with hcap
  have hcapW : cap < W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have fits : ∀ Q, Q ≤ 10^60*(N+1)^60 → Q < W ∧ Q < cap := fun Q hQ => poly_fits hQ
  have hsrc := hpi.src
  obtain ⟨s1,s2,s3⟩ := shape_le (sortOrder a b c) a b c N haN hbN hcN
  have hX1 : 1 ≤ N+1 := by omega
  have xn : boundaryWidth a b c ≤ N+1 := by unfold boundaryWidth; omega
  have xh : boundaryHeight a b c ≤ N+1 := by unfold boundaryHeight; omega
  have xe : F.e ≤ N+1 := by omega
  have xa : a ≤ N+1 := by omega
  have xb : b ≤ N+1 := by omega
  have xc : c ≤ N+1 := by omega
  have nN : boundaryWidth a b c ≤ N := by unfold boundaryWidth; omega
  -- prefix
  obtain ⟨τ, t2, hr2, ht2, hpo⟩ := prefix_run F hpi
  have hreg : ∀ x ∈ stageProtected, τ.vars x = σ3.vars x := hpo.regs
  have hτu : τ.vars "u" = u.toNat := (hreg "u" (by decide)).trans hsrc.unitary_reg
  have hτp : τ.vars canonical.p = F.p := hpo.slots.base.prime
  have hτcols : τ.vars colsReg = boundaryWidth a b c :=
    (hreg colsReg (by decide)).trans hsrc.cols_eq
  have hτe : τ.vars canonical.e = F.e := hpo.slots.base.degree
  have hpB : F.p < W := by
    have h1 := hsrc.nativeValid.arithmetic_word
    have h2 : F.p + 1 ≤ (F.p+1)^2 := Nat.le_self_pow (by norm_num) _
    omega
  have hB1 : 1 < W := by have := F.prime.two_le; omega
  have hwc : majorant cntSize (boundaryWidth a b c) F.e < W :=
    majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
  have hwo : majorant o2Size (boundaryWidth a b c) F.e < W :=
    majorant_fits _ nN heN (by decide +kernel) (by decide +kernel)
  have hwl : 2*memLen (boundaryWidth a b c) F.e < W := by have := hpi.len_word; omega
  have hlenP : 2*memLen (boundaryWidth a b c) F.e ≤ (τ.arrs pairBank).length := by
    rw [hpo.pair_len]; exact hpi.pair_fit
  -- run of setup ; prefix
  have hpre := hrun3.seq hr2
  -- costs
  have hset := setupCost_le F.e a b c
  have hpc := Mathproof.Problem18PairBoundaryPrefixCost20261004.prefixCost_le F q a b c (N+1) hX1
    xn xh xe (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbud : Mathproof.Problem18PairBoundaryModeCost20261004.budgetN F.e F.p.size q.size a b c
      ≤ 6*(N+1) := by
    simp only [Mathproof.Problem18PairBoundaryModeCost20261004.budgetN]; omega
  have hcells : a*b*c = boundaryHeight a b c * boundaryWidth a b c := hsrc.cells_eq
  have huc := Mathproof.Problem18PairBoundaryModeCost20261004.unitaryCost_bound
    (e := F.e) F.p.size q.size hcells hsrc.height_pos
  have huc' : unitaryCost (boundaryWidth a b c) F.e ≤ 1003000*(6*(N+1))^7 :=
    huc.trans (Nat.mul_le_mul
      (show 3000 + Mathproof.Problem18PairBoundaryModeCost20261004.unitaryConst ≤ 1003000 by
        have := unitaryConst_le; omega) (Nat.pow_le_pow_left hbud 7))
  have hcc := Mathproof.Problem18PairBoundaryModeCost20261004.charTwoCost_bound F q.size hcells
    hsrc.width_pos hsrc.height_pos
  have hcc' : Mathproof.Problem18PairBoundaryModeC2Finish20261004.coreCost F (boundaryWidth a b c)
      (boundaryHeight a b c) a b c ≤ 781250000000000*(6*(N+1))^21 :=
    hcc.trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hbud 21))
  have hsetN : setupCost F.e a b c ≤ 400*(N+1) + 1100 := by
    have : F.e + 2*(a*b*c*F.e) + 1 ≤ N + 1 + N := by omega
    omega
  have hdisp : (Cond.eq (.var "u") (.lit 1)).size = 3 ∧
      (Cond.eq (.var canonical.p) (.lit 2)).size = 3 := by
    constructor <;> rfl
  have hc1 : (Cond.eq (.var "u") (.lit 1)).evalB W τ = some (τ.vars "u" == 1) :=
    evalB_condEq (evalB_var (by rw [hτu]; have := Bool.toNat_le u; omega)) (evalB_lit hB1)
  cases u with
  | true =>
    obtain ⟨ρ, hρ, hρo, -⟩ := unitary_leg F hpi.src.first hpo hτcols hτe hlenP hpB hB1 hwc hwo hwl
      (by convert hfc)
    have hct : (Cond.eq (.var "u") (.lit 1)).evalB W τ = some true := by rw [hc1, hτu]; rfl
    have hall : Run W (programWith odd) _ _ _ := hrun3.seq (hr2.seq (Run.ite_true
      (d := .ite (.eq (.var canonical.p) (.lit 2)) twoLeg (oddLeg odd oddFlagName)) hct hρ))
    refine ⟨_, ρ, _, hall, ?_, ?_⟩
    · have := hdisp
      simp only [baseTime]
      omega
    · rw [hρo, hpo.out, hout3]
      rfl
  | false =>
    have hcf : (Cond.eq (.var "u") (.lit 1)).evalB W τ = some false := by rw [hc1, hτu]; rfl
    have hc2 : (Cond.eq (.var canonical.p) (.lit 2)).evalB W τ = some (τ.vars canonical.p == 2) :=
      evalB_condEq (evalB_var (by rw [hτp]; exact hpB))
        (evalB_lit (by have := F.prime.two_le; omega))
    by_cases hp2 : F.p = 2
    · -- characteristic two
      have hmodeτ : τ.arrs modeMem = σ3.arrs modeMem :=
        (run_frame hr2).2.1 _ Mathproof.Problem18PairBoundaryPrefixFacts20261004.prefix_not_modeMem
      have hmode3 : σ3.arrs modeMem = List.replicate cap 0 :=
        hoth3 _ (by decide) (by decide) (by decide) (by decide)
      have hspanτ : (τ.arrs spanMem).length = cap := by
        rw [(run_frame hr2).2.2.1, hoth3 _ (by decide) (by decide) (by decide) (by decide),
          List.length_replicate]
      have hS : boundaryWidth a b c + boundaryHeight a b c + F.e + 1 ≤ 3*N+4 := by omega
      have hcm : charTwoMemLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ cap := by
        refine (fits _ ?_).2.le
        simp only [charTwoMemLen, Mathproof.Problem18PairBoundaryModeC2Base20261004.sideN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.k2N,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.tN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.gN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.utN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.k1N,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.uN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.wN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.sN,
          Mathproof.Problem18PairBoundaryModeC2Base20261004.xN]
        polyfit
      have hcs : charTwoSpanLen (boundaryWidth a b c) (boundaryHeight a b c) F.e ≤ cap := by
        refine (fits _ ?_).2.le
        simp only [charTwoSpanLen]
        polyfit
      have htl : a*b*c*F.e ≤ (τ.arrs tensorBank).length := by
        rw [hpo.tensor_len]
        have h := hsrc.tensor_fit
        have he : (Mathproof.Problem18P36BoundaryRoutedController20261003.externalState σ3).arrs
            tensorBank = σ3.arrs tensorBank := by
          show σ3.arrs (Mathproof.Problem18P36BoundaryRoutedController20261003.bankSwap.symm
            tensorBank) = _
          rw [Mathproof.Problem18P36BoundaryRoutedController20261003.bankSwap, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        rw [he] at h
        exact h
      obtain ⟨ρ, hρ, hρo, -⟩ := two_leg F hpi hpo hpo.tensor_value htl
        (by rw [hmodeτ, hmode3, List.length_replicate]; exact hcm)
        (by rw [hmodeτ, hmode3, List.length_replicate]; exact hcapW)
        (by intro j; rw [hmodeτ, hmode3]; simp)
        (by rw [hspanτ]; exact hcs) (by rw [hspanτ]; exact hcapW)
        (c2_fits hS) (by have := (fits (a*b*c*F.e) (by polyfit)).1; exact this)
        hp2 (by convert hfc)
      have hc2t : (Cond.eq (.var canonical.p) (.lit 2)).evalB W τ = some true := by
        rw [hc2, hτp, hp2]; rfl
      have hall : Run W (programWith odd) _ _ _ := hrun3.seq (hr2.seq (Run.ite_false (c := uLeg)
        hcf (Run.ite_true (d := oddLeg odd oddFlagName) hc2t hρ)))
      refine ⟨_, ρ, _, hall, ?_, ?_⟩
      · have := hdisp
        simp only [baseTime]
        omega
      · rw [hρo, hpo.out, hout3]
        rfl
    · -- odd characteristic
      obtain ⟨τ1, t1, hr1, ht1, hrest⟩ := hodd F hpi hpo heN haN hbN hcN hpN hqN hp2 (by convert hfc)
      obtain ⟨ρ, t3, hρ, ht3, hρo, -⟩ := odd_leg F odd oddFlagName (oc N) oddFlag_fresh hpi hpo
        ⟨τ1, t1, hr1, ht1, hrest⟩ hwc hwo hwl hp2 (by convert hfc)
      have hc2f : (Cond.eq (.var canonical.p) (.lit 2)).evalB W τ = some false := by
        rw [hc2, hτp]; simp [hp2]
      have hall : Run W (programWith odd) _ _ _ := hrun3.seq (hr2.seq (Run.ite_false (c := uLeg)
        hcf (Run.ite_false (c := twoLeg) hc2f hρ)))
      refine ⟨_, ρ, _, hall, ?_, ?_⟩
      · have := hdisp
        simp only [baseTime]
        omega
      · rw [hρo, hpo.out, hout3]
        rfl

end

end Mathproof.Problem18PairBoundaryAsmMain20261004
end

-- Module 1658/1686: Mathproof.Meta.Problem18PairBoundaryAsmGeneric20261004
section
/-!
# Boundary pair assembly: the P37 slot from any odd tail

`boundary_of_odd odd hodd : ∀ B, 8 ≤ B → PairProgram B 2` for every odd tail
satisfying `OddHyp odd` with the cost envelope `2*10^17*(N+1)^9`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryAsmGeneric20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax51.BinaryWordEncoding
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18PairBoundaryAsmMain20261004
open Mathproof.Problem18P37DispatchBridge20261004 Mathproof.Problem18P37BranchSlots20261004

noncomputable section

/-- Cost envelope of the odd tail at bit size `N`. -/
def oddEnvelope (N : Nat) : Nat := 200000000000000000*(N+1)^9

/-- The time polynomial of the boundary pair program. -/
def boundaryTimePoly : Polynomial Nat :=
  Polynomial.C (10^80) * (Polynomial.X + 1) ^ 60

theorem boundaryTimePoly_eval (n : Nat) : boundaryTimePoly.eval n = 10^80*(n+1)^60 := by
  simp [boundaryTimePoly]

theorem time_le (N : Nat) : baseTime N + oddEnvelope N ≤ boundaryTimePoly.eval N := by
  rw [boundaryTimePoly_eval]
  unfold baseTime oddEnvelope
  have hX : 1 ≤ N+1 := by omega
  have p7 : (6*(N+1))^7 = 6^7*(N+1)^7 := by ring
  have p21 : (6*(N+1))^21 = 6^21*(N+1)^21 := by ring
  rw [p7, p21]
  have e1 : (N+1)^1 ≤ (N+1)^60 := Nat.pow_le_pow_right hX (by norm_num)
  have e7 : (N+1)^7 ≤ (N+1)^60 := Nat.pow_le_pow_right hX (by norm_num)
  have e9 : (N+1)^9 ≤ (N+1)^60 := Nat.pow_le_pow_right hX (by norm_num)
  have e21 : (N+1)^21 ≤ (N+1)^60 := Nat.pow_le_pow_right hX (by norm_num)
  have e0 : 1 ≤ (N+1)^60 := Nat.one_le_pow _ _ hX
  simp only [pow_one] at e1
  set Y := (N+1)^60
  have : (10:Nat)^62 + 781250000000000*6^21 + 1003000*6^7 + 400 + 3000 + 200000000000000000
      ≤ 10^80 := by norm_num
  nlinarith

/-- The P37 boundary slot from any odd tail with the stated envelope. -/
def boundary_of_odd (odd : Com) (hodd : OddHyp odd oddEnvelope) :
    ∀ B : Nat, 8 ≤ B → PairProgram B 2 := fun B _ =>
  { program := programWith odd
    wordPolynomial := sourceWordPolynomial
    timePolynomial := boundaryTimePoly
    run := by
      intro x hbr hacc
      obtain ⟨ext, σ, t, hr, ht, hout⟩ := run_with odd oddEnvelope hodd B x hbr hacc
      exact ⟨ext, σ, hr.mono (ht.trans (time_le _)), hout⟩ }

end

end Mathproof.Problem18PairBoundaryAsmGeneric20261004
end

-- Module 1665/1686: Mathproof.Meta.Problem18PairBoundaryOddKrylov20261004
section
/-!
# Pair boundary, odd characteristic: the two Krylov tables

The fixed P18 Krylov routine is configured from runtime registers. Table row `j`
is `S^j v`, rows `0..n-1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryOddKrylov20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryCopy20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004

abbrev KR := Problem18IMPBoundaryKrylov20261001.sizeReg
abbrev KL := Problem18IMPBoundaryKrylov20261001.limitReg
abbrev KM := Problem18IMPBoundaryKrylov20261001.matrixReg
abbrev KT := Problem18IMPBoundaryKrylov20261001.tableReg
abbrev KW := Problem18IMPMatrixProductLoop20261001.workBase

def krylovSetup (mS tS : SizeExpr) : Com :=
  .seq (.assign KR (.var colsR)) <|
  .seq (.assign KL (.bin .sub (.var colsR) (.lit 1))) <|
  .seq (.assign KM (byteE mS)) <|
  .seq (.assign KT (byteE tS)) (.assign KW (byteE sKWS))

noncomputable def krylovStage (mS tS : SizeExpr) : Com :=
  .seq (krylovSetup mS tS) Problem18IMPBoundaryKrylov20261001.routine

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

@[simp] theorem value_setVar (σ : Env) (x : String) (v b n i j : Nat) :
    Problem18IMPBoundaryKrylov20261001.value F (σ.setVar x v) b n i j=
      Problem18IMPBoundaryKrylov20261001.value F σ b n i j := rfl

theorem orbits_at {B n : Nat} {σ τ : Env} (hI : Problem18IMPBoundaryKrylov20261001.Invariant F B σ τ)
    (hidx : τ.vars Problem18IMPBoundaryKrylov20261001.indexReg=σ.vars KL) (hn : σ.vars KR=n) :
    ∀j ≤ σ.vars KL,∀i:Fin n,Problem18IMPBoundaryKrylov20261001.value F τ (σ.vars KT) n i.val j=
      ((Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars KM) n n)^j).mulVec
        (fun k=>Problem18IMPBoundaryKrylov20261001.value F σ (σ.vars KT) n k.val 0) i := by
  subst hn
  intro j hj i
  exact hI.orbits j (by rw [hidx];exact hj) i

end Mathproof.Problem18PairBoundaryOddKrylov20261004
end

-- Module 1666/1686: Mathproof.Meta.Problem18PairBoundaryOddComposeKrylov20261004
section
/-!
# Pair boundary, odd tail composition: Krylov stage with an upper band frame

`krylovStage_run` (OddKrylov) only exports the memory prefix below row 1 of the
table. The odd tail stores the second sweep vector (row 0 of table B) between the
end of table A and the Krylov work block, so the composition needs the band
`[table + e*n*n, work)` to be unchanged as well. This file re-runs the literal
Krylov loop with that extra invariant (the product routine's two-sided memory frame
`Problem18IMPMatrixProductFrame20261001.routine_memory_frame` provides each step).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryOddComposeKrylov20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPBoundaryProductLayout20261001
open Mathproof.Problem18IMPBoundaryKrylov20261001

section Loop

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Two-sided frame of one packed product call: the band between the output row and
the work block is unchanged. -/
theorem packed_frame {B n t : Nat} {σ τ : Env} (h : Packed F B n σ)
    (hrun : Run B Problem18IMPMatrixProductLoop20261001.routine σ τ t)
    (j : Nat) (hout : σ.vars canonical.outBase+F.e*n ≤ j)
    (hwork : j<σ.vars Problem18IMPMatrixProductLoop20261001.workBase) :
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0 := by
  have he:=F.degree_pos
  have hm:=h.valid.memory_word
  have ha:=h.matrix_before
  have hb:=h.vector_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hA : σ.vars canonical.aBase<B := by nlinarith
  have hB : σ.vars canonical.bBase<B := by nlinarith
  have hO : σ.vars canonical.outBase<B := by nlinarith
  have hW : σ.vars Problem18IMPMatrixProductLoop20261001.workBase+2*F.e<B := by nlinarith
  have hrows : σ.vars rows<B := by rw [h.rows_eq]; exact h.n_word
  have hcols : σ.vars columns<B := by rw [h.cols_eq]; nlinarith
  have htotal : σ.vars rows*σ.vars columns<B := by simpa [h.rows_eq,h.cols_eq] using h.n_word
  have hi:=packed_loopInput F h
  have hj : j<(σ.arrs canonical.mem).length := by omega
  exact Problem18IMPMatrixProductFrame20261001.routine_memory_frame F
    h.valid.degree hA hB hO hW hrows hcols htotal hi hrun j hj
    (Or.inr (by rw [h.rows_eq,h.cols_eq,Nat.mul_one]; exact hout)) (Or.inl hwork)

/-- `step_run` plus the band frame. -/
theorem step_run_band {B : Nat} {σ : Env} (h : Input F B σ)
    (hr : σ.vars rows=σ.vars sizeReg)
    (hn : σ.vars Problem18IMPMatrixDot20261001.count=σ.vars sizeReg)
    (hc : σ.vars columns=1) (hi : σ.vars indexReg<σ.vars limitReg) :
    ∃τ,Run B Problem18IMPBoundaryKrylov20261001.body σ τ (stepCost F.e (σ.vars sizeReg)) ∧
      ValidMemory F B τ ∧ τ.vars indexReg=σ.vars indexReg+1 ∧
      (∀i:Fin (σ.vars sizeReg),value F τ (σ.vars tableReg) (σ.vars sizeReg) i.val (σ.vars indexReg+1)=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars matrixReg)
          (σ.vars sizeReg) (σ.vars sizeReg)).mulVec
          (fun j=>value F σ (σ.vars tableReg) (σ.vars sizeReg) j.val (σ.vars indexReg)) i) ∧
      (∀j<vectorBase F σ (σ.vars indexReg+1),
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀j,vectorBase F σ (σ.vars indexReg+1)+F.e*σ.vars sizeReg ≤ j →
        j<σ.vars Problem18IMPMatrixProductLoop20261001.workBase →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x∉scalarWrites Problem18IMPBoundaryKrylov20261001.body → τ.vars x=σ.vars x) := by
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
  refine ⟨ρ.setVar indexReg (σ.vars indexReg+1),?_,?_,by simp,?_,?_,?_,(run_frame hall).1⟩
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
  · intro j hj1 hj2
    have hh := packed_frame F hp hρ j
      (by simpa [stepState,arguments,canonical] using hj1)
      (by simpa [stepState,arguments,canonical,Problem18IMPMatrixProductLoop20261001.workBase] using hj2)
    simpa [stepState,arguments,canonical] using hh

/-- The band of the whole table run. -/
def Band (σ τ : Env) : Prop :=
  ∀j,σ.vars tableReg+F.e*((σ.vars limitReg+1)*σ.vars sizeReg) ≤ j →
    j<σ.vars Problem18IMPMatrixProductLoop20261001.workBase →
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0

theorem step_invariant_band {B : Nat} {σ τ : Env} (h : Input F B σ)
    (hI : Invariant F B σ τ) (hBd : Band F σ τ) (hi : τ.vars indexReg<σ.vars limitReg) :
    ∃ρ,Run B Problem18IMPBoundaryKrylov20261001.body τ ρ (stepCost F.e (σ.vars sizeReg)) ∧
      Invariant F B σ ρ ∧ Band F σ ρ ∧ ρ.vars indexReg=τ.vars indexReg+1 := by
  have heq:=hI.controls
  have ht:=input_transport F h hI
  obtain ⟨ρ,hr,hv,hidx,hval,hpref,hband,hvars⟩:=step_run_band F ht
    (by rw [heq sizeReg (by simp)]; exact hI.rows_eq)
    (by rw [heq sizeReg (by simp)]; exact hI.inner_eq)
    hI.cols_eq (by rw [heq limitReg (by simp)]; exact hi)
  have hr' : Run B Problem18IMPBoundaryKrylov20261001.body τ ρ (stepCost F.e (σ.vars sizeReg)) := by
    simpa only [heq sizeReg (by simp)] using hr
  have hregs (x : String) (hx : x∈controls) : ρ.vars x=τ.vars x:=
    hvars x (controls_safe x hx)
  have hfr:=run_frame hr
  have hmem (k : Nat) (hk : k<vectorBase F τ (τ.vars indexReg+1)) := hpref k hk
  refine ⟨ρ,hr',?_,?_,hidx⟩
  · refine ⟨hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · intro j hj1 hj2
    have hlim : τ.vars indexReg+2 ≤ σ.vars limitReg+1 := by omega
    have hm := Nat.mul_le_mul_left F.e (Nat.mul_le_mul_right (σ.vars sizeReg) hlim)
    have hring : F.e*((τ.vars indexReg+1)*σ.vars sizeReg)+F.e*σ.vars sizeReg=
        F.e*((τ.vars indexReg+2)*σ.vars sizeReg) := by ring
    rw [hband j ?_ ?_]
    · exact hBd j hj1 hj2
    · unfold vectorBase
      rw [heq tableReg (by simp),heq sizeReg (by simp)]
      omega
    · rw [heq Problem18IMPMatrixProductLoop20261001.workBase (by simp)]; exact hj2

/-- `routine_run` plus the band frame. -/
theorem routine_run_band {B : Nat} {σ : Env} (h : Input F B σ) :
    ∃τ,Run B Problem18IMPBoundaryKrylov20261001.routine σ τ (loopCost F.e (σ.vars sizeReg) (σ.vars limitReg)) ∧
      Invariant F B σ τ ∧ Band F σ τ ∧ τ.vars indexReg=σ.vars limitReg := by
  let I:=fun τ : Env=>Invariant F B σ τ ∧ Band F σ τ
  let V:=fun τ : Env=>σ.vars limitReg-τ.vars indexReg
  have hd : σ.vars limitReg<B := h.limit_le.trans_lt h.n_word
  have hdef : ∀τ,I τ→∃v,(Cond.lt (.var indexReg) (.var limitReg)).evalB B τ=some v := by
    intro τ ht
    apply evalB_condLt_vars (ht.1.index_le.trans_lt hd)
    rw [ht.1.controls limitReg (by simp)]
    exact hd
  have hstep : ∀τ,I τ→(Cond.lt (.var indexReg) (.var limitReg)).evalB B τ=some true→
      ∃ρ,Run B Problem18IMPBoundaryKrylov20261001.body τ ρ (stepCost F.e (σ.vars sizeReg)) ∧ I ρ ∧ V ρ<V τ := by
    intro τ ht hb
    have he:=evalB_condLt (evalB_var (ht.1.index_le.trans_lt hd))
      (evalB_var (show τ.vars limitReg<B by rw [ht.1.controls limitReg (by simp)]; exact hd))
    rw [hb,ht.1.controls limitReg (by simp)] at he
    have hi : τ.vars indexReg<σ.vars limitReg := by simpa using he.symm
    obtain ⟨ρ,hr,hρ,hρb,hidx⟩:=step_invariant_band F h ht.1 ht.2 hi
    exact ⟨ρ,hr,⟨hρ,hρb⟩,by dsimp [V]; rw [hidx]; omega⟩
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (stepCost F.e (σ.vars sizeReg)) hdef hstep
    ⟨configured_invariant F h,fun _ _ _=>rfl⟩
  have he:=evalB_condLt (evalB_var (hτ.1.index_le.trans_lt hd))
    (evalB_var (show τ.vars limitReg<B by rw [hτ.1.controls limitReg (by simp)]; exact hd))
  rw [hfalse,hτ.1.controls limitReg (by simp)] at he
  have hi : ¬τ.vars indexReg<σ.vars limitReg := by simpa using he.symm
  have hend : τ.vars indexReg=σ.vars limitReg := by have hh:=hτ.1.index_le; omega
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
  have hband : Band F σ τ := by
    intro j hj1 hj2
    have := hτ.2 j (by simpa [configured] using hj1) (by simpa [configured] using hj2)
    simpa [configured] using this
  refine ⟨τ,hall.mono ?_,hτ.1,hband,hend⟩
  simp [loopCost,V,configured,Cond.size,Expr.size]
  nlinarith

end Loop

open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddKrylov20261004

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- `krylovStage_run` plus the band `[phys t + e*n*n, phys sKW)`. -/
theorem krylovStage_run_band {B n : Nat} (mS tS : SizeExpr) {m t : Nat}
    (hmv : value mS n F.e=m) (htv : value tS n F.e=t)
    (hmt : m+n*n ≤ t) (htw : t+n*n ≤ sKW n) (hwe : sKW n+3 ≤ oddEnd n)
    (hn : 0<n) (σ : Env) (hv : ValidMemory F B σ)
    (hc : σ.vars colsR=n) (hexp : σ.vars canonical.exp<B) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=memLen n F.e)
    (hbm : majorant (byteS mS) n F.e<B) (hbt : majorant (byteS tS) n F.e<B)
    (hbw : majorant (byteS sKWS) n F.e<B) :
    ∃τ c, Run B (krylovStage mS tS) σ τ c ∧
      c ≤ 60+(byteE mS).size+(byteE tS).size+(byteE sKWS).size+
        Problem18IMPBoundaryKrylov20261001.loopCost F.e n (n-1) ∧
      ValidMemory F B τ ∧
      (∀j<phys F.e t+F.e*n,(τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀j,phys F.e t+F.e*(n*n) ≤ j → j<phys F.e (sKW n) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀j<n,∀i:Fin n,Problem18IMPBoundaryKrylov20261001.value F τ (phys F.e t) n i.val j=
        ((Problem18IMPMatrixMemory20261001.matrix F σ (phys F.e m) n n)^j).mulVec
          (fun k=>Problem18IMPBoundaryKrylov20261001.value F σ (phys F.e t) n k.val 0) i) ∧
      (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧
      (∀x,x∉scalarWrites (krylovStage mS tS) → τ.vars x=σ.vars x) ∧
      (∀a,a∉arrayWrites (krylovStage mS tS) → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have he := hv.degree
  have hL : memLen n F.e=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := rfl
  have hLB := hv.memory_word
  rw [hlen] at hLB
  obtain ⟨_,_,hEnd⟩:=layout_facts n
  have hwE := Nat.mul_le_mul_right F.e (hwe.trans hEnd)
  have hmtE := Nat.mul_le_mul_right F.e hmt
  have htwE := Nat.mul_le_mul_right F.e htw
  simp only [Nat.add_mul] at hwE hmtE htwE
  have hcm : F.e*(n*n)=n*n*F.e := by ring
  have hnE : n ≤ n*F.e := Nat.le_mul_of_pos_right n hE
  have hnB : n<B := by rw [hL] at hLB;nlinarith
  let s1:=σ.setVar KR n
  let s2:=s1.setVar KL (n-1)
  let s3:=s2.setVar KM (phys F.e m)
  let s4:=s3.setVar KT (phys F.e t)
  let s5:=s4.setVar KW (phys F.e (sKW n))
  have hc1 : s1.vars colsR=n := by simp only [s1];rw [setVar_cols (by decide)];exact hc
  have hc2 : s2.vars colsR=n := by simp only [s2];rw [setVar_cols (by decide)];exact hc1
  have hc3 : s3.vars colsR=n := by simp only [s3];rw [setVar_cols (by decide)];exact hc2
  have hc4 : s4.vars colsR=n := by simp only [s4];rw [setVar_cols (by decide)];exact hc3
  have he1 : s1.vars canonical.e=F.e := by simp only [s1];rw [setVar_e (by decide)];exact he
  have he2 : s2.vars canonical.e=F.e := by simp only [s2];rw [setVar_e (by decide)];exact he1
  have he3 : s3.vars canonical.e=F.e := by simp only [s3];rw [setVar_e (by decide)];exact he2
  have he4 : s4.vars canonical.e=F.e := by simp only [s4];rw [setVar_e (by decide)];exact he3
  have r1 : Run B (.assign KR (.var colsR)) σ s1 2 := Run.assign (by
    rw [← hc];exact evalB_var (by rw [hc];exact hnB))
  have r2 : Run B (.assign KL (.bin .sub (.var colsR) (.lit 1))) s1 s2 4 := Run.assign
    (evalB_bin (op:=.sub) (by rw [← hc1];exact evalB_var (by rw [hc1];exact hnB))
      (evalB_lit (by omega)) (by show n-1<B;omega))
  have r3 : Run B (.assign KM (byteE mS)) s2 s3 (1+(byteE mS).size) := Run.assign (by
    rw [← hmv];exact byteEval mS hc2 he2 hbm)
  have r4 : Run B (.assign KT (byteE tS)) s3 s4 (1+(byteE tS).size) := Run.assign (by
    rw [← htv];exact byteEval tS hc3 he3 hbt)
  have r5 : Run B (.assign KW (byteE sKWS)) s4 s5 (1+(byteE sKWS).size) := Run.assign (by
    rw [← v_sKW n F.e];exact byteEval sKWS hc4 he4 hbw)
  have hv5 : ValidMemory F B s5 := by
    simp only [s5,s4,s3,s2,s1]
    repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
    all_goals first | exact hv | decide
  have hin : Problem18IMPBoundaryKrylov20261001.Input F B s5 := {
    valid:=hv5
    n_word:=by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW];exact hnB
    limit_le:=by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
    exponent:=by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW,canonical];exact hexp
    matrix_after_modulus:=by
      simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW,canonical]
      rw [show σ.vars "P18.modBase"=σ.vars canonical.modBase from rfl,hmod];unfold phys;omega
    table_after_matrix:=by
      simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW];unfold phys;rw [hcm];omega
    work_after_table:=by
      simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
      rw [show n-1+1=n by omega];unfold phys;rw [hcm];omega
    work_fit:=by
      simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
      rw [hlen];unfold phys memLen;omega }
  obtain ⟨τ,hr,hI,hband,hidx⟩:=routine_run_band F hin
  have hrun : Run B (krylovStage mS tS) σ τ
      (2+(4+((1+(byteE mS).size)+((1+(byteE tS).size)+(1+(byteE sKWS).size))))+
        Problem18IMPBoundaryKrylov20261001.loopCost F.e (s5.vars KR) (s5.vars KL)) :=
    (r1.seq (r2.seq (r3.seq (r4.seq r5)))).seq hr
  have hKR : s5.vars KR=n := by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
  have hKL : s5.vars KL=n-1 := by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
  have hKM : s5.vars KM=phys F.e m := by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
  have hKT : s5.vars KT=phys F.e t := by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
  have hKW : s5.vars KW=phys F.e (sKW n) := by simp (config := {decide := true}) [s5,s4,s3,s2,s1,KR,KL,KM,KT,KW]
  refine ⟨τ,_,hrun,?_,hI.valid,?_,?_,?_,?_,?_,?_,hI.input_tape.trans rfl,hI.output_tape.trans rfl⟩
  · rw [hKR,hKL];omega
  · intro j hj
    have := hI.memory_prefix j (by rw [hKT,hKR];exact hj)
    simpa [s5,s4,s3,s2,s1] using this
  · intro j hj1 hj2
    have hb := hband j
      (by
        show s5.vars KT+F.e*((s5.vars KL+1)*s5.vars KR) ≤ j
        rw [hKT,hKL,hKR,show n-1+1=n by omega];exact hj1)
      (by show j<s5.vars KW;rw [hKW];exact hj2)
    simpa [s5,s4,s3,s2,s1] using hb
  · intro j hj i
    have h:=orbits_at F hI hidx hKR j (by rw [hKL];omega) i
    rw [hKT,hKM] at h
    simpa [s5,s4,s3,s2,s1] using h
  · intro a;rw [hI.lengths a];simp [s5,s4,s3,s2,s1]
  · intro x hx;exact (run_frame hrun).1 x hx
  · intro a ha;exact (run_frame hrun).2.1 a ha

end Mathproof.Problem18PairBoundaryOddComposeKrylov20261004
end

-- Module 1667/1686: Mathproof.Meta.Problem18PairBoundaryOddAssign20261004
section
/-!
# Pair boundary: installing a list of size-expression registers

`sizeAssign xs` assigns `x := expression cols e s` for each `(x,s)` in `xs`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryOddAssign20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddSetup20261004

def sizeAssign : List (String × SizeExpr) → Com
  | [] => .skip
  | (x,s)::xs => .seq (.assign x (expression colsR canonical.e s)) (sizeAssign xs)

def sizeAssignCost : List (String × SizeExpr) → Nat
  | [] => 1
  | (_,s)::xs => 1+(expression colsR canonical.e s).size+sizeAssignCost xs

/-- Install the values in order. -/
def installed (n e : Nat) : List (String × SizeExpr) → Env → Env
  | [],σ => σ
  | (x,s)::xs,σ => installed n e xs (σ.setVar x (value s n e))

theorem installed_arrs (n e : Nat) (xs : List (String × SizeExpr)) (σ : Env) :
    (installed n e xs σ).arrs=σ.arrs := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨x,s⟩;simp only [installed];rw [ih];rfl

theorem installed_inp (n e : Nat) (xs : List (String × SizeExpr)) (σ : Env) :
    (installed n e xs σ).inp=σ.inp := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨x,s⟩;simp only [installed];rw [ih];rfl

theorem installed_out (n e : Nat) (xs : List (String × SizeExpr)) (σ : Env) :
    (installed n e xs σ).out=σ.out := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨x,s⟩;simp only [installed];rw [ih];rfl

theorem installed_other (n e : Nat) (xs : List (String × SizeExpr)) (σ : Env) (y : String)
    (hy : y∉xs.map Prod.fst) : (installed n e xs σ).vars y=σ.vars y := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨x,s⟩
    simp only [List.map_cons,List.mem_cons,not_or] at hy
    simp only [installed];rw [ih _ hy.2,vars_setVar,if_neg hy.1]

theorem installed_mem (n e : Nat) (xs : List (String × SizeExpr)) (σ : Env)
    (hnd : (xs.map Prod.fst).Nodup) (x : String) (s : SizeExpr) (hx : (x,s)∈xs) :
    (installed n e xs σ).vars x=value s n e := by
  induction xs generalizing σ with
  | nil => simp at hx
  | cons p xs ih =>
    rcases p with ⟨y,t⟩
    simp only [List.map_cons,List.nodup_cons] at hnd
    simp only [installed]
    rcases List.mem_cons.mp hx with h|h
    · cases h
      rw [installed_other _ _ _ _ _ hnd.1,vars_setVar,if_pos rfl]
    · exact ih _ hnd.2 h

theorem sizeAssign_run {B n e : Nat} (xs : List (String × SizeExpr)) (σ : Env)
    (hc : σ.vars colsR=n) (he : σ.vars canonical.e=e)
    (hfresh : ∀p∈xs,p.1≠colsR ∧ p.1≠canonical.e)
    (hb : ∀p∈xs,majorant p.2 n e<B) :
    Run B (sizeAssign xs) σ (installed n e xs σ) (sizeAssignCost xs) := by
  induction xs generalizing σ with
  | nil => exact Run.skip
  | cons p xs ih =>
    rcases p with ⟨x,s⟩
    have h0 := hfresh (x,s) (by simp)
    have r1 : Run B (.assign x (expression colsR canonical.e s)) σ (σ.setVar x (value s n e))
        (1+(expression colsR canonical.e s).size) :=
      Run.assign (expression_eval s _ _ hc he (hb (x,s) (by simp)))
    have r2 := ih (σ.setVar x (value s n e))
      (by rw [vars_setVar,if_neg (Ne.symm h0.1)];exact hc)
      (by rw [vars_setVar,if_neg (Ne.symm h0.2)];exact he)
      (fun p hp=>hfresh p (by simp [hp])) (fun p hp=>hb p (by simp [hp]))
    exact r1.seq r2

end Mathproof.Problem18PairBoundaryOddAssign20261004
end

-- Module 1668/1686: Mathproof.Meta.Problem18PairBoundaryOddCoordBuild20261004
section
/-!
# Pair boundary, odd characteristic: building one coordinate system

For the `i`-th coordinate solve, the workspace slots `[5, 5+2n+2n^2)` are
rebuilt: the query row `[e_i | 0]` at slot 5, and augmented rows
`[u_j | e_j]` at `rowStart (2n) j = 5+2n+2nj`, where `u_j` is row `j` of the Krylov
table of `S_A`. Everything is done at word level.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryOddCoordBuild20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryCopy20261004 (segCopy getD_set_self getD_set_ne)
open Mathproof.Problem18PairBoundaryOddTools20261004
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Cₛ"=>SizeExpr.lit
local notation "Dₛ"=>SizeExpr.dim

def cI : String := "P18.pairBoundary.coord.i"
def cJ : String := "P18.pairBoundary.coord.j"
def bI : String := "P18.pairBoundary.coord.fill.i"
def bC : String := "P18.pairBoundary.coord.fill.c"
def bD : String := "P18.pairBoundary.coord.fill.d"
def gI : String := "P18.pairBoundary.coord.copy.i"
def gC : String := "P18.pairBoundary.coord.copy.c"
def gS : String := "P18.pairBoundary.coord.copy.s"
def gD : String := "P18.pairBoundary.coord.copy.d"

/-- `e+1+s*e` for a runtime slot expression `s`. -/
def physE (s : Expr) : Expr :=
  .bin .add (.bin .add (.var canonical.e) (.lit 1)) (.bin .mul s (.var canonical.e))

def regionS : SizeExpr := (Cₛ 2 *ₛ Dₛ +ₛ Cₛ 2 *ₛ (Dₛ *ₛ Dₛ)) *ₛ SizeExpr.degree
def row0S : SizeExpr := Cₛ 5 +ₛ Cₛ 2 *ₛ Dₛ
def twoNS : SizeExpr := Cₛ 2 *ₛ Dₛ

def eE : Expr := .var canonical.e
def nE' : Expr := .var colsR

/-- Source row `j` of the Krylov table: `phys(sTA)+j*n*e`. -/
def srcRow : Expr := .bin .add (byteE sTAS) (.bin .mul (.bin .mul (.var cJ) nE') eE)
/-- Destination row `j`: `phys(5+2n)+j*2n*e`. -/
def dstRow : Expr :=
  .bin .add (byteE row0S) (.bin .mul (.bin .mul (.var cJ) (expression colsR canonical.e twoNS)) eE)
/-- Word of the unit coordinate of row `j`: `dstRow+(n+j)*e`. -/
def unitWord : Expr := .bin .add dstRow (.bin .mul (.bin .add nE' (.var cJ)) eE)

def rowBody : Com :=
  .seq (.assign gC (.bin .mul nE' eE)) <|
  .seq (.assign gS srcRow) <|
  .seq (.assign gD dstRow) <|
  .seq (segCopy canonical.mem canonical.mem gI gC gS gD) <|
  .seq (.store canonical.mem unitWord (.lit 1))
    (.assign cJ (.bin .add (.var cJ) (.lit 1)))

def rowLoop : Com :=
  .seq (.assign cJ (.lit 0)) (.while (.lt (.var cJ) nE') rowBody)

def build : Com :=
  .seq (.assign bD (byteE (Cₛ 5))) <|
  .seq (.assign bC (expression colsR canonical.e regionS)) <|
  .seq (fillWords canonical.mem bI bC bD 0) <|
  .seq (.store canonical.mem (physE (.bin .add (.lit 5) (.var cI))) (.lit 1)) rowLoop

def rowRegs : List String := [cJ,gI,gC,gS,gD]

/-- Words written by rows `< j`. -/
def Written (R n e j k : Nat) : Prop :=
  ∃j'<j,(R+j'*(2*(n*e)) ≤ k ∧ k<R+j'*(2*(n*e))+n*e) ∨ k=R+j'*(2*(n*e))+(n*e+j'*e)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Facts about consecutive row blocks. -/
theorem block_le {j j' M : Nat} (h : j'<j) : j'*M+M ≤ j*M := by
  have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this;exact this

theorem var_eval {B v : Nat} {x : String} {σ : Env} (h : σ.vars x=v) (hv : v<B) :
    (Expr.var x).evalB B σ=some v := by rw [← h];exact evalB_var (by rw [h];exact hv)

theorem srcRow_eval {B n j S : Nat} {σ : Env} (hc : σ.vars colsR=n)
    (he : σ.vars canonical.e=F.e) (hj : σ.vars cJ=j) (hS : phys F.e (sTA n)=S)
    (hbT : majorant (byteS sTAS) n F.e<B) (hjn : j*n*F.e ≤ S+j*n*F.e)
    (hB : S+j*n*F.e<B) (hjB : j<B) (hnB : n<B) (heB : F.e<B) (hjnB : j*n<B) :
    srcRow.evalB B σ=some (S+j*n*F.e) := by
  have hb := byteEval sTAS hc he hbT
  rw [v_sTA,hS] at hb
  exact evalB_bin (op:=.add) hb
    (evalB_bin (op:=.mul) (evalB_bin (op:=.mul) (var_eval hj hjB) (var_eval hc hnB) hjnB)
      (var_eval he heB) (by show j*n*F.e<B;omega))
    hB

theorem dstRow_eval {B n j R : Nat} {σ : Env} (hc : σ.vars colsR=n)
    (he : σ.vars canonical.e=F.e) (hj : σ.vars cJ=j) (hR : phys F.e (5+2*n)=R)
    (hbR : majorant (byteS row0S) n F.e<B) (h2n : majorant twoNS n F.e<B)
    (hB : R+j*(2*n)*F.e<B) (hjB : j<B) (heB : F.e<B) (hj2 : j*(2*n)<B) :
    dstRow.evalB B σ=some (R+j*(2*n)*F.e) := by
  have hb := byteEval row0S hc he hbR
  have hv0 : value row0S n F.e=5+2*n := by simp [row0S,value]
  rw [hv0,hR] at hb
  have h2v : (expression colsR canonical.e twoNS).evalB B σ=some (2*n) := by
    have := sizeEval twoNS hc he h2n
    simpa [twoNS,value] using this
  exact evalB_bin (op:=.add) hb
    (evalB_bin (op:=.mul) (evalB_bin (op:=.mul) (var_eval hj hjB) h2v hj2)
      (var_eval he heB) (by show j*(2*n)*F.e<B;omega))
    hB

theorem unitWord_eval {B n j R : Nat} {σ : Env} (hc : σ.vars colsR=n)
    (he : σ.vars canonical.e=F.e) (hj : σ.vars cJ=j) (hR : phys F.e (5+2*n)=R)
    (hbR : majorant (byteS row0S) n F.e<B) (h2n : majorant twoNS n F.e<B)
    (hB : R+j*(2*n)*F.e+(n+j)*F.e<B) (hjB : j<B) (hnB : n<B) (heB : F.e<B) (hj2 : j*(2*n)<B) :
    unitWord.evalB B σ=some (R+j*(2*n)*F.e+(n+j)*F.e) := by
  have hd := dstRow_eval F hc he hj hR hbR h2n (by omega) hjB heB hj2
  have hnj : n+j<B := by
    have : n+j ≤ (n+j)*F.e := Nat.le_mul_of_pos_right _ F.degree_pos
    omega
  exact evalB_bin (op:=.add) hd
    (evalB_bin (op:=.mul) (evalB_bin (op:=.add) (var_eval hc hnB) (var_eval hj hjB) hnj)
      (var_eval he heB) (by show (n+j)*F.e<B;omega)) hB

noncomputable def rowCost (n e : Nat) : Nat :=
  20*(n*e)+60+srcRow.size+dstRow.size+unitWord.size

theorem rowLoop_run {B n R S : Nat} (σ0 : Env)
    (hc : σ0.vars colsR=n) (he : σ0.vars canonical.e=F.e)
    (hR : phys F.e (5+2*n)=R) (hS : phys F.e (sTA n)=S)
    (hlen : S+n*(n*F.e) ≤ (σ0.arrs canonical.mem).length)
    (hRS : R+n*(2*(n*F.e)) ≤ S)
    (hLB : (σ0.arrs canonical.mem).length<B)
    (hwB : ∀k,S ≤ k → k<(σ0.arrs canonical.mem).length → (σ0.arrs canonical.mem).getD k 0<B)
    (hbT : majorant (byteS sTAS) n F.e<B) (hbR : majorant (byteS row0S) n F.e<B)
    (h2n : majorant twoNS n F.e<B) :
    ∃τ,Run B rowLoop σ0 τ ((4+rowCost n F.e)*n+6) ∧
      (∀j<n,∀w<n*F.e,(τ.arrs canonical.mem).getD (R+j*(2*(n*F.e))+w) 0=
        (σ0.arrs canonical.mem).getD (S+j*(n*F.e)+w) 0) ∧
      (∀j<n,(τ.arrs canonical.mem).getD (R+j*(2*(n*F.e))+(n*F.e+j*F.e)) 0=1) ∧
      (∀k,¬Written R n F.e n k →
        (τ.arrs canonical.mem).getD k 0=(σ0.arrs canonical.mem).getD k 0) ∧
      (∀x,x∉rowRegs → τ.vars x=σ0.vars x) ∧
      (∀a,a≠canonical.mem → τ.arrs a=σ0.arrs a) ∧
      (τ.arrs canonical.mem).length=(σ0.arrs canonical.mem).length ∧
      τ.inp=σ0.inp ∧ τ.out=σ0.out := by
  have hE := F.degree_pos
  have heB : F.e<B := by
    have : F.e ≤ n*(n*F.e) ∨ n=0 := by
      rcases Nat.eq_zero_or_pos n with h|h
      · exact Or.inr h
      · exact Or.inl (by have:=Nat.le_mul_of_pos_left F.e (Nat.mul_pos h h);
                         rw [Nat.mul_assoc] at this;exact this)
    rcases this with h|h
    · omega
    · subst h;unfold phys at hS;omega
  have hnB : n<B := by
    have : n ≤ n*(n*F.e) ∨ n=0 := by
      rcases Nat.eq_zero_or_pos n with h|h
      · exact Or.inr h
      · exact Or.inl (Nat.le_mul_of_pos_right _ (Nat.mul_pos h hE))
    rcases this with h|h <;> omega
  have hneB : n*F.e<B := by
    have : n*F.e ≤ n*(n*F.e) ∨ n=0 := by
      rcases Nat.eq_zero_or_pos n with h|h
      · exact Or.inr h
      · exact Or.inl (Nat.le_mul_of_pos_left _ h)
    rcases this with h|h
    · omega
    · subst h;simp;omega
  set L:=(σ0.arrs canonical.mem).length with hLdef
  let I : Env → Prop := fun ρ => ρ.vars cJ ≤ n ∧
    (∀x,x∉rowRegs → ρ.vars x=σ0.vars x) ∧
    (∀a,a≠canonical.mem → ρ.arrs a=σ0.arrs a) ∧
    (ρ.arrs canonical.mem).length=L ∧
    (∀j<ρ.vars cJ,∀w<n*F.e,(ρ.arrs canonical.mem).getD (R+j*(2*(n*F.e))+w) 0=
      (σ0.arrs canonical.mem).getD (S+j*(n*F.e)+w) 0) ∧
    (∀j<ρ.vars cJ,(ρ.arrs canonical.mem).getD (R+j*(2*(n*F.e))+(n*F.e+j*F.e)) 0=1) ∧
    (∀k,¬Written R n F.e (ρ.vars cJ) k →
      (ρ.arrs canonical.mem).getD k 0=(σ0.arrs canonical.mem).getD k 0) ∧
    ρ.inp=σ0.inp ∧ ρ.out=σ0.out
  let V : Env → Nat := fun ρ => n-ρ.vars cJ
  have hcv : ∀ρ,I ρ → ρ.vars colsR=n := fun ρ h=>(h.2.1 _ (by decide)).trans hc
  have hev : ∀ρ,I ρ → ρ.vars canonical.e=F.e := fun ρ h=>(h.2.1 _ (by decide)).trans he
  have hdef : ∀ρ,I ρ → ∃v,(Cond.lt (.var cJ) nE').evalB B ρ=some v := by
    intro ρ h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [hcv ρ h];omega)
  have hstep : ∀ρ,I ρ → (Cond.lt (.var cJ) nE').evalB B ρ=some true →
      ∃τ,Run B rowBody ρ τ (rowCost n F.e) ∧ I τ ∧ V τ<V ρ := by
    intro ρ h ht
    have hc' := hcv ρ h
    have he' := hev ρ h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=h
    change Cond.evalB B (Cond.lt (Expr.var cJ) (Expr.var colsR)) ρ=some true at ht
    have htest:=evalB_condLt (evalB_var (by omega : ρ.vars cJ<B))
      (evalB_var (by rw [hc'];omega : ρ.vars colsR<B))
    rw [ht,hc'] at htest
    have hj : ρ.vars cJ<n := by simpa using htest.symm
    obtain ⟨j,hjdef⟩ : ∃j,ρ.vars cJ=j := ⟨_,rfl⟩
    rw [hjdef] at hj h1 h5 h6 h7
    have hjb := block_le (M:=2*(n*F.e)) hj
    have hje : j*F.e+F.e ≤ n*F.e := block_le (M:=F.e) hj
    have hjn : j*(n*F.e)+n*F.e ≤ n*(n*F.e) := block_le (M:=n*F.e) hj
    have hsplit1 : j*n*F.e=j*(n*F.e) := by ring
    have hsplit2 : j*(2*n)*F.e=j*(2*(n*F.e)) := by ring
    have hsplit3 : (n+j)*F.e=n*F.e+j*F.e := by ring
    have hjB : j<B := by omega
    have hjnB : j*n<B := by
      have : j*n ≤ j*(n*F.e) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n hE)
      omega
    have hj2B : j*(2*n)<B := by
      have : j*(2*n) ≤ j*(2*(n*F.e)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n hE))
      omega
    -- gC
    let ρ1:=ρ.setVar gC (n*F.e)
    have r1 : Run B (.assign gC (.bin .mul nE' eE)) ρ ρ1 4 :=
      Run.assign (evalB_bin (op:=.mul) (var_eval hc' hnB) (var_eval he' heB) (by show n*F.e<B;omega))
    have h1c : ρ1.vars colsR=n := by simp only [ρ1];rw [setVar_cols (by decide)];exact hc'
    have h1e : ρ1.vars canonical.e=F.e := by simp only [ρ1];rw [setVar_e (by decide)];exact he'
    have h1j : ρ1.vars cJ=j := by simp only [ρ1];rw [vars_setVar,if_neg (by decide)];exact hjdef
    let ρ2:=ρ1.setVar gS (S+j*n*F.e)
    have r2 : Run B (.assign gS srcRow) ρ1 ρ2 (1+srcRow.size) :=
      Run.assign (srcRow_eval F h1c h1e h1j hS hbT (by omega) (by rw [hsplit1];omega)
        hjB hnB heB hjnB)
    have h2c : ρ2.vars colsR=n := by simp only [ρ2];rw [setVar_cols (by decide)];exact h1c
    have h2e : ρ2.vars canonical.e=F.e := by simp only [ρ2];rw [setVar_e (by decide)];exact h1e
    have h2j : ρ2.vars cJ=j := by simp only [ρ2];rw [vars_setVar,if_neg (by decide)];exact h1j
    let ρ3:=ρ2.setVar gD (R+j*(2*n)*F.e)
    have r3 : Run B (.assign gD dstRow) ρ2 ρ3 (1+dstRow.size) :=
      Run.assign (dstRow_eval F h2c h2e h2j hR hbR h2n (by rw [hsplit2];omega) hjB heB hj2B)
    have h3c : ρ3.vars colsR=n := by simp only [ρ3];rw [setVar_cols (by decide)];exact h2c
    have h3e : ρ3.vars canonical.e=F.e := by simp only [ρ3];rw [setVar_e (by decide)];exact h2e
    have h3j : ρ3.vars cJ=j := by simp only [ρ3];rw [vars_setVar,if_neg (by decide)];exact h2j
    have hmem3 : ρ3.arrs canonical.mem=ρ.arrs canonical.mem := rfl
    obtain ⟨ρ4,r4,hcp4,ho4,ha4,hl4,hv4,hi4,hou4⟩:=segCopySame_run (a:=canonical.mem)
      (idx:=gI) (cnt:=gC) (sb:=gS) (db:=gD) (by decide) (by decide) (by decide) (B:=B)
      (n:=n*F.e) (sourceBase:=S+j*n*F.e) (targetBase:=R+j*(2*n)*F.e) ρ3 hneB
      (by simp [ρ3,ρ2,ρ1,gC,gS,gD]) (by simp [ρ3,ρ2,gS,gD]) (by simp [ρ3])
      (by rw [hsplit1];omega) (by rw [hsplit2];omega)
      (by rw [hmem3,h4,hsplit1];omega) (by rw [hmem3,h4,hsplit2];omega)
      (Or.inr (by rw [hsplit1,hsplit2];omega))
      (by
        intro k hk
        rw [hmem3,h7 _ (by
          rintro ⟨j',hj',hw|hw⟩
          · have := block_le (M:=2*(n*F.e)) (lt_of_lt_of_le hj' h1)
            rw [hsplit1] at *;omega
          · have := block_le (M:=2*(n*F.e)) (lt_of_lt_of_le hj' h1)
            have : j'*F.e+F.e ≤ n*F.e := block_le (M:=F.e) (lt_of_lt_of_le hj' h1)
            rw [hsplit1] at *;omega)]
        exact hwB _ (by rw [hsplit1];omega) (by rw [hsplit1];omega))
    have h4c : ρ4.vars colsR=n := by rw [hv4 _ (by decide)];exact h3c
    have h4e : ρ4.vars canonical.e=F.e := by rw [hv4 _ (by decide)];exact h3e
    have h4j : ρ4.vars cJ=j := by rw [hv4 _ (by decide)];exact h3j
    have hl4' : (ρ4.arrs canonical.mem).length=L := by rw [hl4,hmem3,h4]
    let u:=R+j*(2*n)*F.e+(n+j)*F.e
    have hu : u=R+j*(2*(n*F.e))+(n*F.e+j*F.e) := by simp only [u];rw [hsplit2,hsplit3]
    have r5 : Run B (.store canonical.mem unitWord (.lit 1)) ρ4 (ρ4.setArr canonical.mem u 1)
        (1+unitWord.size+1) :=
      Run.store (unitWord_eval F h4c h4e h4j hR hbR h2n (by rw [hsplit2,hsplit3];omega)
        hjB hnB heB hj2B) (evalB_lit (by omega)) (by rw [hl4',hu];omega)
    let ρ5:=ρ4.setArr canonical.mem u 1
    let τ:=ρ5.setVar cJ (j+1)
    have hinc : (Expr.bin .add (.var cJ) (.lit 1)).evalB B ρ5=some (j+1) :=
      evalB_bin (var_eval (by simp [ρ5];exact h4j) hjB) (evalB_lit (by omega)) (by show j+1<B;omega)
    have r6 : Run B (.assign cJ (.bin .add (.var cJ) (.lit 1))) ρ5 τ 4 := Run.assign hinc
    have hτm : ∀k,(τ.arrs canonical.mem).getD k 0=
        if k=u then 1 else (ρ4.arrs canonical.mem).getD k 0 := by
      intro k
      simp only [τ,ρ5,arrs_setVar,arrs_setArr,if_pos rfl]
      by_cases hk : k=u
      · subst hk;rw [if_pos rfl];exact getD_set_self (by rw [hl4',hu];omega)
      · rw [if_neg hk];exact getD_set_ne (Ne.symm hk)
    have hτj : τ.vars cJ=j+1 := by simp [τ]
    refine ⟨τ,?_,?_,?_⟩
    · have hall:=r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))
      exact hall.mono (by unfold rowCost;omega)
    · refine ⟨by rw [hτj];omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        have hx1 : x≠cJ := fun e=>hx (by simp [rowRegs,e])
        have hx2 : x≠gI := fun e=>hx (by simp [rowRegs,e])
        have hx3 : x≠gC := fun e=>hx (by simp [rowRegs,e])
        have hx4 : x≠gS := fun e=>hx (by simp [rowRegs,e])
        have hx5 : x≠gD := fun e=>hx (by simp [rowRegs,e])
        simp only [τ,ρ5,vars_setVar,if_neg hx1,vars_setArr]
        rw [hv4 x hx2]
        simp only [ρ3,ρ2,ρ1,vars_setVar,if_neg hx3,if_neg hx4,if_neg hx5]
        exact h2 x hx
      · intro a ha
        simp only [τ,ρ5,arrs_setVar,arrs_setArr,if_neg ha]
        rw [ha4 a ha];exact h3 a ha
      · simp only [τ,ρ5,arrs_setVar,length_arrs_setArr];exact hl4'
      · intro j' hj' w hw
        rw [hτj] at hj'
        have hneu : R+j'*(2*(n*F.e))+w≠u := by
          rw [hu]
          rcases Nat.lt_or_ge j' j with hl|hl
          · have := block_le (M:=2*(n*F.e)) hl;omega
          · have : j'=j := by omega
            subst this;omega
        rw [hτm,if_neg hneu]
        rcases Nat.lt_or_ge j' j with hl|hl
        · have := block_le (M:=2*(n*F.e)) hl
          rw [ho4 _ (Or.inl (by rw [hsplit2];omega)),hmem3]
          exact h5 j' hl w hw
        · have : j'=j := by omega
          subst this
          rw [show R+j'*(2*(n*F.e))+w=R+j'*(2*n)*F.e+w by rw [hsplit2],hcp4 w hw,hmem3]
          rw [h7 _ (by
            rintro ⟨j'',hj'',hw'|hw'⟩
            · have := block_le (M:=2*(n*F.e)) (lt_of_lt_of_le hj'' h1)
              rw [hsplit1] at *;omega
            · have := block_le (M:=2*(n*F.e)) (lt_of_lt_of_le hj'' h1)
              have : j''*F.e+F.e ≤ n*F.e := block_le (M:=F.e) (lt_of_lt_of_le hj'' h1)
              rw [hsplit1] at *;omega)]
          rw [hsplit1]
      · intro j' hj'
        rw [hτj] at hj'
        rcases Nat.lt_or_ge j' j with hl|hl
        · have := block_le (M:=2*(n*F.e)) hl
          have : j'*F.e+F.e ≤ n*F.e := block_le (M:=F.e) (lt_of_lt_of_le hl (le_of_lt hj))
          rw [hτm,if_neg (by rw [hu];omega),ho4 _ (Or.inl (by rw [hsplit2];omega)),hmem3]
          exact h6 j' hl
        · have : j'=j := by omega
          subst this
          rw [hτm,if_pos hu.symm]
      · intro k hk
        rw [hτj] at hk
        have hnot : ¬Written R n F.e j k := fun ⟨j',hj',hh⟩=>hk ⟨j',by omega,hh⟩
        have hk1 : k≠u := fun e=>hk ⟨j,by omega,Or.inr (by rw [e,hu])⟩
        have hk2 : k<R+j*(2*n)*F.e ∨ R+j*(2*n)*F.e+n*F.e ≤ k := by
          by_contra hc0
          push_neg at hc0
          exact hk ⟨j,by omega,Or.inl ⟨by rw [← hsplit2];omega,by rw [← hsplit2];omega⟩⟩
        rw [hτm,if_neg hk1,ho4 k hk2,hmem3]
        exact h7 k hnot
      · exact hi4.trans h8
      · exact hou4.trans h9
    · show n-τ.vars cJ<n-ρ.vars cJ
      rw [hτj,hjdef];omega
  have hI0 : I (σ0.setVar cJ 0) := by
    refine ⟨by simp,?_,fun _ _=>rfl,rfl,?_,?_,?_,rfl,rfl⟩
    · intro x hx
      have : x≠cJ := fun e=>hx (by simp [rowRegs,e])
      simp [this]
    · intro j hj;simp at hj
    · intro j hj;simp at hj
    · intro k hk;rfl
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (rowCost n F.e) hdef hstep hI0
  have hcτ := hcv τ hτ
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=hτ
  have ht:=evalB_condLt (evalB_var (by omega : τ.vars cJ<B))
    (evalB_var (by rw [hcτ];omega : τ.vars colsR<B))
  change Cond.evalB B (Cond.lt (Expr.var cJ) (Expr.var colsR)) τ=some false at hfalse
  rw [hfalse,hcτ] at ht
  have hdone : τ.vars cJ=n := by
    have hh : ¬τ.vars cJ<n := by simpa using ht.symm
    omega
  have hrun := (Run.assign (σ:=σ0) (x:=cJ) (evalB_lit (show 0<B by omega))).seq hr
  refine ⟨τ,hrun.mono ?_,?_,?_,?_,h2,h3,h4,h8,h9⟩
  · simp only [V,vars_setVar,if_pos rfl,ite_true,if_true,Nat.sub_zero,Cond.size,Expr.size,nE']
    nlinarith
  · intro j hj w hw;exact h5 j (by rw [hdone];exact hj) w hw
  · intro j hj;exact h6 j (by rw [hdone];exact hj)
  · intro k hk;exact h7 k (by rw [hdone];exact hk)

def buildRegs : List String := [bI,bC,bD]++rowRegs

noncomputable def buildCost (n e : Nat) : Nat :=
  (4+rowCost n e)*n+6+20*((2*n+2*(n*n))*e)+60+(byteE (SizeExpr.lit 5)).size+
    (expression colsR canonical.e regionS).size+(physE (.bin .add (.lit 5) (.var cI))).size

theorem build_run {B n i R S : Nat} (σ : Env)
    (hc : σ.vars colsR=n) (he : σ.vars canonical.e=F.e) (hi : σ.vars cI=i) (hin : i<n)
    (hR : phys F.e (5+2*n)=R) (hS : phys F.e (sTA n)=S)
    (hlen : S+n*(n*F.e) ≤ (σ.arrs canonical.mem).length)
    (hRS : R+n*(2*(n*F.e)) ≤ S)
    (hLB : (σ.arrs canonical.mem).length<B)
    (hwB : ∀k,S ≤ k → k<(σ.arrs canonical.mem).length → (σ.arrs canonical.mem).getD k 0<B)
    (hbT : majorant (byteS sTAS) n F.e<B) (hbR : majorant (byteS row0S) n F.e<B)
    (h2n : majorant twoNS n F.e<B) (hb5 : majorant (byteS (SizeExpr.lit 5)) n F.e<B)
    (hrg : majorant regionS n F.e<B) :
    ∃τ,Run B build σ τ (buildCost n F.e) ∧
      (∀k<2*n,∀t<F.e,(τ.arrs canonical.mem).getD (phys F.e (5+k)+t) 0=
        (if k=i ∧ t=0 then 1 else 0)) ∧
      (∀j<n,∀w<n*F.e,(τ.arrs canonical.mem).getD (R+j*(2*(n*F.e))+w) 0=
        (σ.arrs canonical.mem).getD (S+j*(n*F.e)+w) 0) ∧
      (∀j<n,∀w,n*F.e ≤ w → w<2*(n*F.e) →
        (τ.arrs canonical.mem).getD (R+j*(2*(n*F.e))+w) 0=(if w=n*F.e+j*F.e then 1 else 0)) ∧
      (∀k,(k<phys F.e 5 ∨ R+n*(2*(n*F.e)) ≤ k) →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀x,x∉buildRegs → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → τ.arrs a=σ.arrs a) ∧
      (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hP5 : phys F.e 5+2*n*F.e=R := by rw [← hR];unfold phys;ring
  have hreg : (2*n+2*(n*n))*F.e=2*n*F.e+n*(2*(n*F.e)) := by ring
  have heB : F.e<B := by unfold phys at hS;omega
  have h52 : 5+2*n ≤ (5+2*n)*F.e := Nat.le_mul_of_pos_right _ hE
  have hnB : n<B := by unfold phys at hR;omega
  -- fill parameters
  have hv5 : value (SizeExpr.lit 5) n F.e=5 := rfl
  let s1:=σ.setVar bD (phys F.e 5)
  have r1 : Run B (.assign bD (byteE (SizeExpr.lit 5))) σ s1 (1+(byteE (SizeExpr.lit 5)).size) :=
    Run.assign (by have:=byteEval (SizeExpr.lit 5) hc he hb5;rwa [hv5] at this)
  have h1c : s1.vars colsR=n := by simp only [s1];rw [setVar_cols (by decide)];exact hc
  have h1e : s1.vars canonical.e=F.e := by simp only [s1];rw [setVar_e (by decide)];exact he
  have hvr : value regionS n F.e=(2*n+2*(n*n))*F.e := by simp [regionS,value]
  let s2:=s1.setVar bC ((2*n+2*(n*n))*F.e)
  have r2 : Run B (.assign bC (expression colsR canonical.e regionS)) s1 s2
      (1+(expression colsR canonical.e regionS).size) :=
    Run.assign (by have:=sizeEval regionS h1c h1e hrg;rwa [hvr] at this)
  obtain ⟨s3,r3,hz3,ho3,ha3,hl3,hv3,hi3,hou3⟩:=fillWords_run (a:=canonical.mem) (idx:=bI)
    (cnt:=bC) (db:=bD) (by decide) (by decide) (B:=B) (n:=(2*n+2*(n*n))*F.e)
    (targetBase:=phys F.e 5) (v:=0) s2 (by rw [hreg];omega) (by omega) (by simp [s2])
    (by simp only [s2];rw [vars_setVar,if_neg (by decide)];simp [s1])
    (by rw [hreg];omega) (by simp only [s2,s1,arrs_setVar];rw [hreg];omega)
  have h3c : s3.vars colsR=n := by
    rw [hv3 _ (by decide)];simp only [s2];rw [setVar_cols (by decide)];exact h1c
  have h3e : s3.vars canonical.e=F.e := by
    rw [hv3 _ (by decide)];simp only [s2];rw [setVar_e (by decide)];exact h1e
  have h3i : s3.vars cI=i := by
    rw [hv3 _ (by decide)];simp only [s2,s1];rw [vars_setVar,vars_setVar,if_neg (by decide),
      if_neg (by decide)];exact hi
  have hl3' : (s3.arrs canonical.mem).length=(σ.arrs canonical.mem).length := by
    rw [hl3];simp [s2,s1]
  have hm3 : ∀k,(k<phys F.e 5 ∨ R+n*(2*(n*F.e)) ≤ k) →
      (s3.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0 := by
    intro k hk;rw [ho3 k (by rw [hreg];omega)];simp [s2,s1]
  -- query unit
  have hqv : (physE (.bin .add (.lit 5) (.var cI))).evalB B s3=some (phys F.e (5+i)) := by
    have hi5 : 5+i<B := by unfold phys at hR;omega
    have hpq : phys F.e (5+i)<B := by
      have : (5+i)*F.e ≤ (5+2*n)*F.e := Nat.mul_le_mul_right _ (by omega)
      unfold phys at hR ⊢;omega
    unfold physE phys
    exact evalB_bin (op:=.add) (evalB_bin (op:=.add) (var_eval h3e heB) (evalB_lit (by omega))
        (by show F.e+1<B;unfold phys at hpq;omega))
      (evalB_bin (op:=.mul) (evalB_bin (op:=.add) (evalB_lit (by omega)) (var_eval h3i (by omega))
        hi5) (var_eval h3e heB) (by show (5+i)*F.e<B;unfold phys at hpq;omega)) (by unfold phys at hpq;exact hpq)
  have hqpos : phys F.e (5+i)<(s3.arrs canonical.mem).length := by
    rw [hl3']
    have : (5+i)*F.e<(5+2*n)*F.e := Nat.mul_lt_mul_of_pos_right (by omega) hE
    unfold phys at hR ⊢;omega
  let s4:=s3.setArr canonical.mem (phys F.e (5+i)) 1
  have r4 : Run B (.store canonical.mem (physE (.bin .add (.lit 5) (.var cI))) (.lit 1)) s3 s4
      (1+(physE (.bin .add (.lit 5) (.var cI))).size+1) :=
    Run.store hqv (evalB_lit (by omega)) hqpos
  have hm4 : ∀k,(s4.arrs canonical.mem).getD k 0=
      if k=phys F.e (5+i) then 1 else (s3.arrs canonical.mem).getD k 0 := by
    intro k
    simp only [s4,arrs_setArr,if_pos rfl]
    by_cases hk : k=phys F.e (5+i)
    · subst hk;rw [if_pos rfl];exact getD_set_self hqpos
    · rw [if_neg hk];exact getD_set_ne (Ne.symm hk)
  -- rows
  have hl4 : (s4.arrs canonical.mem).length=(σ.arrs canonical.mem).length := by
    simp only [s4,length_arrs_setArr];exact hl3'
  have hzR : ∀k,R ≤ k → k<R+n*(2*(n*F.e)) → (s4.arrs canonical.mem).getD k 0=0 := by
    intro k hk1 hk2
    have hne : k≠phys F.e (5+i) := by
      have : (5+i)*F.e+F.e ≤ (5+2*n)*F.e := by
        have := Nat.mul_le_mul_right F.e (show 5+i+1 ≤ 5+2*n by omega)
        rw [Nat.add_mul,Nat.one_mul] at this;exact this
      unfold phys at hR ⊢;omega
    rw [hm4,if_neg hne]
    obtain ⟨k',rfl⟩ : ∃k',k=phys F.e 5+k' := ⟨k-phys F.e 5,by omega⟩
    exact hz3 k' (by rw [hreg];omega)
  have hsrc0 : ∀k,S ≤ k → (s4.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0 := by
    intro k hk
    have hne : k≠phys F.e (5+i) := by
      have : (5+i)*F.e<(5+2*n)*F.e := Nat.mul_lt_mul_of_pos_right (by omega) hE
      unfold phys at hR ⊢;omega
    rw [hm4,if_neg hne,hm3 k (Or.inr (by omega))]
  have hwB4 : ∀k,S ≤ k → k<(s4.arrs canonical.mem).length → (s4.arrs canonical.mem).getD k 0<B := by
    intro k hk1 hk2
    rw [hsrc0 k hk1];exact hwB k hk1 (by rw [hl4] at hk2;exact hk2)
  have h4c : s4.vars colsR=n := by simp only [s4,vars_setArr];exact h3c
  have h4e : s4.vars canonical.e=F.e := by simp only [s4,vars_setArr];exact h3e
  obtain ⟨τ,r5,hrow,hunit,hrest,hv5,ha5,hl5,hi5,hou5⟩:=rowLoop_run F s4 h4c h4e hR hS
    (by rw [hl4];exact hlen) hRS (by rw [hl4];exact hLB) hwB4 hbT hbR h2n
  -- source rows are untouched by the clearing and the query unit
  have hsrc : ∀k,S ≤ k → (s4.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0 := by
    intro k hk
    have hne : k≠phys F.e (5+i) := by
      have : (5+i)*F.e<(5+2*n)*F.e := Nat.mul_lt_mul_of_pos_right (by omega) hE
      unfold phys at hR ⊢;omega
    rw [hm4,if_neg hne,hm3 k (Or.inr (by omega))]
  refine ⟨τ,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hall:=r1.seq (r2.seq (r3.seq (r4.seq r5)))
    exact hall.mono (by unfold buildCost;rw [hreg] at *;omega)
  · intro k hk t ht
    have hpos : phys F.e (5+k)+t<R := by
      have : (5+k)*F.e+F.e ≤ (5+2*n)*F.e := by
        have := Nat.mul_le_mul_right F.e (show 5+k+1 ≤ 5+2*n by omega)
        rw [Nat.add_mul,Nat.one_mul] at this;exact this
      unfold phys at hR ⊢;omega
    rw [hrest _ (by rintro ⟨j',hj',hw|hw⟩ <;> omega),hm4]
    by_cases hki : k=i ∧ t=0
    · obtain ⟨rfl,rfl⟩:=hki;simp
    · rw [if_neg (by
        intro heq
        apply hki
        unfold phys at heq
        have : (5+k)*F.e+t=(5+i)*F.e+0 := by omega
        constructor
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hl|hl
          · have := Nat.mul_le_mul_right F.e (show 5+k+1 ≤ 5+i by omega)
            rw [Nat.add_mul,Nat.one_mul] at this;omega
          · have := Nat.mul_le_mul_right F.e (show 5+i+1 ≤ 5+k by omega)
            rw [Nat.add_mul,Nat.one_mul] at this;omega
        · have hk' : k=i := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hl|hl
            · have := Nat.mul_le_mul_right F.e (show 5+k+1 ≤ 5+i by omega)
              rw [Nat.add_mul,Nat.one_mul] at this;omega
            · have := Nat.mul_le_mul_right F.e (show 5+i+1 ≤ 5+k by omega)
              rw [Nat.add_mul,Nat.one_mul] at this;omega
          subst hk';omega),if_neg hki]
      have hk2 : phys F.e 5 ≤ phys F.e (5+k)+t := by
        have := Nat.mul_le_mul_right F.e (show 5 ≤ 5+k by omega)
        unfold phys;omega
      obtain ⟨k',hk'⟩ : ∃k',phys F.e (5+k)+t=phys F.e 5+k' := ⟨_,(Nat.add_sub_cancel' hk2).symm⟩
      rw [hk',hz3 k' (by rw [hreg];omega)]
  · intro j hj w hw
    rw [hrow j hj w hw]
    have : j*(n*F.e)+n*F.e ≤ n*(n*F.e) := block_le (M:=n*F.e) hj
    exact hsrc _ (by omega)
  · intro j hj w hw1 hw2
    by_cases hu : w=n*F.e+j*F.e
    · subst hu;rw [if_pos rfl];exact hunit j hj
    · rw [if_neg hu]
      have hb := block_le (M:=2*(n*F.e)) hj
      rw [hrest _ (by
        rintro ⟨j',hj',hw'|hw'⟩
        · rcases Nat.lt_or_ge j' j with hl|hl
          · have := block_le (M:=2*(n*F.e)) hl;omega
          · rcases Nat.lt_or_ge j j' with hl2|hl2
            · have := block_le (M:=2*(n*F.e)) hl2;omega
            · have : j'=j := by omega
              subst this;omega
        · rcases Nat.lt_or_ge j' j with hl|hl
          · have := block_le (M:=2*(n*F.e)) hl
            have : j'*F.e+F.e ≤ n*F.e := block_le (M:=F.e) (lt_of_lt_of_le hl (le_of_lt hj))
            omega
          · rcases Nat.lt_or_ge j j' with hl2|hl2
            · have := block_le (M:=2*(n*F.e)) hl2;omega
            · have : j'=j := by omega
              subst this;omega)]
      exact hzR _ (by omega) (by omega)
  · intro k hk
    rw [hrest k (by
      rintro ⟨j',hj',hw|hw⟩
      · have := block_le (M:=2*(n*F.e)) hj';omega
      · have := block_le (M:=2*(n*F.e)) hj'
        have : j'*F.e+F.e ≤ n*F.e := block_le (M:=F.e) hj'
        omega),hm4,if_neg (by
      have : (5+i)*F.e<(5+2*n)*F.e := Nat.mul_lt_mul_of_pos_right (by omega) hE
      have : 5*F.e ≤ (5+i)*F.e := Nat.mul_le_mul_right _ (by omega)
      have hk' := hk
      unfold phys at hR hk' ⊢;omega),hm3 k hk]
  · intro x hx
    have hx1 : x∉rowRegs := fun h=>hx (by simp only [buildRegs,List.mem_append];exact Or.inr h)
    have hx2 : x≠bI := fun h=>hx (by simp [buildRegs,h])
    have hx3 : x≠bC := fun h=>hx (by simp [buildRegs,h])
    have hx4 : x≠bD := fun h=>hx (by simp [buildRegs,h])
    rw [hv5 x hx1]
    simp only [s4,vars_setArr]
    rw [hv3 x hx2]
    simp only [s2,s1,vars_setVar,if_neg hx3,if_neg hx4]
  · intro a ha
    rw [ha5 a ha]
    simp only [s4,arrs_setArr,if_neg ha]
    rw [ha3 a ha];simp [s2,s1]
  · rw [hl5,hl4]
  · exact hi5.trans hi3
  · exact hou5.trans hou3

end Mathproof.Problem18PairBoundaryOddCoordBuild20261004
end

-- Module 1669/1686: Mathproof.Meta.Problem18PairBoundaryOddCoordIter20261004
section
/-!
# Pair boundary, odd characteristic: one coordinate solve

Iteration `i` builds the system, runs the certified augmented Gaussian
coordinate solver, and copies the negated coordinates of `e_i` (relative to the
rows of the Krylov table) into row `i` of the block `Cn`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mathproof.Problem18PairBoundaryOddCoordIter20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryCopy20261004 (segCopy getD_set_self getD_set_ne)
open Mathproof.Problem18PairBoundaryOddTools20261004
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddCoordBuild20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen)

abbrev qN : Problem18ClaudeIMPAxpy20261001.RNames := Problem18ConcreteSolverNames20261002.names.q

theorem qN_valid : qN.Valid canonical := Problem18ConcreteSolverNames20261002.names_valid.q

theorem qN_ws : qN.WS=wsR := rfl

/-- `phys(5+n)`: the first output slot of the solver. -/
def outS : SizeExpr := SizeExpr.add (SizeExpr.lit 5) SizeExpr.dim
/-- `phys(sCn)+i*n*e`: row `i` of `Cn`. -/
def cnRow : Expr := .bin .add (byteE sCnS) (.bin .mul (.bin .mul (.var cI) nE') eE)

noncomputable def iter : Com :=
  .seq build <|
  .seq (.assign qN.N (.bin .add nE' nE')) <|
  .seq (.assign qN.n nE') <|
  .seq (.assign qN.c nE') <|
  .seq (Problem18IMPConcreteElimination20261001.reduceProgram qN) <|
  .seq (.assign gC (.bin .mul nE' eE)) <|
  .seq (.assign gS (byteE outS)) <|
  .seq (.assign gD cnRow) <|
  .seq (segCopy canonical.mem canonical.mem gI gC gS gD)
    (.assign cI (.bin .add (.var cI) (.lit 1)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Slots survive a memory update that only writes canonical digits outside the modulus. -/
theorem slots_of_words {WS : String} {S B : Nat} {σ τ : Env}
    (hs : Slots F canonical WS S B σ)
    (hlen : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hscr : τ.arrs canonical.scratch=σ.arrs canonical.scratch)
    (he : τ.vars canonical.e=σ.vars canonical.e) (hp : τ.vars canonical.p=σ.vars canonical.p)
    (hm : τ.vars canonical.modBase=σ.vars canonical.modBase)
    (hx : τ.vars canonical.exp=σ.vars canonical.exp) (hw : τ.vars WS=σ.vars WS)
    (hmod : ∀k<F.e,(τ.arrs canonical.mem).getD (σ.vars canonical.modBase+k) 0=
      (σ.arrs canonical.mem).getD (σ.vars canonical.modBase+k) 0)
    (hword : ∀k,(τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0 ∨
      (τ.arrs canonical.mem).getD k 0<F.p) :
    Slots F canonical WS S B τ := by
  have hbase : Base F canonical B τ := {
    names:=hs.base.names
    degree:=he.trans hs.base.degree
    prime:=hp.trans hs.base.prime
    arithmetic_word:=hs.base.arithmetic_word
    inverse_word:=hs.base.inverse_word
    memory_word:=by rw [hlen];exact hs.base.memory_word
    scratch_word:=by rw [hscr];exact hs.base.scratch_word
    scratch_fit:=by rw [hscr];exact hs.base.scratch_fit
    modulus_fit:=by rw [hm,hlen];exact hs.base.modulus_fit
    modulus_value:=by
      intro i;rw [hm,hmod i.val i.isLt];exact hs.base.modulus_value i
    exp_word:=by rw [hx];exact hs.base.exp_word
    priv:=hs.base.priv }
  refine ⟨hbase,hs.ws_reg,by rw [hw,hlen];exact hs.fit,by rw [hm,hw];exact hs.modulus_apart,?_,
    hs.slots_word⟩
  intro s hss i
  unfold slice
  rw [hw]
  rcases hword (σ.vars WS+s*F.e+i.val) with h|h
  · rw [h];exact hs.canon s hss i
  · exact h

theorem decode_slot_unit {σ : Env} {base : Nat}
    (h : ∀t<F.e,(σ.arrs canonical.mem).getD (base+t) 0=(if t=0 then 1 else 0)) :
    decode F (slice F σ canonical base)=1 := by
  have : slice F σ canonical base=fun t : Fin F.e=>if t.val=0 then 1 else 0 := by
    funext t;unfold slice;exact h t.val t.isLt
  rw [this];exact Mathproof.Problem18P351ClaudeMatrixPower20261003.decode_unit F

theorem decode_slot_zero {σ : Env} {base : Nat}
    (h : ∀t<F.e,(σ.arrs canonical.mem).getD (base+t) 0=0) :
    decode F (slice F σ canonical base)=0 := by
  have : slice F σ canonical base=fun _ : Fin F.e=>0 := by
    funext t;unfold slice;exact h t.val t.isLt
  rw [this];exact Mathproof.Problem18P351ClaudeMatrixPower20261003.decode_zeros F

open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPReduce20261001
open Problem18EliminationCoordinates20260929 Problem18ArrayElimination20260929

theorem restRows_eq (g : Nat → K) (n : Nat) (v : Fin n → Fin n → K)
    (hl : ∀j:Fin n,∀k:Fin n,g (rowStart (n+n) j.val+k.val)=v j k)
    (hr : ∀j:Fin n,∀k:Fin n,g (rowStart (n+n) j.val+(n+k.val))=if k=j then 1 else 0) :
    restRows g (n+n) n 0=(rows v).map read := by
  unfold restRows rows
  apply List.ext_getElem
  · simp
  · intro t h1 h2
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange,Nat.zero_add]
    funext k
    have ht : t<n := by simpa using h1
    unfold rowVec augmented
    simp only [read_ofFn]
    refine Fin.addCases (fun k=>?_) (fun k=>?_) k
    · simp only [Fin.addCases_left,Fin.coe_castAdd]
      exact hl ⟨t,ht⟩ k
    · simp only [Fin.addCases_right,Fin.coe_natAdd]
      rw [hr ⟨t,ht⟩ k,Pi.single_apply]
      simp [Fin.cast_mk]

theorem rowVec_query (g : Nat → K) (n : Nat) (x : Fin n → K)
    (hq1 : ∀k:Fin n,g (5+k.val)=x k) (hq2 : ∀k:Fin n,g (5+(n+k.val))=0) :
    rowVec g 5 (n+n)=read (query (m:=n) x) := by
  funext k
  unfold rowVec query
  simp only [read_ofFn]
  refine Fin.addCases (fun k=>?_) (fun k=>?_) k
  · simp only [Fin.addCases_left,Fin.coe_castAdd];exact hq1 k
  · simp only [Fin.addCases_right,Fin.coe_natAdd,Pi.zero_apply];exact hq2 k

theorem slot_word_lt {B n : Nat} {σ : Env}
    (hs : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hws : σ.vars wsR=F.e+1) (hlen : (σ.arrs canonical.mem).length=memLen n F.e) :
    ∀k,F.e+1 ≤ k → k < memLen n F.e → (σ.arrs canonical.mem).getD k 0<F.p := by
  intro k hk1 hk2
  have hE := F.degree_pos
  obtain ⟨s,t,ht,rfl⟩ : ∃s t,t<F.e ∧ k=F.e+1+s*F.e+t :=
    ⟨(k-(F.e+1))/F.e,(k-(F.e+1))%F.e,Nat.mod_lt _ hE,by
      have:=Nat.div_add_mod (k-(F.e+1)) F.e;rw [Nat.mul_comm] at this;pomega⟩
  have hsS : s<Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    by_contra hc
    have : Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e ≤ s*F.e :=
      Nat.mul_le_mul_right _ (by pomega)
    unfold memLen at hk2;pomega
  have := hs.canon s hsS ⟨t,ht⟩
  unfold slice at this
  rw [hws] at this
  exact this

theorem unit_pos {E a b t : Nat} (hE : 0<E) (ht : t<E) : a*E+t=b*E ↔ a=b ∧ t=0 := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with hl|hl|hl
    · have := Nat.mul_le_mul_right E (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this;pomega
    · subst hl;pomega
    · have := Nat.mul_le_mul_right E (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this;pomega
  · rintro ⟨rfl,rfl⟩;rfl

theorem val_phys {s : Nat} {σ : Env} (hws : σ.vars wsR=F.e+1) :
    val F canonical wsR σ s=decode F (slice F σ canonical (phys F.e s)) := by
  unfold Problem18ClaudeIMPSlots20261001.val phys;rw [hws]

def iterRegs : List String :=
  buildRegs++[qN.N,qN.n,qN.c,gC,gS,gD,gI,cI]++qN.moving

noncomputable def iterCost (n : Nat) : Nat :=
  buildCost n F.e+3*(nE'.size+nE'.size+4)+
    1200*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+n+1)*(n+1)^2+
    40+(byteE outS).size+cnRow.size+20*(n*F.e)+20

theorem iter_run {B n i : Nat} (σ : Env)
    (hs : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hws : σ.vars wsR=F.e+1) (hlen : (σ.arrs canonical.mem).length=memLen n F.e)
    (hz : val F canonical wsR σ 0=0)
    (hc : σ.vars colsR=n) (hi : σ.vars cI=i) (hin : i<n)
    (hbT : majorant (byteS sTAS) n F.e<B) (hbR : majorant (byteS row0S) n F.e<B)
    (h2n : majorant twoNS n F.e<B) (hb5 : majorant (byteS (SizeExpr.lit 5)) n F.e<B)
    (hrg : majorant regionS n F.e<B) (hbo : majorant (byteS outS) n F.e<B)
    (hbC : majorant (byteS sCnS) n F.e<B) :
    ∃τ,Run B iter σ τ (iterCost F n) ∧
      Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ ∧
      τ.vars wsR=F.e+1 ∧ (τ.arrs canonical.mem).length=memLen n F.e ∧
      val F canonical wsR τ 0=0 ∧ τ.vars colsR=n ∧ τ.vars cI=i+1 ∧
      (∀j:Fin n,val F canonical wsR τ (sCn n+i*n+j.val)=
        -read (coordinates (fun a b : Fin n=>val F canonical wsR σ (sTA n+a.val*n+b.val))
          (fun k : Fin n=>if k.val=i then 1 else 0)) j) ∧
      (∀s,r0 n ≤ s → s<Problem18IMPBoundaryCyclicLayout20261002.slots n →
        (s < sCn n+i*n ∨ sCn n+i*n+n ≤ s) → val F canonical wsR τ s=val F canonical wsR σ s) ∧
      (∀x,x∉regNames canonical → x∉iterRegs → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have he : σ.vars canonical.e=F.e := hs.base.degree
  have hpB : F.p<B := by have h:=hs.base.arithmetic_word;nlinarith
  have hp2 := F.prime.two_le
  have hLB : memLen n F.e<B := by have:=hs.base.memory_word;rw [hlen] at this;exact this
  obtain ⟨_,_,hEnd⟩:=layout_facts n
  have hEndE := Nat.mul_le_mul_right F.e hEnd
  have hsTA : sTA n+n*n ≤ oddEnd n := by unfold sTA oddEnd r0;pomega
  have hsTAE := Nat.mul_le_mul_right F.e hsTA
  rw [Nat.add_mul] at hsTAE
  have hRS0 : 5+2*n+n*(2*n) ≤ sTA n := by unfold sTA r0;nlinarith
  have hRSE := Nat.mul_le_mul_right F.e hRS0
  have hnnE : n*n*F.e ≤ memLen n F.e := by unfold memLen;pomega
  have hnS : n ≤ sTA n := by unfold sTA r0;pomega
  have hnSE := Nat.mul_le_mul_right F.e hnS
  have hnE1 : n*F.e ≤ memLen n F.e := by unfold memLen;pomega
  have hin2 : i*n ≤ n*n := Nat.mul_le_mul_right _ hin.le
  have hnnle : n*n ≤ n*n*F.e := Nat.le_mul_of_pos_right _ hE
  have hin3 : i*n*F.e+n*F.e ≤ n*n*F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.mul_le_mul_right n (Nat.succ_le_of_lt hin))
    rw [Nat.succ_mul,Nat.add_mul] at this;exact this
  simp only [Nat.add_mul] at hRSE
  have hcm1 : n*(2*n)*F.e=n*(2*(n*F.e)) := by ring
  have hcm2 : n*n*F.e=n*(n*F.e) := by ring
  have hR : phys F.e (5+2*n)=phys F.e (5+2*n) := rfl
  have hRS : phys F.e (5+2*n)+n*(2*(n*F.e)) ≤ phys F.e (sTA n) := by
    unfold phys;rw [← hcm1];nlinarith [Nat.mul_le_mul_right F.e hRS0]
  have hSL : phys F.e (sTA n)+n*(n*F.e) ≤ (σ.arrs canonical.mem).length := by
    rw [hlen];unfold phys memLen;rw [← hcm2];pomega
  have hwB : ∀k,phys F.e (sTA n) ≤ k → k<(σ.arrs canonical.mem).length →
      (σ.arrs canonical.mem).getD k 0<B := by
    intro k hk1 hk2
    have := slot_word_lt F hs hws hlen k (by unfold phys at hk1;pomega) (by rw [← hlen];exact hk2)
    pomega
  obtain ⟨σ1,r1,hq1,hrow1,hunit1,hout1,hv1,ha1,hl1,hi1,ho1⟩:=build_run F (B:=B) (n:=n) (i:=i)
    (R:=phys F.e (5+2*n)) (S:=phys F.e (sTA n)) σ hc he hi hin rfl rfl hSL hRS
    (by rw [hlen];exact hLB) hwB hbT hbR h2n hb5 hrg
  have hvb : ∀x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp,wsR,colsR,cI],
      σ1.vars x=σ.vars x := by
    intro x hx;exact hv1 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hmod0 : σ.vars canonical.modBase+F.e ≤ F.e := by
    rcases hs.modulus_apart with h|h
    · rw [hws] at h;pomega
    · have := hs.base.modulus_fit
      rw [hws] at h;rw [hlen] at this;unfold memLen at this;pomega
  have hq5 : phys F.e 5=F.e+1+5*F.e := rfl
  have hR2 : phys F.e (5+2*n)=phys F.e 5+2*n*F.e := by unfold phys;ring
  have hwords1 : ∀k,(σ1.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0 ∨
      (σ1.arrs canonical.mem).getD k 0<F.p := by
    intro k
    by_cases hk : k<phys F.e 5 ∨ phys F.e (5+2*n)+n*(2*(n*F.e)) ≤ k
    · exact Or.inl (hout1 k hk)
    · right
      push_neg at hk
      by_cases hkq : k<phys F.e (5+2*n)
      · obtain ⟨q,t,ht,hkq'⟩ : ∃q t,t<F.e ∧ k=phys F.e 5+q*F.e+t :=
          ⟨(k-phys F.e 5)/F.e,(k-phys F.e 5)%F.e,Nat.mod_lt _ hE,by
            have:=Nat.div_add_mod (k-phys F.e 5) F.e;rw [Nat.mul_comm] at this;pomega⟩
        have hq : q<2*n := by
          by_contra hc0
          have : 2*n*F.e ≤ q*F.e := Nat.mul_le_mul_right _ (by pomega)
          pomega
        have := hq1 q hq t ht
        rw [show phys F.e (5+q)+t=k by rw [hkq'];unfold phys;ring] at this
        rw [this];split <;> pomega
      · obtain ⟨j,w,hw,hkr⟩ : ∃j w,w<2*(n*F.e) ∧ k=phys F.e (5+2*n)+j*(2*(n*F.e))+w := by
          have hpos : 0<2*(n*F.e) := by
            rcases Nat.eq_zero_or_pos n with h0|h0
            · subst h0;simp at hk;pomega
            · positivity
          exact ⟨(k-phys F.e (5+2*n))/(2*(n*F.e)),(k-phys F.e (5+2*n))%(2*(n*F.e)),
            Nat.mod_lt _ hpos,by
              have:=Nat.div_add_mod (k-phys F.e (5+2*n)) (2*(n*F.e))
              rw [Nat.mul_comm] at this;pomega⟩
        have hj : j<n := by
          by_contra hc0
          have : n*(2*(n*F.e)) ≤ j*(2*(n*F.e)) := Nat.mul_le_mul_right _ (by pomega)
          pomega
        rw [hkr]
        by_cases hwn : w<n*F.e
        · rw [hrow1 j hj w hwn]
          have hb := block_le (M:=n*F.e) hj
          exact slot_word_lt F hs hws hlen _ (by unfold phys;nlinarith)
            (by have:=hSL;rw [hlen] at this;pomega)
        · rw [hunit1 j hj w (by pomega) hw];split <;> pomega
  have hS1 : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ1 :=
    slots_of_words F hs (by rw [hl1]) (ha1 _ (by decide))
      (hvb _ (by simp)) (hvb _ (by simp)) (hvb _ (by simp)) (hvb _ (by simp)) (hvb _ (by simp))
      (by intro k hk;exact hout1 _ (Or.inl (by unfold phys;pomega))) hwords1
  have hws1 : σ1.vars wsR=F.e+1 := (hvb _ (by simp)).trans hws
  -- slot values after the build
  have hval1 : ∀s,val F canonical wsR σ1 s=decode F (slice F σ1 canonical (phys F.e s)) :=
    fun s=>val_phys F hws1
  have hval0 : ∀s,val F canonical wsR σ s=decode F (slice F σ canonical (phys F.e s)) :=
    fun s=>val_phys F hws
  have hz1 : val F canonical wsR σ1 0=0 := by
    rw [hval1,← hz,hval0];congr 1;funext t;unfold slice
    exact hout1 _ (Or.inl (by unfold phys;have:=t.isLt;pomega))
  have hq1v : ∀k<2*n,val F canonical wsR σ1 (5+k)=if k=i then 1 else 0 := by
    intro k hk
    rw [hval1]
    by_cases hki : k=i
    · rw [if_pos hki];apply decode_slot_unit
      intro t ht;rw [hq1 k hk t ht];simp [hki]
    · rw [if_neg hki];apply decode_slot_zero
      intro t ht;rw [hq1 k hk t ht];simp [hki]
  have hrowv : ∀j:Fin n,∀k:Fin n,val F canonical wsR σ1
      (Problem18ClaudeIMPPivot20261001.rowStart (n+n) j.val+k.val)=
      val F canonical wsR σ (sTA n+j.val*n+k.val) := by
    intro j k
    rw [hval1,hval0];congr 1;funext t;unfold slice
    have hk:=k.isLt;have ht:=t.isLt
    have hkE : k.val*F.e+t.val<n*F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this;pomega
    have h1 := hrow1 j.val j.isLt (k.val*F.e+t.val) hkE
    rw [show phys F.e (Problem18ClaudeIMPPivot20261001.rowStart (n+n) j.val+k.val)+t.val=
      phys F.e (5+2*n)+j.val*(2*(n*F.e))+(k.val*F.e+t.val) by
        unfold phys Problem18ClaudeIMPPivot20261001.rowStart;ring,h1]
    congr 1;unfold phys;ring
  have hunitv : ∀j:Fin n,∀k:Fin n,val F canonical wsR σ1
      (Problem18ClaudeIMPPivot20261001.rowStart (n+n) j.val+(n+k.val))=
      if k=j then 1 else 0 := by
    intro j k
    rw [hval1]
    have hk:=k.isLt
    have hpos : ∀t<F.e,phys F.e (Problem18ClaudeIMPPivot20261001.rowStart (n+n) j.val+(n+k.val))+t=
        phys F.e (5+2*n)+j.val*(2*(n*F.e))+((n+k.val)*F.e+t) := by
      intro t ht;unfold phys Problem18ClaudeIMPPivot20261001.rowStart;ring
    have hw : ∀t<F.e,n*F.e ≤ (n+k.val)*F.e+t ∧ (n+k.val)*F.e+t<2*(n*F.e) := by
      intro t ht
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this
      constructor <;> nlinarith
    by_cases hkj : k=j
    · rw [if_pos hkj];apply decode_slot_unit
      intro t ht
      rw [hpos t ht,hunit1 j.val j.isLt _ (hw t ht).1 (hw t ht).2]
      have := unit_pos (a:=n+k.val) (b:=n+j.val) (t:=t) hE ht
      by_cases ht0 : t=0
      · rw [if_pos (by rw [show n*F.e+j.val*F.e=(n+j.val)*F.e by ring];exact this.mpr ⟨by rw [hkj],ht0⟩),
          if_pos ht0]
      · rw [if_neg (by rw [show n*F.e+j.val*F.e=(n+j.val)*F.e by ring];intro h;exact ht0 (this.mp h).2),
          if_neg ht0]
    · rw [if_neg hkj];apply decode_slot_zero
      intro t ht
      rw [hpos t ht,hunit1 j.val j.isLt _ (hw t ht).1 (hw t ht).2]
      have := unit_pos (a:=n+k.val) (b:=n+j.val) (t:=t) hE ht
      have hne : ¬(n+k.val)*F.e+t=n*F.e+j.val*F.e := by
        rw [show n*F.e+j.val*F.e=(n+j.val)*F.e by ring];intro h
        exact hkj (Fin.ext (by have := (this.mp h).1;pomega))
      rw [if_neg hne]
  have hnB : n<B := by
    have : n ≤ n*F.e := Nat.le_mul_of_pos_right n hE
    unfold memLen at hLB;nlinarith
  have hc1 : σ1.vars colsR=n := (hvb _ (by simp)).trans hc
  have he1 : σ1.vars canonical.e=F.e := (hvb _ (by simp)).trans he
  have hi1 : σ1.vars cI=i := (hvb _ (by simp)).trans hi
  -- solver parameters
  let σa:=σ1.setVar qN.N (n+n)
  let σb:=σa.setVar qN.n n
  let σ2:=σb.setVar qN.c n
  have ra : Run B (.assign qN.N (.bin .add nE' nE')) σ1 σa (1+(Expr.bin .add nE' nE').size) :=
    Run.assign (evalB_bin (op:=.add) (var_eval hc1 hnB) (var_eval hc1 hnB) (by show n+n<B;nlinarith))
  have hca : σa.vars colsR=n := by simp only [σa];rw [setVar_cols (by decide)];exact hc1
  have rb : Run B (.assign qN.n nE') σa σb (1+nE'.size) := Run.assign (var_eval hca hnB)
  have hcb : σb.vars colsR=n := by simp only [σb];rw [setVar_cols (by decide)];exact hca
  have rc : Run B (.assign qN.c nE') σb σ2 (1+nE'.size) := Run.assign (var_eval hcb hnB)
  have hS2 : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ2 := by
    have h1:=Slots.setVar F canonical hS1 (x:=qN.N) (by decide) (by decide) (n+n)
    have h2:=Slots.setVar F canonical h1 (x:=qN.n) (by decide) (by decide) n
    exact Slots.setVar F canonical h2 (x:=qN.c) (by decide) (by decide) n
  have hv2 : ∀s,val F canonical wsR σ2 s=val F canonical wsR σ1 s := by
    intro s;simp only [σ2,σb,σa]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
  let v : Fin n → Fin n → K := fun a b=>val F canonical wsR σ (sTA n+a.val*n+b.val)
  let x : Fin n → K := fun k=>if k.val=i then 1 else 0
  have hfit : Problem18ClaudeIMPPivot20261001.rowStart (n+n) n ≤
      Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    unfold Problem18ClaudeIMPPivot20261001.rowStart;unfold oddEnd r0 at hEnd;nlinarith
  obtain ⟨σ3,r3,hS3,hout3,hfr3,hvar3,harr3,hi3,ho3⟩:=
    Problem18IMPCoordinates20261001.coordinates_framed_polynomial F qN qN_valid hS2 v x
      (by simp (config := {decide := true}) [σ2,σb,σa,qN,Problem18ConcreteSolverNames20261002.names])
      (by simp (config := {decide := true}) [σ2,σb,σa,qN,Problem18ConcreteSolverNames20261002.names])
      (by simp [σ2]) hfit (by rw [qN_ws,hv2];exact hz1) hnB
      (by
        apply restRows_eq
        · intro j k;rw [qN_ws,hv2];exact hrowv j k
        · intro j k;rw [qN_ws,hv2];exact hunitv j k)
      (by
        apply rowVec_query
        · intro k;rw [qN_ws,hv2,hq1v k.val (by pomega)]
        · intro k;rw [qN_ws,hv2,hq1v (n+k.val) (by pomega),if_neg (by pomega)])
  have hws3 : σ3.vars wsR=F.e+1 := by
    rw [hvar3 _ (by decide) (by decide)];simp [σ2,σb,σa];exact hws1
  have hc3 : σ3.vars colsR=n := by
    rw [hvar3 _ (by decide) (by decide)];simp only [σ2];rw [setVar_cols (by decide)];exact hcb
  have hi3' : σ3.vars cI=i := by
    rw [hvar3 _ (by decide) (by decide)]
    simp (config := {decide := true}) [σ2,σb,σa,qN,Problem18ConcreteSolverNames20261002.names]
    exact hi1
  have he3 : σ3.vars canonical.e=F.e := hS3.base.degree
  have hl3 : (σ3.arrs canonical.mem).length=memLen n F.e := by
    rw [(run_frame r3).2.2.1 canonical.mem];simp [σ2,σb,σa];rw [hl1,hlen]
  rw [qN_ws] at hS3
  have hfr3' : ∀ s<Problem18IMPBoundaryCyclicLayout20261002.slots n,
      (s=0 ∨ Problem18ClaudeIMPPivot20261001.rowStart (n+n) n ≤ s) →
      val F canonical wsR σ3 s=val F canonical wsR σ2 s := hfr3
  -- copy the negated coordinates into row i of Cn
  let σ4:=σ3.setVar gC (n*F.e)
  have r4 : Run B (.assign gC (.bin .mul nE' eE)) σ3 σ4 4 :=
    Run.assign (evalB_bin (op:=.mul) (var_eval hc3 hnB) (var_eval he3 (by pomega))
      (by show n*F.e<B;pomega))
  have hc4 : σ4.vars colsR=n := by simp only [σ4];rw [setVar_cols (by decide)];exact hc3
  have he4 : σ4.vars canonical.e=F.e := by simp only [σ4];rw [setVar_e (by decide)];exact he3
  have hvo : value outS n F.e=5+n := rfl
  let σ5:=σ4.setVar gS (phys F.e (5+n))
  have r5 : Run B (.assign gS (byteE outS)) σ4 σ5 (1+(byteE outS).size) :=
    Run.assign (by have:=byteEval outS hc4 he4 hbo;rwa [hvo] at this)
  have hc5 : σ5.vars colsR=n := by simp only [σ5];rw [setVar_cols (by decide)];exact hc4
  have he5 : σ5.vars canonical.e=F.e := by simp only [σ5];rw [setVar_e (by decide)];exact he4
  have hi5 : σ5.vars cI=i := by
    simp only [σ5,σ4];rw [vars_setVar,vars_setVar,if_neg (by decide),if_neg (by decide)];exact hi3'
  have hcnB : phys F.e (sCn n)+i*n*F.e+n*F.e ≤ memLen n F.e := by
    have h1 : sCn n+n*n ≤ oddEnd n := by unfold sCn oddEnd r0;pomega
    have h2 := Nat.mul_le_mul_right F.e (h1.trans hEnd)
    rw [Nat.add_mul] at h2
    unfold phys memLen;pomega
  let σ6:=σ5.setVar gD (phys F.e (sCn n)+i*n*F.e)
  have r6 : Run B (.assign gD cnRow) σ5 σ6 (1+cnRow.size) := by
    apply Run.assign
    have hb := byteEval sCnS hc5 he5 hbC
    rw [v_sCn] at hb
    have hinB : i<B := by pomega
    exact evalB_bin (op:=.add) hb
      (evalB_bin (op:=.mul) (evalB_bin (op:=.mul) (var_eval hi5 hinB) (var_eval hc5 hnB)
        (by show i*n<B;pomega)) (var_eval he5 (by pomega)) (by show i*n*F.e<B;pomega))
      (by show phys F.e (sCn n)+i*n*F.e<B;pomega)
  have hmem6 : σ6.arrs canonical.mem=σ3.arrs canonical.mem := rfl
  have hS6 : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ6 := by
    have h1:=Slots.setVar F canonical hS3 (x:=gC) (by decide) (by decide) (n*F.e)
    have h2:=Slots.setVar F canonical h1 (x:=gS) (by decide) (by decide) (phys F.e (5+n))
    exact Slots.setVar F canonical h2 (x:=gD) (by decide) (by decide) _
  have hws6 : σ6.vars wsR=F.e+1 := by simp [σ6,σ5,σ4];exact hws3
  have hsrcB : phys F.e (5+n)+n*F.e ≤ phys F.e (sCn n)+i*n*F.e := by
    have h5 : 5+n+n ≤ sCn n := by unfold sCn r0;pomega
    have := Nat.mul_le_mul_right F.e h5
    unfold phys;rw [Nat.add_mul,Nat.add_mul] at this;rw [Nat.add_mul];pomega
  obtain ⟨σ7,r7,hcp7,hout7,ha7,hl7,hv7,hi7,ho7⟩:=segCopySame_run (a:=canonical.mem) (idx:=gI)
    (cnt:=gC) (sb:=gS) (db:=gD) (by decide) (by decide) (by decide) (B:=B) (n:=n*F.e)
    (sourceBase:=phys F.e (5+n)) (targetBase:=phys F.e (sCn n)+i*n*F.e) σ6
    (by pomega) (by simp [σ6,σ5,σ4,gC,gS,gD]) (by simp [σ6,σ5,gS,gD])
    (by simp [σ6]) (by pomega) (by pomega) (by rw [hmem6,hl3];pomega) (by rw [hmem6,hl3];pomega)
    (Or.inl hsrcB)
    (by
      intro k hk
      have := slot_word_lt F hS6 hws6 (by rw [hmem6];exact hl3) (phys F.e (5+n)+k)
        (by unfold phys;pomega) (by pomega)
      pomega)
  let τ:=σ7.setVar cI (i+1)
  have r8 : Run B (.assign cI (.bin .add (.var cI) (.lit 1))) σ7 τ 4 := by
    apply Run.assign
    have : σ7.vars cI=i := by rw [hv7 _ (by decide)];simp [σ6];exact hi5
    exact evalB_bin (op:=.add) (var_eval this (by pomega)) (evalB_lit (by pomega)) (by show i+1<B;pomega)
  have hl6 : (σ6.arrs canonical.mem).length=memLen n F.e := by rw [hmem6];exact hl3
  have hS7 : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ7 := by
    apply slots_of_words F hS6 hl7 (ha7 _ (by decide)) (hv7 _ (by decide)) (hv7 _ (by decide))
      (hv7 _ (by decide)) (hv7 _ (by decide)) (hv7 _ (by decide))
    · intro k hk
      have hm0 := hS6.base.modulus_fit
      have hmod6 : σ6.vars canonical.modBase+F.e ≤ F.e := by
        rcases hS6.modulus_apart with h|h
        · rw [hws6] at h;pomega
        · rw [hws6] at h;rw [hl6] at hm0;unfold memLen at hm0;pomega
      exact hout7 _ (Or.inl (by unfold phys;pomega))
    · intro k
      by_cases hk : phys F.e (sCn n)+i*n*F.e ≤ k ∧ k<phys F.e (sCn n)+i*n*F.e+n*F.e
      · right
        obtain ⟨w,rfl⟩ : ∃w,k=phys F.e (sCn n)+i*n*F.e+w := ⟨k-(phys F.e (sCn n)+i*n*F.e),by pomega⟩
        rw [hcp7 w (by pomega)]
        exact slot_word_lt F hS6 hws6 hl6 _ (by unfold phys;pomega) (by pomega)
      · left;exact hout7 k (by pomega)
  have hτS : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ :=
    Slots.setVar F canonical hS7 (by decide) (by decide) (i+1)
  have hws7 : σ7.vars wsR=F.e+1 := by rw [hv7 _ (by decide)];exact hws6
  have hτws : τ.vars wsR=F.e+1 := by simp only [τ];rw [vars_setVar,if_neg (by decide)];exact hws7
  have hvτ : ∀s,val F canonical wsR τ s=val F canonical wsR σ7 s := fun s=>val_setVar F canonical (by decide) σ7 _ s
  have hv76 : ∀s,(phys F.e s+F.e ≤ phys F.e (sCn n)+i*n*F.e ∨
      phys F.e (sCn n)+i*n*F.e+n*F.e ≤ phys F.e s) →
      val F canonical wsR σ7 s=val F canonical wsR σ6 s := by
    intro s hs
    rw [val_phys F hws7,val_phys F hws6];congr 1;funext t;unfold slice
    exact hout7 _ (by have:=t.isLt;pomega)
  have hv63 : ∀s,val F canonical wsR σ6 s=val F canonical wsR σ3 s := by
    intro s;simp only [σ6,σ5,σ4]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
  have hSn : 0<Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    unfold oddEnd r0 at hEnd;pomega
  refine ⟨τ,?_,hτS,hτws,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hall:=r1.seq (ra.seq (rb.seq (rc.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8))))))))
    refine hall.mono ?_
    unfold iterCost
    simp only [Expr.size,nE'] at *
    pomega
  · simp only [τ,arrs_setVar];rw [hl7];exact hl6
  · rw [hvτ,hv76 0 (Or.inl (by
      have h1 : 1 ≤ sCn n := by unfold sCn r0;pomega
      have := Nat.mul_le_mul_right F.e h1
      unfold phys;pomega)),hv63,hfr3' 0 hSn (Or.inl rfl),hv2];exact hz1
  · simp only [τ];rw [setVar_cols (by decide),hv7 _ (by decide)]
    simp only [σ6];rw [setVar_cols (by decide)];exact hc5
  · simp [τ]
  · intro j
    rw [hvτ,← hout3 j,qN_ws,val_phys F hws7,val_phys F hws3]
    congr 1;funext t;unfold slice
    have hj:=j.isLt;have ht:=t.isLt
    have hjE : j.val*F.e+t.val<n*F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at this;pomega
    have := hcp7 (j.val*F.e+t.val) hjE
    rw [show phys F.e (sCn n+i*n+j.val)+t.val=phys F.e (sCn n)+i*n*F.e+(j.val*F.e+t.val) by
      unfold phys;ring,this,hmem6]
    congr 1;unfold phys;ring
  · intro s hs1 hs2 hs3
    rw [hvτ,hv76 s (by
      rcases hs3 with h|h
      · left
        have := Nat.mul_le_mul_right F.e (show s+1 ≤ sCn n+i*n by pomega)
        unfold phys;rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at this;
        rw [show i*n*F.e=(i*n)*F.e from rfl];pomega
      · right
        have := Nat.mul_le_mul_right F.e h
        unfold phys;rw [Nat.add_mul,Nat.add_mul] at this;pomega),hv63]
    have hrs : Problem18ClaudeIMPPivot20261001.rowStart (n+n) n ≤ s := by
      unfold Problem18ClaudeIMPPivot20261001.rowStart;unfold r0 at hs1;nlinarith
    rw [hfr3' s hs2 (Or.inr hrs),hv2,val_phys F hws1,val_phys F hws]
    congr 1;funext t;unfold slice
    apply hout1;right
    have key : (5+2*n)*F.e+n*(2*(n*F.e)) ≤ s*F.e := by
      unfold Problem18ClaudeIMPPivot20261001.rowStart at hrs
      rw [show (5+2*n)*F.e+n*(2*(n*F.e))=(5+(n+n)+n*(n+n))*F.e by ring]
      exact Nat.mul_le_mul_right F.e hrs
    unfold phys;have:=t.isLt;pomega
  · intro x hx1 hx2
    have hn : ∀y∈iterRegs,x≠y := fun y hy h=>hx2 (h ▸ hy)
    simp only [τ];rw [vars_setVar,if_neg (hn cI (by simp [iterRegs]))]
    rw [hv7 x (hn gI (by simp [iterRegs]))]
    simp only [σ6,σ5,σ4,vars_setVar,if_neg (hn gD (by simp [iterRegs])),
      if_neg (hn gS (by simp [iterRegs])),if_neg (hn gC (by simp [iterRegs]))]
    rw [hvar3 x hx1 (fun h=>hx2 (by simp only [iterRegs,List.mem_append];exact Or.inr h))]
    simp only [σ2,σb,σa,vars_setVar,if_neg (hn qN.c (by simp [iterRegs])),
      if_neg (hn qN.n (by simp [iterRegs])),if_neg (hn qN.N (by simp [iterRegs]))]
    exact hv1 x (fun h=>hx2 (by simp only [iterRegs,List.mem_append];exact Or.inl (Or.inl h)))
  · intro a h1 h2
    simp only [τ,arrs_setVar];rw [ha7 a h1]
    simp only [σ6,σ5,σ4,arrs_setVar];rw [harr3 a h1 h2]
    simp only [σ2,σb,σa,arrs_setVar];exact ha1 a h1
  · exact hi7.trans (hi3.trans (by assumption))
  · exact ho7.trans (ho3.trans ho1)

end Mathproof.Problem18PairBoundaryOddCoordIter20261004
end

-- Module 1670/1686: Mathproof.Meta.Problem18PairBoundaryOddProducts20261004
section
/-!
# Pair boundary, odd characteristic: gap repair and slot-matrix bridges
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryOddProducts20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddAssign20261004
open Mathproof.Problem18PairBoundaryTransfer20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen zeroGap)
open Mathproof.Problem18PairBoundaryCopy20261004 (getD_set_self getD_set_ne)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The slot matrix with top-left slot `s`. -/
noncomputable def smat (σ : Env) (n s : Nat) : Matrix (Fin n) (Fin n) K :=
  fun i j=>val F canonical wsR σ (s+i.val*n+j.val)

theorem matrix_eq_smat {σ : Env} {n s : Nat} (hws : σ.vars wsR=F.e+1) :
    Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars wsR+s*F.e) n n=smat F σ n s := by
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix smat Problem18ClaudeIMPSlots20261001.val
    Problem18IMPMatrixMemory20261001.address
  congr 2;rw [hws];ring

/-- Gap repair: the gap word is cleared and the full canonical-memory invariant holds. -/
theorem gapFix_run {B S : Nat} {σ : Env} (hs : Slots F canonical wsR S B σ)
    (hws : σ.vars wsR=F.e+1) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e) :
    ∃τ,Run B zeroGap σ τ 3 ∧ ValidMemory F B τ ∧ Slots F canonical wsR S B τ ∧
      (∀s,val F canonical wsR τ s=val F canonical wsR σ s) ∧
      τ.vars=σ.vars ∧ (∀a,a≠canonical.mem → τ.arrs a=σ.arrs a) ∧
      (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have he : σ.vars canonical.e=F.e := hs.base.degree
  have hB : F.e+1<B := by
    have h1:=hs.base.memory_word
    rw [hlen] at h1;omega
  have hl : F.e<(σ.arrs canonical.mem).length := by rw [hlen];omega
  let τ:=σ.setArr canonical.mem F.e 0
  have hr : Run B zeroGap σ τ 3 := by
    have h:=Run.store (a:=canonical.mem) (B:=B) (σ:=σ)
      (by rw [evalB_var (by rw [he];omega),he]) (evalB_lit (by omega : 0<B)) hl
    simpa [zeroGap,Expr.size] using h
  have hagree : MemAgree F wsR F.e σ τ := by
    refine ⟨by simp [τ],?_,?_,?_,by simp [τ,show canonical.scratch≠canonical.mem by decide],
      rfl,rfl,rfl,rfl,rfl⟩
    · intro k hk
      simp only [τ,arrs_setArr,if_pos rfl]
      exact getD_set_ne (Ne.symm hk)
    · rw [hws];omega
    · rw [hmod];omega
  have hst:=hagree.slots F hs
  refine ⟨τ,hr,?_,hst,fun s=>hagree.val F s,rfl,?_,by simp [τ],rfl,rfl⟩
  · apply validMemory_of_slots F hst (by simp [τ];exact hws) (by simp [τ];exact hmod)
      (by simp [τ];exact hlen)
    · rw [show τ.arrs canonical.mem=(σ.arrs canonical.mem).set F.e 0 by simp [τ]]
      rw [getD_set_self hl]
      exact Nat.pos_of_ne_zero F.prime.ne_zero
    · have h:=hst.base.scratch_fit
      omega
  · intro a ha
    simp [τ,ha]

theorem installed_valid {B n e : Nat} (xs : List (String × SizeExpr)) {σ : Env}
    (hv : ValidMemory F B σ)
    (hf : ∀p∈xs,canonical.e≠p.1 ∧ canonical.p≠p.1 ∧ canonical.modBase≠p.1) :
    ValidMemory F B (installed n e xs σ) := by
  induction xs generalizing σ with
  | nil => exact hv
  | cons p xs ih =>
    rcases p with ⟨x,s⟩
    obtain ⟨h1,h2,h3⟩:=hf (x,s) (by simp)
    exact ih (Problem18IMPMatrixDot20261001.validMemory_setVar F hv x _ h1 h2 h3)
      (fun p hp=>hf p (by simp [hp]))

theorem installed_slots {B n e S : Nat} (xs : List (String × SizeExpr)) {σ : Env}
    (hs : Slots F canonical wsR S B σ)
    (hf : ∀p∈xs,p.1∉regNames canonical ∧ p.1≠wsR) :
    Slots F canonical wsR S B (installed n e xs σ) := by
  induction xs generalizing σ with
  | nil => exact hs
  | cons p xs ih =>
    rcases p with ⟨x,s⟩
    obtain ⟨h1,h2⟩:=hf (x,s) (by simp)
    exact ih (Slots.setVar F canonical hs h1 h2 _) (fun p hp=>hf p (by simp [hp]))

theorem installed_val {n e : Nat} (xs : List (String × SizeExpr)) {σ : Env}
    (hf : ∀p∈xs,p.1≠wsR) (s : Nat) :
    val F canonical wsR (installed n e xs σ) s=val F canonical wsR σ s := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨x,t⟩
    simp only [installed]
    rw [ih (fun p hp=>hf p (by simp [hp])),val_setVar F canonical (hf (x,t) (by simp))]

/-- A slot whose words are unchanged keeps its value. -/
theorem val_of_words {σ τ : Env} {s : Nat} (hws : τ.vars wsR=σ.vars wsR)
    (h : ∀t<F.e,(τ.arrs canonical.mem).getD (σ.vars wsR+s*F.e+t) 0=
      (σ.arrs canonical.mem).getD (σ.vars wsR+s*F.e+t) 0) :
    val F canonical wsR τ s=val F canonical wsR σ s := by
  unfold Problem18ClaudeIMPSlots20261001.val
  rw [hws];congr 1;funext t;unfold slice;exact h t.val t.isLt

end Mathproof.Problem18PairBoundaryOddProducts20261004
end

-- Module 1671/1686: Mathproof.Meta.Problem18PairBoundaryOddCoordLoop20261004
section
/-!
# Pair boundary, odd characteristic: all `n` coordinate solves
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryOddCoordLoop20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddCoordBuild20261004
open Mathproof.Problem18PairBoundaryOddCoordIter20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen)
open Problem18EliminationCoordinates20260929 Problem18ArrayElimination20260929

noncomputable def coordLoop : Com :=
  .seq (.assign cI (.lit 0)) (.while (.lt (.var cI) nE') iter)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Words needed by one coordinate solve. -/
structure CoordWords (B n e : Nat) : Prop where
  bT : majorant (byteS sTAS) n e<B
  bR : majorant (byteS row0S) n e<B
  twoN : majorant twoNS n e<B
  b5 : majorant (byteS (SizeExpr.lit 5)) n e<B
  rg : majorant regionS n e<B
  bo : majorant (byteS outS) n e<B
  bC : majorant (byteS sCnS) n e<B

noncomputable def coordLoopCost (n : Nat) : Nat := (iterCost F n+4)*n+6

theorem coordLoop_run {B n : Nat} (σ : Env)
    (hs : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hws : σ.vars wsR=F.e+1) (hlen : (σ.arrs canonical.mem).length=memLen n F.e)
    (hz : val F canonical wsR σ 0=0) (hc : σ.vars colsR=n) (hw : CoordWords B n F.e) :
    ∃τ,Run B coordLoop σ τ (coordLoopCost F n) ∧
      Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ ∧
      τ.vars wsR=F.e+1 ∧ (τ.arrs canonical.mem).length=memLen n F.e ∧
      val F canonical wsR τ 0=0 ∧ τ.vars colsR=n ∧
      (∀i<n,∀j:Fin n,val F canonical wsR τ (sCn n+i*n+j.val)=
        -read (coordinates (fun a b : Fin n=>val F canonical wsR σ (sTA n+a.val*n+b.val))
          (fun k : Fin n=>if k.val=i then 1 else 0)) j) ∧
      (∀s,r0 n ≤ s → s<Problem18IMPBoundaryCyclicLayout20261002.slots n →
        (s < sCn n ∨ sCn n+n*n ≤ s) → val F canonical wsR τ s=val F canonical wsR σ s) ∧
      (∀x,x∉regNames canonical → x∉iterRegs → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hLB : memLen n F.e<B := by have:=hs.base.memory_word;rw [hlen] at this;exact this
  have hnB : n<B := by
    have : n ≤ n*F.e := Nat.le_mul_of_pos_right n F.degree_pos
    have : n*F.e ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := by
      apply Nat.mul_le_mul_right
      have := (layout_facts n).2.2;unfold oddEnd r0 at this;nlinarith
    unfold memLen at hLB;omega
  have hTA : ∀s,sTA n ≤ s → s<Problem18IMPBoundaryCyclicLayout20261002.slots n →
      ∀i<n,(s < sCn n+i*n ∨ sCn n+i*n+n ≤ s) := by
    intro s hs1 _ i hi
    right
    have : i*n+n ≤ n*n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi);rw [Nat.succ_mul] at this;exact this
    unfold sTA sCn at *;omega
  let v : Fin n → Fin n → K := fun a b=>val F canonical wsR σ (sTA n+a.val*n+b.val)
  let I : Env → Prop := fun ρ =>
    ρ.vars cI ≤ n ∧
    Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B ρ ∧
    ρ.vars wsR=F.e+1 ∧ (ρ.arrs canonical.mem).length=memLen n F.e ∧
    val F canonical wsR ρ 0=0 ∧ ρ.vars colsR=n ∧
    (∀i<ρ.vars cI,∀j:Fin n,val F canonical wsR ρ (sCn n+i*n+j.val)=
      -read (coordinates v (fun k : Fin n=>if k.val=i then 1 else 0)) j) ∧
    (∀s,r0 n ≤ s → s<Problem18IMPBoundaryCyclicLayout20261002.slots n →
      (s < sCn n ∨ sCn n+ρ.vars cI*n ≤ s) → val F canonical wsR ρ s=val F canonical wsR σ s) ∧
    (∀x,x∉regNames canonical → x∉iterRegs → ρ.vars x=σ.vars x) ∧
    (∀a,a≠canonical.mem → a≠canonical.scratch → ρ.arrs a=σ.arrs a) ∧
    ρ.inp=σ.inp ∧ ρ.out=σ.out
  let V : Env → Nat := fun ρ => n-ρ.vars cI
  have hdef : ∀ρ,I ρ → ∃b,(Cond.lt (.var cI) nE').evalB B ρ=some b := by
    intro ρ h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.2.2.2.2.1];exact hnB)
  have hstep : ∀ρ,I ρ → (Cond.lt (.var cI) nE').evalB B ρ=some true →
      ∃τ,Run B iter ρ τ (iterCost F n) ∧ I τ ∧ V τ<V ρ := by
    intro ρ h ht
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=h
    change Cond.evalB B (Cond.lt (Expr.var cI) (Expr.var colsR)) ρ=some true at ht
    have htest:=evalB_condLt (evalB_var (by omega : ρ.vars cI<B))
      (evalB_var (by rw [h6];exact hnB : ρ.vars colsR<B))
    rw [ht,h6] at htest
    have hi : ρ.vars cI<n := by simpa using htest.symm
    obtain ⟨τ,r,hS,hws',hl',hz',hc',hci,hrow,hpres,hvars,harr,hin,hout⟩:=
      iter_run F (i:=ρ.vars cI) ρ h2 h3 h4 h5 h6 rfl hi hw.bT hw.bR hw.twoN hw.b5 hw.rg hw.bo hw.bC
    have hv : (fun a b : Fin n=>val F canonical wsR ρ (sTA n+a.val*n+b.val))=v := by
      funext a b
      apply h8
      · unfold sTA r0;omega
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)
        rw [Nat.succ_mul] at this
        have := (layout_facts n).2.2;unfold oddEnd sTA r0 at *;have := b.isLt;omega
      · right
        have : ρ.vars cI*n ≤ n*n := Nat.mul_le_mul_right _ h1
        unfold sTA sCn at *;omega
    rw [hv] at hrow
    refine ⟨τ,r,⟨by omega,hS,hws',hl',hz',hc',?_,?_,?_,?_,?_,?_⟩,by simp only [V];omega⟩
    · intro i hi' j
      rw [hci] at hi'
      rcases Nat.lt_or_ge i (ρ.vars cI) with hl|hl
      · rw [hpres _ (by unfold sCn r0 at *;omega) (by
            have := (layout_facts n).2.2
            have : i*n+n ≤ n*n := by
              have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (lt_trans hl hi))
              rw [Nat.succ_mul] at this;exact this
            have := j.isLt;unfold oddEnd sCn r0 at *;omega) (Or.inl (by
            have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hl)
            rw [Nat.succ_mul] at this;have := j.isLt;omega))]
        exact h7 i hl j
      · have : i=ρ.vars cI := by omega
        subst this;exact hrow j
    · intro s hs1 hs2 hs3
      rw [hci] at hs3
      rw [hpres s hs1 hs2 (by
        rcases hs3 with h|h
        · left;omega
        · right;rw [Nat.add_mul,Nat.one_mul] at h;omega)]
      exact h8 s hs1 hs2 (by
        rcases hs3 with h|h
        · left;exact h
        · right;rw [Nat.add_mul,Nat.one_mul] at h;omega)
    · intro x hx1 hx2;rw [hvars x hx1 hx2];exact h9 x hx1 hx2
    · intro a ha1 ha2;rw [harr a ha1 ha2];exact h10 a ha1 ha2
    · exact hin.trans h11
    · exact hout.trans h12
  have hI0 : I (σ.setVar cI 0) := by
    refine ⟨by simp,Slots.setVar F canonical hs (by decide) (by decide) 0,
      by simp [cI];exact hws,hlen,?_,by simp [cI];exact hc,?_,?_,?_,fun _ _ _=>rfl,rfl,rfl⟩
    · rw [val_setVar F canonical (by decide)];exact hz
    · intro i hi;simp at hi
    · intro s _ _ _;rw [val_setVar F canonical (by decide)]
    · intro x _ hx
      have : x≠cI := fun e=>hx (by simp [iterRegs,e])
      simp [this]
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (iterCost F n) hdef hstep hI0
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=hτ
  change Cond.evalB B (Cond.lt (Expr.var cI) (Expr.var colsR)) τ=some false at hfalse
  have ht:=evalB_condLt (evalB_var (by omega : τ.vars cI<B))
    (evalB_var (by rw [h6];exact hnB : τ.vars colsR<B))
  rw [hfalse,h6] at ht
  have hdone : τ.vars cI=n := by
    have hh : ¬τ.vars cI<n := by simpa using ht.symm
    omega
  have hrun := (Run.assign (σ:=σ) (x:=cI) (evalB_lit (show 0<B by omega))).seq hr
  refine ⟨τ,hrun.mono ?_,h2,h3,h4,h5,h6,?_,?_,h9,h10,h11,h12⟩
  · simp only [V,vars_setVar,if_pos rfl,ite_true,if_true,Nat.sub_zero,Cond.size,Expr.size,nE',
      coordLoopCost]
    nlinarith
  · intro i hi j;exact h7 i (by rw [hdone];exact hi) j
  · intro s hs1 hs2 hs3;exact h8 s hs1 hs2 (by rw [hdone];exact hs3)

end Mathproof.Problem18PairBoundaryOddCoordLoop20261004
end

-- Module 1672/1686: Mathproof.Meta.Problem18PairBoundaryOddRank20261004
section
/-!
# Pair boundary, odd characteristic: the two rank calls of one degree test

`M` is stored row-major at slot `sM n`, `N` at slot `sN n = sM n + n*n`. The certified
compression program computes the rank of the column family `inStart n j`,
`j < R`, i.e. of `Mᵀ` (`R = n`) or of `(stack M N)ᵀ` (`R = 2n`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryOddRank20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddMath20261004

abbrev qN : Problem18ClaudeIMPAxpy20261001.RNames := Problem18ConcreteSolverNames20261002.names.q

def cnR : Problem18ClaudeIMPCompress20261001.CNames :=
  ⟨"P18.pairBoundary.rank.ct","P18.pairBoundary.rank.cc","P18.pairBoundary.rank.R",
    "P18.pairBoundary.rank.z","P18.pairBoundary.rank.ck"⟩

theorem cnR_valid : cnR.Valid canonical qN := by constructor <;> decide

theorem qN_valid : qN.Valid canonical := Problem18ConcreteSolverNames20261002.names_valid.q

/-- One rank call with `R` columns given by the expression `rE`. -/
noncomputable def rankCall (rE : Expr) : Com :=
  .seq (.assign qN.N (.var colsR)) <|
  .seq (.assign cnR.R rE)
    (Problem18IMPConcreteElimination20261001.compressProgram qN cnR)

theorem inStart_eq (n j : Nat) :
    Problem18ClaudeIMPLoad20261001.inStart n j=sM n+j*n := by
  unfold Problem18ClaudeIMPLoad20261001.inStart Problem18ClaudeIMPPivot20261001.rowStart sM
  ring

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem rank_stack_input {n : Nat} (M N : Matrix (Fin n) (Fin n) K) (g : Nat → K)
    (hM : ∀i j:Fin n,g (sM n+i.val*n+j.val)=M i j)
    (hN : ∀i j:Fin n,g (sN n+i.val*n+j.val)=N i j) :
    ∀j:Fin (n+n),∀i:Fin n,g (Problem18ClaudeIMPLoad20261001.inStart n j.val+i.val)=
      (stack M N).transpose i j := by
  intro j i
  rw [inStart_eq]
  simp only [Matrix.transpose_apply,stack,Matrix.of_apply]
  split_ifs with h
  · exact hM ⟨j.val,h⟩ i
  · have := hN ⟨j.val-n,by omega⟩ i
    rw [← this];congr 1;unfold sN sM
    have hj : n ≤ j.val := by omega
    have : j.val*n=(j.val-n)*n+n*n := by rw [← Nat.add_mul,Nat.sub_add_cancel hj]
    simp only [Fin.val_mk];omega

theorem rank_input {n : Nat} (M : Matrix (Fin n) (Fin n) K) (g : Nat → K)
    (hM : ∀i j:Fin n,g (sM n+i.val*n+j.val)=M i j) :
    ∀j:Fin n,∀i:Fin n,g (Problem18ClaudeIMPLoad20261001.inStart n j.val+i.val)=M.transpose i j := by
  intro j i;rw [inStart_eq];exact hM j i

theorem rankCall_run {B Sn n R : Nat} {rE : Expr} {σ : Env} {A : Matrix (Fin n) (Fin R) K}
    (hS : Slots F canonical wsR Sn B σ) (hc : σ.vars colsR=n) (hnB : n<B) (hRB : R<B)
    (hr : rE.evalB B (σ.setVar qN.N n)=some R)
    (hfit : Problem18ClaudeIMPLoad20261001.inStart n R ≤ Sn) (hz : val F canonical wsR σ 0=0)
    (hin : ∀j:Fin R,∀i:Fin n,val F canonical wsR σ (Problem18ClaudeIMPLoad20261001.inStart n j.val+i.val)=A i j) :
    ∃τ,Run B (rankCall rE) σ τ
        (2+rE.size+2+2100*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+1)^3*(R+1)) ∧
      Slots F canonical wsR Sn B τ ∧ τ.vars cnR.cc=A.rank ∧
      (∀s<Sn,(s=0 ∨ Problem18ClaudeIMPLoad20261001.inStart n 0 ≤ s) →
        val F canonical wsR τ s=val F canonical wsR σ s) ∧
      (∀x,x∉regNames canonical → x∉Problem18ClaudeIMPCompress20261001.movingC qN cnR →
        x≠qN.N → x≠cnR.R → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ1:=σ.setVar qN.N n
  let σ2:=σ1.setVar cnR.R R
  have r1 : Run B (.assign qN.N (.var colsR)) σ σ1 2 := Run.assign (by
    rw [← hc];exact evalB_var (by rw [hc];exact hnB))
  have r2 : Run B (.assign cnR.R rE) σ1 σ2 (1+rE.size) := Run.assign hr
  have hS2 : Slots F canonical wsR Sn B σ2 := by
    have h1:=Slots.setVar F canonical hS (x:=qN.N) (by decide) (by decide) n
    exact Slots.setVar F canonical h1 (x:=cnR.R) (by decide) (by decide) R
  have hv2 : ∀s,val F canonical wsR σ2 s=val F canonical wsR σ s := by
    intro s;simp only [σ2,σ1]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide)]
  obtain ⟨τ,hr3,hS3,hcc,-,hfr,hvars,harr,hi,ho⟩:=
    Problem18IMPConcreteElimination20261001.compress_run_concrete F qN qN_valid cnR cnR_valid
      (rows:=(List.finRange R).map (fun j=>Vector.ofFn (fun i=>A i j))) hS2
      (by simp [σ2,σ1,qN,Problem18ConcreteSolverNames20261002.names,cnR])
      (by simp [σ2,cnR]) (by simpa using hfit) (by show val F canonical wsR σ2 0 = 0;rw [hv2];exact hz) (by simpa using hRB)
      (by
        intro t ht k
        simp only [List.length_map,List.length_finRange] at ht
        show val F canonical wsR σ2 _ = _
        rw [hv2]
        simp [Problem18ArrayElimination20260929.read_ofFn]
        exact hin ⟨t,ht⟩ k)
  refine ⟨τ,?_,hS3,?_,?_,?_,?_,?_,?_⟩
  · have := r1.seq (r2.seq hr3)
    refine this.mono ?_
    have hc := Problem18IMPConcreteEliminationBounds20261001.compress_cost F qN cnR n R
    simp only [List.length_map,List.length_finRange] at *
    omega
  · rw [hcc,← Problem18PolynomialCompression20261001.compress_finrank,
      ← Problem18PolynomialCompression20261001.matrixRank_correct]
    rfl
  · intro s hs h0
    have := hfr s hs (by simpa using h0)
    show val F canonical wsR τ s = _
    rw [show val F canonical wsR τ s=val F canonical wsR σ2 s from this,hv2]
  · intro x h1 h2 h3 h4
    rw [hvars x h1 h2];simp [σ2,σ1,h3,h4]
  · intro a h1 h2;rw [harr a h1 h2];rfl
  · exact hi
  · exact ho

end Mathproof.Problem18PairBoundaryOddRank20261004
end

-- Module 1673/1686: Mathproof.Meta.Problem18PairBoundaryOddAlg20261004
section
/-!
# Pair boundary, odd characteristic: matrix identities for the machine's `D`

The machine stores the Krylov tables `T` (row `j` is `S^j v`), the negated
inverse `N = -T_A⁻¹` (computed row by row from coordinates), and
`P = N * T_B`. Then `formD = P * Pᵀ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryOddAlg20261004

open Matrix
open Mathproof.Problem18PairBoundaryOddMath20261004

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n : Nat}

/-- The Krylov table: row `j` is `S^j v`. -/
def table (S : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j i => ((S^j.val).mulVec v) i

theorem table_transpose (S : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    (table S v).transpose=Problem18KrylovCandidate20260930.krylovMatrix S.toLin' v := by
  ext i j
  rw [Problem18KrylovCandidate20260930.krylovMatrix_apply]
  simp [table,← Matrix.toLin'_pow,Matrix.toLin'_apply]

theorem formD_eq (SA SB : Matrix (Fin n) (Fin n) K) (v w : Fin n → K)
    (N : Matrix (Fin n) (Fin n) K) (hN : N*table SA v=-1) :
    formD SA SB v w=(N*table SB w)*(N*table SB w).transpose := by
  have hdet : IsUnit (table SA v).det := by
    have h : (-N)*table SA v=1 := by rw [neg_mul,hN,neg_neg]
    exact (Matrix.isUnit_det_of_left_inverse h)
  have hinv : (table SA v)⁻¹=-N := by
    have h : (-N)*table SA v=1 := by rw [neg_mul,hN,neg_neg]
    exact (Matrix.inv_eq_left_inv h)
  unfold formD candidateQ
  rw [← table_transpose,← table_transpose,← Matrix.transpose_nonsing_inv,hinv]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_neg,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

open Problem18EliminationCoordinates20260929 Problem18ArrayElimination20260929

/-- Negated coordinates of the unit vectors form `-V⁻¹`. -/
theorem coords_inverse (V : Matrix (Fin n) (Fin n) K) (hV : IsUnit V.det)
    (N : Matrix (Fin n) (Fin n) K)
    (hN : ∀i j:Fin n,N i j=-read (coordinates (fun a b=>V a b) (fun k=>if k.val=i.val then 1 else 0)) j) :
    N*V=-1 := by
  ext i k
  have hx : (fun k : Fin n=>if k.val=i.val then (1:K) else 0) ∈ Submodule.span K (Set.range (fun a b=>V a b)) := by
    have hrow : ∀x : Fin n → K,x ∈ Submodule.span K (Set.range (fun a b=>V a b)) := by
      intro x
      have hx' : x=∑ j,(Matrix.vecMul x V⁻¹) j • (fun b=>V j b) := by
        funext b
        have := congrFun (show Matrix.vecMul (Matrix.vecMul x V⁻¹) V=x by
          rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hV,Matrix.vecMul_one]) b
        rw [← this]
        simp [Matrix.vecMul,dotProduct,Finset.sum_apply,mul_comm]
      rw [hx']
      exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
    exact hrow _
  have hs := congrFun (coordinates_solution (fun a b=>V a b) _ hx) k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hs
  simp only [Matrix.mul_apply,hN,neg_mul,Finset.sum_neg_distrib,Matrix.neg_apply,Matrix.one_apply]
  rw [hs]
  by_cases h : k=i
  · subst h;simp
  · simp [h,Fin.val_ne_of_ne h,Ne.symm h]

end Mathproof.Problem18PairBoundaryOddAlg20261004
end

-- Module 1674/1686: Mathproof.Meta.Problem18PairBoundaryOddRunDefs20261004
section
/-!
# Pair boundary, odd characteristic: the fixed odd tail program and its cost

Stages: setup; two Krylov tables; `n` coordinate solves (`N = -T_A⁻¹`);
`P = N T_B`; `Pᵀ`; `D = P Pᵀ`; identity; then for `d = 1..n` the rank test
`rank (S^E - S) = rank (stack (S^E - S) (D^(E/2) - 1))`, `E = q^d`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryOddRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddAssign20261004
open Mathproof.Problem18PairBoundaryOddKrylov20261004
open Mathproof.Problem18PairBoundaryOddCoordLoop20261004
open Mathproof.Problem18PairBoundaryOddRank20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen zeroGap)

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Dₛ"=>SizeExpr.dim
local notation "Cₛ"=>SizeExpr.lit

def oddFlag : String := "P18.pairBoundary.odd.flag"
def expR : String := "P18.pairBoundary.odd.E"
def degR : String := "P18.pairBoundary.odd.d"
def r1R : String := "P18.pairBoundary.odd.r1"

/-- Layout registers for a product `out := acc * base` with work block `work`. -/
def prodLayout (acc base out work : SizeExpr) : List (String × SizeExpr) :=
  [(Mathproof.Problem18PairBoundaryMatrixPower20261004.nReg,Dₛ),(Mathproof.Problem18PairBoundaryMatrixPower20261004.nnReg,Dₛ *ₛ Dₛ),(Mathproof.Problem18PairBoundaryMatrixPower20261004.n1Reg,Dₛ +ₛ Cₛ 1),
   (Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,acc),(Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR,base),(Mathproof.Problem18PairBoundaryMatrixPower20261004.outR,out),(Mathproof.Problem18PairBoundaryMatrixPower20261004.workR,work)]

/-- Layout registers for a power with input `inp`. -/
def powLayout (inp : SizeExpr) : List (String × SizeExpr) :=
  [(Mathproof.Problem18PairBoundaryMatrixPower20261004.nReg,Dₛ),(Mathproof.Problem18PairBoundaryMatrixPower20261004.nnReg,Dₛ *ₛ Dₛ),(Mathproof.Problem18PairBoundaryMatrixPower20261004.n1Reg,Dₛ +ₛ Cₛ 1),(Mathproof.Problem18PairBoundaryMatrixPower20261004.inR,inp),
   (Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,sAccS),(Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR,sBaseS),(Mathproof.Problem18PairBoundaryMatrixPower20261004.copyR,sCopyS),(Mathproof.Problem18PairBoundaryMatrixPower20261004.outR,sOutS),(Mathproof.Problem18PairBoundaryMatrixPower20261004.workR,sWorkS)]

def tLayout : List (String × SizeExpr) :=
  [(canonical.aBase,byteS sZS),(canonical.outBase,byteS sZtS),
   (Problem18IMPMatrixTranspose20261001.rowCount,Dₛ),
   (Problem18IMPMatrixTranspose20261001.colCount,Dₛ),
   (Problem18IMPMatrixTranspose20261001.total,SizeExpr.degree *ₛ (Dₛ *ₛ Dₛ))]

def ewLayout (b out : SizeExpr) : List (String × SizeExpr) :=
  [(Problem18PairBoundaryEntrywise20261004.ewN,Dₛ *ₛ Dₛ),
   (Problem18PairBoundaryEntrywise20261004.ewA,byteS sAccS),
   (Problem18PairBoundaryEntrywise20261004.ewB,byteS b),
   (Problem18PairBoundaryEntrywise20261004.ewO,byteS out)]

noncomputable def ewSub : Com :=
  Problem18PairBoundaryEntrywise20261004.entrywise Problem18PairBoundaryEntrywise20261004.subMacro

noncomputable def products : Com :=
  .seq zeroGap <|
  .seq (sizeAssign (prodLayout sCnS sTBS sZS sW1S)) <|
  .seq (Mathproof.Problem18PairBoundaryMatrixPower20261004.productCall Mathproof.Problem18PairBoundaryMatrixPower20261004.accR Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR Mathproof.Problem18PairBoundaryMatrixPower20261004.outR Mathproof.Problem18PairBoundaryMatrixPower20261004.workR) <|
  .seq (sizeAssign tLayout) <|
  .seq Problem18IMPMatrixTranspose20261001.routine <|
  .seq (sizeAssign (prodLayout sZS sZtS sDS sW2S)) <|
  .seq (Mathproof.Problem18PairBoundaryMatrixPower20261004.productCall Mathproof.Problem18PairBoundaryMatrixPower20261004.accR Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR Mathproof.Problem18PairBoundaryMatrixPower20261004.outR Mathproof.Problem18PairBoundaryMatrixPower20261004.workR) <|
  .seq (sizeAssign [(Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,sIS)]) (Mathproof.Problem18PairBoundaryMatrixPower20261004.identityMatrix Mathproof.Problem18PairBoundaryMatrixPower20261004.accR)

noncomputable def degBody : Com :=
  .seq zeroGap <|
  .seq (.assign expR (.bin .mul (.var expR) (.var "q"))) <|
  .seq (sizeAssign (powLayout sSAS)) <|
  .seq (.assign Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg (.var expR)) <|
  .seq Mathproof.Problem18PairBoundaryMatrixPower20261004.program <|
  .seq (sizeAssign (ewLayout sSAS sMS)) <|
  .seq ewSub <|
  .seq (sizeAssign [(Mathproof.Problem18PairBoundaryMatrixPower20261004.inR,sDS)]) <|
  .seq (.assign Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg (.bin .div (.var expR) (.lit 2))) <|
  .seq Mathproof.Problem18PairBoundaryMatrixPower20261004.program <|
  .seq (sizeAssign (ewLayout sIS sNS)) <|
  .seq ewSub <|
  .seq (rankCall (.var colsR)) <|
  .seq (.assign r1R (.var cnR.cc)) <|
  .seq (rankCall (.bin .add (.var colsR) (.var colsR))) <|
  .seq (.ite (.eq (.var r1R) (.var cnR.cc)) .skip (.assign oddFlag (.lit 0)))
    (.assign degR (.bin .add (.var degR) (.lit 1)))

noncomputable def degLoop : Com :=
  .seq (.assign oddFlag (.lit 1)) <|
  .seq (.assign expR (.lit 1)) <|
  .seq (.assign degR (.lit 0)) (.while (.lt (.var degR) (.var colsR)) degBody)

noncomputable def oddTail : Com :=
  .seq oddSetup <|
  .seq (krylovStage sSAS sTAS) <|
  .seq (krylovStage sSBS sTBS) <|
  .seq coordLoop <|
  .seq products degLoop

/-! ## Stage costs -/

variable {K : Type} [Field K] [Fintype K]

noncomputable def krylovCost (F : FieldPresentation K) (n : Nat) (mS tS : SizeExpr) : Nat :=
  60+(byteE mS).size+(byteE tS).size+(byteE sKWS).size+
    Problem18IMPBoundaryKrylov20261001.loopCost F.e n (n-1)

noncomputable def productsCost (F : FieldPresentation K) (n : Nat) : Nat :=
  3+sizeAssignCost (prodLayout sCnS sTBS sZS sW1S)+Mathproof.Problem18PairBoundaryMatrixPower20261004.productCost F.e n+
    sizeAssignCost tLayout+1010*(F.e*(n*n)+1)+
    sizeAssignCost (prodLayout sZS sZtS sDS sW2S)+Mathproof.Problem18PairBoundaryMatrixPower20261004.productCost F.e n+
    sizeAssignCost [(Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,sIS)]+(31*(n*n*F.e)+8)

noncomputable def rankCost (F : FieldPresentation K) (n R : Nat) (rE : Expr) : Nat :=
  2+rE.size+2+2100*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+1)^3*(R+1)

noncomputable def ewCost (F : FieldPresentation K) (n : Nat) : Nat :=
  (1000*(F.e+1)+50)*(n*n)+10

/-- `s` bounds the binary size of every exponent used. -/
noncomputable def degBodyCost (F : FieldPresentation K) (n s : Nat) : Nat :=
  3+6+sizeAssignCost (powLayout sSAS)+2+Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost F.e n s+
    sizeAssignCost (ewLayout sSAS sMS)+ewCost F n+
    sizeAssignCost [(Mathproof.Problem18PairBoundaryMatrixPower20261004.inR,sDS)]+4+Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost F.e n s+
    sizeAssignCost (ewLayout sIS sNS)+ewCost F n+
    rankCost F n n (.var colsR)+2+rankCost F n (n+n) (.bin .add (.var colsR) (.var colsR))+
    10+4

noncomputable def degLoopCost (F : FieldPresentation K) (n s : Nat) : Nat :=
  6+((degBodyCost F n s+4)*n+6)

/-- Total cost: a plain sum of the stage costs. -/
noncomputable def oddCost (F : FieldPresentation K) (n q : Nat) : Nat :=
  setupCost n F.e+krylovCost F n sSAS sTAS+krylovCost F n sSBS sTBS+
    coordLoopCost F n+productsCost F n+degLoopCost F n (Nat.size ((q+1)^(n+1)))+5

end Mathproof.Problem18PairBoundaryOddRun20261004
end

-- Module 1675/1686: Mathproof.Meta.Problem18PairBoundaryOddProductsRun20261004
section
/-!
# Pair boundary, odd characteristic: running the product stage
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

namespace Mathproof.Problem18PairBoundaryOddRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddAssign20261004
open Mathproof.Problem18PairBoundaryOddProducts20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen zeroGap memLenSize)

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Dₛ"=>SizeExpr.dim
local notation "Cₛ"=>SizeExpr.lit

/-- Every size expression the odd tail evaluates. -/
def oddSizes : List SizeExpr :=
  [Dₛ,Dₛ *ₛ Dₛ,Dₛ +ₛ Cₛ 1,SizeExpr.degree *ₛ (Dₛ *ₛ Dₛ),
   sSAS,sSBS,sCnS,sTAS,sTBS,sKWS,sZS,sW1S,sZtS,sDS,sW2S,sAccS,sBaseS,sCopyS,sOutS,sWorkS,sIS,
   byteS sSAS,byteS sSBS,byteS sCnS,byteS sTAS,byteS sTBS,byteS sKWS,byteS sZS,byteS sZtS,
   byteS sAccS,byteS sIS,byteS sMS,byteS sNS,
   byteS Problem18IMPBoundaryPhaseMetadata20261002.S.matrix,
   byteS Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
   nnWS,nWS,
   byteS Mathproof.Problem18PairBoundaryOddCoordBuild20261004.row0S,
   Mathproof.Problem18PairBoundaryOddCoordBuild20261004.twoNS,
   byteS (Cₛ 5),Mathproof.Problem18PairBoundaryOddCoordBuild20261004.regionS,
   byteS Mathproof.Problem18PairBoundaryOddCoordIter20261004.outS]

/-- Word bounds of the odd tail. -/
structure OddWords (B n e q : Nat) : Prop where
  sizes : ∀s∈oddSizes,majorant s n e<B
  mem : majorant memLenSize n e+2*memLen n e<B
  pow : (q+1)^(n+1)<B
  stride : (n+1)*e<B

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem slots_of_vars {W : String} {S B : Nat} {σ τ : Env} (hs : Slots F canonical W S B σ)
    (ha : τ.arrs=σ.arrs)
    (hv : ∀x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp,W],τ.vars x=σ.vars x) :
    Slots F canonical W S B τ := by
  have he := hv canonical.e (by simp)
  have hp := hv canonical.p (by simp)
  have hm := hv canonical.modBase (by simp)
  have hx := hv canonical.exp (by simp)
  have hw := hv W (by simp)
  refine ⟨⟨hs.base.names,he.trans hs.base.degree,hp.trans hs.base.prime,hs.base.arithmetic_word,
    hs.base.inverse_word,by rw [ha];exact hs.base.memory_word,by rw [ha];exact hs.base.scratch_word,
    by rw [ha];exact hs.base.scratch_fit,by rw [hm,ha];exact hs.base.modulus_fit,
    by intro i;rw [hm,ha];exact hs.base.modulus_value i,by rw [hx];exact hs.base.exp_word,
    hs.base.priv⟩,hs.ws_reg,by rw [hw,ha];exact hs.fit,by rw [hm,hw];exact hs.modulus_apart,?_,
    hs.slots_word⟩
  intro s hss i
  unfold slice;rw [hw,ha];exact hs.canon s hss i

/-- The standing workspace facts of the odd tail. -/
structure Base0 (B n : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  slots : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ
  ws : σ.vars wsR=F.e+1
  mod : σ.vars canonical.modBase=0
  len : (σ.arrs canonical.mem).length=memLen n F.e
  cols : σ.vars colsR=n

def baseRegs : List String :=
  [canonical.e,canonical.p,canonical.modBase,canonical.exp,wsR,colsR]

theorem Base0.of_vars {B n : Nat} {σ τ : Env} (h : Base0 F B n σ) (ha : τ.arrs=σ.arrs)
    (hv : ∀x∈baseRegs,τ.vars x=σ.vars x) : Base0 F B n τ := by
  have he := hv canonical.e (by simp [baseRegs])
  have hp := hv canonical.p (by simp [baseRegs])
  have hm := hv canonical.modBase (by simp [baseRegs])
  have hws := hv wsR (by simp [baseRegs])
  have hc := hv colsR (by simp [baseRegs])
  refine ⟨⟨he.trans h.valid.degree,hp.trans h.valid.prime,h.valid.arithmetic_word,
    h.valid.inverse_word,by rw [ha];exact h.valid.memory_word,by rw [ha];exact h.valid.scratch_word,
    by rw [ha];exact h.valid.scratch_fit,by rw [hm,ha];exact h.valid.modulus_fit,?_,
    by rw [ha];exact h.valid.coefficients⟩,
    slots_of_vars F h.slots ha (fun x hx=>hv x (by simp [baseRegs] at hx ⊢;tauto)),
    by rw [hws];exact h.ws,by rw [hm];exact h.mod,by rw [ha];exact h.len,by rw [hc];exact h.cols⟩
  intro i
  unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
  rw [hm,ha];exact h.valid.modulus_value i

theorem Base0.installed {B n : Nat} {σ : Env} (h : Base0 F B n σ) (xs : List (String × SizeExpr))
    (hf : ∀p∈xs,p.1∉baseRegs) : Base0 F B n (installed n F.e xs σ) :=
  h.of_vars F (installed_arrs _ _ _ _)
    (fun x hx=>installed_other _ _ _ _ x (fun hm=>by
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
      exact hf p hp hx))

theorem layout_order (n : Nat) :
    sCn n+n*n ≤ sTB n ∧ sTB n+n*n ≤ sZ n ∧ sZ n+n*n ≤ sW1 n ∧
    sZ n+n*n ≤ sZt n ∧ sZt n+n*n ≤ sD n ∧ sD n+n*n ≤ sW2 n ∧
    sW2 n+3 ≤ sAcc n ∧ sI n+n*n ≤ oddEnd n ∧ sW1 n+3 ≤ sZt n ∧ sSA n+n*n ≤ sCn n := by
  unfold sCn sTB sZ sW1 sZt sD sW2 sAcc sI oddEnd sSA
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem prod1_free : ∀p∈prodLayout sCnS sTBS sZS sW1S,p.1∉baseRegs := by decide
theorem prod2_free : ∀p∈prodLayout sZS sZtS sDS sW2S,p.1∉baseRegs := by decide
theorem acc_free : ∀p∈[(Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,sIS)],
    p.1∉baseRegs := by decide
theorem t_free : ∀p∈tLayout,p.1∉baseRegs := by decide
theorem prod1_nd : ((prodLayout sCnS sTBS sZS sW1S).map Prod.fst).Nodup := by decide
theorem prod2_nd : ((prodLayout sZS sZtS sDS sW2S).map Prod.fst).Nodup := by decide
theorem t_nd : (tLayout.map Prod.fst).Nodup := by decide

theorem pc_saved : ∀x∈baseRegs,x∉scalarWrites (Mathproof.Problem18PairBoundaryMatrixPower20261004.productCall
    Mathproof.Problem18PairBoundaryMatrixPower20261004.accR
    Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR
    Mathproof.Problem18PairBoundaryMatrixPower20261004.outR
    Mathproof.Problem18PairBoundaryMatrixPower20261004.workR) := by decide

theorem pc_layout : ∀x∈Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
    x∉scalarWrites (Mathproof.Problem18PairBoundaryMatrixPower20261004.productCall
    Mathproof.Problem18PairBoundaryMatrixPower20261004.accR
    Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR
    Mathproof.Problem18PairBoundaryMatrixPower20261004.outR
    Mathproof.Problem18PairBoundaryMatrixPower20261004.workR) := by decide

/-- Two-range slot-level block frame. -/
theorem smat_frame2 {σ τ : Env} {n s o m w m' : Nat} (hws : τ.vars wsR=σ.vars wsR)
    (h : ∀k,(k<σ.vars wsR+o*F.e ∨ σ.vars wsR+o*F.e+m*F.e ≤ k) →
      (k<σ.vars wsR+w*F.e ∨ σ.vars wsR+w*F.e+m'*F.e ≤ k) →
      (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0)
    (hd1 : s+n*n ≤ o ∨ o+m ≤ s) (hd2 : s+n*n ≤ w ∨ w+m' ≤ s) :
    smat F τ n s=smat F σ n s := by
  funext i j
  unfold smat
  apply val_of_words F hws
  intro t ht
  have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
  have he : s+i.val*n+j.val=s+(i.val*n+j.val) := by omega
  rw [he]
  have h1 : (s+(i.val*n+j.val))*F.e+t<(s+n*n)*F.e := by
    have := Nat.mul_le_mul_right F.e (show s+(i.val*n+j.val)+1 ≤ s+n*n by omega)
    rw [Nat.add_mul (s+(i.val*n+j.val)) 1,Nat.one_mul] at this;omega
  have h2 : s*F.e ≤ (s+(i.val*n+j.val))*F.e := Nat.mul_le_mul_right _ (by omega)
  apply h
  · rcases hd1 with hd|hd
    · left;have := Nat.mul_le_mul_right F.e hd;omega
    · right;have := Nat.mul_le_mul_right F.e hd;rw [Nat.add_mul] at this;omega
  · rcases hd2 with hd|hd
    · left;have := Nat.mul_le_mul_right F.e hd;omega
    · right;have := Nat.mul_le_mul_right F.e hd;rw [Nat.add_mul] at this;omega

/-- One-range version. -/
theorem smat_frame1 {σ τ : Env} {n s o m : Nat} (hws : τ.vars wsR=σ.vars wsR)
    (h : ∀k,(k<σ.vars wsR+o*F.e ∨ σ.vars wsR+o*F.e+m*F.e ≤ k) →
      (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0)
    (hd1 : s+n*n ≤ o ∨ o+m ≤ s) :
    smat F τ n s=smat F σ n s :=
  smat_frame2 F (o:=o) (m:=m) (w:=o) (m':=m) hws (fun k h1 _=>h k h1) hd1 hd1

theorem prodLayout_mem_sizes {a b o w : SizeExpr} (ha : a∈oddSizes) (hb : b∈oddSizes)
    (ho : o∈oddSizes) (hw' : w∈oddSizes) : ∀p∈prodLayout a b o w,p.2∈oddSizes := by
  intro p hp
  simp only [prodLayout,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | simp [oddSizes]

theorem phys_ws {σ : Env} {s : Nat} (hws : σ.vars wsR=F.e+1) : phys F.e s=σ.vars wsR+s*F.e := by
  rw [hws];rfl

end Mathproof.Problem18PairBoundaryOddRun20261004
end

-- Module 1676/1686: Mathproof.Meta.Problem18PairBoundaryOddComposeProducts20261004
section
/-!
# Pair boundary, odd tail composition: product stage with the slot-0 frame

Same proof as `OddProductsRun.products_run`, additionally exporting that slot 0
(the zero slot the rank calls need) is unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

namespace Mathproof.Problem18PairBoundaryOddComposeProducts20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddAssign20261004
open Mathproof.Problem18PairBoundaryOddProducts20261004
open Mathproof.Problem18PairBoundaryOddRun20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen zeroGap memLenSize)

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Dₛ"=>SizeExpr.dim
local notation "Cₛ"=>SizeExpr.lit

theorem lt_slot {a t e s : Nat} (ht : t<e) (hs : e ≤ s*e) : a+0*e+t<a+s*e := by omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem products_run_z {B n q : Nat} (σ : Env)
    (hs : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hws : σ.vars wsR=F.e+1) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=memLen n F.e) (hc : σ.vars colsR=n) (hn : 0<n)
    (hw : OddWords B n F.e q) :
    ∃τ,Run B products σ τ (productsCost F n) ∧ Base0 F B n τ ∧
      smat F τ n (sD n)=(smat F σ n (sCn n)*smat F σ n (sTB n))*
        (smat F σ n (sCn n)*smat F σ n (sTB n)).transpose ∧
      smat F τ n (sI n)=1 ∧ smat F τ n (sSA n)=smat F σ n (sSA n) ∧
      val F canonical wsR τ 0=val F canonical wsR σ 0 ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩:=layout_order n
  have hEnd := (layout_facts n).2.2
  have hS : ∀s,s ≤ oddEnd n → s ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n :=
    fun s h=>h.trans hEnd
  have hAccEnd : sAcc n ≤ oddEnd n := by unfold sAcc oddEnd;omega
  have hlenS : memLen n F.e=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := rfl
  have hEndE := Nat.mul_le_mul_right F.e hEnd
  have hLB : memLen n F.e<B := by have:=hw.mem;omega
  have hge : ∀s,1 ≤ s → F.e ≤ s*F.e := fun s h=>by
    have := Nat.mul_le_mul_right F.e h;rw [Nat.one_mul] at this;exact this
  have gZ := hge (sZ n) (by unfold sZ r0;omega)
  have gW1 := hge (sW1 n) (by unfold sW1 r0;omega)
  have gZt := hge (sZt n) (by unfold sZt r0;omega)
  have gD := hge (sD n) (by unfold sD r0;omega)
  have gW2 := hge (sW2 n) (by unfold sW2 r0;omega)
  have gI := hge (sI n) (by unfold sI r0;omega)
  -- gap repair
  obtain ⟨s1,r1,hv1,hs1,hval1,hvars1,ha1,hl1,hi1,ho1⟩:=gapFix_run F hs hws hmod hlen
  have hB1 : Base0 F B n s1 := ⟨hv1,hs1,by rw [hvars1];exact hws,by rw [hvars1];exact hmod,
    by rw [hl1];exact hlen,by rw [hvars1];exact hc⟩
  have hsm1 : ∀s,smat F s1 n s=smat F σ n s := by
    intro s;funext i j;unfold smat;exact hval1 _
  have z1 : val F canonical wsR s1 0=val F canonical wsR σ 0 := hval1 0
  -- first product
  let L1:=prodLayout sCnS sTBS sZS sW1S
  have r2 := sizeAssign_run (B:=B) L1 s1 hB1.cols hv1.degree
    (fun p hp=>⟨fun h=>prod1_free p hp (by rw [h];simp [baseRegs]),
      fun h=>prod1_free p hp (by rw [h];simp [baseRegs])⟩)
    (fun p hp=>hw.sizes p.2 (prodLayout_mem_sizes (by simp [oddSizes]) (by simp [oddSizes])
      (by simp [oddSizes]) (by simp [oddSizes]) p hp))
  let s2:=installed n F.e L1 s1
  have hB2 : Base0 F B n s2 := hB1.installed F L1 prod1_free
  have hsm2 : ∀s,smat F s2 n s=smat F s1 n s := by
    intro s;funext i j;unfold smat;exact installed_val F L1 (fun p hp=>by
      have := prod1_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have z2 : val F canonical wsR s2 0=val F canonical wsR s1 0 := installed_val F L1 (fun p hp=>by
      have := prod1_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have hreg2 : ∀x s,(x,s)∈L1 → s2.vars x=value s n F.e :=
    fun x s h=>installed_mem n F.e L1 s1 prod1_nd x s h
  obtain ⟨s3,r3,hv3,hs3,hp3,hf3,hx3,ha3,hl3,hi3,ho3⟩:=
    Mathproof.Problem18PairBoundaryMatrixPower20261004.product_call_run F n (sCn n) (sTB n)
      (sZ n) (sW1 n) Mathproof.Problem18PairBoundaryMatrixPower20261004.accR Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR Mathproof.Problem18PairBoundaryMatrixPower20261004.outR Mathproof.Problem18PairBoundaryMatrixPower20261004.workR s2
      (by rw [hreg2 Mathproof.Problem18PairBoundaryMatrixPower20261004.accR sCnS (by simp [L1,prodLayout])];exact v_sCn n F.e)
      (by rw [hreg2 Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR sTBS (by simp [L1,prodLayout])];exact v_sTB n F.e)
      (by rw [hreg2 Mathproof.Problem18PairBoundaryMatrixPower20261004.outR sZS (by simp [L1,prodLayout])];exact v_sZ n F.e)
      (by rw [hreg2 Mathproof.Problem18PairBoundaryMatrixPower20261004.workR sW1S (by simp [L1,prodLayout])];exact v_sW1 n F.e)
      (by rw [hreg2 Mathproof.Problem18PairBoundaryMatrixPower20261004.nReg Dₛ (by simp [L1,prodLayout])];rfl)
      (by decide) (by decide) (by decide) (by decide) hB2.valid hB2.slots
      (by show s2.vars canonical.modBase+F.e ≤ s2.vars wsR;rw [hB2.mod,hB2.ws];omega)
      hn o1 o2 o3 (hS _ (by unfold sW1 oddEnd;omega))
  have hws3 : s3.vars wsR=s2.vars wsR := hx3 _ (by decide)
  have hB3 : Base0 F B n s3 := by
    refine ⟨hv3,hs3,by rw [hws3];exact hB2.ws,by rw [hx3 _ (by decide)];exact hB2.mod,
      by rw [hl3];exact hB2.len,?_⟩
    rw [(run_frame r3).1 _ (pc_saved colsR (by simp [baseRegs]))];exact hB2.cols
  have hP : smat F s3 n (sZ n)=smat F σ n (sCn n)*smat F σ n (sTB n) := by
    have h := hp3
    rw [matrix_eq_smat F hB2.ws,matrix_eq_smat F hB2.ws,← hws3,matrix_eq_smat F hB3.ws] at h
    rw [h,hsm2,hsm2,hsm1,hsm1]
  have hfr3 : ∀s,(s+n*n ≤ sZ n ∨ sW1 n+3 ≤ s) → smat F s3 n s=smat F s2 n s := by
    intro s hs'
    apply smat_frame2 F (o:=sZ n) (m:=n*n) (w:=sW1 n) (m':=3) hws3
    · intro k h1 h2
      exact hf3 k h1 h2
    · rcases hs' with h|h
      · left;exact h
      · right;omega
    · rcases hs' with h|h
      · left;omega
      · right;exact h
  have z3 : val F canonical wsR s3 0=val F canonical wsR s2 0 :=
    val_of_words F hws3 (fun t ht=>hf3 _ (Or.inl (lt_slot ht gZ)) (Or.inl (lt_slot ht gW1)))
  -- transpose P into sZt
  have r4 := sizeAssign_run (B:=B) tLayout s3 hB3.cols hv3.degree
    (fun p hp=>⟨fun h=>t_free p hp (by rw [h];simp [baseRegs]),
      fun h=>t_free p hp (by rw [h];simp [baseRegs])⟩)
    (fun p hp=>hw.sizes p.2 (by
      simp only [tLayout,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp [oddSizes]))
  let s4:=installed n F.e tLayout s3
  have hB4 : Base0 F B n s4 := hB3.installed F tLayout t_free
  have hreg4 : ∀x s,(x,s)∈tLayout → s4.vars x=value s n F.e :=
    fun x s h=>installed_mem n F.e tLayout s3 t_nd x s h
  have hsm4 : ∀s,smat F s4 n s=smat F s3 n s := by
    intro s;funext i j;unfold smat;exact installed_val F tLayout (fun p hp=>by
      have := t_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have z4 : val F canonical wsR s4 0=val F canonical wsR s3 0 := installed_val F tLayout (fun p hp=>by
      have := t_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have hA4 : s4.vars canonical.aBase=phys F.e (sZ n) := by
    rw [hreg4 canonical.aBase (byteS sZS) (by simp [tLayout]),byteS_value,v_sZ]
  have hO4 : s4.vars canonical.outBase=phys F.e (sZt n) := by
    rw [hreg4 canonical.outBase (byteS sZtS) (by simp [tLayout]),byteS_value,v_sZt]
  have hpe : ∀s,s+n*n ≤ oddEnd n → phys F.e s+F.e*(n*n) ≤ memLen n F.e := by
    intro s hs'
    have := Nat.mul_le_mul_right F.e (hs'.trans hEnd)
    rw [Nat.add_mul] at this
    unfold phys;rw [hlenS,Nat.mul_comm F.e];omega
  obtain ⟨s5,r5,hv5,hs5,hT5,hf5,hx5,hl5,hi5,ho5⟩:=
    Problem18P34AssemblyMatrixTranspose20261003.run F (m:=n) (n:=n) s4 hB4.valid hB4.slots
      (by decide) (hreg4 Problem18IMPMatrixTranspose20261001.rowCount Dₛ (by simp [tLayout])) (hreg4 Problem18IMPMatrixTranspose20261001.colCount Dₛ (by simp [tLayout]))
      (by rw [hreg4 Problem18IMPMatrixTranspose20261001.total (SizeExpr.degree *ₛ (Dₛ *ₛ Dₛ)) (by simp [tLayout])];rfl)
      (by have:=hw.stride;nlinarith) (by have:=hw.stride;nlinarith)
      (by have:=hpe (sZ n) (by unfold sZ oddEnd;omega);unfold phys at this;omega)
      (by rw [hA4,hB4.len];exact hpe _ (by unfold sZ oddEnd;omega))
      (by rw [hO4,hB4.len];exact hpe _ (by unfold sZt oddEnd;omega))
      (by rw [hA4,hO4];left
          have := Nat.mul_le_mul_right F.e o4;rw [Nat.add_mul] at this;unfold phys;
          rw [Nat.mul_comm F.e];omega)
      (by rw [hO4,hB4.mod];right;unfold phys;omega)
  have hws5 : s5.vars wsR=s4.vars wsR := hx5 _ (by decide)
  have hB5 : Base0 F B n s5 := ⟨hv5,hs5,by rw [hws5];exact hB4.ws,
    by rw [hx5 _ (by decide)];exact hB4.mod,by rw [hl5];exact hB4.len,
    by rw [hx5 _ (by decide)];exact hB4.cols⟩
  have hPt : smat F s5 n (sZt n)=(smat F σ n (sCn n)*smat F σ n (sTB n)).transpose := by
    have h := hT5
    rw [hA4,hO4,phys_ws F hB4.ws,phys_ws F hB4.ws,matrix_eq_smat F hB4.ws,← hws5,
      matrix_eq_smat F hB5.ws] at h
    rw [h,hsm4,hP]
  have hfr5 : ∀s,(s+n*n ≤ sZt n ∨ sZt n+n*n ≤ s) → smat F s5 n s=smat F s4 n s := by
    intro s hs'
    apply smat_frame1 F (o:=sZt n) (m:=n*n) hws5
    · intro k h1
      by_cases hk : k<(s4.arrs canonical.mem).length
      · exact hf5 k hk (by rw [hO4,phys_ws F hB4.ws,Nat.mul_comm F.e];exact h1)
      · have h1' : (s5.arrs canonical.mem).length ≤ k := by rw [hl5];omega
        simp [List.getD,List.getElem?_eq_none h1',List.getElem?_eq_none (show
          (s4.arrs canonical.mem).length ≤ k by omega)]
    · exact hs'
  have z5 : val F canonical wsR s5 0=val F canonical wsR s4 0 := by
    apply val_of_words F hws5
    intro t ht
    by_cases hk : s4.vars wsR+0*F.e+t<(s4.arrs canonical.mem).length
    · exact hf5 _ hk (by rw [hO4,phys_ws F hB4.ws];left;exact lt_slot ht gZt)
    · have h1' : (s5.arrs canonical.mem).length ≤ s4.vars wsR+0*F.e+t := by rw [hl5];omega
      have h2' : (s4.arrs canonical.mem).length ≤ s4.vars wsR+0*F.e+t := by omega
      rw [List.getD_eq_default _ _ h1',List.getD_eq_default _ _ h2']
  -- second product: D = P Pᵀ
  let L2:=prodLayout sZS sZtS sDS sW2S
  have r6 := sizeAssign_run (B:=B) L2 s5 hB5.cols hv5.degree
    (fun p hp=>⟨fun h=>prod2_free p hp (by rw [h];simp [baseRegs]),
      fun h=>prod2_free p hp (by rw [h];simp [baseRegs])⟩)
    (fun p hp=>hw.sizes p.2 (prodLayout_mem_sizes (by simp [oddSizes]) (by simp [oddSizes])
      (by simp [oddSizes]) (by simp [oddSizes]) p hp))
  let s6:=installed n F.e L2 s5
  have hB6 : Base0 F B n s6 := hB5.installed F L2 prod2_free
  have hsm6 : ∀s,smat F s6 n s=smat F s5 n s := by
    intro s;funext i j;unfold smat;exact installed_val F L2 (fun p hp=>by
      have := prod2_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have z6 : val F canonical wsR s6 0=val F canonical wsR s5 0 := installed_val F L2 (fun p hp=>by
      have := prod2_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have hreg6 : ∀x s,(x,s)∈L2 → s6.vars x=value s n F.e :=
    fun x s h=>installed_mem n F.e L2 s5 prod2_nd x s h
  obtain ⟨s7,r7,hv7,hs7,hp7,hf7,hx7,ha7,hl7,hi7,ho7⟩:=
    Mathproof.Problem18PairBoundaryMatrixPower20261004.product_call_run F n (sZ n) (sZt n)
      (sD n) (sW2 n) Mathproof.Problem18PairBoundaryMatrixPower20261004.accR Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR Mathproof.Problem18PairBoundaryMatrixPower20261004.outR Mathproof.Problem18PairBoundaryMatrixPower20261004.workR s6
      (by rw [hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.accR sZS (by simp [L2,prodLayout])];exact v_sZ n F.e)
      (by rw [hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.baseR sZtS (by simp [L2,prodLayout])];exact v_sZt n F.e)
      (by rw [hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.outR sDS (by simp [L2,prodLayout])];exact v_sD n F.e)
      (by rw [hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.workR sW2S (by simp [L2,prodLayout])];exact v_sW2 n F.e)
      (by rw [hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.nReg Dₛ (by simp [L2,prodLayout])];rfl)
      (by decide) (by decide) (by decide) (by decide) hB6.valid hB6.slots
      (by show s6.vars canonical.modBase+F.e ≤ s6.vars wsR;rw [hB6.mod,hB6.ws];omega)
      hn o4 o5 o6 (hS _ (by unfold sW2 oddEnd;omega))
  have hws7 : s7.vars wsR=s6.vars wsR := hx7 _ (by decide)
  have hB7 : Base0 F B n s7 := by
    refine ⟨hv7,hs7,by rw [hws7];exact hB6.ws,by rw [hx7 _ (by decide)];exact hB6.mod,
      by rw [hl7];exact hB6.len,?_⟩
    rw [(run_frame r7).1 _ (pc_saved colsR (by simp [baseRegs]))];exact hB6.cols
  have hD : smat F s7 n (sD n)=(smat F σ n (sCn n)*smat F σ n (sTB n))*
      (smat F σ n (sCn n)*smat F σ n (sTB n)).transpose := by
    have h := hp7
    rw [matrix_eq_smat F hB6.ws,matrix_eq_smat F hB6.ws,← hws7,matrix_eq_smat F hB7.ws] at h
    rw [h,hsm6,hsm6,hPt,hfr5 _ (Or.inl o4),hsm4,hP]
  have hfr7 : ∀s,(s+n*n ≤ sD n ∨ sW2 n+3 ≤ s) → smat F s7 n s=smat F s6 n s := by
    intro s hs'
    apply smat_frame2 F (o:=sD n) (m:=n*n) (w:=sW2 n) (m':=3) hws7
    · intro k h1 h2
      exact hf7 k h1 h2
    · rcases hs' with h|h
      · left;exact h
      · right;omega
    · rcases hs' with h|h
      · left;omega
      · right;exact h
  have z7 : val F canonical wsR s7 0=val F canonical wsR s6 0 :=
    val_of_words F hws7 (fun t ht=>hf7 _ (Or.inl (lt_slot ht gD)) (Or.inl (lt_slot ht gW2)))
  -- identity at sI
  let L3:=[(Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,sIS)]
  have r8 := sizeAssign_run (B:=B) L3 s7 hB7.cols hv7.degree
    (fun p hp=>⟨fun h=>acc_free p hp (by rw [h];simp [baseRegs]),
      fun h=>acc_free p hp (by rw [h];simp [baseRegs])⟩)
    (fun p hp=>hw.sizes p.2 (by simp [L3] at hp;rw [hp];simp [oddSizes]))
  let s8:=installed n F.e L3 s7
  have hB8 : Base0 F B n s8 := hB7.installed F L3 acc_free
  have hsm8 : ∀s,smat F s8 n s=smat F s7 n s := by
    intro s;funext i j;unfold smat;exact installed_val F L3 (fun p hp=>by
      have := acc_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have z8 : val F canonical wsR s8 0=val F canonical wsR s7 0 := installed_val F L3 (fun p hp=>by
      have := acc_free p hp;intro h;rw [h] at this;simp [baseRegs] at this) _
  have hlay8 : ∀x∈Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,x≠
      Mathproof.Problem18PairBoundaryMatrixPower20261004.accR →
      s8.vars x=s6.vars x := by
    intro x hx hne
    rw [installed_other _ _ _ _ x (by simp [L3,hne])]
    rw [(run_frame r7).1 x (pc_layout x hx)]
  obtain ⟨s9,r9,hv9,hs9,hI9,hf9,ha9,hx9,hl9,hi9,ho9⟩:=
    Mathproof.Problem18PairBoundaryMatrixPower20261004.identity_run F n (sI n) Mathproof.Problem18PairBoundaryMatrixPower20261004.accR s8
      (by rw [installed_mem n F.e L3 s7 (by decide) _ sIS (by simp [L3])];exact v_sI n F.e)
      (by rw [hlay8 Mathproof.Problem18PairBoundaryMatrixPower20261004.nnReg (by decide) (by decide),hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.nnReg (Dₛ *ₛ Dₛ) (by simp [L2,prodLayout])];rfl)
      (by rw [hlay8 Mathproof.Problem18PairBoundaryMatrixPower20261004.n1Reg (by decide) (by decide),hreg6 Mathproof.Problem18PairBoundaryMatrixPower20261004.n1Reg (Dₛ +ₛ Cₛ 1) (by simp [L2,prodLayout])];rfl)
      (by decide) hB8.valid hB8.slots
      (by show s8.vars canonical.modBase+F.e ≤ s8.vars wsR;rw [hB8.mod,hB8.ws];omega)
      (hS _ o8) hw.stride
  have hws9 : s9.vars wsR=s8.vars wsR := hx9 _ (by decide)
  have hB9 : Base0 F B n s9 := ⟨hv9,hs9,by rw [hws9];exact hB8.ws,
    by rw [hx9 _ (by decide)];exact hB8.mod,by rw [hl9];exact hB8.len,
    by rw [hx9 _ (by decide)];exact hB8.cols⟩
  have hfr9 : ∀s,(s+n*n ≤ sI n ∨ sI n+n*n ≤ s) → smat F s9 n s=smat F s8 n s := by
    intro s hs'
    apply smat_frame1 F (o:=sI n) (m:=n*n) hws9
    · intro k h1;exact hf9 k h1
    · exact hs'
  have z9 : val F canonical wsR s9 0=val F canonical wsR s8 0 :=
    val_of_words F hws9 (fun t ht=>hf9 _ (Or.inl (lt_slot ht gI)))
  have hSAc : sSA n+n*n ≤ sZ n := by unfold sSA sZ;omega
  refine ⟨s9,?_,hB9,?_,?_,?_,?_,?_,?_,?_⟩
  · have hall:=r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq r9)))))))
    have e1 : sizeAssignCost L1=sizeAssignCost (prodLayout sCnS sTBS sZS sW1S) := rfl
    have e2 : sizeAssignCost L2=sizeAssignCost (prodLayout sZS sZtS sDS sW2S) := rfl
    have e3 : sizeAssignCost L3=sizeAssignCost [(Mathproof.Problem18PairBoundaryMatrixPower20261004.accR,sIS)] := rfl
    exact hall.mono (by unfold productsCost;omega)
  · rw [hfr9 _ (Or.inl (by unfold sD sI;omega)),hsm8,hD]
  · have h := hI9
    rw [show s8.vars wsR+sI n*F.e=s9.vars wsR+sI n*F.e by rw [hws9],
      matrix_eq_smat F hB9.ws] at h
    exact h
  · rw [hfr9 _ (Or.inl (by unfold sSA sI;omega)),hsm8,hfr7 _ (Or.inl (by unfold sSA sD;omega)),
      hsm6,hfr5 _ (Or.inl (by unfold sSA sZt;omega)),hsm4,hfr3 _ (Or.inl hSAc),hsm2,hsm1]
  · rw [z9,z8,z7,z6,z5,z4,z3,z2,z1]
  · intro a h1 h2
    rw [ha9 a h1,installed_arrs,ha7 a h1 h2,installed_arrs,(run_frame r5).2.1 a (by
      simp [Problem18IMPMatrixTranspose20261001.routine,Problem18IMPMatrixTranspose20261001.body,
        arrayWrites,h1]),installed_arrs,ha3 a h1 h2,installed_arrs,ha1 a h1]
  · rw [hi9,installed_inp,hi7,installed_inp,hi5,installed_inp,hi3,installed_inp,hi1]
  · rw [ho9,installed_out,ho7,installed_out,ho5,installed_out,ho3,installed_out,ho1]

end Mathproof.Problem18PairBoundaryOddComposeProducts20261004
end

-- Module 1677/1686: Mathproof.Meta.Problem18PairBoundaryOddComposeFrame20261004
section
/-!
# Pair boundary, odd tail composition: syntactic write-set facts
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryOddComposeFrame20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Mathproof.Problem18PairBoundaryOddRun20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddKrylov20261004
open Mathproof.Problem18PairBoundaryOddCoordLoop20261004
open Mathproof.Problem18PairBoundaryOddLayout20261004

/-- Registers the whole tail never assigns. -/
def tailKeep : List String :=
  Mathproof.Problem18PairBoundaryStage20261004.stageProtected ++
    [Problem18P36BoundaryDecision20261002.resultReg,
     Mathproof.Problem18PairBoundaryModeUnitary20261004.modeResult]

theorem tail_vars : ∀x∈tailKeep,x∉scalarWrites oddTail := by decide

/-- Registers each stage before the degree loop keeps. -/
def stageKeep : List String :=
  ["q",colsR,canonical.modBase,canonical.exp]

theorem setup_keep : ∀x∈stageKeep,x∉setupRegs := by decide
theorem krylovA_keep : ∀x∈stageKeep ++ [wsR],x∉scalarWrites (krylovStage sSAS sTAS) := by decide
theorem krylovB_keep : ∀x∈stageKeep ++ [wsR],x∉scalarWrites (krylovStage sSBS sTBS) := by decide
theorem coord_keep : ∀x∈stageKeep,x∉scalarWrites coordLoop := by decide
theorem products_keep : ∀x∈stageKeep,x∉scalarWrites products := by decide
theorem krylovA_arrays : arrayWrites (krylovStage sSAS sTAS) ⊆ {canonical.mem,canonical.scratch} := by
  decide
theorem krylovB_arrays : arrayWrites (krylovStage sSBS sTBS) ⊆ {canonical.mem,canonical.scratch} := by
  decide

end Mathproof.Problem18PairBoundaryOddComposeFrame20261004
end

-- Module 1678/1686: Mathproof.Meta.Problem18PairBoundaryOddComposeCore20261004
section
/-!
# Pair boundary, odd tail: composition of the stage runs

`oddTail_run_core` proves the ODD INTERFACE statement of `oddTail_run` from the
degree-loop run `DegLoopHyp` (an explicit premise, discharged in
`Problem18PairBoundaryOddCompose20261004` by PAIR-BOUNDARY's `degLoop_run`).

Stages: `oddSetup` (OddSetup.oddSetup_run); two Krylov tables
(`krylovStage_run_band`, which also keeps the band holding the second sweep vector);
`coordLoop` (OddCoordLoop.coordLoop_run, `N = -T_A⁻¹`); `products`
(`products_run_z`, `D = (N T_B)(N T_B)ᵀ`); `degLoop`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

namespace Mathproof.Problem18PairBoundaryOddComposeCore20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18EliminationCoordinates20260929 Problem18ArrayElimination20260929
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddKrylov20261004
open Mathproof.Problem18PairBoundaryOddCoordLoop20261004
open Mathproof.Problem18PairBoundaryOddProducts20261004
open Mathproof.Problem18PairBoundaryOddRun20261004
open Mathproof.Problem18PairBoundaryOddMath20261004 (rankTest formD)
open Mathproof.Problem18PairBoundaryOddAlg20261004 (table table_transpose formD_eq coords_inverse)
open Mathproof.Problem18PairBoundaryOddComposeKrylov20261004 (krylovStage_run_band)
open Mathproof.Problem18PairBoundaryOddComposeProducts20261004 (products_run_z)
open Mathproof.Problem18PairBoundaryOddComposeFrame20261004
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen Snap)
open Mathproof.Problem18PairBoundaryStage20261004 (pairBank stageProtected)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The state handed to the degree loop (same fields as `OddDegBody.DegInv`). -/
structure DegPre (B n q : Nat) (SA D : Matrix (Fin n) (Fin n) K) (σ0 σ : Env) : Prop where
  slots : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ
  ws : σ.vars wsR=F.e+1
  mod : σ.vars canonical.modBase=0
  len : (σ.arrs canonical.mem).length=memLen n F.e
  cols : σ.vars colsR=n
  z : val F canonical wsR σ 0=0
  sa : smat F σ n (sSA n)=SA
  d : smat F σ n (sD n)=D
  i : smat F σ n (sI n)=1
  q : σ.vars "q"=q
  arrs : ∀a,a≠canonical.mem → a≠canonical.scratch → σ.arrs a=σ0.arrs a
  inp : σ.inp=σ0.inp
  out : σ.out=σ0.out

/-- DEG INTERFACE: the degree-loop run. -/
def DegLoopHyp : Prop :=
  ∀ {B n q : Nat} {SA D : Matrix (Fin n) (Fin n) K} {σ0 σ : Env},
    DegPre F B n q SA D σ0 σ → 0<n → OddWords B n F.e q →
    ∃τ t, Run B degLoop σ τ t ∧ t ≤ degLoopCost F n (Nat.size ((q+1)^(n+1))) ∧
      (τ.vars oddFlag=0 ∨ τ.vars oddFlag=1) ∧
      (τ.vars oddFlag=1 ↔ (List.range n).all (fun i=>rankTest SA D q (i+1))=true) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out

/-! ## Memory bridges -/

theorem slots_transfer {B S : Nat} {σ τ : Env} (h : Slots F canonical wsR S B σ)
    (hv : ValidMemory F B τ)
    (hl : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hsl : (τ.arrs canonical.scratch).length=(σ.arrs canonical.scratch).length)
    (hm : τ.vars canonical.modBase=σ.vars canonical.modBase) (hws : τ.vars wsR=σ.vars wsR)
    (hx : τ.vars canonical.exp=σ.vars canonical.exp) : Slots F canonical wsR S B τ := by
  have hbase : Base F canonical B τ := {
    names:=h.base.names
    degree:=hv.degree
    prime:=hv.prime
    arithmetic_word:=hv.arithmetic_word
    inverse_word:=hv.inverse_word
    memory_word:=hv.memory_word
    scratch_word:=hv.scratch_word
    scratch_fit:=by rw [hsl];exact h.base.scratch_fit
    modulus_fit:=by rw [hm,hl];exact h.base.modulus_fit
    modulus_value:=by
      intro i
      have := hv.modulus_value i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at this
      exact this
    exp_word:=by rw [hx];exact h.base.exp_word
    priv:=h.base.priv }
  exact Problem18IMPSlotsMemory20261001.slots_of_valid F hv hbase h.ws_reg
    (by rw [hws,hl];exact h.fit) (by rw [hm,hws];exact h.modulus_apart) h.slots_word

theorem smat_words {σ τ : Env} {n s : Nat} (hws : τ.vars wsR=σ.vars wsR)
    (h : ∀k,k<σ.vars wsR+(s+n*n)*F.e →
      (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) :
    smat F τ n s=smat F σ n s := by
  funext i j
  unfold smat
  apply val_of_words F hws
  intro t ht
  apply h
  have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
  have hm := Nat.mul_le_mul_right F.e (show s+i.val*n+j.val+1 ≤ s+n*n by omega)
  rw [Nat.add_mul _ 1,Nat.one_mul] at hm
  omega

/-- Prefix frame on a slot block (workspace `e+1`). -/
theorem smat_pre {σ τ : Env} {n s cut : Nat} (hwt : τ.vars wsR=F.e+1) (hws : σ.vars wsR=F.e+1)
    (h : ∀j<cut,(τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0)
    (hc : F.e+1+(s*F.e+n*n*F.e) ≤ cut) : smat F τ n s=smat F σ n s := by
  apply smat_words F (by rw [hwt,hws])
  intro k hk
  apply h
  rw [hws,Nat.add_mul] at hk
  omega

theorem smat_vals {σ τ : Env} {n s : Nat}
    (h : ∀s',s ≤ s' → s'<s+n*n → val F canonical wsR τ s'=val F canonical wsR σ s') :
    smat F τ n s=smat F σ n s := by
  funext i j
  have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
  exact h _ (by omega) (by omega)

theorem smat_value {σ : Env} {n s : Nat} (hws : σ.vars wsR=F.e+1) (i j : Fin n) :
    smat F σ n s i j=Problem18IMPBoundaryKrylov20261001.value F σ (phys F.e s) n j.val i.val := by
  show val F canonical wsR σ (s+i.val*n+j.val)=_
  unfold Problem18ClaudeIMPSlots20261001.val Problem18IMPBoundaryKrylov20261001.value phys
  rw [hws,show F.e+1+(s+i.val*n+j.val)*F.e=F.e+1+s*F.e+F.e*(i.val*n+j.val) by ring]

theorem value_words {σ τ : Env} {base n i j : Nat}
    (h : ∀t<F.e,(τ.arrs canonical.mem).getD (base+F.e*(j*n+i)+t) 0=
      (σ.arrs canonical.mem).getD (base+F.e*(j*n+i)+t) 0) :
    Problem18IMPBoundaryKrylov20261001.value F τ base n i j=
      Problem18IMPBoundaryKrylov20261001.value F σ base n i j := by
  unfold Problem18IMPBoundaryKrylov20261001.value
  apply congrArg (decode F)
  funext k
  exact h k.val k.isLt

theorem mat_smat {σ : Env} {n s : Nat} (hws : σ.vars wsR=F.e+1) :
    Problem18IMPMatrixMemory20261001.matrix F σ (phys F.e s) n n=smat F σ n s := by
  rw [phys_ws F hws,matrix_eq_smat F hws]

theorem table_unit {n : Nat} (SA : Matrix (Fin n) (Fin n) K) (hsq : Squarefree SA.charpoly) :
    IsUnit (table SA (Problem18PairBoundarySemantics20261004.sweepOf SA).1).det := by
  have hk : IsUnit (Problem18KrylovCandidate20260930.krylovMatrix SA.toLin'
      (Problem18PairBoundarySemantics20261004.sweepOf SA).1).det :=
    Problem18KrylovCandidate20260930.krylovMatrix_isUnit_det _ _
      (Problem18DeterministicCyclicSweep20261001.cyclicVector_correct SA.toLin'
        (by rwa [Matrix.charpoly_toLin']))
  rw [← table_transpose,Matrix.det_transpose] at hk
  exact hk

/-! ## The composition -/

theorem oddTail_run_core (hdeg : DegLoopHyp F) {B n q : Nat} {W' : String}
    {SA SB : Matrix (Fin n) (Fin n) K} {σ : Env}
    (hS : Slots F canonical W' (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=memLen n F.e)
    (hcols : σ.vars Problem18IMPTensorGather20261002.cols=n) (hq : σ.vars "q"=q)
    (hA : Snap F σ 0 SA) (hB : Snap F σ (memLen n F.e) SB)
    (hpair : 2*memLen n F.e ≤ (σ.arrs pairBank).length)
    (hn : 0<n) (hsq : Squarefree SA.charpoly) (hw : OddWords B n F.e q) :
    ∃τ t,Run B oddTail σ τ t ∧ t ≤ oddCost F n q ∧
      (τ.vars oddFlag=0 ∨ τ.vars oddFlag=1) ∧
      (τ.vars oddFlag=1 ↔
        (List.range n).all (fun i=>rankTest SA
          (formD SA SB (Problem18PairBoundarySemantics20261004.sweepOf SA).1
            (Problem18PairBoundarySemantics20261004.sweepOf SB).1) q (i+1))=true) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      (∀x∈stageProtected++[Problem18P36BoundaryDecision20261002.resultReg,
          Mathproof.Problem18PairBoundaryModeUnitary20261004.modeResult],τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hEnd := (layout_facts n).2.2
  have hsz := hw.sizes
  -- 1. setup
  have hsw : SetupWords B n F.e := ⟨hw.mem,hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),
    hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),
    hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes])⟩
  obtain ⟨s1,c1,r1,hc1,hR,hv1,ha1,hi1,ho1⟩:=oddSetup_run F hS hmod hlen hcols hA hB hpair hsw
  have k1 : ∀x∈stageKeep,s1.vars x=σ.vars x := fun x hx=>hv1 x (setup_keep x hx)
  have cols1 : s1.vars colsR=n := by rw [k1 colsR (by decide)];exact hcols
  have mod1 : s1.vars canonical.modBase=0 := by rw [k1 _ (by decide)];exact hmod
  have exp1 : s1.vars canonical.exp<B := by rw [k1 _ (by decide)];exact hS.base.exp_word
  -- layout arithmetic
  have hmtA : sSA n+n*n ≤ sTA n := by unfold sSA sTA;omega
  have htwA : sTA n+n*n ≤ sKW n := by unfold sTA sKW;omega
  have hmtB : sSB n+n*n ≤ sTB n := by unfold sSB sTB;omega
  have htwB : sTB n+n*n ≤ sKW n := by unfold sTB sKW;omega
  have hwe : sKW n+3 ≤ oddEnd n := by unfold sKW oddEnd;omega
  have hTB : sTB n=sTA n+n*n := by unfold sTB sTA;omega
  have hKW : sKW n=sTB n+n*n := by unfold sKW sTB;omega
  have hSB : sSB n=sSA n+n*n := by unfold sSB sSA;omega
  have hTA1 : 1 ≤ sTA n := by unfold sTA r0;omega
  have gTA : F.e ≤ sTA n*F.e := by
    have := Nat.mul_le_mul_right F.e hTA1;rw [Nat.one_mul] at this;exact this
  have eTB : sTB n*F.e=sTA n*F.e+n*n*F.e := by rw [hTB,Nat.add_mul]
  have eKW : sKW n*F.e=sTB n*F.e+n*n*F.e := by rw [hKW,Nat.add_mul]
  have eSB : sSB n*F.e=sSA n*F.e+n*n*F.e := by rw [hSB,Nat.add_mul]
  have eTA : sSB n*F.e+n*n*F.e ≤ sTA n*F.e := by
    rw [← Nat.add_mul];exact Nat.mul_le_mul_right F.e (by unfold sSB sTA;omega)
  have hcomm : F.e*(n*n)=n*n*F.e := by ring
  have hcomm1 : F.e*n=n*F.e := by ring
  have hnn : n*F.e ≤ n*n*F.e := Nat.mul_le_mul_right F.e (Nat.le_mul_of_pos_left n hn)
  have hSAeq : sSA n=r0 n := rfl
  -- 2. Krylov A
  obtain ⟨s2,c2,r2,hc2,hvl2,pre2,band2,tab2,len2,vars2,arrs2,i2,o2⟩:=
    krylovStage_run_band F sSAS sTAS (v_sSA n F.e) (v_sTA n F.e) hmtA htwA hwe hn s1 hR.valid
      cols1 exp1 mod1 hR.len (hsz _ (by simp [oddSizes])) (hsz _ (by simp [oddSizes]))
      (hsz _ (by simp [oddSizes]))
  have k2 : ∀x∈stageKeep++[wsR],s2.vars x=s1.vars x := fun x hx=>vars2 x (krylovA_keep x hx)
  have cols2 : s2.vars colsR=n := by rw [k2 colsR (by decide)];exact cols1
  have mod2 : s2.vars canonical.modBase=0 := by rw [k2 _ (by decide)];exact mod1
  have exp2 : s2.vars canonical.exp<B := by rw [k2 _ (by decide)];exact exp1
  have ws2 : s2.vars wsR=F.e+1 := by rw [k2 _ (by decide)];exact hR.ws
  have mlen2 : (s2.arrs canonical.mem).length=memLen n F.e := by rw [len2];exact hR.len
  -- 3. Krylov B
  obtain ⟨s3,c3,r3,hc3,hvl3,pre3,band3,tab3,len3,vars3,arrs3,i3,o3⟩:=
    krylovStage_run_band F sSBS sTBS (v_sSB n F.e) (v_sTB n F.e) hmtB htwB hwe hn s2 hvl2
      cols2 exp2 mod2 mlen2 (hsz _ (by simp [oddSizes])) (hsz _ (by simp [oddSizes]))
      (hsz _ (by simp [oddSizes]))
  have k3 : ∀x∈stageKeep++[wsR],s3.vars x=s2.vars x := fun x hx=>vars3 x (krylovB_keep x hx)
  have cols3 : s3.vars colsR=n := by rw [k3 colsR (by decide)];exact cols2
  have ws3 : s3.vars wsR=F.e+1 := by rw [k3 _ (by decide)];exact ws2
  have mlen3 : (s3.arrs canonical.mem).length=memLen n F.e := by rw [len3];exact mlen2
  have hS3 : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B s3 :=
    slots_transfer F hR.slots hvl3 (by rw [len3,len2]) (by rw [len3,len2])
      (by rw [k3 _ (by decide),k2 _ (by decide)]) (by rw [k3 _ (by decide),k2 _ (by decide)])
      (by rw [k3 _ (by decide),k2 _ (by decide)])
  have hz3 : val F canonical wsR s3 0=0 := by
    unfold Problem18ClaudeIMPSlots20261001.val
    rw [ws3]
    have hsl : slice F s3 canonical (F.e+1+0*F.e)=fun _=>0 := by
      funext t
      show (s3.arrs canonical.mem).getD (F.e+1+0*F.e+t.val) 0=0
      have ht := t.isLt
      rw [pre3 _ (by unfold phys;omega),pre2 _ (by unfold phys;omega)]
      have := hR.zero t.val ht
      simpa using this
    rw [hsl]
    exact Mathproof.Problem18P351ClaudeMatrixPower20261003.decode_zeros F
  -- semantic content after the Krylov stages
  let vA := (Problem18PairBoundarySemantics20261004.sweepOf SA).1
  let vB := (Problem18PairBoundarySemantics20261004.sweepOf SB).1
  have hSA1 : smat F s1 n (sSA n)=SA := by rw [← mat_smat F hR.ws];exact hR.matA
  have hSB1 : smat F s1 n (sSB n)=SB := by rw [← mat_smat F hR.ws];exact hR.matB
  have hSA2 : smat F s2 n (sSA n)=SA := by
    rw [smat_pre F ws2 hR.ws pre2 (by unfold phys;omega),hSA1]
  have hSB2 : smat F s2 n (sSB n)=SB := by
    rw [smat_pre F ws2 hR.ws pre2 (by unfold phys;omega),hSB1]
  have hTA2 : smat F s2 n (sTA n)=table SA vA := by
    funext i j
    rw [smat_value F ws2 i j,tab2 i.val i.isLt j,hR.matA]
    have hvec : (fun k : Fin n=>Problem18IMPBoundaryKrylov20261001.value F s1
        (phys F.e (sTA n)) n k.val 0)=vA := funext hR.vecA
    rw [hvec]
    rfl
  have hTA3 : smat F s3 n (sTA n)=table SA vA := by
    rw [smat_pre F ws3 ws2 pre3 (by unfold phys;omega),hTA2]
  have hSA3 : smat F s3 n (sSA n)=SA := by
    rw [smat_pre F ws3 ws2 pre3 (by unfold phys;omega),hSA2]
  have hTB3 : smat F s3 n (sTB n)=table SB vB := by
    funext i j
    rw [smat_value F ws3 i j,tab3 i.val i.isLt j,mat_smat F ws2,hSB2]
    have hvec : (fun k : Fin n=>Problem18IMPBoundaryKrylov20261001.value F s2
        (phys F.e (sTB n)) n k.val 0)=vB := by
      funext k
      rw [value_words F (fun t ht=>band2 _ ?_ ?_)]
      · exact hR.vecB k
      · unfold phys;omega
      · have hk := k.isLt
        have h1 := Nat.mul_le_mul_left F.e (show k.val+1 ≤ n from hk)
        rw [Nat.mul_add,Nat.mul_one] at h1
        unfold phys
        simp only [Nat.zero_mul,Nat.zero_add]
        omega
    rw [hvec]
    rfl
  -- 4. coordinate solves
  have cw : CoordWords B n F.e := ⟨hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),
    hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes]),
    hsz _ (by simp [oddSizes]),hsz _ (by simp [oddSizes])⟩
  obtain ⟨s4,r4,hS4,ws4,mlen4,hz4,cols4,hN4,hpres4,_,harr4,hi4,ho4⟩:=
    coordLoop_run F s3 hS3 ws3 mlen3 hz3 cols3 cw
  have k4 : ∀x∈stageKeep,s4.vars x=s3.vars x := fun x hx=>(run_frame r4).1 x (coord_keep x hx)
  have mod4 : s4.vars canonical.modBase=0 := by
    rw [k4 _ (by decide),k3 _ (by decide),k2 _ (by decide)];exact mod1
  have hslots : ∀s,s+n*n ≤ oddEnd n → s+n*n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n :=
    fun s h=>h.trans hEnd
  have hSA4 : smat F s4 n (sSA n)=SA := by
    rw [smat_vals F (fun s' h1 h2=>hpres4 s' (by rw [hSAeq] at h1;exact h1)
      (by have := hslots (sSA n) (by unfold sSA oddEnd;omega);omega)
      (Or.inl (by unfold sSA sCn at *;omega))),hSA3]
  have hTB4 : smat F s4 n (sTB n)=table SB vB := by
    rw [smat_vals F (fun s' h1 h2=>hpres4 s' (by unfold sTB at h1;omega)
      (by have := hslots (sTB n) (by unfold sTB oddEnd;omega);omega)
      (Or.inr (by unfold sTB sCn at *;omega))),hTB3]
  have hfun : (fun a b : Fin n=>val F canonical wsR s3 (sTA n+a.val*n+b.val))=
      fun a b=>table SA vA a b := by
    funext a b;exact congrFun (congrFun hTA3 a) b
  let N := smat F s4 n (sCn n)
  have hN : ∀i j:Fin n,N i j=-read (coordinates (fun a b=>table SA vA a b)
      (fun k=>if k.val=i.val then 1 else 0)) j := by
    intro i j
    have h := hN4 i.val i.isLt j
    rw [hfun] at h
    exact h
  have hNV : N*table SA vA=-1 := coords_inverse (table SA vA) (table_unit SA hsq) N hN
  -- 5. products
  obtain ⟨s5,r5,hB5,hD5,hI5,hSA5,hz5,harr5,hi5,ho5⟩:=
    products_run_z F (q:=q) s4 hS4 ws4 mod4 mlen4 cols4 hn hw
  have hD : smat F s5 n (sD n)=formD SA SB vA vB := by
    rw [hD5,hTB4,formD_eq SA SB vA vB N hNV]
  have k5 : ∀x∈stageKeep,s5.vars x=s4.vars x := fun x hx=>(run_frame r5).1 x (products_keep x hx)
  have hq5 : s5.vars "q"=q := by
    rw [k5 _ (by decide),k4 _ (by decide),k3 _ (by decide),k2 _ (by decide),k1 _ (by decide)]
    exact hq
  have harrs5 : ∀a,a≠canonical.mem → a≠canonical.scratch → s5.arrs a=σ.arrs a := by
    intro a h1 h2
    have hA2 : a∉arrayWrites (krylovStage sSAS sTAS) := fun h=>by
      have := krylovA_arrays h;simp at this;tauto
    have hB2 : a∉arrayWrites (krylovStage sSBS sTBS) := fun h=>by
      have := krylovB_arrays h;simp at this;tauto
    rw [harr5 a h1 h2,harr4 a h1 h2,arrs3 a hB2,arrs2 a hA2,ha1 a h1]
  have hpre : DegPre F B n q SA (formD SA SB vA vB) σ s5 :=
    ⟨hB5.slots,hB5.ws,hB5.mod,hB5.len,hB5.cols,by rw [hz5,hz4],by rw [hSA5,hSA4],hD,hI5,hq5,
      harrs5,by rw [hi5,hi4,i3,i2,hi1],by rw [ho5,ho4,o3,o2,ho1]⟩
  -- 6. degree loop
  obtain ⟨s6,c6,r6,hc6,hflag,hiff,harr6,hi6,ho6⟩:=hdeg hpre hn hw
  have rall : Run B oddTail σ s6 (c1+(c2+(c3+(coordLoopCost F n+(productsCost F n+c6))))) :=
    r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))
  refine ⟨s6,_,rall,?_,hflag,hiff,?_,?_,?_,?_⟩
  · unfold oddCost krylovCost
    omega
  · intro a h1 h2;rw [harr6 a h1 h2];exact harrs5 a h1 h2
  · intro x hx;exact (run_frame rall).1 x (tail_vars x hx)
  · rw [hi6];exact hpre.inp
  · rw [ho6];exact hpre.out

end Mathproof.Problem18PairBoundaryOddComposeCore20261004
end

-- Module 1679/1686: Mathproof.Meta.Problem18PairBoundaryOddCostStages20261004
section
/-!
# Pair boundary, odd characteristic: polynomial bounds of the stage costs

Every stage cost of the odd tail is bounded by `c * X^d` (explicit numerals) whenever
`1 ≤ X` dominates `n`, `F.e` and `F.p.size`.  Proofs split sums, products and powers
monomial by monomial (`pbound`); no `nlinarith`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryOddCostStages20261004

open Mathproof.Problem18P36BoundaryCost20261004
open Problem18AllFormatRoot20260930

/-- Layout-unfolding lemmas used before `pbound`. -/
macro "layout_unfold" : tactic => `(tactic| (
  try simp only [Mathproof.Problem18PairBoundaryPrefix20261004.memLen,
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
      Mathproof.Problem18ClaudeIMPPivot20261001.rowStart]))

theorem memLen_le {X n e : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : e ≤ X) :
    Mathproof.Problem18PairBoundaryPrefix20261004.memLen n e ≤ 10^6*X^5 := by
  apply pb_close hX
  · layout_unfold; pbound
  · decide +kernel
  · decide +kernel

theorem setupCost_le {X n e : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : e ≤ X) :
    Mathproof.Problem18PairBoundaryOddSetup20261004.setupCost n e ≤ 10^12*X^5 := by
  apply pb_close hX
  · simp only [Mathproof.Problem18PairBoundaryOddSetup20261004.setupCost]
    layout_unfold; pbound
  · decide +kernel
  · decide +kernel

theorem krylovLoop_le {X n e : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : e ≤ X) :
    Problem18IMPBoundaryKrylov20261001.loopCost e n (n-1) ≤ 10^6*X^6 := by
  have hmono : Problem18IMPBoundaryKrylov20261001.loopCost e n (n-1) ≤
      Problem18IMPBoundaryKrylov20261001.loopCost e n n := by
    unfold Problem18IMPBoundaryKrylov20261001.loopCost
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le n 1)) _
  refine hmono.trans ?_
  apply pb_close hX
  · simp only [Problem18IMPBoundaryKrylov20261001.loopCost,
      Problem18IMPBoundaryKrylov20261001.stepCost, Problem18IMPMatrixProductLoop20261001.cost]
    pbound
  · decide +kernel
  · decide +kernel

section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
set_option linter.unusedSectionVars false

theorem coordLoopCost_le {X n : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : F.e ≤ X)
    (hp : F.p.size ≤ X) :
    Mathproof.Problem18PairBoundaryOddCoordLoop20261004.coordLoopCost F n ≤ 10^15*X^8 := by
  apply pb_close hX
  · simp only [Mathproof.Problem18PairBoundaryOddCoordLoop20261004.coordLoopCost,
      Mathproof.Problem18PairBoundaryOddCoordIter20261004.iterCost,
      Mathproof.Problem18PairBoundaryOddCoordBuild20261004.buildCost,
      Mathproof.Problem18PairBoundaryOddCoordBuild20261004.rowCost,
      Problem18IMPConcreteEliminationBounds20261001.macroBudget]
    pbound
  · decide +kernel
  · decide +kernel

open Mathproof.Problem18PairBoundaryOddLayout20261004 in
theorem krylovCostA_le {X n : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : F.e ≤ X) :
    Mathproof.Problem18PairBoundaryOddRun20261004.krylovCost F n sSAS sTAS ≤ 10^7*X^6 := by
  unfold Mathproof.Problem18PairBoundaryOddRun20261004.krylovCost
  have h := krylovLoop_le hX hn he
  have hc : 60+(Mathproof.Problem18PairBoundaryOddSetup20261004.byteE sSAS).size+
      (Mathproof.Problem18PairBoundaryOddSetup20261004.byteE sTAS).size+
      (Mathproof.Problem18PairBoundaryOddSetup20261004.byteE sKWS).size ≤ 10^6 := by
    decide +kernel
  have h1 : 1 ≤ X^6 := Nat.one_le_pow _ _ hX
  omega

open Mathproof.Problem18PairBoundaryOddLayout20261004 in
theorem krylovCostB_le {X n : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : F.e ≤ X) :
    Mathproof.Problem18PairBoundaryOddRun20261004.krylovCost F n sSBS sTBS ≤ 10^7*X^6 := by
  unfold Mathproof.Problem18PairBoundaryOddRun20261004.krylovCost
  have h := krylovLoop_le hX hn he
  have hc : 60+(Mathproof.Problem18PairBoundaryOddSetup20261004.byteE sSBS).size+
      (Mathproof.Problem18PairBoundaryOddSetup20261004.byteE sTBS).size+
      (Mathproof.Problem18PairBoundaryOddSetup20261004.byteE sKWS).size ≤ 10^6 := by
    decide +kernel
  have h1 : 1 ≤ X^6 := Nat.one_le_pow _ _ hX
  omega

theorem productsCost_le {X n : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : F.e ≤ X) :
    Mathproof.Problem18PairBoundaryOddRun20261004.productsCost F n ≤ 10^12*X^5 := by
  apply pb_close hX
  · simp only [Mathproof.Problem18PairBoundaryOddRun20261004.productsCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.productCost,
      Problem18IMPMatrixProductLoop20261001.cost]
    pbound
  · decide +kernel
  · decide +kernel

/-- The degree-test loop, with every exponent of bit length `≤ s ≤ X^2`. -/
theorem degLoopCost_le {X n s : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : F.e ≤ X)
    (hp : F.p.size ≤ X) (hs : s ≤ 1*X^2) :
    Mathproof.Problem18PairBoundaryOddRun20261004.degLoopCost F n s ≤ 10^17*X^9 := by
  apply pb_close hX
  · simp only [Mathproof.Problem18PairBoundaryOddRun20261004.degLoopCost,
      Mathproof.Problem18PairBoundaryOddRun20261004.degBodyCost,
      Mathproof.Problem18PairBoundaryOddRun20261004.ewCost,
      Mathproof.Problem18PairBoundaryOddRun20261004.rankCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.bodyCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.productCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.copyCost,
      Problem18IMPMatrixProductLoop20261001.cost,
      Problem18IMPConcreteEliminationBounds20261001.macroBudget]
    pbound
  · decide +kernel
  · decide +kernel

end

/-- Matrix power with exponent of bit length `s ≤ X^2`. -/
theorem powerCost_le {X n e s : Nat} (hX : 1 ≤ X) (hn : n ≤ X) (he : e ≤ X) (hs : s ≤ 1*X^2) :
    Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost e n s ≤ 10^7*X^7 := by
  apply pb_close hX
  · simp only [Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.bodyCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.productCost,
      Mathproof.Problem18PairBoundaryMatrixPower20261004.copyCost,
      Problem18IMPMatrixProductLoop20261001.cost]
    pbound
  · decide +kernel
  · decide +kernel

/-- Bit length of the exponent bound used by `oddCost`. -/
theorem size_succ_pow_le (q n : Nat) : ((q+1)^(n+1)).size ≤ (n+1)*(q.size+1) := by
  rw [Nat.size_le]
  have h1 : q+1 < 2^(q.size+1) := by
    have := Nat.lt_size_self q
    rw [Nat.pow_succ]; omega
  calc (q+1)^(n+1) < (2^(q.size+1))^(n+1) := Nat.pow_lt_pow_left h1 (by omega)
    _ = 2^((n+1)*(q.size+1)) := by rw [← Nat.pow_mul, Nat.mul_comm]

end Mathproof.Problem18PairBoundaryOddCostStages20261004
end

-- Module 1680/1686: Mathproof.Meta.Problem18PairBoundaryOddCost20261004
section
/-!
# Pair boundary, odd characteristic: polynomial bound of `oddCost`

`oddCost F n q ≤ 2*10^17 * (X+1)^9` whenever `F.e`, `F.p.size`, `q.size`, `n ≤ X`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryOddCost20261004

open Problem18AllFormatRoot20260930
open Mathproof.Problem18PairBoundaryOddCostStages20261004

/-- ODD INTERFACE cost bound: `C = 2*10^17`, `D = 9`. -/
theorem oddCost_le {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) {n q X : Nat}
    (he : F.e ≤ X) (hp : F.p.size ≤ X) (hq : q.size ≤ X) (hn : n ≤ X) :
    Mathproof.Problem18PairBoundaryOddRun20261004.oddCost F n q ≤
      200000000000000000*(X+1)^9 := by
  have hY : 1 ≤ X+1 := by omega
  have he' : F.e ≤ X+1 := by omega
  have hp' : F.p.size ≤ X+1 := by omega
  have hn' : n ≤ X+1 := by omega
  have hs : ((q+1)^(n+1)).size ≤ 1*(X+1)^2 := by
    have h1 := size_succ_pow_le q n
    have h2 : (n+1)*(q.size+1) ≤ (X+1)*(X+1) := Nat.mul_le_mul (by omega) (by omega)
    calc ((q+1)^(n+1)).size ≤ (X+1)*(X+1) := h1.trans h2
      _ = 1*(X+1)^2 := by ring
  have h1 := setupCost_le hY hn' he'
  have h2 := krylovCostA_le F hY hn' he'
  have h3 := krylovCostB_le F hY hn' he'
  have h4 := coordLoopCost_le F hY hn' he' hp'
  have h5 := productsCost_le F hY hn' he'
  have h6 := degLoopCost_le F hY hn' he' hp' hs
  have m5 : (X+1)^5 ≤ (X+1)^9 := Nat.pow_le_pow_right hY (by norm_num)
  have m6 : (X+1)^6 ≤ (X+1)^9 := Nat.pow_le_pow_right hY (by norm_num)
  have m8 : (X+1)^8 ≤ (X+1)^9 := Nat.pow_le_pow_right hY (by norm_num)
  have m0 : 1 ≤ (X+1)^9 := Nat.one_le_pow _ _ hY
  unfold Mathproof.Problem18PairBoundaryOddRun20261004.oddCost
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  omega

end Mathproof.Problem18PairBoundaryOddCost20261004
end

-- Module 1681/1686: Mathproof.Meta.Problem18PairBoundaryAsmOddHyp20261004
section
/-!
# Boundary pair assembly: the odd tail satisfies `OddHyp`

`oddWords_of_word`: every odd-tail word bound holds at the routed word size.
`oddHyp_core`: `OddHyp oddTail oddEnvelope`, given the degree-loop premise of
`oddTail_run_core` (discharged in `Problem18PairBoundaryAsmProgram20261004`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryAsmOddHyp20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18TensorSorting20261001
open Mathproof.Problem18P36RoutedAssembly20261003
open Mathproof.Problem18P36BoundaryCost20261004
open Mathproof.Problem18P36BoundarySourceRun20261004
open Mathproof.Problem18PairBoundaryStage20261004
open Mathproof.Problem18PairBoundaryPrefix20261004
open Mathproof.Problem18PairBoundaryPrefixRun20261004
open Mathproof.Problem18PairBoundaryPrefixFull20261004
open Mathproof.Problem18PairBoundaryAsmSemantic20261004
open Mathproof.Problem18PairBoundaryAsmLegOdd20261004
open Mathproof.Problem18PairBoundaryAsmMain20261004
open Mathproof.Problem18PairBoundaryAsmGeneric20261004
open Mathproof.Problem18PairBoundaryOddRun20261004
open Mathproof.Problem18P36BoundaryRoutedController20261003 (boundaryWidth boundaryHeight)

theorem oddSizes_small : ∀ s ∈ oddSizes, majorant s 0 0 ≤ 10^60 ∧ sdeg s ≤ 60 := by
  decide +kernel

theorem oddWords_of_word {N n e q : Nat} (hn : n ≤ N) (he : e ≤ N) (hq : q.size + 1 ≤ N) :
    OddWords (wordOf N) n e q := by
  have hX1 : 1 ≤ N+1 := by omega
  have xn : n ≤ N+1 := by omega
  have xe : e ≤ N+1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := oddSizes_small s hs
    exact majorant_fits s hn he h1 h2
  · exact (Mathproof.Problem18PairBoundaryAsmInput20261004.pair_words hn he).2
  · exact prime_power_fits (p:=q) (e:=n) (N:=N) (by omega) hn
  · exact (poly_fits (Q := (n+1)*e) (N := N) (by polyfit)).1

/-- The odd tail satisfies the assembly's odd premise, given the degree loop. -/
theorem oddHyp_core
    (hdeg : ∀ {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K),
      Mathproof.Problem18PairBoundaryOddComposeCore20261004.DegLoopHyp F) :
    OddHyp oddTail oddEnvelope := by
  intro K _ _ _ F N a b c q A T σ τ hpi hpo heN haN hbN hcN hpN hqN hp2 hfc
  have hsrc := hpi.src
  have hreg : ∀ x ∈ stageProtected, τ.vars x = σ.vars x := hpo.regs
  obtain ⟨s1,s2,s3⟩ := shape_le (sortOrder a b c) a b c N haN hbN hcN
  have nN : boundaryWidth a b c ≤ N := by unfold boundaryWidth; omega
  have hmod : τ.vars canonical.modBase = 0 :=
    (hreg canonical.modBase (by decide)).trans hsrc.modBase_zero
  have hcols : τ.vars Problem18IMPTensorGather20261002.cols = boundaryWidth a b c :=
    (hreg Problem18IMPTensorGather20261002.cols (by decide)).trans hsrc.cols_eq
  have hq : τ.vars "q" = q := (hreg "q" (by decide)).trans hsrc.q_reg
  have hpair : 2*memLen (boundaryWidth a b c) F.e ≤ (τ.arrs pairBank).length := by
    rw [hpo.pair_len]; exact hpi.pair_fit
  have hsq := squarefree_of_first false q A hpi.src.first hfc
  obtain ⟨τ1, t, hr, ht, hb, hi, harr, hregs, hin, hout⟩ :=
    Mathproof.Problem18PairBoundaryOddComposeCore20261004.oddTail_run_core F (hdeg F)
      hpo.slots hmod hpo.mem_len hcols hq hpo.snapA hpo.snapB hpair hsrc.width_pos hsq
      (oddWords_of_word nN heN hqN)
  have hc := Mathproof.Problem18PairBoundaryOddCost20261004.oddCost_le F (n := boundaryWidth a b c)
    (q := q) (X := N) heN (by omega) (by omega) nN
  exact ⟨τ1, t, hr, ht.trans hc, hb, hi, harr, hregs, hin, hout⟩

end Mathproof.Problem18PairBoundaryAsmOddHyp20261004
end

-- Module 1682/1686: Mathproof.Meta.Problem18PairBoundaryOddDegBody20261004
section
/-!
# Pair boundary, odd characteristic: one degree test
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

namespace Mathproof.Problem18PairBoundaryOddRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddAssign20261004
open Mathproof.Problem18PairBoundaryOddProducts20261004
open Mathproof.Problem18PairBoundaryOddRank20261004
open Mathproof.Problem18PairBoundaryOddMath20261004 (rankTest stack)
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen zeroGap memLenSize)

local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Dₛ"=>SizeExpr.dim
local notation "Cₛ"=>SizeExpr.lit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem Base0.of_valid {B n : Nat} {σ τ : Env} (h : Base0 F B n σ) (hv : ValidMemory F B τ)
    (hl : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hsl : (τ.arrs canonical.scratch).length=(σ.arrs canonical.scratch).length)
    (hvars : ∀x∈baseRegs,τ.vars x=σ.vars x) : Base0 F B n τ := by
  have hm := hvars canonical.modBase (by simp [baseRegs])
  have hws := hvars wsR (by simp [baseRegs])
  have hx := hvars canonical.exp (by simp [baseRegs])
  have hbase : Base F canonical B τ := {
    names:=h.slots.base.names
    degree:=hv.degree
    prime:=hv.prime
    arithmetic_word:=hv.arithmetic_word
    inverse_word:=hv.inverse_word
    memory_word:=hv.memory_word
    scratch_word:=hv.scratch_word
    scratch_fit:=by rw [hsl];exact h.slots.base.scratch_fit
    modulus_fit:=by rw [hm,hl];exact h.slots.base.modulus_fit
    modulus_value:=by
      intro i
      have := hv.modulus_value i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at this
      exact this
    exp_word:=by rw [hx];exact h.slots.base.exp_word
    priv:=h.slots.base.priv }
  refine ⟨hv,Problem18IMPSlotsMemory20261001.slots_of_valid F hv hbase h.slots.ws_reg
    (by rw [hws,hl];exact h.slots.fit) (by rw [hm,hws];exact h.slots.modulus_apart)
    h.slots.slots_word,by rw [hws];exact h.ws,by rw [hm];exact h.mod,by rw [hl];exact h.len,
    by rw [hvars colsR (by simp [baseRegs])];exact h.cols⟩

/-- Entrywise results as slot matrices. -/
theorem ew_smat {σ τ : Env} {n a b o : Nat} {f : K → K → K}
    (hws : σ.vars wsR=F.e+1) (hwt : τ.vars wsR=F.e+1)
    (h : ∀t<n*n,decode F (slice F τ canonical (phys F.e o+t*F.e))=
      f (decode F (slice F σ canonical (phys F.e a+t*F.e)))
        (decode F (slice F σ canonical (phys F.e b+t*F.e)))) :
    smat F τ n o=Matrix.of fun i j=>f (smat F σ n a i j) (smat F σ n b i j) := by
  funext i j
  have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
  have hh := h _ hij
  simp only [Matrix.of_apply,smat]
  unfold Problem18ClaudeIMPSlots20261001.val
  rw [hws,hwt]
  have e1 : ∀s,F.e+1+(s+i.val*n+j.val)*F.e=phys F.e s+(i.val*n+j.val)*F.e := by
    intro s;unfold phys;ring
  rw [e1,e1,e1];exact hh

def keepRegs : List String :=
  baseRegs ++ [expR,degR,oddFlag,r1R,"q"]

def powL (n : Nat) (inp : Nat) : Mathproof.Problem18PairBoundaryMatrixPower20261004.Layout :=
  ⟨n,inp,sAcc n,sBase n,sCopy n,sOut n,sWork n⟩

theorem keep_prog : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
    x∉scalarWrites Mathproof.Problem18PairBoundaryMatrixPower20261004.program := by decide

theorem keep_ew : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
    Problem18PairBoundaryEntrywise20261004.frameVars x := by decide

theorem keep_rank : ∀x∈keepRegs,x≠r1R →
    x∉scalarWrites (rankCall (.var colsR)) ∧
    x∉scalarWrites (rankCall (.bin .add (.var colsR) (.var colsR))) := by decide

theorem pow_free : ∀p∈powLayout sSAS,p.1∉keepRegs := by decide
theorem pow_nd : ((powLayout sSAS).map Prod.fst).Nodup := by decide
theorem ew_free (b o : SizeExpr) : ∀p∈ewLayout b o,p.1∉keepRegs ∧
    p.1∉Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs := by
  intro p hp;simp only [ewLayout,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> dsimp only <;> exact ⟨by decide,by decide⟩
theorem ew_nd (b o : SizeExpr) : ((ewLayout b o).map Prod.fst).Nodup := by
  simp [ewLayout];decide
theorem inR_free : ∀p∈[(Mathproof.Problem18PairBoundaryMatrixPower20261004.inR,sDS)],
    p.1∉keepRegs := by decide

theorem base_sub_keep : ∀x∈baseRegs,x∈keepRegs := by decide

theorem powL_ok (n inp : Nat) (hn : 0<n) (hin : inp+n*n ≤ sAcc n) :
    (powL n inp).Ok (Problem18IMPBoundaryCyclicLayout20261002.slots n) := by
  have hEnd := (layout_facts n).2.2
  refine ⟨hn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [powL,Mathproof.Problem18P351ClaudeMatrixPower20261003.Apart] <;>
    simp only [sAcc,sBase,sCopy,sOut,sWork,oddEnd] at * <;> omega

theorem size_le_bound {q d n : Nat} (hd : d ≤ n) (x : Nat) (hx : x ≤ q^(d+1)) :
    Nat.size x ≤ Nat.size ((q+1)^(n+1)) := by
  apply Nat.size_le_size
  calc x ≤ q^(d+1) := hx
    _ ≤ (q+1)^(d+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (q+1)^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem pow_lt {q d n B : Nat} (hd : d<n) (h : (q+1)^(n+1)<B) : q^(d+1)<B := by
  calc q^(d+1) ≤ (q+1)^(d+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (q+1)^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ < B := h

theorem outside_of_range {n inp W E k : Nat}
    (hk : k<W+sAcc n*E ∨ W+sAcc n*E+(sWork n+3-sAcc n)*E ≤ k) :
    Mathproof.Problem18PairBoundaryMatrixPower20261004.Outside (powL n inp) W E k := by
  have h1 : sAcc n+n*n ≤ sBase n := by unfold sAcc sBase;omega
  have h2 : sBase n+n*n ≤ sCopy n := by unfold sBase sCopy;omega
  have h3 : sCopy n+n*n ≤ sOut n := by unfold sCopy sOut;omega
  have h4 : sOut n+n*n ≤ sWork n := by unfold sOut sWork;omega
  have hm : (sWork n+3-sAcc n)*E=sWork n*E+3*E-sAcc n*E := by
    rw [Nat.sub_mul,Nat.add_mul]
  have m1 := Nat.mul_le_mul_right E h1
  have m2 := Nat.mul_le_mul_right E h2
  have m3 := Nat.mul_le_mul_right E h3
  have m4 := Nat.mul_le_mul_right E h4
  simp only [Nat.add_mul] at m1 m2 m3 m4
  simp only [Mathproof.Problem18PairBoundaryMatrixPower20261004.Outside,powL]
  rcases hk with hk|hk
  · refine ⟨Or.inl hk,Or.inl ?_,Or.inl ?_,Or.inl ?_,Or.inl ?_⟩ <;> omega
  · rw [hm] at hk
    refine ⟨Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inr ?_⟩ <;> omega

theorem smat_pow_frame {σ τ : Env} {n inp s : Nat} (hws : τ.vars wsR=σ.vars wsR)
    (h : ∀k,Mathproof.Problem18PairBoundaryMatrixPower20261004.Outside (powL n inp)
      (σ.vars wsR) F.e k → (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0)
    (hs : s+n*n ≤ sAcc n ∨ sWork n+3 ≤ s) : smat F τ n s=smat F σ n s := by
  apply smat_frame1 F (o:=sAcc n) (m:=sWork n+3-sAcc n) hws
  · intro k hk;exact h k (outside_of_range hk)
  · rcases hs with h|h
    · left;exact h
    · right;have : sAcc n ≤ sWork n := by unfold sAcc sWork;omega
      omega

theorem M_input {σ : Env} {n : Nat} (hws : σ.vars wsR=F.e+1) :
    ∀i j:Fin n,val F canonical wsR σ (sM n+i.val*n+j.val)=smat F σ n (sM n) i j :=
  fun _ _=>rfl

theorem smat_setVar {σ : Env} {x : String} {v n s : Nat} (hx : x≠wsR) :
    smat F (σ.setVar x v) n s=smat F σ n s := by
  funext i j;unfold smat;exact val_setVar F canonical hx _ _ _

theorem programCost_mono {E n s s' : Nat} (h : s ≤ s') :
    Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost E n s ≤
      Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost E n s' := by
  unfold Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost
  have := Nat.mul_le_mul_left (4+Mathproof.Problem18PairBoundaryMatrixPower20261004.bodyCost E n) h
  omega

/-- Facts carried by the degree loop. -/
structure DegInv (B n q : Nat) (SA D : Matrix (Fin n) (Fin n) K) (σ0 σ : Env) : Prop where
  slots : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ
  ws : σ.vars wsR=F.e+1
  mod : σ.vars canonical.modBase=0
  len : (σ.arrs canonical.mem).length=memLen n F.e
  cols : σ.vars colsR=n
  z : val F canonical wsR σ 0=0
  sa : smat F σ n (sSA n)=SA
  d : smat F σ n (sD n)=D
  i : smat F σ n (sI n)=1
  q : σ.vars "q"=q
  arrs : ∀a,a≠canonical.mem → a≠canonical.scratch → σ.arrs a=σ0.arrs a
  inp : σ.inp=σ0.inp
  out : σ.out=σ0.out

theorem degBody_arrays : ∀a∈arrayWrites degBody,a=canonical.mem ∨ a=canonical.scratch := by
  decide

theorem degBody_run {B n q d : Nat} {SA D : Matrix (Fin n) (Fin n) K} {σ0 σ : Env}
    (h : DegInv F B n q SA D σ0 σ) (hE : σ.vars expR=q^d) (hdR : σ.vars degR=d) (hdn : d<n)
    (hn : 0<n) (hw : OddWords B n F.e q) :
    ∃τ,Run B degBody σ τ (degBodyCost F n (Nat.size ((q+1)^(n+1)))) ∧ DegInv F B n q SA D σ0 τ ∧
      τ.vars expR=q^(d+1) ∧ τ.vars degR=d+1 ∧
      τ.vars oddFlag=(if rankTest SA D q (d+1) then σ.vars oddFlag else 0) ∧
      (∀x∈keepRegs,x≠expR → x≠degR → x≠oddFlag → x≠r1R → τ.vars x=σ.vars x) := by
  have hE0 := F.degree_pos
  have hEnd := (layout_facts n).2.2
  have hlenS : memLen n F.e=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := rfl
  have hLB : memLen n F.e<B := by have:=hw.mem;omega
  have hqd := pow_lt hdn hw.pow
  have hbig : ∀k ≤ n+1,q^k<B := by
    intro k hk
    calc q^k ≤ (q+1)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (q+1)^(n+1) := Nat.pow_le_pow_right (by omega) hk
      _ < B := hw.pow
  have hqB : q<B := by
    have : q+1 ≤ (q+1)^(n+1) := Nat.le_self_pow (by omega) _
    have := hw.pow;omega
  have hn2 : n+n<B := by
    have := Nat.le_mul_of_pos_right (Problem18IMPBoundaryCyclicLayout20261002.slots n) hE0
    have h2 := hEnd;unfold oddEnd r0 at h2;omega
  have hnB : n<B := by omega
  -- 1. gap
  obtain ⟨s1,r1,hv1,hs1,hval1,hvars1,ha1,hl1,hi1,ho1⟩:=
    gapFix_run F h.slots h.ws h.mod (by rw [h.len];rfl)
  have hB1 : Base0 F B n s1 := ⟨hv1,hs1,by rw [hvars1];exact h.ws,
    by rw [hvars1];exact h.mod,by rw [hl1];exact h.len,by rw [hvars1];exact h.cols⟩
  have hsm1 : ∀s,smat F s1 n s=smat F σ n s := by
    intro s;funext i j;unfold smat;exact hval1 _
  -- 2. E := E*q
  have hq1 : s1.vars "q"=q := by rw [hvars1];exact h.q
  have hE1 : s1.vars expR=q^d := by rw [hvars1];exact hE
  let s2:=s1.setVar expR (q^(d+1))
  have r2 : Run B (.assign expR (.bin .mul (.var expR) (.var "q"))) s1 s2 4 := by
    have := Run.assign (x:=expR) (evalB_bin (op:=.mul)
      (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval hE1 (hbig d (by omega)))
      (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval hq1 hqB)
      (by show q^d*q<B;rw [← pow_succ];exact hqd))
    simpa [Bop.apply,← pow_succ,Expr.size,s2] using this
  have hB2 : Base0 F B n s2 := hB1.of_vars F rfl (fun x hx=>by
    simp only [s2];rw [vars_setVar,if_neg (by
      intro e;subst e;revert hx;decide)])
  have hsm2 : ∀s,smat F s2 n s=smat F s1 n s := by
    intro s;funext i j;unfold smat;simp only [s2];exact val_setVar F canonical (by decide) _ _ _
  -- 3. power layout
  let LP:=powLayout sSAS
  have r3 := sizeAssign_run (B:=B) LP s2 hB2.cols hB2.valid.degree
    (fun p hp=>⟨fun e=>pow_free p hp (by rw [e];decide),fun e=>pow_free p hp (by rw [e];decide)⟩)
    (fun p hp=>hw.sizes p.2 (by
      simp only [LP,powLayout,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [oddSizes]))
  let s3:=installed n F.e LP s2
  have hpfb : ∀p∈LP,p.1∉baseRegs := fun p hp hb=>pow_free p hp (base_sub_keep _ hb)
  have hB3 : Base0 F B n s3 := hB2.installed F LP hpfb
  have hsm3 : ∀s,smat F s3 n s=smat F s2 n s := by
    intro s;funext i j;unfold smat;exact installed_val F LP (fun p hp e=>hpfb p hp (by
      rw [e];simp [baseRegs])) _
  have hreg3 : ∀x s,(x,s)∈LP → s3.vars x=value s n F.e :=
    fun x s hx=>installed_mem n F.e LP s2 pow_nd x s hx
  have hkeep3 : ∀x∈keepRegs,s3.vars x=s2.vars x := by
    intro x hx;exact installed_other _ _ _ _ x (fun hm=>by
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm;exact pow_free p hp hx)
  -- 4. exponent
  let s4:=s3.setVar Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg (q^(d+1))
  have hE3 : s3.vars expR=q^(d+1) := by
    rw [hkeep3 _ (by decide)];simp [s2]
  have r4 : Run B (.assign Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg
      (.var expR)) s3 s4 2 :=
    Run.assign (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval hE3 hqd)
  have hB4 : Base0 F B n s4 := hB3.of_vars F rfl (fun x hx=>by
    simp only [s4];rw [vars_setVar,if_neg (by intro e;subst e;revert hx;decide)])
  have hR4 : Mathproof.Problem18PairBoundaryMatrixPower20261004.Regs (powL n (sSA n)) s4 := by
    have hx : ∀x,x∈Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs →
        s4.vars x=s3.vars x := by
      intro x hx;simp only [s4];rw [vars_setVar,if_neg (by intro e;subst e;revert hx;decide)]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [powL] <;>
      rw [hx _ (by decide)]
    · rw [hreg3 _ Dₛ (by simp [LP,powLayout])];rfl
    · rw [hreg3 _ (Dₛ *ₛ Dₛ) (by simp [LP,powLayout])];rfl
    · rw [hreg3 _ (Dₛ +ₛ Cₛ 1) (by simp [LP,powLayout])];rfl
    · rw [hreg3 _ sSAS (by simp [LP,powLayout])];exact v_sSA n F.e
    · rw [hreg3 _ sAccS (by simp [LP,powLayout])];exact v_sAcc n F.e
    · rw [hreg3 _ sBaseS (by simp [LP,powLayout])];exact v_sBase n F.e
    · rw [hreg3 _ sCopyS (by simp [LP,powLayout])];exact v_sCopy n F.e
    · rw [hreg3 _ sOutS (by simp [LP,powLayout])];exact v_sOut n F.e
    · rw [hreg3 _ sWorkS (by simp [LP,powLayout])];exact v_sWork n F.e
  have hsa4 : smat F s4 n (sSA n)=SA := by
    rw [smat_setVar F (by decide),hsm3,hsm2,hsm1,h.sa]
  have hSAacc : sSA n+n*n ≤ sAcc n := by unfold sSA sAcc;omega
  obtain ⟨s5,r5,hacc5,hin5,hv5,hs5,hws5,hmod5,hx5,hout5,hvars5,ha5,hl5,hi5,ho5⟩:=
    Mathproof.Problem18PairBoundaryMatrixPower20261004.program_run F (powL n (sSA n)) s4
      (powL_ok n (sSA n) hn hSAacc) hR4 hB4.valid hB4.slots
      (by show s4.vars canonical.modBase+F.e ≤ s4.vars wsR;rw [hB4.mod,hB4.ws];omega)
      (by simp [s4];exact hqd)
  have hk5 : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
      s5.vars x=s4.vars x := fun x hx=>(run_frame r5).1 x (keep_prog x hx)
  have hB5 : Base0 F B n s5 := Base0.of_valid F hB4 hv5 (hl5 _) (hl5 _)
    (fun x hx=>hk5 x (by simp only [List.mem_append];exact Or.inl (base_sub_keep x hx)))
  have hws45 : s5.vars wsR=s4.vars wsR := hws5
  have hacc : smat F s5 n (sAcc n)=SA^(q^(d+1)) := by
    have h' := hacc5
    simp only [powL] at h'
    rw [matrix_eq_smat F hB4.ws,← hws45,matrix_eq_smat F hB5.ws] at h'
    rw [h',hsa4]
    simp [s4]
  have hpowfr : ∀s,(s+n*n ≤ sAcc n ∨ sWork n+3 ≤ s) → smat F s5 n s=smat F s4 n s := by
    intro s hs';apply smat_pow_frame F (inp:=sSA n) hws45 hout5 hs'
  have hEndE := Nat.mul_le_mul_right F.e hEnd
  have hpe : ∀s,s+n*n ≤ oddEnd n → phys F.e s+n*n*F.e ≤ memLen n F.e := by
    intro s hs'
    have := Nat.mul_le_mul_right F.e (hs'.trans hEnd)
    rw [Nat.add_mul] at this
    unfold phys;rw [hlenS];omega
  have hMend : sM n+n*n ≤ oddEnd n := by unfold sM oddEnd r0;omega
  have hNend : sN n+n*n ≤ oddEnd n := by unfold sN oddEnd r0;omega
  have hAccEnd : sAcc n+n*n ≤ oddEnd n := by unfold sAcc oddEnd;omega
  have hSAEnd : sSA n+n*n ≤ oddEnd n := by unfold sSA oddEnd;omega
  have hIEnd : sI n+n*n ≤ oddEnd n := by unfold sI oddEnd;omega
  have hDEnd : sD n+n*n ≤ oddEnd n := by unfold sD oddEnd;omega
  have hMN : sM n+n*n ≤ sN n := by unfold sM sN;omega
  have hNr0 : sN n+n*n ≤ r0 n := by unfold sN r0;omega
  have hblk : ∀a b,a+n*n ≤ b → phys F.e a+n*n*F.e ≤ phys F.e b := by
    intro a b hab;have := Nat.mul_le_mul_right F.e hab;rw [Nat.add_mul] at this;unfold phys;omega
  -- 6/7. M := SA^E - SA at sM
  let LE1:=ewLayout sSAS sMS
  have r6 := sizeAssign_run (B:=B) LE1 s5 hB5.cols hB5.valid.degree
    (fun p hp=>⟨fun e=>(ew_free _ _ p hp).1 (by rw [e];decide),
      fun e=>(ew_free _ _ p hp).1 (by rw [e];decide)⟩)
    (fun p hp=>hw.sizes p.2 (by
      simp only [LE1,ewLayout,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp [oddSizes]))
  let s6:=installed n F.e LE1 s5
  have he1fb : ∀p∈LE1,p.1∉baseRegs := fun p hp hb=>(ew_free _ _ p hp).1 (base_sub_keep _ hb)
  have hB6 : Base0 F B n s6 := hB5.installed F LE1 he1fb
  have hsm6 : ∀s,smat F s6 n s=smat F s5 n s := by
    intro s;funext i j;unfold smat;exact installed_val F LE1 (fun p hp e=>he1fb p hp (by
      rw [e];simp [baseRegs])) _
  have hreg6 : ∀x s,(x,s)∈LE1 → s6.vars x=value s n F.e :=
    fun x s hx=>installed_mem n F.e LE1 s5 (ew_nd _ _) x s hx
  have hkeep6 : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
      s6.vars x=s5.vars x := by
    intro x hx;exact installed_other _ _ _ _ x (fun hm=>by
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
      simp only [List.mem_append] at hx
      rcases hx with hx|hx
      · exact (ew_free _ _ p hp).1 hx
      · exact (ew_free _ _ p hp).2 hx)
  obtain ⟨s7,r7,hv7,hdec7,hout7,hvars7,ha7,hl7,hsl7,hi7,ho7⟩:=
    Problem18PairBoundaryEntrywise20261004.entrywise_run F
      (Problem18PairBoundaryEntrywise20261004.sub_spec F) (N:=n*n) (A:=phys F.e (sAcc n))
      (Bp:=phys F.e (sSA n)) (O:=phys F.e (sM n)) s6 hB6.valid
      (by have := hB6.slots.base.scratch_fit;exact this) hB6.slots.base.exp_word
      (by rw [hreg6 _ (Dₛ *ₛ Dₛ) (by simp [LE1,ewLayout])];rfl)
      (by rw [hreg6 _ (byteS sAccS) (by simp [LE1,ewLayout]),byteS_value,v_sAcc])
      (by rw [hreg6 _ (byteS sSAS) (by simp [LE1,ewLayout]),byteS_value,v_sSA])
      (by rw [hreg6 _ (byteS sMS) (by simp [LE1,ewLayout]),byteS_value,v_sM])
      (by rw [hB6.len];exact hpe _ hAccEnd) (by rw [hB6.len];exact hpe _ hSAEnd)
      (by rw [hB6.len];exact hpe _ hMend)
      (Or.inl (hblk _ _ (by unfold sM sAcc r0 at *;omega)))
      (Or.inl (hblk _ _ (by unfold sM sSA r0 at *;omega)))
      (by rw [hB6.mod];unfold phys sM;nlinarith)
  have hk7 : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
      s7.vars x=s6.vars x := fun x hx=>hvars7 x (keep_ew x hx)
  have hB7 : Base0 F B n s7 := Base0.of_valid F hB6 hv7 hl7 hsl7
    (fun x hx=>hk7 x (by simp only [List.mem_append];exact Or.inl (base_sub_keep x hx)))
  have hM : smat F s7 n (sM n)=SA^(q^(d+1))-SA := by
    rw [ew_smat F hB6.ws hB7.ws hdec7]
    funext i j
    simp only [Matrix.of_apply,Matrix.sub_apply,hsm6]
    rw [hacc,hpowfr _ (Or.inl hSAacc),hsa4]
  have hws67 : s7.vars wsR=s6.vars wsR := hk7 _ (by decide)
  have hewfr : ∀s,(s+n*n ≤ sM n ∨ sM n+n*n ≤ s) → smat F s7 n s=smat F s6 n s := by
    intro s hs'
    apply smat_frame1 F (o:=sM n) (m:=n*n) hws67
    · intro k hk;exact hout7 k (by rw [hB6.ws] at hk;unfold phys;omega)
    · exact hs'
  -- 8. inR := sD
  let LI:=[(Mathproof.Problem18PairBoundaryMatrixPower20261004.inR,sDS)]
  have r8 := sizeAssign_run (B:=B) LI s7 hB7.cols hB7.valid.degree
    (fun p hp=>⟨fun e=>inR_free p hp (by rw [e];decide),fun e=>inR_free p hp (by rw [e];decide)⟩)
    (fun p hp=>hw.sizes p.2 (by simp [LI] at hp;rw [hp];simp [oddSizes]))
  let s8:=installed n F.e LI s7
  have hifb : ∀p∈LI,p.1∉baseRegs := fun p hp hb=>inR_free p hp (base_sub_keep _ hb)
  have hB8 : Base0 F B n s8 := hB7.installed F LI hifb
  have hsm8 : ∀s,smat F s8 n s=smat F s7 n s := by
    intro s;funext i j;unfold smat;exact installed_val F LI (fun p hp e=>hifb p hp (by
      rw [e];simp [baseRegs])) _
  have hkeep8 : ∀x∈keepRegs,s8.vars x=s7.vars x := by
    intro x hx;exact installed_other _ _ _ _ x (fun hm=>by
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm;exact inR_free p hp hx)
  -- 9. exponent := E/2
  have hE8 : s8.vars expR=q^(d+1) := by
    rw [hkeep8 _ (by decide),hk7 _ (by decide),hkeep6 _ (by decide),hk5 _ (by decide)]
    simp only [s4];rw [vars_setVar,if_neg (by decide)];exact hE3
  let s9:=s8.setVar Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg (q^(d+1)/2)
  have r9 : Run B (.assign Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg
      (.bin .div (.var expR) (.lit 2))) s8 s9 4 := by
    have := Run.assign (x:=Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg)
      (evalB_bin (op:=.div) (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval hE8 hqd)
        (evalB_lit (σ:=s8) (show 2<B by omega)) (show q^(d+1)/2<B by
          have := Nat.div_le_self (q^(d+1)) 2;omega))
    simpa [Bop.apply,Expr.size,s9] using this
  have hB9 : Base0 F B n s9 := hB8.of_vars F rfl (fun x hx=>by
    simp only [s9];rw [vars_setVar,if_neg (by intro e;subst e;revert hx;decide)])
  have hR9 : Mathproof.Problem18PairBoundaryMatrixPower20261004.Regs (powL n (sD n)) s9 := by
    have hR5 := hR4.transfer (fun x hx=>hk5 x (by simp only [List.mem_append];exact Or.inr hx))
    have hR6 := hR5.transfer (fun x hx=>hkeep6 x (by simp only [List.mem_append];exact Or.inr hx))
    have hR7 := hR6.transfer (fun x hx=>hk7 x (by simp only [List.mem_append];exact Or.inr hx))
    have hx9 : ∀x∈Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
        x≠Mathproof.Problem18PairBoundaryMatrixPower20261004.inR → s9.vars x=s7.vars x := by
      intro x hx hne
      simp only [s9];rw [vars_setVar,if_neg (by intro e;subst e;revert hx;decide)]
      exact installed_other _ _ _ _ x (by simp [LI,hne])
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [powL]
    · rw [hx9 _ (by decide) (by decide)];exact hR7.n
    · rw [hx9 _ (by decide) (by decide)];exact hR7.nn
    · rw [hx9 _ (by decide) (by decide)];exact hR7.n1
    · simp only [s9];rw [vars_setVar,if_neg (by decide)]
      rw [installed_mem n F.e LI s7 (by decide) _ sDS (by simp [LI])];exact v_sD n F.e
    · rw [hx9 _ (by decide) (by decide)];exact hR7.acc
    · rw [hx9 _ (by decide) (by decide)];exact hR7.base
    · rw [hx9 _ (by decide) (by decide)];exact hR7.copy
    · rw [hx9 _ (by decide) (by decide)];exact hR7.out
    · rw [hx9 _ (by decide) (by decide)];exact hR7.work
  have hDacc : sD n+n*n ≤ sAcc n := by unfold sD sAcc;omega
  have hd9 : smat F s9 n (sD n)=D := by
    rw [smat_setVar F (by decide),hsm8,hewfr _ (Or.inr (by unfold sM sD r0;omega)),hsm6,
      hpowfr _ (Or.inl hDacc),smat_setVar F (by decide),hsm3,hsm2,hsm1,h.d]
  obtain ⟨s10,r10,hacc10,hin10,hv10,hs10,hws10,hmod10,hx10,hout10,hvars10,ha10,hl10,hi10,ho10⟩:=
    Mathproof.Problem18PairBoundaryMatrixPower20261004.program_run F (powL n (sD n)) s9
      (powL_ok n (sD n) hn hDacc) hR9 hB9.valid hB9.slots
      (by show s9.vars canonical.modBase+F.e ≤ s9.vars wsR;rw [hB9.mod,hB9.ws];omega)
      (by simp [s9];have := Nat.div_le_self (q^(d+1)) 2;omega)
  have hk10 : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
      s10.vars x=s9.vars x := fun x hx=>(run_frame r10).1 x (keep_prog x hx)
  have hB10 : Base0 F B n s10 := Base0.of_valid F hB9 hv10 (hl10 _) (hl10 _)
    (fun x hx=>hk10 x (by simp only [List.mem_append];exact Or.inl (base_sub_keep x hx)))
  have hacc10 : smat F s10 n (sAcc n)=D^(q^(d+1)/2) := by
    have h' := hacc10
    simp only [powL] at h'
    rw [matrix_eq_smat F hB9.ws,← (show s10.vars wsR=s9.vars wsR from hws10),
      matrix_eq_smat F hB10.ws] at h'
    rw [h',hd9]
    simp [s9]
  have hpow10 : ∀s,(s+n*n ≤ sAcc n ∨ sWork n+3 ≤ s) → smat F s10 n s=smat F s9 n s := by
    intro s hs';apply smat_pow_frame F (inp:=sD n) hws10 hout10 hs'
  -- 11/12. N := D^(E/2) - 1 at sN
  let LE2:=ewLayout sIS sNS
  have r11 := sizeAssign_run (B:=B) LE2 s10 hB10.cols hB10.valid.degree
    (fun p hp=>⟨fun e=>(ew_free _ _ p hp).1 (by rw [e];decide),
      fun e=>(ew_free _ _ p hp).1 (by rw [e];decide)⟩)
    (fun p hp=>hw.sizes p.2 (by
      simp only [LE2,ewLayout,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp [oddSizes]))
  let s11:=installed n F.e LE2 s10
  have he2fb : ∀p∈LE2,p.1∉baseRegs := fun p hp hb=>(ew_free _ _ p hp).1 (base_sub_keep _ hb)
  have hB11 : Base0 F B n s11 := hB10.installed F LE2 he2fb
  have hsm11 : ∀s,smat F s11 n s=smat F s10 n s := by
    intro s;funext i j;unfold smat;exact installed_val F LE2 (fun p hp e=>he2fb p hp (by
      rw [e];simp [baseRegs])) _
  have hreg11 : ∀x s,(x,s)∈LE2 → s11.vars x=value s n F.e :=
    fun x s hx=>installed_mem n F.e LE2 s10 (ew_nd _ _) x s hx
  have hkeep11 : ∀x∈keepRegs,s11.vars x=s10.vars x := by
    intro x hx;exact installed_other _ _ _ _ x (fun hm=>by
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm;exact (ew_free _ _ p hp).1 hx)
  obtain ⟨s12,r12,hv12,hdec12,hout12,hvars12,ha12,hl12,hsl12,hi12,ho12⟩:=
    Problem18PairBoundaryEntrywise20261004.entrywise_run F
      (Problem18PairBoundaryEntrywise20261004.sub_spec F) (N:=n*n) (A:=phys F.e (sAcc n))
      (Bp:=phys F.e (sI n)) (O:=phys F.e (sN n)) s11 hB11.valid
      (by have := hB11.slots.base.scratch_fit;exact this) hB11.slots.base.exp_word
      (by rw [hreg11 _ (Dₛ *ₛ Dₛ) (by simp [LE2,ewLayout])];rfl)
      (by rw [hreg11 _ (byteS sAccS) (by simp [LE2,ewLayout]),byteS_value,v_sAcc])
      (by rw [hreg11 _ (byteS sIS) (by simp [LE2,ewLayout]),byteS_value,v_sI])
      (by rw [hreg11 _ (byteS sNS) (by simp [LE2,ewLayout]),byteS_value,v_sN])
      (by rw [hB11.len];exact hpe _ hAccEnd) (by rw [hB11.len];exact hpe _ hIEnd)
      (by rw [hB11.len];exact hpe _ hNend)
      (Or.inl (hblk _ _ (by unfold sN sAcc r0 at *;omega)))
      (Or.inl (hblk _ _ (by unfold sN sI r0 at *;omega)))
      (by rw [hB11.mod];unfold phys sN;nlinarith)
  have hk12 : ∀x∈keepRegs ++ Mathproof.Problem18PairBoundaryMatrixPower20261004.layoutRegs,
      s12.vars x=s11.vars x := fun x hx=>hvars12 x (keep_ew x hx)
  have hB12 : Base0 F B n s12 := Base0.of_valid F hB11 hv12 hl12 hsl12
    (fun x hx=>hk12 x (by simp only [List.mem_append];exact Or.inl (base_sub_keep x hx)))
  have hws12 : s12.vars wsR=s11.vars wsR := hk12 _ (by decide)
  have hI11 : smat F s10 n (sI n)=1 := by
    rw [hpow10 _ (Or.inr (by unfold sWork sI;omega)),smat_setVar F (by decide),hsm8,
      hewfr _ (Or.inr (by unfold sM sI r0;omega)),hsm6,hpowfr _ (Or.inr (by unfold sWork sI;omega)),
      smat_setVar F (by decide),hsm3,hsm2,hsm1,h.i]
  have hN : smat F s12 n (sN n)=D^(q^(d+1)/2)-1 := by
    rw [ew_smat F hB11.ws hB12.ws hdec12]
    funext i j
    simp only [Matrix.of_apply,Matrix.sub_apply,hsm11]
    rw [hacc10,hI11]
  have hew2fr : ∀s,(s+n*n ≤ sN n ∨ sN n+n*n ≤ s) → smat F s12 n s=smat F s11 n s := by
    intro s hs'
    apply smat_frame1 F (o:=sN n) (m:=n*n) hws12
    · intro k hk;exact hout12 k (by rw [hB11.ws] at hk;unfold phys;omega)
    · exact hs'
  have hM12 : smat F s12 n (sM n)=SA^(q^(d+1))-SA := by
    rw [hew2fr _ (Or.inl hMN),hsm11,hpow10 _ (Or.inl (by unfold sM sAcc r0;omega)),
      smat_setVar F (by decide),hsm8,hM]
  -- slot 0 is never written before the ranks
  have hz12 : val F canonical wsR s12 0=0 := by
    have hlow : ∀(a b : Env),a.vars wsR=F.e+1 → b.vars wsR=F.e+1 →
        (∀k,k<phys F.e (sM n) → (b.arrs canonical.mem).getD k 0=(a.arrs canonical.mem).getD k 0) →
        val F canonical wsR b 0=val F canonical wsR a 0 := by
      intro a b ha hb hk
      apply val_of_words F (by rw [ha,hb])
      intro t ht;apply hk;rw [ha];unfold phys sM;nlinarith
    have hSM : phys F.e (sM n) ≤ phys F.e (sAcc n) := by
      unfold phys;exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold sM sAcc r0;omega)) _
    rw [hlow s11 s12 hB11.ws hB12.ws (fun k hk=>hout12 k (Or.inl (by
        have : phys F.e (sM n) ≤ phys F.e (sN n) := by
          unfold phys;exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold sM sN;omega)) _
        omega)))]
    rw [installed_val F LE2 (fun p hp e=>he2fb p hp (by rw [e];simp [baseRegs]))]
    rw [hlow s9 s10 hB9.ws hB10.ws (fun k hk=>hout10 k (outside_of_range (Or.inl (by
        rw [hB9.ws];unfold phys at hk hSM;omega))))]
    simp only [s9];rw [val_setVar F canonical (by decide)]
    rw [installed_val F LI (fun p hp e=>hifb p hp (by rw [e];simp [baseRegs]))]
    rw [hlow s6 s7 hB6.ws hB7.ws (fun k hk=>hout7 k (Or.inl hk))]
    rw [installed_val F LE1 (fun p hp e=>he1fb p hp (by rw [e];simp [baseRegs]))]
    rw [hlow s4 s5 hB4.ws hB5.ws (fun k hk=>hout5 k (outside_of_range (Or.inl (by
        rw [hB4.ws];unfold phys at hk hSM;omega))))]
    simp only [s4];rw [val_setVar F canonical (by decide)]
    rw [installed_val F LP (fun p hp e=>hpfb p hp (by rw [e];simp [baseRegs]))]
    simp only [s2];rw [val_setVar F canonical (by decide),hval1]
    exact h.z
  -- 13. first rank
  have hfit1 : Problem18ClaudeIMPLoad20261001.inStart n n ≤
      Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    rw [inStart_eq];have := hEnd;unfold sM oddEnd r0 at *;nlinarith
  have hfit2 : Problem18ClaudeIMPLoad20261001.inStart n (n+n) ≤
      Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    rw [inStart_eq];have := hEnd;unfold sM oddEnd r0 at *;nlinarith
  obtain ⟨s13,r13,hs13,hcc13,hfr13,hvars13,ha13,hi13,ho13⟩:=
    rankCall_run F (A:=(smat F s12 n (sM n)).transpose) (R:=n) (rE:=.var colsR) hB12.slots
      hB12.cols hnB hnB (by
        have : (s12.setVar qN.N n).vars colsR=n := by
          rw [vars_setVar,if_neg (by decide)];exact hB12.cols
        exact Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval this hnB)
      hfit1 hz12 (rank_input _ (fun s=>val F canonical wsR s12 s) (fun i j=>rfl))
  have hk13 : ∀x∈keepRegs,x≠r1R → s13.vars x=s12.vars x := by
    intro x hx hne
    exact (run_frame r13).1 x (keep_rank x hx hne).1
  -- 14. r1 := cc
  let s14:=s13.setVar r1R (s13.vars cnR.cc)
  have r14 : Run B (.assign r1R (.var cnR.cc)) s13 s14 2 := by
    apply Run.assign;apply evalB_var
    rw [hcc13];exact lt_of_le_of_lt (Matrix.rank_le_card_width _) (by simpa using hnB)
  have hs14 : Slots F canonical wsR (Problem18IMPBoundaryCyclicLayout20261002.slots n) B s14 :=
    Slots.setVar F canonical hs13 (by decide) (by decide) _
  have hv14 : ∀s,val F canonical wsR s14 s=val F canonical wsR s13 s :=
    fun s=>val_setVar F canonical (by decide) _ _ _
  have hk14 : ∀x∈keepRegs,x≠r1R → s14.vars x=s12.vars x := by
    intro x hx hne;simp only [s14];rw [vars_setVar,if_neg hne];exact hk13 x hx hne
  have hcols14 : s14.vars colsR=n := by rw [hk14 _ (by decide) (by decide)];exact hB12.cols
  have hval14 : ∀s,s<Problem18IMPBoundaryCyclicLayout20261002.slots n → sM n ≤ s →
      val F canonical wsR s14 s=val F canonical wsR s12 s := by
    intro s hs1 hs2;rw [hv14];exact hfr13 s hs1 (Or.inr (by rw [inStart_eq];simpa using hs2))
  have hz14 : val F canonical wsR s14 0=0 := by
    rw [hv14,hfr13 0 (by unfold oddEnd r0 at hEnd;omega) (Or.inl rfl)];exact hz12
  have hbM : ∀i j:Fin n,sM n+i.val*n+j.val<Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    intro i j
    have := Problem18IMPMatrixMemory20261001.index_lt i j
    have := hEnd;unfold sM oddEnd r0 at *;omega
  have hbN : ∀i j:Fin n,sN n+i.val*n+j.val<Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    intro i j
    have := Problem18IMPMatrixMemory20261001.index_lt i j
    have := hEnd;unfold sN oddEnd r0 at *;omega
  -- 15. second rank
  obtain ⟨s15,r15,hs15,hcc15,hfr15,hvars15,ha15,hi15,ho15⟩:=
    rankCall_run F (A:=(stack (smat F s12 n (sM n)) (smat F s12 n (sN n))).transpose) (R:=n+n)
      (rE:=.bin .add (.var colsR) (.var colsR)) hs14 hcols14 hnB hn2 (by
        have : (s14.setVar qN.N n).vars colsR=n := by
          rw [vars_setVar,if_neg (by decide)];exact hcols14
        exact evalB_bin (op:=.add) (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval this hnB)
          (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval this hnB) hn2)
      hfit2 hz14 (rank_stack_input _ _ (fun s=>val F canonical wsR s14 s) (fun i j=>by
          rw [hval14 _ (hbM i j) (by omega)];rfl)
        (fun i j=>by
          rw [hval14 _ (hbN i j) (by unfold sM sN;omega)];rfl))
  have hk15 : ∀x∈keepRegs,x≠r1R → s15.vars x=s12.vars x := by
    intro x hx hne
    rw [(run_frame r15).1 x (keep_rank x hx hne).2];exact hk14 x hx hne
  have hr1_15 : s15.vars r1R=s13.vars cnR.cc := by
    rw [(run_frame r15).1 r1R (by decide)];simp [s14]
  have hfl15 : s15.vars oddFlag=σ.vars oddFlag := by
    rw [hk15 _ (by decide) (by decide),hk12 _ (by decide),hkeep11 _ (by decide),
      hk10 _ (by decide),show s9.vars oddFlag=s8.vars oddFlag by simp only [s9];rw [vars_setVar,if_neg (by decide)],hkeep8 _ (by decide),
      hk7 _ (by decide),hkeep6 _ (by decide),hk5 _ (by decide),
      show s4.vars oddFlag=s3.vars oddFlag by simp only [s4];rw [vars_setVar,if_neg (by decide)],hkeep3 _ (by decide)]
    simp only [s2];rw [vars_setVar,if_neg (by decide),hvars1]
  have hdeg15 : s15.vars degR=d := by
    rw [hk15 _ (by decide) (by decide),hk12 _ (by decide),hkeep11 _ (by decide),
      hk10 _ (by decide),show s9.vars degR=s8.vars degR by simp only [s9];rw [vars_setVar,if_neg (by decide)],hkeep8 _ (by decide),
      hk7 _ (by decide),hkeep6 _ (by decide),hk5 _ (by decide),
      show s4.vars degR=s3.vars degR by simp only [s4];rw [vars_setVar,if_neg (by decide)],hkeep3 _ (by decide)]
    simp only [s2];rw [vars_setVar,if_neg (by decide),hvars1];exact hdR
  have hE15 : s15.vars expR=q^(d+1) := by
    rw [hk15 _ (by decide) (by decide),hk12 _ (by decide),hkeep11 _ (by decide),
      hk10 _ (by decide),show s9.vars expR=s8.vars expR by simp only [s9];rw [vars_setVar,if_neg (by decide)]];exact hE8
  -- 16. flag update
  have hrank : (s13.vars cnR.cc==s15.vars cnR.cc)=rankTest SA D q (d+1) := by
    rw [hcc13,hcc15,Matrix.rank_transpose,Matrix.rank_transpose,hM12,hN]
    unfold rankTest
    by_cases hr : (SA^(q^(d+1))-SA).rank=(stack (SA^(q^(d+1))-SA) (D^(q^(d+1)/2)-1)).rank
    · simp [hr]
    · simp [hr]
  let s16:=if rankTest SA D q (d+1) then s15 else s15.setVar oddFlag 0
  have r16 : Run B (.ite (.eq (.var r1R) (.var cnR.cc)) .skip (.assign oddFlag (.lit 0))) s15 s16 10 := by
    have hc := evalB_condEq (B:=B) (σ:=s15) (e:=.var r1R) (f:=.var cnR.cc)
      (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval hr1_15 (by
        rw [hcc13];exact lt_of_le_of_lt (Matrix.rank_le_card_width _) (by simpa using hnB)))
      (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval rfl (by
        rw [hcc15];exact lt_of_le_of_lt (Matrix.rank_le_card_width _) (by simpa using hn2)))
    rw [hrank] at hc
    simp only [s16]
    split
    · rename_i ht
      rw [ht] at hc
      exact (Run.ite_true hc Run.skip).mono (by simp [Cond.size,Expr.size])
    · rename_i hf
      have hc' : (Cond.eq (Expr.var r1R) (Expr.var cnR.cc)).evalB B s15=some false := by
        rw [hc];simp [hf]
      exact (Run.ite_false hc' (Run.assign (evalB_lit (show 0<B by omega)))).mono
        (by simp [Cond.size,Expr.size])
  have hv16 : ∀x,x≠oddFlag → s16.vars x=s15.vars x := by
    intro x hx;simp only [s16];split
    · rfl
    · rw [vars_setVar,if_neg hx]
  have hfl16 : s16.vars oddFlag=(if rankTest SA D q (d+1) then σ.vars oddFlag else 0) := by
    simp only [s16];split
    · exact hfl15
    · simp
  have hss16 : s16.arrs=s15.arrs := by simp only [s16];split <;> rfl
  have hio16 : s16.inp=s15.inp ∧ s16.out=s15.out := by simp only [s16];split <;> simp
  -- 17. d := d+1
  let τ:=s16.setVar degR (d+1)
  have r17 : Run B (.assign degR (.bin .add (.var degR) (.lit 1))) s16 τ 4 := by
    have hd16 : s16.vars degR=d := by rw [hv16 _ (by decide)];exact hdeg15
    exact Run.assign (evalB_bin (op:=.add)
      (Mathproof.Problem18PairBoundaryOddCoordBuild20261004.var_eval hd16 (by omega))
      (evalB_lit (by omega)) (show d+1<B by omega))
  have hchain : ∀x∈keepRegs,x≠expR → x≠degR → x≠oddFlag → x≠r1R → τ.vars x=σ.vars x := by
    intro x hx h1 h2 h3 h4
    have hp : x≠Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg := by
      intro e;subst e;revert hx;decide
    simp only [τ];rw [vars_setVar,if_neg h2,hv16 x h3,hk15 x hx h4,hk12 _ (by simp [hx]),
      hkeep11 x hx,hk10 _ (by simp [hx]),show s9.vars x=s8.vars x by
        simp only [s9];rw [vars_setVar,if_neg hp],
      hkeep8 x hx,hk7 _ (by simp [hx]),hkeep6 _ (by simp [hx]),hk5 _ (by simp [hx]),
      show s4.vars x=s3.vars x by simp only [s4];rw [vars_setVar,if_neg hp],
      hkeep3 x hx]
    simp only [s2];rw [vars_setVar,if_neg h1,hvars1]
  have hτ15 : ∀s,smat F τ n s=smat F s15 n s := by
    intro s
    simp only [τ];rw [smat_setVar F (by decide)]
    simp only [s16];split
    · rfl
    · rw [smat_setVar F (by decide)]
  have hsm15 : ∀s,s+n*n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n → sM n ≤ s →
      smat F τ n s=smat F s12 n s := by
    intro s hs1 hs2
    rw [hτ15]
    funext i j;unfold smat
    have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
    have hlt : s+i.val*n+j.val<Problem18IMPBoundaryCyclicLayout20261002.slots n := by omega
    rw [hfr15 _ hlt (Or.inr (by rw [inStart_eq];omega)),hv14,
      hfr13 _ hlt (Or.inr (by rw [inStart_eq];omega))]
  have hfin : ∀s,s+n*n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n → sN n+n*n ≤ s →
      smat F τ n s=smat F s11 n s := by
    intro s hs1 hs2
    rw [hsm15 s hs1 (by unfold sM sN at *;omega),hew2fr _ (Or.inr hs2)]
  have hSAs : sSA n+n*n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    have := hEnd;unfold sSA oddEnd at *;omega
  have hDs : sD n+n*n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    have := hEnd;unfold sD oddEnd at *;omega
  have hIs : sI n+n*n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := hIEnd.trans hEnd
  have hall:=r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq
    (r11.seq (r12.seq (r13.seq (r14.seq (r15.seq (r16.seq r17)))))))))))))))
  have hsz : ∀x,x ≤ q^(d+1) → Nat.size x ≤ Nat.size ((q+1)^(n+1)) :=
    fun x hx=>size_le_bound (by omega) x hx
  have hpc5 := programCost_mono (E:=F.e) (n:=n) (hsz (s4.vars Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg)
    (by simp [s4]))
  have hpc10 := programCost_mono (E:=F.e) (n:=n) (hsz (s9.vars Mathproof.Problem18PairBoundaryMatrixPower20261004.exponentReg)
    (by simp [s9];exact Nat.div_le_self _ _))
  have e1 : sizeAssignCost LP=sizeAssignCost (powLayout sSAS) := rfl
  have e2 : sizeAssignCost LE1=sizeAssignCost (ewLayout sSAS sMS) := rfl
  have e3 : sizeAssignCost LI=
      sizeAssignCost [(Mathproof.Problem18PairBoundaryMatrixPower20261004.inR,sDS)] := rfl
  have e4 : sizeAssignCost LE2=sizeAssignCost (ewLayout sIS sNS) := rfl
  have hpow : ∀L : Mathproof.Problem18PairBoundaryMatrixPower20261004.Layout,L.n=n →
      ∀s,Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost F.e L.n s=
        Mathproof.Problem18PairBoundaryMatrixPower20261004.programCost F.e n s :=
    fun L hL s=>by rw [hL]
  refine ⟨τ,hall.mono ?_,?_,?_,?_,?_,?_⟩
  · simp only [powL] at hpc5 hpc10 ⊢
    unfold degBodyCost ewCost rankCost
    simp only [Expr.size] at *
    omega
  · refine ⟨Slots.setVar F canonical (by
        simp only [s16];split
        · exact hs15
        · exact Slots.setVar F canonical hs15 (by decide) (by decide) 0) (by decide) (by decide) _,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hchain _ (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.ws
    · rw [hchain _ (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.mod
    · rw [(run_frame hall).2.2.1 canonical.mem];exact h.len
    · rw [hchain _ (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.cols
    · simp only [τ];rw [val_setVar F canonical (by decide)]
      simp only [s16];split
      · rw [hfr15 0 (by unfold oddEnd r0 at hEnd;omega) (Or.inl rfl)];exact hz14
      · rw [val_setVar F canonical (by decide),hfr15 0 (by unfold oddEnd r0 at hEnd;omega) (Or.inl rfl)]
        exact hz14
    · rw [hfin _ hSAs (by unfold sN sSA r0;omega),hsm11,hpow10 _ (Or.inl hSAacc),
        smat_setVar F (by decide),hsm8,hewfr _ (Or.inr (by unfold sM sSA r0;omega)),hsm6,
        hpowfr _ (Or.inl hSAacc),hsa4]
    · rw [hfin _ hDs (by unfold sN sD r0;omega),hsm11,hpow10 _ (Or.inl hDacc),hd9]
    · rw [hfin _ hIs (by unfold sN sI r0;omega),hsm11,hI11]
    · rw [hchain _ (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.q
    · intro a h1 h2
      have := degBody_arrays
      rw [(run_frame hall).2.1 a (fun hm=>by rcases this a hm with e|e <;> contradiction)]
      exact h.arrs a h1 h2
    · exact hio16.1.trans (hi15.trans (hi13.trans (hi12.trans ((installed_inp _ _ _ _).trans
        (hi10.trans ((installed_inp _ _ _ _).trans (hi7.trans ((installed_inp _ _ _ _).trans
        (hi5.trans ((installed_inp _ _ _ _).trans (hi1.trans h.inp)))))))))))
    · exact hio16.2.trans (ho15.trans (ho13.trans (ho12.trans ((installed_out _ _ _ _).trans
        (ho10.trans ((installed_out _ _ _ _).trans (ho7.trans ((installed_out _ _ _ _).trans
        (ho5.trans ((installed_out _ _ _ _).trans (ho1.trans h.out)))))))))))
  · simp only [τ];rw [vars_setVar,if_neg (by decide)];rw [hv16 _ (by decide)];exact hE15
  · simp [τ]
  · simp only [τ];rw [vars_setVar,if_neg (by decide)];exact hfl16
  · intro x hx h1 h2 h3 h4;rw [hchain x hx h1 h2 h3 h4]

end Mathproof.Problem18PairBoundaryOddRun20261004
end

-- Module 1683/1686: Mathproof.Meta.Problem18PairBoundaryOddDegLoop20261004
section
/-!
# Pair boundary, odd characteristic: the degree loop
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryOddRun20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Mathproof.Problem18PairBoundaryOddLayout20261004
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddProducts20261004
open Mathproof.Problem18PairBoundaryOddMath20261004 (rankTest)
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem DegInv.setVar {B n q : Nat} {SA D : Matrix (Fin n) (Fin n) K} {σ0 σ : Env}
    (h : DegInv F B n q SA D σ0 σ) (x : String) (v : Nat)
    (hx : x∈[oddFlag,expR,degR]) : DegInv F B n q SA D σ0 (σ.setVar x v) := by
  have hr : x∉regNames canonical := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  have hw : x≠wsR := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  have hk : ∀y∈[wsR,canonical.modBase,colsR,"q"],y≠x := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> decide
  refine ⟨Slots.setVar F canonical h.slots hr hw v,?_,?_,h.len,?_,?_,?_,?_,?_,?_,h.arrs,h.inp,h.out⟩
  · rw [vars_setVar,if_neg (hk _ (by simp))];exact h.ws
  · rw [vars_setVar,if_neg (hk _ (by simp))];exact h.mod
  · rw [vars_setVar,if_neg (hk _ (by simp))];exact h.cols
  · rw [val_setVar F canonical hw];exact h.z
  · rw [smat_setVar F hw];exact h.sa
  · rw [smat_setVar F hw];exact h.d
  · rw [smat_setVar F hw];exact h.i
  · rw [vars_setVar,if_neg (hk _ (by simp))];exact h.q

theorem degLoop_run {B n q : Nat} {SA D : Matrix (Fin n) (Fin n) K} {σ0 σ : Env}
    (h : DegInv F B n q SA D σ0 σ) (hn : 0<n) (hw : OddWords B n F.e q) :
    ∃τ t,Run B degLoop σ τ t ∧ t ≤ degLoopCost F n (Nat.size ((q+1)^(n+1))) ∧
      (τ.vars oddFlag=0 ∨ τ.vars oddFlag=1) ∧
      (τ.vars oddFlag=1 ↔ (List.range n).all (fun i=>rankTest SA D q (i+1))=true) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hnB : n<B := by
    have := F.degree_pos
    have : n ≤ (n+1)*F.e := by nlinarith
    have := hw.stride;omega
  have hB2 : 1<B := by
    have := F.degree_pos
    have : 1 ≤ (n+1)*F.e := by nlinarith
    have := hw.stride;omega
  -- initial assignments
  let s1:=σ.setVar oddFlag 1
  let s2:=s1.setVar expR 1
  let s3:=s2.setVar degR 0
  have r1 : Run B (.assign oddFlag (.lit 1)) σ s1 2 := Run.assign (evalB_lit hB2)
  have r2 : Run B (.assign expR (.lit 1)) s1 s2 2 := Run.assign (evalB_lit hB2)
  have r3 : Run B (.assign degR (.lit 0)) s2 s3 2 := Run.assign (evalB_lit (by omega))
  have h3 : DegInv F B n q SA D σ0 s3 :=
    ((h.setVar F oddFlag 1 (by decide)).setVar F expR 1 (by decide)).setVar F degR 0 (by decide)
  let I : Env → Prop := fun ρ=>DegInv F B n q SA D σ0 ρ ∧ ρ.vars degR ≤ n ∧
    ρ.vars expR=q^(ρ.vars degR) ∧ (ρ.vars oddFlag=0 ∨ ρ.vars oddFlag=1) ∧
    (ρ.vars oddFlag=1 ↔ (List.range (ρ.vars degR)).all (fun i=>rankTest SA D q (i+1))=true)
  let V : Env → Nat := fun ρ=>n-ρ.vars degR
  have hdef : ∀ρ,I ρ → ∃v,(Cond.lt (.var degR) (.var colsR)).evalB B ρ=some v := by
    intro ρ hρ
    exact evalB_condLt_vars (by have:=hρ.2.1;omega) (by rw [hρ.1.cols];exact hnB)
  have hstep : ∀ρ,I ρ → (Cond.lt (.var degR) (.var colsR)).evalB B ρ=some true →
      ∃τ,Run B degBody ρ τ (degBodyCost F n (Nat.size ((q+1)^(n+1)))) ∧ I τ ∧ V τ<V ρ := by
    intro ρ hρ ht
    obtain ⟨hI,hle,hE,hbit,hiff⟩:=hρ
    have htest:=evalB_condLt (evalB_var (by omega : ρ.vars degR<B))
      (evalB_var (by rw [hI.cols];exact hnB : ρ.vars colsR<B))
    rw [ht,hI.cols] at htest
    have hd : ρ.vars degR<n := by simpa using htest.symm
    obtain ⟨τ,r,hτ,hEτ,hdτ,hfτ,_⟩:=degBody_run F hI hE rfl hd hn hw
    refine ⟨τ,r,⟨hτ,by omega,by rw [hEτ,hdτ],?_,?_⟩,by simp only [V];omega⟩
    · rw [hfτ];split
      · exact hbit
      · exact Or.inl rfl
    · rw [hfτ,hdτ,List.range_succ,List.all_append]
      simp only [List.all_cons,List.all_nil,Bool.and_true]
      split
      · rename_i ht';rw [ht',Bool.and_true];exact hiff
      · rename_i hf';simp [hf']
  have ne1 : expR≠degR := by decide
  have ne2 : oddFlag≠degR := by decide
  have ne3 : oddFlag≠expR := by decide
  have hI3 : I s3 := ⟨h3,by simp [s3],by simp [s3,s2,ne1],by simp [s3,s2,s1,ne2,ne3],
    by simp [s3,s2,s1,ne2,ne3]⟩
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (degBodyCost F n (Nat.size ((q+1)^(n+1))))
    hdef hstep hI3
  obtain ⟨hI,hle,hE,hbit,hiff⟩:=hτ
  have htest:=evalB_condLt (evalB_var (by omega : τ.vars degR<B))
    (evalB_var (by rw [hI.cols];exact hnB : τ.vars colsR<B))
  rw [hfalse,hI.cols] at htest
  have hdone : τ.vars degR=n := by
    have : ¬τ.vars degR<n := by simpa using htest.symm
    first | omega | nlinarith
  refine ⟨τ,_,r1.seq (r2.seq (r3.seq hr)),?_,hbit,by rwa [hdone] at hiff,?_,?_,?_⟩
  · simp only [V,s3,vars_setVar,if_true,ite_true,Nat.sub_zero,Cond.size,Expr.size,degLoopCost]
    nlinarith
  · intro a h1 h2;rw [hI.arrs a h1 h2,h.arrs a h1 h2]
  · rw [hI.inp,h.inp]
  · rw [hI.out,h.out]

end Mathproof.Problem18PairBoundaryOddRun20261004
end

-- Module 1684/1686: Mathproof.Meta.Problem18PairBoundaryOddCompose20261004
section
/-!
# Pair boundary, odd tail: `oddTail_run` (ODD INTERFACE), no remaining premises

`oddTail_run_core` with its degree-loop premise discharged by PAIR-BOUNDARY's
`degLoop_run`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairBoundaryOddCompose20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairBoundaryOddSetup20261004
open Mathproof.Problem18PairBoundaryOddRun20261004
open Mathproof.Problem18PairBoundaryOddMath20261004 (rankTest formD)
open Mathproof.Problem18PairBoundaryPrefix20261004 (memLen Snap)
open Mathproof.Problem18PairBoundaryStage20261004 (pairBank stageProtected)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem degLoopHyp : Mathproof.Problem18PairBoundaryOddComposeCore20261004.DegLoopHyp F := by
  intro B n q SA D σ0 σ h hn hw
  exact degLoop_run F ⟨h.slots,h.ws,h.mod,h.len,h.cols,h.z,h.sa,h.d,h.i,h.q,h.arrs,h.inp,h.out⟩
    hn hw

end Mathproof.Problem18PairBoundaryOddCompose20261004
end

-- Module 1685/1686: Mathproof.Meta.Problem18PairBoundaryAsmProgram20261004
section
/-!
# Boundary pair assembly: the P37 boundary slot

`boundary : ∀ B, 8 ≤ B → PairProgram B 2`. One literal program
(`programWith oddTail`: P34 loader, target copy, P36 gather configuration,
PAIR-BOUNDARY prefix, then the unitary / characteristic-two / odd tail by the
registers `u` and `p`), word polynomial `sourceWordPolynomial`, time
polynomial `10^80 (X+1)^60`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryAsmProgram20261004

open Mathproof.Problem18P37BranchSlots20261004

/-- The P37 route-2 slot. -/
noncomputable def boundary : ∀ B : Nat, 8 ≤ B → PairProgram B 2 :=
  Mathproof.Problem18PairBoundaryAsmGeneric20261004.boundary_of_odd
    Mathproof.Problem18PairBoundaryOddRun20261004.oddTail
    (Mathproof.Problem18PairBoundaryAsmOddHyp20261004.oddHyp_core
      (fun F => Mathproof.Problem18PairBoundaryOddCompose20261004.degLoopHyp F))

end Mathproof.Problem18PairBoundaryAsmProgram20261004
end

