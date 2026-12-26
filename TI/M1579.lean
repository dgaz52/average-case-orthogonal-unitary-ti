/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1501
public import TI.M1553

@[expose] public section
set_option linter.all false

-- Module 1537/1686: Mathproof.Meta.Problem18PairLargeFirst20261004
section
/-!
# PAIR-LARGE: the first covariant family of a bank tensor

Re-gather a sorted bank tensor, run P36's certified raw-first preparation and
power/trace controller (`first_prep_run`, `fullProgram_run_costF`), transpose
each stored generator with one map loop, and store `flat3 (rawFirst u q Z)`
to the bank.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeFirst20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Problem18IMPFieldCircuit20261001 Problem18LargeRootPredicate20261001
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36RoutedAssembly20261003

noncomputable section

abbrev dimA : String := Problem18P36LargeCovariantController20261003.dimA
abbrev dimB : String := Problem18P36LargeCovariantController20261003.dimB
abbrev dimC : String := Problem18P36LargeCovariantController20261003.dimC
abbrev famBase : String := Problem18P36LargeFirstController20261003.familyBase

/-- Free slot region above every P36 lane slot. -/
def rFree : String := "P18.pair.free"

/-! ## Transposed generator addressing -/

def bbE : Expr := .mul (.var dimB) (.var dimB)
def tE : Expr := .div (.var mIdx) bbE
def rE : Expr := .sub (.var mIdx) (.mul tE bbE)
def iE : Expr := .div rE (.var dimB)
def jE : Expr := .sub rE (.mul iE (.var dimB))
def permE : Expr := .add (.mul tE bbE) (.add (.mul jE (.var dimB)) iE)
def transAddr : Expr := .add (.var famBase) (.mul (.var canonical.e) permE)

def perm (b i : Nat) : Nat := i / (b * b) * (b * b) + (i % (b * b) % b) * b + i % (b * b) / b

theorem perm_lt {b c i : Nat} (hb : 0 < b) (hi : i < c * (b * b)) : perm b i < c * (b * b) := by
  unfold perm
  have hbb : 0 < b * b := Nat.mul_pos hb hb
  have h1 : i / (b * b) < c := (Nat.div_lt_iff_lt_mul hbb).mpr hi
  have h2 : i % (b * b) % b < b := Nat.mod_lt _ hb
  have h3 : i % (b * b) / b < b := (Nat.div_lt_iff_lt_mul hb).mpr (Nat.mod_lt _ hbb)
  have h4 : (i % (b * b) % b) * b + i % (b * b) / b < b * b := by nlinarith
  have h5 : i / (b * b) * (b * b) + b * b ≤ c * (b * b) := by
    have := Nat.mul_le_mul_right (b * b) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this; exact this
  omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem transAddr_eval {W : Nat} {ρ : Env} {fb b c i : Nat}
    (hfb : ρ.vars famBase = fb) (hb : ρ.vars dimB = b) (he : ρ.vars canonical.e = F.e)
    (hi : ρ.vars mIdx = i) (hbpos : 0 < b) (hic : i < c * (b * b))
    (hW : fb + F.e * (c * (b * b)) < W) :
    transAddr.evalB W ρ = some (fb + F.e * perm b i) := by
  have he1 := F.degree_pos
  have hbb : 0 < b * b := Nat.mul_pos hbpos hbpos
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hic
    · exact h
  have hcbbE : c * (b * b) ≤ F.e * (c * (b * b)) := Nat.le_mul_of_pos_left _ he1
  have hbbc : b * b ≤ c * (b * b) := Nat.le_mul_of_pos_left _ hc1
  have hbbb : b ≤ b * b := Nat.le_mul_of_pos_left _ hbpos
  have heW : F.e ≤ F.e * (c * (b * b)) := Nat.le_mul_of_pos_right _ (by omega)
  have hiW : i < W := by omega
  have hbW : b < W := by omega
  have hbbW : b * b < W := by omega
  have vb : (Expr.var dimB).evalB W ρ = some b := by rw [← hb]; exact evalB_var (by rw [hb]; exact hbW)
  have vi : (Expr.var mIdx).evalB W ρ = some i := by rw [← hi]; exact evalB_var (by rw [hi]; exact hiW)
  have ve : (Expr.var canonical.e).evalB W ρ = some F.e := by
    rw [← he]; exact evalB_var (by rw [he]; omega)
  have vfb : (Expr.var famBase).evalB W ρ = some fb := by
    rw [← hfb]; exact evalB_var (by rw [hfb]; omega)
  have vbb : bbE.evalB W ρ = some (b * b) := evalB_bin (op := Bop.mul) vb vb hbbW
  have hdiv := Nat.div_add_mod i (b * b)
  have htle : i / (b * b) * (b * b) ≤ i := Nat.div_mul_le_self i (b * b)
  have vt : tE.evalB W ρ = some (i / (b * b)) :=
    evalB_bin (op := Bop.div) vi vbb (lt_of_le_of_lt (Nat.div_le_self i _) hiW)
  have vtbb : (Expr.mul tE bbE).evalB W ρ = some (i / (b * b) * (b * b)) :=
    evalB_bin (op := Bop.mul) vt vbb (lt_of_le_of_lt htle hiW)
  have hr : i - i / (b * b) * (b * b) = i % (b * b) := by
    have h' : i / (b * b) * (b * b) = b * b * (i / (b * b)) := Nat.mul_comm _ _
    omega
  have hrle : i % (b * b) ≤ i := Nat.mod_le _ _
  have vr : rE.evalB W ρ = some (i % (b * b)) := by
    have := evalB_bin (op := Bop.sub) vi vtbb (by rw [Bop.apply_sub, hr]; omega)
    rw [Bop.apply_sub, hr] at this; exact this
  have vii : iE.evalB W ρ = some (i % (b * b) / b) :=
    evalB_bin (op := Bop.div) vr vb (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have hiib : i % (b * b) / b * b ≤ i % (b * b) := Nat.div_mul_le_self _ _
  have viib : (Expr.mul iE (.var dimB)).evalB W ρ = some (i % (b * b) / b * b) :=
    evalB_bin (op := Bop.mul) vii vb (lt_of_le_of_lt hiib (lt_of_le_of_lt hrle hiW))
  have hdiv2 := Nat.div_add_mod (i % (b * b)) b
  have hj : i % (b * b) - i % (b * b) / b * b = i % (b * b) % b := by
    have h' : i % (b * b) / b * b = b * (i % (b * b) / b) := Nat.mul_comm _ _
    omega
  have vj : jE.evalB W ρ = some (i % (b * b) % b) := by
    have := evalB_bin (op := Bop.sub) vr viib (by rw [Bop.apply_sub, hj]; have := Nat.mod_le (i % (b * b)) b; omega)
    rw [Bop.apply_sub, hj] at this; exact this
  have h2 : i % (b * b) % b < b := Nat.mod_lt _ hbpos
  have h3 : i % (b * b) / b < b := (Nat.div_lt_iff_lt_mul hbpos).mpr (Nat.mod_lt _ hbb)
  have h4 : (i % (b * b) % b) * b + i % (b * b) / b < b * b := by nlinarith
  have hp := perm_lt hbpos hic
  have vjb : (Expr.mul jE (.var dimB)).evalB W ρ = some (i % (b * b) % b * b) :=
    evalB_bin (op := Bop.mul) vj vb (by
      have : i % (b * b) % b * b < b * b := by nlinarith
      show i % (b * b) % b * b < W; omega)
  have vin : (Expr.add (.mul jE (.var dimB)) iE).evalB W ρ =
      some (i % (b * b) % b * b + i % (b * b) / b) :=
    evalB_bin (op := Bop.add) vjb vii (by show _ + _ < W; omega)
  have hpv : i / (b * b) * (b * b) + (i % (b * b) % b * b + i % (b * b) / b) = perm b i := by
    unfold perm; ring
  have hcbbW : c * (b * b) < W := by omega
  have vperm : permE.evalB W ρ = some (perm b i) := by
    have := evalB_bin (op := Bop.add) vtbb vin (by rw [Bop.apply_add, hpv]; omega)
    rw [Bop.apply_add, hpv] at this; exact this
  have hpe : F.e * perm b i ≤ F.e * (c * (b * b)) := Nat.mul_le_mul_left _ (le_of_lt hp)
  have vm : (Expr.mul (.var canonical.e) permE).evalB W ρ = some (F.e * perm b i) :=
    evalB_bin (op := Bop.mul) ve vperm (by rw [Bop.apply_mul]; omega)
  exact evalB_bin (op := Bop.add) vfb vm (by rw [Bop.apply_add]; omega)

/-! ## Sorted re-gather -/

theorem sortOrder_of_sorted {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : sortOrder a b c = .abc := by
  simp [sortOrder, hab, hbc]

theorem gather_sorted {W Sn bankLen gLen a b c oz : Nat} {u : Bool} {q : Nat} {σ : Env}
    (oZ x y z : String) (hG : Glob F W Sn bankLen σ) (htail : σ.vars memTail = 1 + Sn * F.e)
    (hGS : GStore F W gLen σ) (Z : RectTensor a b c K) (hT : TensorAt F bank σ oz Z)
    (hozL : oz + a * b * c * F.e ≤ bankLen)
    (hoz : σ.vars oZ = oz) (hx : σ.vars x = a) (hy : σ.vars y = b) (hz : σ.vars z = c)
    (hgl : a * b * c * F.e ≤ gLen) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : σ.vars "u" = u.toNat) (hq : σ.vars "q" = q) (hqW : q < W)
    (hfit : layoutEndN a b c ≤ Sn) (hSnW : Sn < W)
    (hnames : ∀ v ∈ [oZ, x, y, z], v ∉ wcRegs) (hya : y ≠ "a") (hza : z ≠ "a")
    (hzb : z ≠ "b") :
    ∃ τ, Run W (gatherStage oZ x y z) σ τ (gatherCost F Sn a b c) ∧
      PostGather F W Sn a b c u q Z τ ∧
      Glob F W Sn bankLen τ ∧ GStore F W gLen τ ∧ τ.arrs bank = σ.arrs bank ∧
      (∀ v, v ∉ wcRegs → v ∉ ["a", "b", "c", gtotal] →
        v ∉ scalarWrites sortedTensorProgram → τ.vars v = σ.vars v) ∧
      τ.vars "a" = a ∧ τ.vars "b" = b ∧ τ.vars "c" = c ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := gatherStage_run F oZ x y z hG htail
    hGS Z hT hozL hoz hx hy hz hgl ha (by omega) (by omega) hu hq hqW hfit hSnW hnames hya hza hzb
  have hso := sortOrder_of_sorted hab hbc
  rw [hso] at h2
  exact ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## The stage -/

def prepCom : Com := .seq firstGramProgram (.seq configureFirstController initializeOne)

def cbbE : Expr := .mul (.var dimC) bbE

def firstStage (oZ x y z oOut : String) : Com :=
  .seq (gatherStage oZ x y z) <|
  .seq prepCom <|
  .seq Problem18P36LargeFirstController20261003.fullProgram <|
  .seq (.assign mCnt cbbE) <|
  .seq (.assign mOut (physE (.var rFree))) <|
  .seq (mapLoop (.point .copy) transAddr transAddr) <|
    copyBlock canonical.mem bank (.var mOut) (.var oOut) (.mul (.var canonical.e) cbbE)

def firstCost (Sn a b c q : Nat) : Nat :=
  gatherCost F Sn a b c + Mathproof.Problem18P36LargeFirstPrep20261004.firstPrepCost F a b c q +
    Problem18P36LargeFirstFullExecution20261004.fullProgramCost F a b c (a * b) + 30 +
    mapCost F (.point .copy) transAddr transAddr 1 (c * (b * b)) +
    (20 * (F.e * (c * (b * b))) + 30)

/-- Registers written by any part of the stage other than the parameters. -/
def laneWrites : List String :=
  wcRegs ++ ["a", "b", "c", gtotal, mCnt, mOut, mIdx] ++ callRegisters

theorem flat3_val {m n : Nat} (S : Fin m → Matrix (Fin n) (Fin n) K) {i : Nat}
    (h : i < m * (n * n)) (hn : 0 < n) :
    flat3 S i = S ⟨i / (n * n), (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)).mpr h⟩
      ⟨i % (n * n) / n, (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mod_lt _ (Nat.mul_pos hn hn))⟩
      ⟨i % n, Nat.mod_lt _ hn⟩ := by
  unfold flat3; rw [dif_pos h]

theorem firstStage_run {W Sn bankLen gLen a b c oz oo L : Nat} {u : Bool} {q : Nat} {σ : Env}
    (oZ x y z oOut : String) (hG : Glob F W Sn bankLen σ)
    (htail : σ.vars memTail = 1 + Sn * F.e)
    (hGS : GStore F W gLen σ) (Z : RectTensor a b c K) (hT : TensorAt F bank σ oz Z)
    (hozL : oz + a * b * c * F.e ≤ bankLen)
    (hoz : σ.vars oZ = oz) (hx : σ.vars x = a) (hy : σ.vars y = b) (hz : σ.vars z = c)
    (hoo : σ.vars oOut = oo) (hL : σ.vars rFree = L)
    (hgl : a * b * c * F.e ≤ gLen) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : σ.vars "u" = u.toNat) (hq : σ.vars "q" = q) (hqW : q < W)
    (hfit : layoutEndN a b c ≤ L) (hLS : L + c * (b * b) ≤ Sn) (hSnW : Sn < W)
    (hooL : oo + F.e * (c * (b * b)) ≤ bankLen)
    (hnames : ∀ v ∈ [oZ, x, y, z], v ∉ wcRegs) (hya : y ≠ "a") (hza : z ≠ "a")
    (hzb : z ≠ "b")
    (hO : ∀ v ∈ [oOut, rFree], v ∉ laneWrites ∧ v ∉ scalarWrites sortedTensorProgram ∧
      v ∉ scalarWrites prepCom ∧
      v ∉ scalarWrites Problem18P36LargeFirstController20261003.fullProgram) :
    ∃ τ, Run W (firstStage oZ x y z oOut) σ τ (firstCost F Sn a b c q) ∧
      Glob F W Sn bankLen τ ∧ GStore F W gLen τ ∧
      Vals F bank τ oo (c * (b * b)) (flat3 (rawFirst u q Z)) ∧
      (∀ j, (j < oo ∨ oo + F.e * (c * (b * b)) ≤ j) →
        (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      τ.vars "a" = a ∧ τ.vars "b" = b ∧ τ.vars "c" = c ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hlayout : layoutEndN a b c ≤ Sn := by omega
  obtain ⟨σ1, hr1, hPG, hG1, hGS1, hb1, hk1, ha1, hb1', hc1', hi1, ho1⟩ :=
    gather_sorted F oZ x y z hG htail hGS Z hT hozL hoz hx hy hz hgl ha hab hbc hu hq hqW
      hlayout hSnW hnames hya hza hzb
  have kp1 : ∀ v ∈ [oOut, rFree], σ1.vars v = σ.vars v := by
    intro v hv
    obtain ⟨h1, h2, -, -⟩ := hO v hv
    apply hk1 v
    · intro h; apply h1; simp only [laneWrites, List.mem_append]; tauto
    · intro h; apply h1; simp only [laneWrites, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h ⊢; tauto
    · exact h2
  obtain ⟨σ2, hr2, hPG2, hfull, hfam2, hexp2, hi2, ho2⟩ :=
    Mathproof.Problem18P36LargeFirstPrep20261004.first_prep_run F hPG
  obtain ⟨σ3, hr3, hV3, hvals3⟩ :=
    Problem18P36LargeFirstFullExecution20261004.fullProgram_run_costF F hfull
  have hfr2 := run_frame hr2
  have hfr3 := run_frame hr3
  have kp23 : ∀ v ∈ [oOut, rFree], σ3.vars v = σ.vars v := by
    intro v hv
    obtain ⟨-, -, h3, h4⟩ := hO v hv
    rw [hfr3.1 v h4, hfr2.1 v h3, kp1 v hv]
  have prot : ∀ v ∈ Mathproof.Problem18P36LargeFirstCore20261004.firstProtected,
      σ3.vars v = σ2.vars v := fun v hv =>
    hfr3.1 v (Mathproof.Problem18P36LargeFirstCore20261004.firstProtected_not_written v hv)
  have hfam3 : σ3.vars famBase = physN F.e (firstFamilyN a b c) := by
    rw [prot _ (by decide), hfam2]
  have hdB3 : σ3.vars dimB = b := by rw [prot _ (by decide)]; exact hPG2.dims.2.1
  have hdC3 : σ3.vars dimC = c := by rw [prot _ (by decide)]; exact hPG2.dims.2.2
  have he3 : σ3.vars canonical.e = F.e := hV3.degree
  have hexp3 : σ3.vars canonical.exp < W := by rw [prot _ (by decide)]; exact hexp2
  have hmod3 : σ3.vars canonical.modBase = 0 := by rw [prot _ (by decide)]; exact hPG2.modBase
  have hbank3 : σ3.arrs bank = σ1.arrs bank := by
    rw [hfr3.2.1 _ (by decide), hfr2.2.1 _ (by decide)]
  have hgmem3 : σ3.arrs gmem = σ1.arrs gmem := by
    rw [hfr3.2.1 _ (by decide), hfr2.2.1 _ (by decide)]
  have sv : ∀ (ρ : Env) (x y : String) (v : Nat), y ≠ x → (ρ.setVar x v).vars y = ρ.vars y :=
    fun ρ x y v h => by simp [Env.setVar, h]
  have ss : ∀ (ρ : Env) (x : String) (v : Nat), (ρ.setVar x v).vars x = v :=
    fun ρ x v => by simp [Env.setVar]
  have hlen1 : (σ1.arrs canonical.mem).length = F.e + 1 + Sn * F.e := hG1.mem_len
  have hlen3 : (σ3.arrs canonical.mem).length = F.e + 1 + Sn * F.e :=
    (hfr3.2.2.1 _).trans ((hfr2.2.2.1 _).trans hlen1)
  have hlenW : F.e + 1 + Sn * F.e < W := by rw [← hlen1]; exact hG1.mem_word
  have hbb1 : 1 ≤ b * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcbb1 : 1 ≤ c * (b * b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLe : (L + c * (b * b)) * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ hLS
  have hcbbW : c * (b * b) < W := by nlinarith
  let n := c * (b * b)
  let o := F.e + 1 + L * F.e
  let s4 := σ3.setVar mCnt n
  let σ5 := s4.setVar mOut o
  have r4 : Run W (.assign mCnt cbbE) σ3 s4 (1 + cbbE.size) := by
    apply Run.assign
    have := evalB_mono (B := W) (σ := σ3) cbbE
      (by simp only [cbbE, bbE, Mono, evalN, Bop.apply, hdB3, hdC3]
          exact ⟨trivial, ⟨trivial, trivial, hb0, hb0⟩, hc0, hbb1⟩)
      (by simp only [cbbE, bbE, evalN, Bop.apply, hdB3, hdC3]; exact hcbbW)
    rw [this]; show some (evalN σ3 cbbE) = some (c * (b * b))
    simp only [cbbE, bbE, evalN, Bop.apply, hdB3, hdC3]
  have e4 : s4.vars canonical.e = F.e := by rw [sv _ _ _ _ (by decide)]; exact he3
  have hL4 : s4.vars rFree = L := by
    rw [sv _ _ _ _ (by decide), kp23 rFree (by simp)]; exact hL
  have r5 : Run W (.assign mOut (physE (.var rFree))) s4 σ5 (1 + (physE (.var rFree)).size) :=
    Run.assign (physE_eval F (Sn := Sn) e4 hL4 (by omega) hlenW)
  have hV5 : ValidMemory F W σ5 := by
    apply Problem18IMPMatrixDot20261001.validMemory_setVar F _ _ _ (by decide) (by decide) (by decide)
    apply Problem18IMPMatrixDot20261001.validMemory_setVar F hV3 _ _ (by decide) (by decide) (by decide)
  have harr5 : σ5.arrs = σ3.arrs := rfl
  have hcnt5 : σ5.vars mCnt = n := by rw [sv _ _ _ _ (by decide), ss]
  have hout5 : σ5.vars mOut = o := ss _ _ _
  have k5 : ∀ v, v ≠ mCnt → v ≠ mOut → σ5.vars v = σ3.vars v := by
    intro v h1 h2; rw [sv _ _ _ _ h2, sv _ _ _ _ h1]
  have hfam5 : σ5.vars famBase = physN F.e (firstFamilyN a b c) := by
    rw [k5 _ (by decide) (by decide)]; exact hfam3
  -- index facts
  have hfamEnd : firstFamilyN a b c + c * (b * b) ≤ L := by
    have h1 : c * (b * b) ≤ capGenN a b c * capFlatN a b c := by
      simp only [capGenN, capFlatN, dimSumN]
      have hb' : b ≤ a + b + c := by omega
      have hc' : c ≤ a + b + c := by omega
      have := Nat.mul_le_mul hc' (Nat.mul_le_mul hb' hb')
      nlinarith
    have h2 : firstFamilyN a b c + capGenN a b c * capFlatN a b c ≤ layoutEndN a b c := by
      simp only [layoutEndN, firstAlgScratchN, firstOutputN, firstRightN, firstScratchN]; omega
    omega
  let A : Nat → Nat := fun i => physN F.e (firstFamilyN a b c) + F.e * perm b i
  have hAend : ∀ i < n, A i + F.e ≤ o := by
    intro i hi
    have hp := perm_lt hb0 hi
    have h1 : F.e * perm b i + F.e ≤ F.e * (c * (b * b)) := by
      have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hp); rw [Nat.mul_succ] at this; exact this
    have h2 : (firstFamilyN a b c + c * (b * b)) * F.e ≤ L * F.e := Nat.mul_le_mul_right _ hfamEnd
    show physN F.e (firstFamilyN a b c) + F.e * perm b i + F.e ≤ F.e + 1 + L * F.e
    unfold physN
    rw [Nat.add_mul] at h2
    rw [Nat.mul_comm F.e (c * (b * b))] at h1
    omega
  have hmapIn : MapInput F W transAddr transAddr A A n o σ5 := {
    valid := hV5
    cnt := hcnt5
    out := hout5
    exp_word := by rw [k5 _ (by decide) (by decide)]; exact hexp3
    out_fit := by
      rw [harr5, hlen3]
      show F.e + 1 + L * F.e + F.e * (c * (b * b)) ≤ F.e + 1 + Sn * F.e
      rw [Nat.mul_comm F.e (c * (b * b))]; rw [Nat.add_mul] at hLe; omega
    out_mod := Or.inr (by rw [k5 _ (by decide) (by decide), hmod3]; show 0 + F.e ≤ F.e + 1 + L * F.e; omega)
    a_fit := by
      intro i hi; rw [harr5, hlen3]
      have := hAend i hi
      have : L * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ (by omega)
      simp only [o] at *; omega
    b_fit := by
      intro i hi; rw [harr5, hlen3]
      have := hAend i hi
      have : L * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ (by omega)
      simp only [o] at *; omega
    a_sep := fun i hi => Or.inl (hAend i hi)
    b_sep := fun i hi => Or.inl (hAend i hi)
    a_eval := by
      intro ρ hag hi
      have h1 : ρ.vars famBase = physN F.e (firstFamilyN a b c) := by
        rw [hag _ (by decide) (by decide)]; exact hfam5
      have h2 : ρ.vars dimB = b := by
        rw [hag _ (by decide) (by decide), k5 _ (by decide) (by decide)]; exact hdB3
      have h3 : ρ.vars canonical.e = F.e := by
        rw [hag _ (by decide) (by decide), k5 _ (by decide) (by decide)]; exact he3
      exact transAddr_eval F h1 h2 h3 rfl hb0 (c := c) hi (by
        have := hAend 0 hcbb1
        have hp0 : F.e * (c * (b * b)) ≤ (L + c * (b * b)) * F.e := by
          rw [Nat.mul_comm F.e, Nat.add_mul]; omega
        simp only [physN] at *
        have : (firstFamilyN a b c + c * (b * b)) * F.e ≤ L * F.e := Nat.mul_le_mul_right _ hfamEnd
        rw [Nat.add_mul] at this
        rw [Nat.mul_comm F.e (c * (b * b))]
        have : L * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ (by omega)
        omega)
    b_eval := by
      intro ρ hag hi
      have h1 : ρ.vars famBase = physN F.e (firstFamilyN a b c) := by
        rw [hag _ (by decide) (by decide)]; exact hfam5
      have h2 : ρ.vars dimB = b := by
        rw [hag _ (by decide) (by decide), k5 _ (by decide) (by decide)]; exact hdB3
      have h3 : ρ.vars canonical.e = F.e := by
        rw [hag _ (by decide) (by decide), k5 _ (by decide) (by decide)]; exact he3
      exact transAddr_eval F h1 h2 h3 rfl hb0 (c := c) hi (by
        have : (firstFamilyN a b c + c * (b * b)) * F.e ≤ L * F.e := Nat.mul_le_mul_right _ hfamEnd
        rw [Nat.add_mul] at this
        simp only [physN]
        rw [Nat.mul_comm F.e (c * (b * b))]
        have : L * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ (by omega)
        omega) }
  obtain ⟨σ6, hr6, hV6, hag6, harr6, hlens6, hi6, ho6, hfr6, hval6⟩ :=
    mapLoop_run F (.point .copy) transAddr transAddr hmapIn
  have hn0 : 0 < n := hcbb1
  have hk6 : ∀ v, v ≠ mIdx → v ∉ callRegisters → v ≠ mCnt → v ≠ mOut → σ6.vars v = σ3.vars v :=
    fun v h1 h2 h3 h4 => (hag6 v h1 h2).trans (k5 v h3 h4)
  have hmv : MemVals F σ6 o n (flat3 (rawFirst u q Z)) := by
    intro i hi
    rw [hval6 i hi]
    simp only [Primitive.value, fieldValue]
    have hbb : 0 < b * b := Nat.mul_pos hb0 hb0
    have ht : i / (b * b) < c := (Nat.div_lt_iff_lt_mul hbb).mpr hi
    have hr : i % (b * b) / b < b := (Nat.div_lt_iff_lt_mul hb0).mpr (Nat.mod_lt _ hbb)
    have hs : i % (b * b) % b < b := Nat.mod_lt _ hb0
    have hfl := hvals3 ⟨i / (b * b), ht⟩ ⟨i % (b * b) / b, hr⟩ ⟨i % (b * b) % b, hs⟩
    rw [hfam3] at hfl
    have hidx : Problem18P36LargeFirstFullExecution20261004.flatIndex
        (⟨i / (b * b), ht⟩ : Fin c) (⟨i % (b * b) / b, hr⟩ : Fin b) ⟨i % (b * b) % b, hs⟩ =
        perm b i := by
      simp only [Problem18P36LargeFirstFullExecution20261004.flatIndex, perm]; ring
    rw [hidx] at hfl
    show decode F (slice F σ3 canonical (physN F.e (firstFamilyN a b c) + F.e * perm b i)) = _
    rw [hfl, flat3_val _ hi hb0]
    have hmm : i % (b * b) % b = i % b := Nat.mod_mod_of_dvd i (Dvd.intro_left b rfl)
    congr 1
    exact Fin.ext hmm
  have hG6 : Glob F W Sn bankLen σ6 := by
    apply Glob.transfer F hG1
    · rw [hV6.degree, hG1.e_reg]
    · rw [hV6.prime, hG1.p_reg]
    · rw [hk6 canonical.modBase (by decide) (by decide) (by decide) (by decide), hmod3, hG1.mod_reg]
    · intro i
      have h1 := hV6.modulus_value i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at h1
      rw [hk6 canonical.modBase (by decide) (by decide) (by decide) (by decide), hmod3,
        Nat.zero_add] at h1
      rw [h1, hG1.modulus i]
    · intro arr
      rw [hlens6 arr]
      show (σ3.arrs arr).length = _
      rw [hfr3.2.2.1, hfr2.2.2.1]
  have hoO : oOut ∉ laneWrites := (hO oOut (by simp)).1
  have hoO6 : σ6.vars oOut = oo := by
    rw [hk6 oOut (fun h => hoO (by simp [laneWrites, h]))
      (fun h => hoO (by simp only [laneWrites, List.mem_append]; right; exact h))
      (fun h => hoO (by simp [laneWrites, h])) (fun h => hoO (by simp [laneWrites, h])),
      kp23 oOut (by simp), hoo]
  have hdB6 : σ6.vars dimB = b := by
    rw [hk6 _ (by decide) (by decide) (by decide) (by decide)]; exact hdB3
  have hdC6 : σ6.vars dimC = c := by
    rw [hk6 _ (by decide) (by decide) (by decide) (by decide)]; exact hdC3
  have hoW : oo < W := by have := hG.bank_word; omega
  obtain ⟨σ7, hr7, hG7, hV7, hbf7, hv7, ha7, hi7, ho7⟩ := store_run F hG6
    (s := .var mOut) (d := .var oOut) (n := .mul (.var canonical.e) cbbE) (sv := o) (dv := oo)
    (nv := n) (v := flat3 (rawFirst u q Z))
    (clean_var mOut (by decide))
    (clean_var oOut (fun h => hoO (by simp only [laneWrites, List.mem_append]; left; left; exact h)))
    (by simp only [Clean, cbbE, bbE, Problem18ClaudeIMPSlots20261001.NoVar]; decide)
    (by
      have hmo6 : σ6.vars mOut = o := (hag6 mOut (by decide) (by decide)).trans hout5
      have : L * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ (by omega)
      rw [← hmo6]; exact evalB_var (by rw [hmo6]; show F.e + 1 + L * F.e < W; omega))
    (by rw [← hoO6]; exact evalB_var (by rw [hoO6]; exact hoW))
    (by
      have := evalB_mono (B := W) (σ := σ6) (.mul (.var canonical.e) cbbE)
        (by simp only [cbbE, bbE, Mono, evalN, Bop.apply, hdB6, hdC6, hV6.degree]
            exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, hb0, hb0⟩, hc0, hbb1⟩, he, hcbb1⟩)
        (by simp only [cbbE, bbE, evalN, Bop.apply, hdB6, hdC6, hV6.degree]
            have : F.e * (c * (b * b)) ≤ (L + c * (b * b)) * F.e := by
              rw [Nat.mul_comm F.e, Nat.add_mul]; omega
            omega)
      rw [this]; show some (evalN σ6 (.mul (.var canonical.e) cbbE)) = some (F.e * (c * (b * b)))
      simp only [cbbE, bbE, evalN, Bop.apply, hdB6, hdC6, hV6.degree])
    hmv
    (by
      intro j hj
      have hof : F.e + 1 + L * F.e + F.e * (c * (b * b)) ≤ (σ6.arrs canonical.mem).length := by
        rw [hlens6]; show _ ≤ (σ3.arrs canonical.mem).length; rw [hlen3]
        rw [Nat.mul_comm F.e (c * (b * b))]; rw [Nat.add_mul] at hLe; omega
      have hj' : j < F.e * (c * (b * b)) := hj
      exact hV6.coefficients _ (by show F.e + 1 + L * F.e + j < _; omega))
    (by
      show F.e + 1 + L * F.e + F.e * (c * (b * b)) ≤ F.e + 1 + Sn * F.e
      rw [Nat.mul_comm F.e (c * (b * b))]; rw [Nat.add_mul] at hLe; omega)
    hooL
  have hgm7 : σ7.arrs gmem = σ1.arrs gmem := by
    rw [ha7 gmem (Ne.symm bank_ne_gmem), harr6 gmem gmem_ne_mem gmem_ne_scratch]
    exact hgmem3
  have habc : ∀ v ∈ ["a", "b", "c"], σ7.vars v = σ1.vars v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hw : v ∉ wcRegs := by rcases hv with rfl | rfl | rfl <;> decide
    have hc : v ∉ callRegisters := by rcases hv with rfl | rfl | rfl <;> decide
    have hi : v ≠ mIdx := by rcases hv with rfl | rfl | rfl <;> decide
    have h1 : v ≠ mCnt := by rcases hv with rfl | rfl | rfl <;> decide
    have h2 : v ≠ mOut := by rcases hv with rfl | rfl | rfl <;> decide
    have hp : v ∈ Mathproof.Problem18P36LargeFirstCore20261004.firstProtected := by
      rcases hv with rfl | rfl | rfl <;> decide
    have hq : v ∉ scalarWrites prepCom := by rcases hv with rfl | rfl | rfl <;> decide
    rw [hv7 v hw, hk6 v hi hc h1 h2, prot v hp, hfr2.1 v hq]
  have htape3 := Mathproof.Problem18PairLargeTape20261004.tape_frame hr3 (by decide) (by decide)
  refine ⟨σ7, ?_, hG7, ⟨by rw [hgm7, hGS1.len], hGS1.word, fun j hj => by
      rw [hgm7]; exact hGS1.vals j hj⟩, hV7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq (r4.seq (r5.seq (hr6.seq hr7)))))
    apply hall.mono
    simp only [firstCost, mapCost, Primitive.cost, prepCom, cbbE, bbE, physE, transAddr, permE,
      tE, rE, iE, jE, Expr.size, n, o]
    omega
  · intro j hj
    rw [hbf7 j hj, harr6 bank bank_ne_mem bank_ne_scratch]
    show (σ3.arrs bank).getD j 0 = _
    rw [hbank3, hb1]
  · rw [habc "a" (by simp)]; exact ha1
  · rw [habc "b" (by simp)]; exact hb1'
  · rw [habc "c" (by simp)]; exact hc1'
  · rw [hi7, hi6]; show σ3.inp = σ.inp; rw [htape3.1, hi2, hi1]
  · rw [ho7, ho6]; show σ3.out = σ.out; rw [htape3.2, ho2, ho1]

end

end Mathproof.Problem18PairLargeFirst20261004
end

-- Module 1549/1686: Mathproof.Meta.Problem18PairLargeSecond20261004
section
/-!
# PAIR-LARGE: the second covariant family of a bank tensor

Re-gather a sorted bank tensor, run P36's certified raw-second prefix and
direct controller (`after_power`, `direct_run`), and store the contiguous
generator-major family `flat3 (rawSecondIndexed u q Z)` to the bank.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeSecond20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004
open Problem18IMPFieldCircuit20261001 Problem18LargeRootPredicate20261001
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36RoutedAssembly20261003

noncomputable section

abbrev famBase2 : String := Problem18P36LargeCovariantController20261003.familyBase

def secWordsE : Expr :=
  .mul (.var canonical.e) (.mul (.mul (.var dimB) (.var dimB)) (.mul (.var dimA) (.var dimA)))

def secondStage (oZ x y z oOut : String) : Com :=
  .seq (gatherStage oZ x y z) <|
  .seq secondFamilyProgram <|
    copyBlock canonical.mem bank (.var famBase2) (.var oOut) secWordsE

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def secondCost (Sn a b c q : Nat) (u : Bool) : Nat :=
  gatherCost F Sn a b c +
    (20 + Mathproof.Problem18IMPAssignments20261002.cost
        Mathproof.Problem18P36LargeSecondLane20261004.bufferBindings +
      Mathproof.Problem18P36LargeSecondLane20261004.powerCost F u q (a * b * c) +
      Problem18P36LargeSecondRuntime20261004.programCost F a b c) +
    (20 * (F.e * (b * b * (a * a))) + 30)

theorem program_keeps_fam2 :
    famBase2 ∉ scalarWrites Problem18P36LargeCovariantController20261003.program := by decide

theorem rawSecondIndexed_flat {a b c : Nat} (u : Bool) (q : Nat) (Z : RectTensor a b c K)
    {idx : Nat} (hidx : idx < b * b * (a * a)) (ha : 0 < a) (hb : 0 < b) :
    flat3 (Problem18LargeRootDecision20261001.rawSecondIndexed u q Z) idx =
      rawSecond u q Z
        (⟨idx / (a * a) / b, by
            have : idx / (a * a) < b * b := (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha ha)).mpr hidx
            exact (Nat.div_lt_iff_lt_mul hb).mpr this⟩,
         ⟨idx / (a * a) % b, Nat.mod_lt _ hb⟩)
        ⟨idx % (a * a) / a, (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mod_lt _ (Nat.mul_pos ha ha))⟩
        ⟨idx % a, Nat.mod_lt _ ha⟩ := by
  rw [flat3_val _ hidx ha]
  simp only [Problem18LargeRootDecision20261001.rawSecondIndexed]
  congr 2

theorem flatIndex_eq {a b idx : Nat} (ha : 0 < a) (hb : 0 < b) (hidx : idx < b * b * (a * a))
    (h1 : idx / (a * a) / b < b) (h2 : idx / (a * a) % b < b)
    (h3 : idx % (a * a) / a < a) (h4 : idx % a < a) :
    Problem18P36LargeSecondRuntime20261004.flatIndex (a := a) (b := b)
      ⟨idx / (a * a) / b, h1⟩ ⟨idx / (a * a) % b, h2⟩ ⟨idx % (a * a) / a, h3⟩ ⟨idx % a, h4⟩ =
      idx := by
  simp only [Problem18P36LargeSecondRuntime20261004.flatIndex]
  have e1 := Nat.div_add_mod (idx / (a * a)) b
  have e2 := Nat.div_add_mod idx (a * a)
  have e3 := Nat.div_add_mod (idx % (a * a)) a
  have e4 : idx % (a * a) % a = idx % a := Nat.mod_mod_of_dvd idx (Dvd.intro_left a rfl)
  rw [← e4]
  have : idx / (a * a) / b * b + idx / (a * a) % b = idx / (a * a) := by
    rw [Nat.mul_comm]; exact e1
  rw [this]
  nlinarith [e2, e3]

theorem secondStage_run {W Sn bankLen gLen a b c oz oo : Nat} {u : Bool} {q : Nat} {σ : Env}
    (oZ x y z oOut : String) (hG : Glob F W Sn bankLen σ)
    (htail : σ.vars memTail = 1 + Sn * F.e)
    (hGS : GStore F W gLen σ) (Z : RectTensor a b c K) (hT : TensorAt F bank σ oz Z)
    (hozL : oz + a * b * c * F.e ≤ bankLen)
    (hoz : σ.vars oZ = oz) (hx : σ.vars x = a) (hy : σ.vars y = b) (hz : σ.vars z = c)
    (hoo : σ.vars oOut = oo)
    (hgl : a * b * c * F.e ≤ gLen) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : σ.vars "u" = u.toNat) (hq : σ.vars "q" = q) (hqW : q < W)
    (hfit : layoutEndN a b c ≤ Sn) (hSnW : Sn < W)
    (hooL : oo + F.e * (b * b * (a * a)) ≤ bankLen)
    (hnames : ∀ v ∈ [oZ, x, y, z], v ∉ wcRegs) (hya : y ≠ "a") (hza : z ≠ "a")
    (hzb : z ≠ "b")
    (hO : oOut ∉ laneWrites ∧ oOut ∉ scalarWrites sortedTensorProgram ∧
      oOut ∉ scalarWrites secondFamilyProgram) :
    ∃ τ, Run W (secondStage oZ x y z oOut) σ τ (secondCost F Sn a b c q u) ∧
      Glob F W Sn bankLen τ ∧ GStore F W gLen τ ∧
      Vals F bank τ oo (b * b * (a * a))
        (flat3 (Problem18LargeRootDecision20261001.rawSecondIndexed u q Z)) ∧
      (∀ j, (j < oo ∨ oo + F.e * (b * b * (a * a)) ≤ j) →
        (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      τ.vars "a" = a ∧ τ.vars "b" = b ∧ τ.vars "c" = c ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  obtain ⟨σ1, hr1, hPG, hG1, hGS1, hb1, hk1, ha1, hb1', hc1', hi1, ho1⟩ :=
    gather_sorted F oZ x y z hG htail hGS Z hT hozL hoz hx hy hz hgl ha hab hbc hu hq hqW
      hfit hSnW hnames hya hza hzb
  obtain ⟨hO1, hO2, hO3⟩ := hO
  have kO1 : σ1.vars oOut = oo := by
    rw [hk1 oOut (fun h => hO1 (by simp only [laneWrites, List.mem_append]; tauto))
      (fun h => hO1 (by simp only [laneWrites, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h ⊢; tauto)) hO2]
    exact hoo
  obtain ⟨τ2, hcont, hAP, hi2, ho2⟩ := Mathproof.Problem18P36LargeSecondLane20261004.after_power hPG
  obtain ⟨σ3, hr3, hAD, hi3, ho3⟩ := Mathproof.Problem18P36LargeSecondLane20261004.direct_run hAP
  have hr23 := hcont _ σ3 _ hr3
  have hfr23 := run_frame (c := secondFamilyProgram) hr23
  have hfr3 := run_frame hr3
  have hfam3 : σ3.vars famBase2 = physN F.e (secondFamilyN a b c) := by
    rw [hfr3.1 _ program_keeps_fam2]; exact hAP.vF
  have hdA3 : σ3.vars dimA = a := hAD.dims.1
  have hdB3 : σ3.vars dimB = b := hAD.dims.2.1
  have hV3 := hAD.valid
  have hlen3 : (σ3.arrs canonical.mem).length = F.e + 1 + Sn * F.e := hAD.length
  have hlenW : F.e + 1 + Sn * F.e < W := by rw [← hlen3]; exact hV3.memory_word
  -- the family fits below the lane end
  have hfamEnd : secondFamilyN a b c + b * b * (a * a) ≤ Sn := by
    have h1 : b * b * (a * a) ≤ capGenN a b c * capFlatN a b c := by
      simp only [capGenN, capFlatN, dimSumN]
      have hb' : b ≤ a + b + c := by omega
      have ha' : a ≤ a + b + c := by omega
      have := Nat.mul_le_mul (Nat.mul_le_mul hb' hb') (Nat.mul_le_mul ha' ha')
      nlinarith
    have h2 := Mathproof.Problem18P36LargeSecondLane20261004.secondRight_le_layoutEnd a b c
    simp only [secondRightN] at h2
    omega
  have hEnd : physN F.e (secondFamilyN a b c) + F.e * (b * b * (a * a)) ≤ F.e + 1 + Sn * F.e := by
    unfold physN
    have := Nat.mul_le_mul_right F.e hfamEnd
    rw [Nat.add_mul] at this
    rw [Nat.mul_comm F.e (b * b * (a * a))]
    omega
  have hG3 : Glob F W Sn bankLen σ3 := by
    apply Glob.transfer F hG1
    · rw [hV3.degree, hG1.e_reg]
    · rw [hV3.prime, hG1.p_reg]
    · rw [hAD.modBase, hG1.mod_reg]
    · intro i
      have h1 := hV3.modulus_value i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at h1
      rw [hAD.modBase, Nat.zero_add] at h1
      rw [h1, hG1.modulus i]
    · intro arr; exact hfr23.2.2.1 arr
  have hmv : MemVals F σ3 (physN F.e (secondFamilyN a b c)) (b * b * (a * a))
      (flat3 (Problem18LargeRootDecision20261001.rawSecondIndexed u q Z)) := by
    intro idx hidx
    rw [rawSecondIndexed_flat u q Z hidx ha hb0]
    have h1 : idx / (a * a) / b < b := (Nat.div_lt_iff_lt_mul hb0).mpr
      ((Nat.div_lt_iff_lt_mul (Nat.mul_pos ha ha)).mpr hidx)
    have h3 : idx % (a * a) / a < a :=
      (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mod_lt _ (Nat.mul_pos ha ha))
    have hfl := hAD.family ⟨idx / (a * a) / b, h1⟩ ⟨idx / (a * a) % b, Nat.mod_lt _ hb0⟩
      ⟨idx % (a * a) / a, h3⟩ ⟨idx % a, Nat.mod_lt _ ha⟩
    rw [flatIndex_eq ha hb0 hidx] at hfl
    exact hfl
  have hoW : oo < W := by have := hG.bank_word; omega
  have kO3 : σ3.vars oOut = oo := by rw [hfr23.1 oOut hO3]; exact kO1
  obtain ⟨σ4, hr4, hG4, hV4, hbf4, hv4, ha4, hi4, ho4⟩ := store_run F hG3
    (s := .var famBase2) (d := .var oOut) (n := secWordsE)
    (sv := physN F.e (secondFamilyN a b c)) (dv := oo) (nv := b * b * (a * a))
    (v := flat3 (Problem18LargeRootDecision20261001.rawSecondIndexed u q Z))
    (clean_var famBase2 (by decide))
    (clean_var oOut (fun h => hO1 (by simp only [laneWrites, List.mem_append]; left; left; exact h)))
    (by simp only [Clean, secWordsE, Problem18ClaudeIMPSlots20261001.NoVar]; decide)
    (by rw [← hfam3]; exact evalB_var (by rw [hfam3]; omega))
    (by rw [← kO3]; exact evalB_var (by rw [kO3]; exact hoW))
    (by
      have hbbaa : 1 ≤ b * b * (a * a) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have := evalB_mono (B := W) (σ := σ3) secWordsE
        (by simp only [secWordsE, Mono, evalN, Bop.apply, hdA3, hdB3, hV3.degree]
            exact ⟨trivial, ⟨⟨trivial, trivial, hb0, hb0⟩, ⟨trivial, trivial, ha, ha⟩,
              Nat.mul_pos hb0 hb0, Nat.mul_pos ha ha⟩, he, hbbaa⟩)
        (by simp only [secWordsE, evalN, Bop.apply, hdA3, hdB3, hV3.degree]
            unfold physN at hEnd; omega)
      rw [this]
      show some (evalN σ3 secWordsE) = some (F.e * (b * b * (a * a)))
      simp only [secWordsE, evalN, Bop.apply, hdA3, hdB3, hV3.degree])
    hmv
    (by intro j hj; exact hV3.coefficients _ (by rw [hlen3]; omega))
    hEnd hooL
  have hgm4 : σ4.arrs gmem = σ1.arrs gmem := by
    rw [ha4 gmem (Ne.symm bank_ne_gmem)]; exact hfr23.2.1 _ (by decide)
  have habc : ∀ v ∈ ["a", "b", "c"], σ4.vars v = σ1.vars v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hw : v ∉ wcRegs := by rcases hv with rfl | rfl | rfl <;> decide
    have hs : v ∉ scalarWrites secondFamilyProgram := by rcases hv with rfl | rfl | rfl <;> decide
    rw [hv4 v hw, hfr23.1 v hs]
  have htape := Mathproof.Problem18PairLargeTape20261004.tape_frame hr23 (by decide) (by decide)
  refine ⟨σ4, ?_, hG4, ⟨by rw [hgm4, hGS1.len], hGS1.word, fun j hj => by
      rw [hgm4]; exact hGS1.vals j hj⟩, hV4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr23.seq hr4)
    apply hall.mono
    simp only [secondCost, secWordsE, Expr.size]
    omega
  · intro j hj
    rw [hbf4 j hj, hfr23.2.1 bank (by decide), hb1]
  · rw [habc "a" (by simp)]; exact ha1
  · rw [habc "b" (by simp)]; exact hb1'
  · rw [habc "c" (by simp)]; exact hc1'
  · rw [hi4, htape.1, hi1]
  · rw [ho4, htape.2, ho1]

end

end Mathproof.Problem18PairLargeSecond20261004
end

-- Module 1551/1686: Mathproof.Meta.Problem18PairLargeMidMath20261004
section
/-!
# PAIR-LARGE-MID: the mathematics of the middle stages as flat index formulas

* `flat2`, `tflat`: row-major flattenings of square matrices and of `RectTensor`s;
  `tensorAt_iff_vals`: PAIR-LARGE's `TensorAt` layout is `Vals … (tflat Z)`.
* `prodVal`: the value of entry `t` of a row-major `m × p` product of row-major
  `m × n` and `n × p` operands (what the P34 rectangular product stores).
* `gram_eq`: `rawGram` as a `1 × n` by `n × n` product of `1` and `Z^ex ∘ Z`.
* `undo_eq`: `undoFirst T X` as the `(c a) × b` by `b × b` product with
  `M = X^ex * dx⁻¹` (under the first Gram identity).
* `scale_eq`: scaling a family entrywise.
* `outer_eq`: `outerImage A Y X` as `A_(c × ab) * K2`, `K2 = kflat Y X`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairLargeMidMath20261004

open Matrix
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Mathproof.Problem18PairLargeBank20261004 Mathproof.Problem18PairLargeInter20261004
open Mathproof.Problem18PairLargeGather20261004

/-! ## Index arithmetic -/

theorem pos_of_lt_mul {i m n : Nat} (h : i < m * n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp at h
  · exact h0

theorem idx2_div {n i j : Nat} (hj : j < n) : (i * n + j) / n = i := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem idx2_mod {n i j : Nat} (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem idx2_lt {m n i j : Nat} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this; omega

theorem decomp2 {m n t : Nat} (ht : t < m * n) :
    ∃ i : Fin m, ∃ j : Fin n, t = i.val * n + j.val := by
  have hn := pos_of_lt_mul ht
  refine ⟨⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩, ⟨t % n, Nat.mod_lt _ hn⟩, ?_⟩
  simp only
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem decomp3 {a b c t : Nat} (ht : t < c * (a * b)) :
    ∃ k : Fin c, ∃ i : Fin a, ∃ j : Fin b, t = k.val * (a * b) + i.val * b + j.val := by
  obtain ⟨k, s, rfl⟩ := decomp2 ht
  obtain ⟨i, j, hs⟩ := decomp2 s.isLt
  exact ⟨k, i, j, by rw [hs, Nat.add_assoc]⟩

/-! ## Flattenings -/

variable {K : Type} [Field K]

def flat2 {n : Nat} (Z : Matrix (Fin n) (Fin n) K) (i : Nat) : K :=
  if h : i < n * n then
    Z ⟨i / n, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul h)).mpr h⟩
      ⟨i % n, Nat.mod_lt _ (pos_of_lt_mul h)⟩
  else 0

theorem flat2_apply {n : Nat} (Z : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    flat2 Z (i.val * n + j.val) = Z i j := by
  have hlt := idx2_lt i.isLt j.isLt
  unfold flat2
  rw [dif_pos hlt]
  congr 1
  · exact Fin.ext (idx2_div j.isLt)
  · exact Fin.ext (idx2_mod j.isLt)

def tflat {a b c : Nat} (Z : RectTensor a b c K) (i : Nat) : K :=
  if h : i < c * (a * b) then
    Z ⟨i / (a * b), (Nat.div_lt_iff_lt_mul (pos_of_lt_mul h)).mpr h⟩
      (⟨i % (a * b) / b, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul (pos_of_lt_mul h))).mpr
          (Nat.mod_lt _ (pos_of_lt_mul h))⟩,
        ⟨i % b, Nat.mod_lt _ (pos_of_lt_mul (pos_of_lt_mul h))⟩)
  else 0

theorem tflat_apply {a b c : Nat} (Z : RectTensor a b c K) (k : Fin c) (i : Fin a) (j : Fin b) :
    tflat Z (k.val * (a * b) + i.val * b + j.val) = Z k (i, j) := by
  have hs : i.val * b + j.val < a * b := idx2_lt i.isLt j.isLt
  have hlt : k.val * (a * b) + i.val * b + j.val < c * (a * b) := by
    rw [Nat.add_assoc]; exact idx2_lt k.isLt hs
  unfold tflat
  rw [dif_pos hlt]
  have h1 : (k.val * (a * b) + i.val * b + j.val) / (a * b) = k.val := by
    rw [Nat.add_assoc]; exact idx2_div hs
  have h2 : (k.val * (a * b) + i.val * b + j.val) % (a * b) = i.val * b + j.val := by
    rw [Nat.add_assoc]; exact idx2_mod hs
  have h3 : (k.val * (a * b) + i.val * b + j.val) % b = j.val := by
    rw [show k.val * (a * b) + i.val * b + j.val = (k.val * a + i.val) * b + j.val by ring]
    exact idx2_mod j.isLt
  congr 1
  · exact Fin.ext h1
  · refine Prod.ext (Fin.ext ?_) (Fin.ext h3)
    show (k.val * (a * b) + i.val * b + j.val) % (a * b) / b = i.val
    rw [h2]; exact idx2_div j.isLt

section Tensor
variable (F : FieldPresentation K)

theorem tensorAt_iff_vals (arr : String) (σ : Lax13Proofs.Imp.Env) (off : Nat) {a b c : Nat}
    (Z : RectTensor a b c K) :
    TensorAt F arr σ off Z ↔ Vals F arr σ off (c * (a * b)) (tflat Z) := by
  have hoff : ∀ (k : Fin c) (i : Fin a) (j : Fin b) (t : Fin F.e),
      Problem18EncodedTensorSort20261001.offset a b F.e k.val i.val j.val t.val =
        F.e * (k.val * (a * b) + i.val * b + j.val) + t.val := by
    intro k i j t; simp only [Problem18EncodedTensorSort20261001.offset]; ring
  constructor
  · intro h s hs t
    obtain ⟨k, i, j, rfl⟩ := decomp3 hs
    have hlt := Problem18EncodedTensorSort20261001.offset_lt k i j t
    have := h (Problem18EncodedTensorSort20261001.offset a b F.e k.val i.val j.val t.val) (by
      have : c * (a * (b * F.e)) = a * b * c * F.e := by ring
      omega)
    rw [hoff] at this
    rw [Nat.add_assoc, this, ← hoff, Problem18EncodedTensorSort20261001.tensorCoordinates_getD,
      tflat_apply]
  · intro h s hs
    have he := F.degree_pos
    have hsi : s / F.e < c * (a * b) := by
      rw [Nat.div_lt_iff_lt_mul he]
      have : a * b * c * F.e = c * (a * b) * F.e := by ring
      omega
    obtain ⟨k, i, j, hkij⟩ := decomp3 hsi
    have hts : s % F.e < F.e := Nat.mod_lt _ he
    have hsplit : s = F.e * (s / F.e) + s % F.e := (Nat.div_add_mod s F.e).symm
    have := h (s / F.e) hsi ⟨s % F.e, hts⟩
    simp only at this
    rw [show off + s = off + F.e * (s / F.e) + s % F.e by rw [Nat.add_assoc, ← hsplit], this, hkij, tflat_apply]
    have ho : Problem18EncodedTensorSort20261001.offset a b F.e k.val i.val j.val
        (⟨s % F.e, hts⟩ : Fin F.e).val = s := by rw [hoff, ← hkij]; exact hsplit.symm
    conv_rhs => rw [← ho]
    rw [Problem18EncodedTensorSort20261001.tensorCoordinates_getD]

end Tensor

/-! ## Products -/

def prodVal (fL fR : Nat → K) (n p t : Nat) : K :=
  ∑ k : Fin n, fL (t / p * n + k.val) * fR (k.val * p + t % p)

def ex (u : Bool) (q : Nat) : Nat := if u then q else 1

theorem raw_pow (u : Bool) (q : Nat) (x : K) : (if u then x ^ q else x) = x ^ ex u q := by
  cases u <;> simp [ex]

variable [DecidableEq K]

/-- The Gram scalar is entry 0 of `1_(1×n) * (Z^ex ∘ Z)`. -/
theorem gram_eq {n : Nat} (hn : 0 < n) (u : Bool) (q : Nat) (Z : Matrix (Fin n) (Fin n) K) :
    rawGram hn u q Z = prodVal (fun _ => 1) (fun i => flat2 Z i ^ ex u q * flat2 Z i) n n 0 := by
  unfold rawGram prodVal
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hz := flat2_apply Z k ⟨0, hn⟩
  simp only [Nat.add_zero] at hz
  simp only [Nat.zero_mod, Nat.add_zero, one_mul, hz]
  simp only [rawAdjoint]
  cases u <;> simp [ex, Matrix.transpose_apply]

/-- `undoFirst` as the row-major product `T_(ca×b) * M`, `M = X^ex * dx⁻¹`. -/
theorem undo_eq [Fintype K] {a b c : Nat} (hb : 0 < b) (u : Bool) (q : Nat) (T : RectTensor a b c K)
    (X : Matrix (Fin b) (Fin b) K)
    (hgram : rawAdjoint u q X * X = rawGram hb u q X • 1) (hd : rawGram hb u q X ≠ 0) :
    ∀ t < c * (a * b), tflat (Problem18TwoIntertwinerRecovery20261001.undoFirst T X) t =
      prodVal (tflat T) (fun i => flat2 X i ^ ex u q * (rawGram hb u q X)⁻¹) b b t := by
  intro t ht
  obtain ⟨k, i, j, rfl⟩ := decomp3 ht
  let _ : StarRing K := identityStar
  rw [tflat_apply, Mathproof.Problem18PairLargeSemantic20261004.undoFirst_entry u q T X _ hgram hd]
  unfold prodVal
  apply Finset.sum_congr rfl
  intro j' _
  have e1 : (k.val * (a * b) + i.val * b + j.val) / b * b + j'.val =
      k.val * (a * b) + i.val * b + j'.val := by
    rw [show k.val * (a * b) + i.val * b + j.val = (k.val * a + i.val) * b + j.val by ring,
      idx2_div j.isLt]; ring
  have e2 : j'.val * b + (k.val * (a * b) + i.val * b + j.val) % b = j'.val * b + j.val := by
    rw [show k.val * (a * b) + i.val * b + j.val = (k.val * a + i.val) * b + j.val by ring,
      idx2_mod j.isLt]
  rw [e1, e2, tflat_apply]
  dsimp only
  rw [flat2_apply, raw_pow]
  ring

/-- Scaling a family entrywise. -/
theorem scale_eq {m n : Nat} (G : Fin m → Matrix (Fin n) (Fin n) K) (d : K) (i : Nat) :
    flat3 (fun t => d • G t) i = flat3 G i * d := by
  unfold flat3
  split_ifs
  · simp [smul_eq_mul, mul_comm]
  · simp

/-! ## The outer image -/

/-- Address arithmetic of the Kronecker map, exactly as the machine evaluates it. -/
def rI (a b idx : Nat) : Nat := idx / (a * b)
def sI (a b idx : Nat) : Nat := idx - rI a b idx * (a * b)
def yI (a b idx : Nat) : Nat := sI a b idx / b * a + rI a b idx / b
def xI (a b idx : Nat) : Nat :=
  (sI a b idx - sI a b idx / b * b) * b + (rI a b idx - rI a b idx / b * b)

/-- `K2 = (Y ⊗ X)ᵀ`, row-major `ab × ab`. -/
def kflat (a b : Nat) (Y : Matrix (Fin a) (Fin a) K) (X : Matrix (Fin b) (Fin b) K)
    (idx : Nat) : K :=
  flat2 Y (yI a b idx) * flat2 X (xI a b idx)

theorem kflat_apply {a b : Nat} (Y : Matrix (Fin a) (Fin a) K) (X : Matrix (Fin b) (Fin b) K)
    (i' i : Fin a) (j' j : Fin b) :
    kflat a b Y X ((i'.val * b + j'.val) * (a * b) + (i.val * b + j.val)) = Y i i' * X j j' := by
  have hr : i'.val * b + j'.val < a * b := idx2_lt i'.isLt j'.isLt
  have hs : i.val * b + j.val < a * b := idx2_lt i.isLt j.isLt
  have h1 : rI a b ((i'.val * b + j'.val) * (a * b) + (i.val * b + j.val)) = i'.val * b + j'.val :=
    idx2_div hs
  have h2 : sI a b ((i'.val * b + j'.val) * (a * b) + (i.val * b + j.val)) = i.val * b + j.val := by
    unfold sI; rw [h1]; omega
  unfold kflat yI xI
  rw [h1, h2, idx2_div j.isLt, idx2_div j'.isLt,
    show i.val * b + j.val - i.val * b = j.val by omega,
    show i'.val * b + j'.val - i'.val * b = j'.val by omega, flat2_apply, flat2_apply]

theorem outer_eq {a b c : Nat} (A : RectTensor a b c K) (Y : Matrix (Fin a) (Fin a) K)
    (X : Matrix (Fin b) (Fin b) K) :
    ∀ t < c * (a * b), tflat (Problem18LargeRecoveryCriterion20261001.outerImage A Y X) t =
      prodVal (tflat A) (kflat a b Y X) (a * b) (a * b) t := by
  intro t ht
  obtain ⟨k, i, j, rfl⟩ := decomp3 ht
  rw [tflat_apply]
  have hs : i.val * b + j.val < a * b := idx2_lt i.isLt j.isLt
  have e1 : (k.val * (a * b) + i.val * b + j.val) / (a * b) = k.val := by
    rw [Nat.add_assoc]; exact idx2_div hs
  have e2 : (k.val * (a * b) + i.val * b + j.val) % (a * b) = i.val * b + j.val := by
    rw [Nat.add_assoc]; exact idx2_mod hs
  unfold prodVal
  rw [e1, e2]
  simp only [Problem18LargeRecoveryCriterion20261001.outerImage, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.kronecker_apply]
  rw [← (finProdFinEquiv (m := a) (n := b)).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  have hv : (finProdFinEquiv x).val = x.1.val * b + x.2.val := by
    simp [finProdFinEquiv]; ring
  rw [hv, show k.val * (a * b) + (x.1.val * b + x.2.val) =
    k.val * (a * b) + x.1.val * b + x.2.val by ring, tflat_apply, kflat_apply]
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply]

end Mathproof.Problem18PairLargeMidMath20261004
end

-- Module 1552/1686: Mathproof.Meta.Problem18PairLargeInterStore20261004
section
/-!
# PAIR-LARGE: reading the intertwiner witness back into the bank

After `inter_run`, the flag register decides `intertwiner S T = none`; on
success the decoded witness slots are copied to the bank as the row-major
matrix `flat2 X`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeInterStore20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004
open Mathproof.Problem18PairLargeMidMath20261004

noncomputable section

abbrev kflag : String := Problem18IMPIntertwinerScan20261001.flag

def nnE : Expr := .mul (.var iN) (.var iN)
def eqRowsE : Expr := .mul (.var iM) nnE
def rowLenE : Expr := .add (.add eqRowsE (.lit 1)) nnE
/-- `blockSize (m*(n*n)) (n*n)` over the stage registers. -/
def bsE : Expr := .add (.add (.lit 5) rowLenE) (.mul nnE rowLenE)
def nnWords : Expr := .mul (.var canonical.e) nnE

def storeX (oX : String) : Com := copyBlock canonical.mem bank (physE bsE) (.var oX) nnWords

theorem blockSize_eq (n m : Nat) :
    Problem18IMPIntertwinerScan20261001.blockSize (m * (n * n)) (n * n) =
      5 + (m * (n * n) + 1 + n * n) + n * n * (m * (n * n) + 1 + n * n) := by
  simp [Problem18IMPIntertwinerScan20261001.blockSize, Problem18ClaudeIMPPivot20261001.rowStart]

theorem noVar_of_reads (x : String) : ∀ e : Expr, x ∉ reads e → NoVar x e
  | .lit _, _ => trivial
  | .var y, h => fun hy => h (by simp [reads, hy])
  | .get _ i, h => noVar_of_reads x i (by simpa [reads] using h)
  | .bin _ e f, h => ⟨noVar_of_reads x e (fun h' => h (by simp [reads, h'])),
      noVar_of_reads x f (fun h' => h (by simp [reads, h']))⟩

theorem clean_of_reads (e : Expr) (h : ∀ x ∈ reads e, x ∉ wcRegs) : Clean e :=
  ⟨noVar_of_reads _ e (fun hx => h _ hx (by simp [wcRegs])),
   noVar_of_reads _ e (fun hx => h _ hx (by simp [wcRegs])),
   noVar_of_reads _ e (fun hx => h _ hx (by simp [wcRegs]))⟩

/-- Discharge `Mono` side conditions: conjunctions of `True` and positivity facts. -/
macro "mono_tac" : tactic => `(tactic| (repeat' apply And.intro) <;>
  first | trivial | omega | (apply Nat.one_le_iff_ne_zero.mpr; positivity))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem decoded_none_iff {N M : Nat} {τ : Env} :
    Problem18IMPKernelWitness20261001.decoded F N M τ = none ↔ τ.vars kflag ≠ 0 := by
  unfold Problem18IMPKernelWitness20261001.decoded
  split_ifs with h <;> simp [h]

theorem decoded_values {n m : Nat} {τ : Env} {X : Matrix (Fin n) (Fin n) K}
    (hdec : (Problem18IMPKernelWitness20261001.decoded F (m * (n * n)) (n * n) τ).map
      Problem18EliminationWords20260929.encoding.symm = some X) :
    τ.vars kflag = 0 ∧ ∀ i < n * n,
      val F canonical Problem18IMPIntertwinerScan20261001.q.WS τ
        (Problem18IMPIntertwinerScan20261001.blockSize (m * (n * n)) (n * n) + i) = flat2 X i := by
  unfold Problem18IMPKernelWitness20261001.decoded at hdec
  split_ifs at hdec with h
  · refine ⟨h, ?_⟩
    simp only [Option.map_some, Option.some.injEq] at hdec
    intro i hi
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hi
      · exact h0
    rw [← hdec]
    unfold flat2
    rw [dif_pos hi]
    simp only [Problem18EliminationWords20260929.encoding,
      Problem18EliminationRecord20260929.matrixEncoding, LinearEquiv.coe_symm_mk,
      Equiv.refl_symm, Equiv.refl_apply]
    congr 2
    simp only [finProdFinEquiv_apply_val]
    have h1 := Nat.div_add_mod i n
    have h2 : n * (i / n) = i / n * n := Nat.mul_comm _ _
    omega
  · simp at hdec

theorem storeX_run {W Sn bankLen n m ox : Nat} {τ : Env} (oX : String)
    (X : Matrix (Fin n) (Fin n) K)
    (hG : Glob F W Sn bankLen τ)
    (hS : Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W τ)
    (hws : τ.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1)
    (hdec : (Problem18IMPKernelWitness20261001.decoded F (m * (n * n)) (n * n) τ).map
      Problem18EliminationWords20260929.encoding.symm = some X)
    (hn : τ.vars iN = n) (hm : τ.vars iM = m) (hox : τ.vars oX = ox)
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (hcap : Problem18IMPIntertwinerScan20261001.blockSize (m * (n * n)) (n * n) + n * n ≤ Sn)
    (hoxL : ox + F.e * (n * n) ≤ bankLen) (hoX : oX ∉ wcRegs) :
    ∃ τ', Run W (storeX oX) τ τ' (20 * (F.e * (n * n)) + 13 + (physE bsE).size + 1 + nnWords.size) ∧
      Glob F W Sn bankLen τ' ∧ Vals F bank τ' ox (n * n) (flat2 X) ∧
      (∀ j, (j < ox ∨ ox + F.e * (n * n) ≤ j) →
        (τ'.arrs bank).getD j 0 = (τ.arrs bank).getD j 0) ∧
      (∀ x, x ∉ wcRegs → τ'.vars x = τ.vars x) ∧
      (∀ a, a ≠ bank → τ'.arrs a = τ.arrs a) ∧ τ'.inp = τ.inp ∧ τ'.out = τ.out := by
  have he := F.degree_pos
  obtain ⟨hflag, hvals⟩ := decoded_values F hdec
  set bs := Problem18IMPIntertwinerScan20261001.blockSize (m * (n * n)) (n * n) with hbs
  have hlen := hG.mem_len
  have hlenW : F.e + 1 + Sn * F.e < W := by rw [← hlen]; exact hG.mem_word
  have hnn1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hend : F.e + 1 + bs * F.e + F.e * (n * n) ≤ F.e + 1 + Sn * F.e := by
    have := Nat.mul_le_mul_right F.e hcap
    rw [Nat.add_mul] at this
    rw [Nat.mul_comm F.e (n * n)]; omega
  have he' : τ.vars canonical.e = F.e := hG.e_reg
  have hbsv : evalN τ bsE = bs := by
    simp only [bsE, rowLenE, eqRowsE, nnE, evalN, Bop.apply, hn, hm, hbs, blockSize_eq]
  have hmonoBs : Mono τ bsE := by
    simp only [bsE, rowLenE, eqRowsE, nnE, Mono, evalN, Bop.apply, hn, hm]
    mono_tac
  have hphys : (physE bsE).evalB W τ = some (F.e + 1 + bs * F.e) := by
    have hbs1 : 1 ≤ bs := by rw [hbs, blockSize_eq]; omega
    have h := evalB_mono (B := W) (σ := τ) (physE bsE)
      (by simp only [physE, Mono, evalN, Bop.apply, he']
          refine ⟨⟨trivial, trivial⟩, hmonoBs, trivial, by rw [hbsv]; exact hbs1, he⟩)
      (by simp only [physE, evalN, Bop.apply, he']; rw [hbsv]; omega)
    rw [h]; simp only [physE, evalN, Bop.apply, he']; rw [hbsv]
  have hwords : nnWords.evalB W τ = some (F.e * (n * n)) := by
    have h := evalB_mono (B := W) (σ := τ) nnWords
      (by simp only [nnWords, nnE, Mono, evalN, Bop.apply, he', hn]
          mono_tac)
      (by simp only [nnWords, nnE, evalN, Bop.apply, he', hn]; omega)
    rw [h]; simp only [nnWords, nnE, evalN, Bop.apply, he', hn]
  have hoW : ox < W := by have := hG.bank_word; omega
  have hmv : MemVals F τ (F.e + 1 + bs * F.e) (n * n) (flat2 X) := by
    intro i hi
    have := hvals i hi
    unfold val at this
    rw [hws, show F.e + 1 + (bs + i) * F.e = F.e + 1 + bs * F.e + F.e * i by ring] at this
    exact this
  have hcan : ∀ j < F.e * (n * n), (τ.arrs canonical.mem).getD (F.e + 1 + bs * F.e + j) 0 < F.p := by
    intro j hj
    have hi : j / F.e < n * n := by rw [Nat.div_lt_iff_lt_mul he]; rw [Nat.mul_comm] at hj; exact hj
    have hc := hS.canon (bs + j / F.e) (by omega) ⟨j % F.e, Nat.mod_lt _ he⟩
    simp only [slice, hws] at hc
    have hjd := Nat.div_add_mod j F.e
    rw [show F.e + 1 + (bs + j / F.e) * F.e + j % F.e = F.e + 1 + bs * F.e + j by
      rw [Nat.add_mul]; rw [Nat.mul_comm (j / F.e)] ; omega] at hc
    exact hc
  obtain ⟨τ', hr, hG', hV', hbf, hv, ha, hi, ho⟩ := store_run F hG
    (s := physE bsE) (d := .var oX) (n := nnWords) (sv := F.e + 1 + bs * F.e) (dv := ox)
    (nv := n * n) (v := flat2 X)
    (clean_of_reads _ (by decide))
    (clean_var oX hoX)
    (clean_of_reads _ (by decide))
    hphys (by rw [← hox]; exact evalB_var (by rw [hox]; exact hoW)) hwords hmv hcan hend hoxL
  exact ⟨τ', hr.mono (by simp only [Expr.size]; omega), hG', hV', hbf, hv, ha, hi, ho⟩

end

end Mathproof.Problem18PairLargeInterStore20261004
end

-- Module 1553/1686: Mathproof.Meta.Problem18PairLargeSetup20261004
section
/-!
# PAIR-LARGE: register setup and the initial sorts

All layout registers of the pair program are computed once from the header
dimension registers: the native slot count `Sn`, the free slot region, the
intertwiner input slots and fifteen bank regions of `cw = e*(S+1)^4` words
(`S = a+b+c`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeSetup20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004 Mathproof.Problem18PairLargeInterStore20261004

noncomputable section

/-! ## Layout numbers -/

def S1 (a b c : Nat) : Nat := a + b + c + 1
def snOf (a b c : Nat) : Nat := 2 * 10 ^ 20 * S1 a b c ^ 20
def freeOf (a b c : Nat) : Nat := 10 ^ 20 * S1 a b c ^ 20
def cwOf (e a b c : Nat) : Nat := e * S1 a b c ^ 4
def sbOf (a b c : Nat) : Nat := 5 + S1 a b c ^ 6
def tbOf (a b c : Nat) : Nat := 5 + S1 a b c ^ 6 + S1 a b c ^ 4
def bankLenOf (e a b c : Nat) : Nat := 16 * cwOf e a b c

/-! ## Registers -/

def rA : String := "P18.pair.A"
def rB : String := "P18.pair.B"
def rC : String := "P18.pair.C"
def o0 : String := "P18.pair.r0"
def o1 : String := "P18.pair.r1"
def o2 : String := "P18.pair.r2"
def o3 : String := "P18.pair.r3"
def o4 : String := "P18.pair.r4"
def o5 : String := "P18.pair.r5"
def o6 : String := "P18.pair.r6"
def o7 : String := "P18.pair.r7"
def o8 : String := "P18.pair.r8"
def o9 : String := "P18.pair.r9"
def o10 : String := "P18.pair.r10"
def o11 : String := "P18.pair.r11"
def o12 : String := "P18.pair.r12"
def o13 : String := "P18.pair.r13"
def o14 : String := "P18.pair.r14"

/-! ## Expressions over the header -/

def s1E : Expr := .add (.add (.add (.var "a") (.var "b")) (.var "c")) (.lit 1)

def powE (x : Expr) : Nat → Expr
  | 0 => .lit 1
  | k + 1 => .mul (powE x k) x

def cwE : Expr := .mul (.var canonical.e) (powE s1E 4)

def regionE (k : Nat) : Expr := if k = 0 then .lit 0 else .mul (.lit k) cwE

def setupList : List (String × Expr) :=
  [(memTail, .add (.lit 1) (.mul (.mul (.lit (2 * 10 ^ 20)) (powE s1E 20)) (.var canonical.e))),
   (rFree, .mul (.lit (10 ^ 20)) (powE s1E 20)),
   (rSb, .add (.lit 5) (powE s1E 6)),
   (rTb, .add (.add (.lit 5) (powE s1E 6)) (powE s1E 4)),
   (o0, regionE 0), (o1, regionE 1), (o2, regionE 2), (o3, regionE 3), (o4, regionE 4),
   (o5, regionE 5), (o6, regionE 6), (o7, regionE 7), (o8, regionE 8), (o9, regionE 9),
   (o10, regionE 10), (o11, regionE 11), (o12, regionE 12), (o13, regionE 13),
   (o14, regionE 14)]

def setupCom : Com := Mathproof.Problem18IMPAssignments20261002.program setupList

theorem setupList_names_nodup : (setupList.map Prod.fst).Nodup := by decide

theorem setupList_reads : ∀ p ∈ setupList, ∀ q ∈ setupList, p.1 ∉ reads q.2 := by decide

theorem setupList_independent :
    Mathproof.Problem18IMPAssignments20261002.Independent setupList :=
  fun p hp q hq => noVar_of_reads p.1 q.2 (setupList_reads p hp q hq)

theorem evalN_powE (σ : Env) (x : Expr) : ∀ k, evalN σ (powE x k) = evalN σ x ^ k
  | 0 => rfl
  | k + 1 => by simp only [powE, evalN, Bop.apply, evalN_powE σ x k, pow_succ]

theorem mono_powE (σ : Env) (x : Expr) (hx : Mono σ x) (h1 : 1 ≤ evalN σ x) :
    ∀ k, Mono σ (powE x k)
  | 0 => trivial
  | k + 1 => ⟨mono_powE σ x hx h1 k, hx, by rw [evalN_powE]; exact Nat.one_le_pow _ _ h1, h1⟩

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

section Values
variable {W a0 b0 c0 : Nat} {σ : Env} (ha : σ.vars "a" = a0) (hb : σ.vars "b" = b0)
  (hc : σ.vars "c" = c0) (he : σ.vars canonical.e = F.e)
  (hW : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) + 1 < W)
include ha hb hc he

theorem evalN_s1 : evalN σ s1E = S1 a0 b0 c0 := by
  simp only [s1E, evalN, Bop.apply, ha, hb, hc, S1]

theorem evalN_pow (k : Nat) : evalN σ (powE s1E k) = S1 a0 b0 c0 ^ k := by
  rw [evalN_powE, evalN_s1 F ha hb hc he]

theorem evalN_cw : evalN σ cwE = cwOf F.e a0 b0 c0 := by
  simp only [cwE, evalN, Bop.apply, he, evalN_pow F ha hb hc he, cwOf]

theorem evalN_region (k : Nat) : evalN σ (regionE k) = k * cwOf F.e a0 b0 c0 := by
  unfold regionE
  split_ifs with h
  · subst h; simp [evalN]
  · simp only [evalN, Bop.apply, evalN_cw F ha hb hc he]

theorem mono_s1 : Mono σ s1E := ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

include hW

theorem S1_facts : 1 ≤ S1 a0 b0 c0 ∧ ∀ k ≤ 20, S1 a0 b0 c0 ^ k < W := by
  have hS1 : 1 ≤ S1 a0 b0 c0 := by simp [S1]
  refine ⟨hS1, fun k hk => ?_⟩
  have h1 := Nat.pow_le_pow_right hS1 hk
  have h2 : 1 ≤ 2 * 10 ^ 20 * (F.e + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem pow_eval (k : Nat) (hk : k ≤ 20) :
    (powE s1E k).evalB W σ = some (evalN σ (powE s1E k)) := by
  obtain ⟨hS1, hlt⟩ := S1_facts F ha hb hc he hW
  apply evalB_mono
  · exact mono_powE σ s1E (mono_s1 F ha hb hc he) (by rw [evalN_s1 F ha hb hc he]; exact hS1) k
  · rw [evalN_pow F ha hb hc he]; exact hlt k hk

theorem cw_le : 14 * cwOf F.e a0 b0 c0 + 1 < W := by
  obtain ⟨hS1, hlt⟩ := S1_facts F ha hb hc he hW
  have h1 := Nat.pow_le_pow_right hS1 (show 4 ≤ 20 by norm_num)
  have h2 : F.e * S1 a0 b0 c0 ^ 4 ≤ (F.e + 1) * S1 a0 b0 c0 ^ 20 :=
    Nat.mul_le_mul (by omega) h1
  unfold cwOf
  have hX : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) = 2 * 10 ^ 20 * (S1 a0 b0 c0 ^ 20 * (F.e + 1)) := by ring
  have h2' : F.e * S1 a0 b0 c0 ^ 4 ≤ S1 a0 b0 c0 ^ 20 * (F.e + 1) := by
    rw [Nat.mul_comm (S1 a0 b0 c0 ^ 20)]; exact h2
  rw [hX] at hW
  omega

theorem region_eval (k : Nat) (hk : k ≤ 14) :
    (regionE k).evalB W σ = some (evalN σ (regionE k)) := by
  obtain ⟨hS1, hlt⟩ := S1_facts F ha hb hc he hW
  have hcw := cw_le F ha hb hc he hW
  have he1 := F.degree_pos
  apply evalB_mono
  · unfold regionE
    split_ifs with h
    · trivial
    · refine ⟨trivial, ⟨trivial, mono_powE σ s1E (mono_s1 F ha hb hc he)
        (by rw [evalN_s1 F ha hb hc he]; exact hS1) 4, by simp only [evalN, he]; exact he1,
        by rw [evalN_pow F ha hb hc he]; exact Nat.one_le_pow _ _ hS1⟩, by simp [evalN]; omega, ?_⟩
      rw [evalN_cw F ha hb hc he]
      unfold cwOf; exact Nat.mul_pos he1 (Nat.one_le_pow _ _ hS1)
  · rw [evalN_region F ha hb hc he]
    have : k * cwOf F.e a0 b0 c0 ≤ 14 * cwOf F.e a0 b0 c0 := Nat.mul_le_mul_right _ hk
    omega

end Values

/-- The value function of the setup assignments. -/
theorem setup_run {W a0 b0 c0 : Nat} (σ : Env) (ha : σ.vars "a" = a0) (hb : σ.vars "b" = b0)
    (hc : σ.vars "c" = c0) (he : σ.vars canonical.e = F.e)
    (hW : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) + 1 < W) :
    let τ := Mathproof.Problem18IMPAssignments20261002.applyValues setupList (evalN σ) σ
    Run W setupCom σ τ (Mathproof.Problem18IMPAssignments20261002.cost setupList) ∧
      τ.vars memTail = 1 + snOf a0 b0 c0 * F.e ∧
      τ.vars rFree = freeOf a0 b0 c0 ∧ τ.vars rSb = sbOf a0 b0 c0 ∧ τ.vars rTb = tbOf a0 b0 c0 ∧
      (∀ k ≤ 14, ∀ x, (x, regionE k) ∈ setupList → τ.vars x = k * cwOf F.e a0 b0 c0) ∧
      (∀ x, x ∉ setupList.map Prod.fst → τ.vars x = σ.vars x) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  intro τ
  obtain ⟨hS1, hlt⟩ := S1_facts F ha hb hc he hW
  have he1 := F.degree_pos
  have hpw := pow_eval F ha hb hc he hW
  have hrg := region_eval F ha hb hc he hW
  have hp20 := hlt 20 (le_refl _)
  have hmt : (Expr.add (.lit 1) (.mul (.mul (.lit (2 * 10 ^ 20)) (powE s1E 20))
      (.var canonical.e))).evalB W σ =
      some (evalN σ (.add (.lit 1) (.mul (.mul (.lit (2 * 10 ^ 20)) (powE s1E 20))
        (.var canonical.e)))) := by
    apply evalB_mono
    · refine ⟨trivial, ⟨trivial, mono_powE σ s1E (mono_s1 F ha hb hc he)
        (by rw [evalN_s1 F ha hb hc he]; exact hS1) 20, by simp [evalN],
        by rw [evalN_pow F ha hb hc he]; exact Nat.one_le_pow _ _ hS1⟩, trivial, ?_, ?_⟩
      · simp only [evalN, Bop.apply, evalN_pow F ha hb hc he]
        exact Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ hS1)
      · simp only [evalN, he]; exact he1
    · simp only [evalN, Bop.apply, evalN_pow F ha hb hc he, he]
      have : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * F.e ≤ 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  have hfr : (Expr.mul (.lit (10 ^ 20)) (powE s1E 20)).evalB W σ =
      some (evalN σ (Expr.mul (.lit (10 ^ 20)) (powE s1E 20))) := by
    apply evalB_mono
    · exact ⟨trivial, mono_powE σ s1E (mono_s1 F ha hb hc he)
        (by rw [evalN_s1 F ha hb hc he]; exact hS1) 20, by simp [evalN],
        by rw [evalN_pow F ha hb hc he]; exact Nat.one_le_pow _ _ hS1⟩
    · simp only [evalN, Bop.apply, evalN_pow F ha hb hc he]
      have : 10 ^ 20 * S1 a0 b0 c0 ^ 20 ≤ 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) := by
        have h1 : 10 ^ 20 * S1 a0 b0 c0 ^ 20 ≤ 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 := by omega
        exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
  have hsb : (Expr.add (.lit 5) (powE s1E 6)).evalB W σ =
      some (evalN σ (Expr.add (.lit 5) (powE s1E 6))) := by
    apply evalB_mono
    · exact ⟨trivial, mono_powE σ s1E (mono_s1 F ha hb hc he)
        (by rw [evalN_s1 F ha hb hc he]; exact hS1) 6⟩
    · simp only [evalN, Bop.apply, evalN_pow F ha hb hc he]
      have h6 := Nat.pow_le_pow_right hS1 (show 6 ≤ 20 by norm_num)
      have hA : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 ≤ 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hp20 : 1 ≤ S1 a0 b0 c0 ^ 20 := Nat.one_le_pow _ _ hS1
      omega
  have htb : (Expr.add (.add (.lit 5) (powE s1E 6)) (powE s1E 4)).evalB W σ =
      some (evalN σ (Expr.add (.add (.lit 5) (powE s1E 6)) (powE s1E 4))) := by
    apply evalB_mono
    · exact ⟨⟨trivial, mono_powE σ s1E (mono_s1 F ha hb hc he)
        (by rw [evalN_s1 F ha hb hc he]; exact hS1) 6⟩, mono_powE σ s1E (mono_s1 F ha hb hc he)
        (by rw [evalN_s1 F ha hb hc he]; exact hS1) 4⟩
    · simp only [evalN, Bop.apply, evalN_pow F ha hb hc he]
      have h6 := Nat.pow_le_pow_right hS1 (show 6 ≤ 20 by norm_num)
      have h4 := Nat.pow_le_pow_right hS1 (show 4 ≤ 20 by norm_num)
      have hA : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 ≤ 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hp20 : 1 ≤ S1 a0 b0 c0 ^ 20 := Nat.one_le_pow _ _ hS1
      omega
  have heval : ∀ p ∈ setupList, p.2.evalB W σ = some (evalN σ p.2) := by
    intro p hp
    simp only [setupList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmt
    · exact hfr
    · exact hsb
    · exact htb
    all_goals (dsimp only; apply hrg; norm_num)
  have hrun := Mathproof.Problem18IMPAssignments20261002.run_assignments setupList (evalN σ) σ
    heval setupList_independent
  have get : ∀ x e, (x, e) ∈ setupList → τ.vars x = evalN σ e := fun x e hm =>
    Mathproof.Problem18P36LargeFirstPrep20261004.applyValues_get setupList (evalN σ) σ x e hm
      setupList_names_nodup
  refine ⟨hrun, ?_, ?_, ?_, ?_, ?_,
    fun x hx => Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx,
    Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _⟩
  · rw [get _ _ (List.mem_cons_self)]
    simp only [evalN, Bop.apply, evalN_pow F ha hb hc he, he, snOf]; try ring
  · rw [get _ _ (List.mem_cons_of_mem _ (List.mem_cons_self))]
    simp only [evalN, Bop.apply, evalN_pow F ha hb hc he, freeOf]
  · rw [get _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))]
    simp only [evalN, Bop.apply, evalN_pow F ha hb hc he, sbOf]
  · rw [get _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self))))]
    simp only [evalN, Bop.apply, evalN_pow F ha hb hc he, tbOf]
  · intro k _ x hx
    rw [get _ _ hx, evalN_region F ha hb hc he]

end

end Mathproof.Problem18PairLargeSetup20261004
end

-- Module 1554/1686: Mathproof.Meta.Problem18PairLargeSort20261004
section
/-!
# PAIR-LARGE: the initial sorts

The raw source and target coordinate words are copied from the external
gather array to bank regions 0 and 1; each is re-gathered by P36's certified
sorted gather and the sorted coordinate words are stored to bank regions 2
and 3.  The sorted dimensions are saved in `rA rB rC`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeSort20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004 Mathproof.Problem18PairLargeInterStore20261004
open Mathproof.Problem18PairLargeSetup20261004
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36RoutedAssembly20261003

noncomputable section

def hdrWords : Expr := tensorWords "a" "b" "c"

def storeSorted (oOut : String) : Com :=
  copyBlock canonical.mem bank sortedBase (.var oOut) (tensorWords rA rB rC)

def sortStage : Com :=
  .seq (copyBlock gmem bank (.lit 0) (.var o0) hdrWords) <|
  .seq (copyBlock gmem bank hdrWords (.var o1) hdrWords) <|
  .seq (gatherStage o0 "a" "b" "c") <|
  .seq (.assign rA (.var dimA)) <|
  .seq (.assign rB (.var dimB)) <|
  .seq (.assign rC (.var dimC)) <|
  .seq (storeSorted o2) <|
  .seq (gatherStage o1 "a" "b" "c") <|
    storeSorted o3

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem sortedBase_eval {W a0 b0 c0 : Nat} {σ : Env}
    (ha : σ.vars "a" = a0) (hb : σ.vars "b" = b0) (hc : σ.vars "c" = c0)
    (he : σ.vars canonical.e = F.e) (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0)
    (hW : physN F.e (sortedN a0 b0 c0) < W) :
    sortedBase.evalB W σ = some (physN F.e (sortedN a0 b0 c0)) := by
  have hpos : Mathproof.Problem18P36PosEval20261004.Pos σ sortedBase := by
    simp [Mathproof.Problem18P36PosEval20261004.Pos, sortedBase, physicalSlot, sortedSlot,
      algebraPrefix, candidateEnd, capFlat, capGen, dimSum, ha, hb, hc, he]
    have := F.degree_pos
    omega
  have hnom : Mathproof.Problem18P36PosEval20261004.nom σ sortedBase =
      physN F.e (sortedN a0 b0 c0) := by
    simp only [Mathproof.Problem18P36PosEval20261004.nom, sortedBase, physicalSlot, sortedSlot,
      algebraPrefix, candidateEnd, capFlat, capGen, dimSum, ha, hb, hc, he, physN, sortedN,
      prefixN, candEndN, capFlatN, capGenN, dimSumN, Expr.add, Expr.mul]
    try ring
  rw [← hnom]
  apply Mathproof.Problem18P36PosEval20261004.evalB_pos _ _ hpos
  rw [hnom]; exact hW

theorem getD_append_left' (l l' : List Nat) (j : Nat) (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l l' : List Nat) (j : Nat) :
    (l ++ l').getD (l.length + j) 0 = l'.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  congr 2; omega

theorem glob_of_copy {W Sn bankLen : Nat} {σ τ : Env} (hG : Glob F W Sn bankLen σ)
    (hv : ∀ x, x ∉ wcRegs → τ.vars x = σ.vars x)
    (hm : τ.arrs canonical.mem = σ.arrs canonical.mem)
    (hl : ∀ arr, (τ.arrs arr).length = (σ.arrs arr).length) : Glob F W Sn bankLen τ :=
  Glob.transfer F hG (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide))
    (fun i => by rw [hm]) hl

theorem gstore_of {W gLen : Nat} {σ τ : Env} (h : GStore F W gLen σ)
    (hg : τ.arrs gmem = σ.arrs gmem) : GStore F W gLen τ :=
  ⟨by rw [hg]; exact h.len, h.word, fun x hx => by rw [hg]; exact h.vals x hx⟩

def sortCost (Sn a b c : Nat) : Nat :=
  2 * (20 * (a * b * c * F.e) + 13 + 1 + 2 * hdrWords.size) + 2 * gatherCost F Sn a b c + 6 +
    2 * (20 * (a * b * c * F.e) + 13 + sortedBase.size + 1 + (tensorWords rA rB rC).size)

theorem sortStage_run {W Sn bankLen gLen a0 b0 c0 cw : Nat} {u : Bool} {q : Nat} {σ : Env}
    (A T : RectTensor a0 b0 c0 K)
    (hG : Glob F W Sn bankLen σ) (htail : σ.vars memTail = 1 + Sn * F.e)
    (hGS : GStore F W gLen σ)
    (hgm : ∀ j < 2 * (a0 * b0 * c0 * F.e), (σ.arrs gmem).getD j 0 =
      (tensorCoordinates F A ++ tensorCoordinates F T).getD j 0)
    (hgl : 2 * (a0 * b0 * c0 * F.e) ≤ gLen)
    (ha : σ.vars "a" = a0) (hb : σ.vars "b" = b0) (hc : σ.vars "c" = c0)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0)
    (h0 : σ.vars o0 = 0) (h1 : σ.vars o1 = cw) (h2 : σ.vars o2 = 2 * cw) (h3 : σ.vars o3 = 3 * cw)
    (hcw : a0 * b0 * c0 * F.e ≤ cw) (hbank : 4 * cw ≤ bankLen)
    (hu : σ.vars "u" = u.toNat) (hq : σ.vars "q" = q) (hqW : q < W)
    (hfit : layoutEndN a0 b0 c0 ≤ Sn) (hSnW : Sn < W) :
    ∃ τ, Run W sortStage σ τ (sortCost F Sn a0 b0 c0) ∧
      Glob F W Sn bankLen τ ∧ GStore F W gLen τ ∧
      TensorAt F bank τ (2 * cw) (tensorEquiv (sortOrder a0 b0 c0) A) ∧
      TensorAt F bank τ (3 * cw) (tensorEquiv (sortOrder a0 b0 c0) T) ∧
      τ.vars rA = (shape (sortOrder a0 b0 c0) a0 b0 c0).1 ∧
      τ.vars rB = (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1 ∧
      τ.vars rC = (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2 ∧
      τ.vars "a" = a0 ∧ τ.vars "b" = b0 ∧ τ.vars "c" = c0 ∧
      (∀ x, x ∉ scalarWrites sortStage → τ.vars x = σ.vars x) ∧
      (∀ j, 4 * cw ≤ j → (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hpW : F.p < W := by
    have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have := hG.arith; omega
  have hB2 : 1 < W := by have := hG.mem_word; have := hG.mem_len; omega
  have hgW := hGS.word
  have hbW := hG.bank_word
  set N := a0 * b0 * c0 * F.e with hN
  have hlenA : (tensorCoordinates F A).length = N := by
    rw [Problem18TensorGatherRefinement20261002.tensorCoordinates_length]
  have hNW : N < W := by omega
  have he0 : σ.vars canonical.e = F.e := hG.e_reg
  have hev : ∀ (ρ : Env), ρ.vars "a" = a0 → ρ.vars "b" = b0 → ρ.vars "c" = c0 →
      ρ.vars canonical.e = F.e → hdrWords.evalB W ρ = some N :=
    fun ρ h1 h2 h3 h4 => tensorWords_eval F h1 h2 h3 h4 ha0 hb0 hc0 hNW
  -- (1) raw source to bank region 0
  obtain ⟨σ1, hr1, hv1, ha1, hl1, hd1, hi1, ho1⟩ := copyBlock_run (B := W) gmem bank
    (Ne.symm bank_ne_gmem) σ (s := .lit 0) (d := .var o0) (n := hdrWords) (sv := 0) (dv := 0)
    (nv := N) ⟨trivial, trivial, trivial⟩ (clean_var o0 (by decide))
    (clean_of_reads _ (by decide)) (evalB_lit (by omega))
    (by rw [← h0]; exact evalB_var (by rw [h0]; omega)) (hev σ ha hb hc he0)
    (by rw [hGS.len]; omega) (by rw [hG.bank_len]; omega) (by rw [hGS.len]; exact hgW)
    (by rw [hG.bank_len]; exact hbW)
    (fun j hj => lt_trans (hGS.vals _ (by omega)) hpW) hB2
  have kv1 : ∀ x, x ∉ wcRegs → σ1.vars x = σ.vars x := hv1
  have hG1 : Glob F W Sn bankLen σ1 := glob_of_copy F hG hv1 (ha1 _ (Ne.symm bank_ne_mem))
    (fun arr => by by_cases h : arr = bank
                   · subst h; exact hl1
                   · rw [ha1 arr h])
  have hGS1 : GStore F W gLen σ1 := gstore_of F hGS (ha1 _ (Ne.symm bank_ne_gmem))
  have hTA1 : TensorAt F bank σ1 0 A := by
    intro j hj
    rw [Nat.zero_add, hd1, if_pos ⟨Nat.zero_le _, by omega⟩, Nat.zero_add, Nat.sub_zero,
      hgm j (by omega), getD_append_left' _ _ _ (by omega)]
  -- (2) raw target to bank region 1
  obtain ⟨σ2, hr2, hv2, ha2, hl2, hd2, hi2, ho2⟩ := copyBlock_run (B := W) gmem bank
    (Ne.symm bank_ne_gmem) σ1 (s := hdrWords) (d := .var o1) (n := hdrWords) (sv := N) (dv := cw)
    (nv := N) (clean_of_reads _ (by decide)) (clean_var o1 (by decide))
    (clean_of_reads _ (by decide))
    (hev σ1 ((kv1 _ (by decide)).trans ha) ((kv1 _ (by decide)).trans hb)
      ((kv1 _ (by decide)).trans hc) ((kv1 _ (by decide)).trans he0))
    (by rw [← h1, ← kv1 o1 (by decide)]; exact evalB_var (by rw [kv1 o1 (by decide), h1]; omega))
    (hev σ1 ((kv1 _ (by decide)).trans ha) ((kv1 _ (by decide)).trans hb)
      ((kv1 _ (by decide)).trans hc) ((kv1 _ (by decide)).trans he0))
    (by rw [ha1 _ (Ne.symm bank_ne_gmem), hGS.len]; omega) (by rw [hl1, hG.bank_len]; omega)
    (by rw [ha1 _ (Ne.symm bank_ne_gmem), hGS.len]; exact hgW)
    (by rw [hl1, hG.bank_len]; exact hbW)
    (fun j hj => by rw [ha1 _ (Ne.symm bank_ne_gmem)]; exact lt_trans (hGS.vals _ (by omega)) hpW) hB2
  have kv2 : ∀ x, x ∉ wcRegs → σ2.vars x = σ.vars x := fun x hx => (hv2 x hx).trans (kv1 x hx)
  have hG2 : Glob F W Sn bankLen σ2 := glob_of_copy F hG1 hv2 (ha2 _ (Ne.symm bank_ne_mem))
    (fun arr => by by_cases h : arr = bank
                   · subst h; exact hl2
                   · rw [ha2 arr h])
  have hGS2 : GStore F W gLen σ2 := gstore_of F hGS1 (ha2 _ (Ne.symm bank_ne_gmem))
  have hTA2 : TensorAt F bank σ2 0 A := by
    intro j hj; rw [Nat.zero_add, hd2, if_neg (by omega)]; have := hTA1 j hj; rwa [Nat.zero_add] at this
  have hTT2 : TensorAt F bank σ2 cw T := by
    intro j hj
    have hlenT : (tensorCoordinates F T).length = N := by
      rw [Problem18TensorGatherRefinement20261002.tensorCoordinates_length]
    rw [hd2, if_pos ⟨by omega, by omega⟩, ha1 _ (Ne.symm bank_ne_gmem),
      show N + (cw + j - cw) = N + j by omega, hgm _ (by omega), ← hlenA, getD_append_right']
  -- (3) sort the source
  have hhd : σ2.vars "a" = a0 ∧ σ2.vars "b" = b0 ∧ σ2.vars "c" = c0 :=
    ⟨(kv2 _ (by decide)).trans ha, (kv2 _ (by decide)).trans hb, (kv2 _ (by decide)).trans hc⟩
  obtain ⟨σ3, hr3, hPG3, hG3, hGS3, hb3, hk3, ha3, hb3', hc3', hi3, ho3⟩ := gatherStage_run F
    o0 "a" "b" "c" hG2 ((kv2 _ (by decide)).trans htail) hGS2 A hTA2 (by omega)
    ((kv2 _ (by decide)).trans h0) hhd.1 hhd.2.1 hhd.2.2 (by omega) ha0 hb0 hc0
    ((kv2 _ (by decide)).trans hu) ((kv2 _ (by decide)).trans hq) hqW hfit hSnW
    (by decide) (by decide) (by decide) (by decide)
  have k3 : ∀ v, v ∉ wcRegs → v ∉ ["a", "b", "c", gtotal] →
      v ∉ scalarWrites sortedTensorProgram → σ3.vars v = σ.vars v :=
    fun v h1 h2 h3 => (hk3 v h1 h2 h3).trans (kv2 v h1)
  have hprod := Mathproof.Problem18P36LargeSourceRun20261004.shape_prod (sortOrder a0 b0 c0) a0 b0 c0
  have hsum := Mathproof.Problem18P36LargeSourceRun20261004.shape_sum (sortOrder a0 b0 c0) a0 b0 c0
  have hpos := Mathproof.Problem18P36LargeSourceRun20261004.shape_pos (sortOrder a0 b0 c0) ha0 hb0 hc0
  set s := shape (sortOrder a0 b0 c0) a0 b0 c0 with hs
  -- (4) save the sorted dims
  have sv : ∀ (ρ : Env) (x y : String) (v : Nat), y ≠ x → (ρ.setVar x v).vars y = ρ.vars y :=
    fun ρ x y v h => by simp [Env.setVar, h]
  have ss : ∀ (ρ : Env) (x : String) (v : Nat), (ρ.setVar x v).vars x = v :=
    fun ρ x v => by simp [Env.setVar]
  have hNs : s.1 * s.2.1 * s.2.2 * F.e = N := by rw [hN, ← hprod]
  have hs1W : s.1 < W := by
    have : s.1 ≤ s.1 * s.2.1 * s.2.2 * F.e := by
      have h1 := Nat.le_mul_of_pos_right s.1 hpos.2.1
      have h2 := Nat.le_mul_of_pos_right (s.1 * s.2.1) hpos.2.2
      have h3 := Nat.le_mul_of_pos_right (s.1 * s.2.1 * s.2.2) he
      omega
    omega
  have hs2W : s.2.1 < W := by
    have : s.2.1 ≤ s.1 * s.2.1 * s.2.2 * F.e := by
      have h1 := Nat.le_mul_of_pos_left s.2.1 hpos.1
      have h2 := Nat.le_mul_of_pos_right (s.1 * s.2.1) hpos.2.2
      have h3 := Nat.le_mul_of_pos_right (s.1 * s.2.1 * s.2.2) he
      omega
    omega
  have hs3W : s.2.2 < W := by
    have : s.2.2 ≤ s.1 * s.2.1 * s.2.2 * F.e := by
      have h1 := Nat.le_mul_of_pos_left s.2.2 (Nat.mul_pos hpos.1 hpos.2.1)
      have h3 := Nat.le_mul_of_pos_right (s.1 * s.2.1 * s.2.2) he
      omega
    omega
  let σ4 := σ3.setVar rA s.1
  let σ5 := σ4.setVar rB s.2.1
  let σ6 := σ5.setVar rC s.2.2
  have r4 : Run W (.assign rA (.var dimA)) σ3 σ4 2 := by
    have := Run.assign (x := rA) (σ := σ3) (B := W)
      (evalB_var (σ := σ3) (x := dimA) (by rw [hPG3.dims.1]; exact hs1W))
    simpa [hPG3.dims.1, Expr.size] using this
  have r5 : Run W (.assign rB (.var dimB)) σ4 σ5 2 := by
    have hd : σ4.vars dimB = s.2.1 := by rw [sv _ _ _ _ (by decide)]; exact hPG3.dims.2.1
    have := Run.assign (x := rB) (σ := σ4) (B := W)
      (evalB_var (σ := σ4) (x := dimB) (by rw [hd]; exact hs2W))
    simpa [hd, Expr.size] using this
  have r6 : Run W (.assign rC (.var dimC)) σ5 σ6 2 := by
    have hd : σ5.vars dimC = s.2.2 := by
      rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide)]; exact hPG3.dims.2.2
    have := Run.assign (x := rC) (σ := σ5) (B := W)
      (evalB_var (σ := σ5) (x := dimC) (by rw [hd]; exact hs3W))
    simpa [hd, Expr.size] using this
  have k6 : ∀ v, v ≠ rA → v ≠ rB → v ≠ rC → σ6.vars v = σ3.vars v := by
    intro v h1 h2 h3; rw [sv _ _ _ _ h3, sv _ _ _ _ h2, sv _ _ _ _ h1]
  have hA6 : σ6.vars rA = s.1 := by rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss]
  have hB6 : σ6.vars rB = s.2.1 := by rw [sv _ _ _ _ (by decide), ss]
  have hC6 : σ6.vars rC = s.2.2 := ss _ _ _
  have harr6 : σ6.arrs = σ3.arrs := rfl
  -- (5) store the sorted source
  have hlen3 := hG3.mem_len
  have hlenW : F.e + 1 + Sn * F.e < W := by rw [← hlen3]; exact hG3.mem_word
  have hsEnd : sortedN a0 b0 c0 + a0 * b0 * c0 ≤ Sn := by
    have h1 : sortedN a0 b0 c0 + a0 * b0 * c0 ≤ layoutEndN a0 b0 c0 := by
      simp only [layoutEndN, firstAlgScratchN, firstOutputN, firstRightN, firstScratchN,
        firstFamilyN, firstOneN, firstProductWorkN, firstPowerN, firstGramN, transposedN,
        poweredN, tensorN]
      omega
    omega
  have hphysEnd : physN F.e (sortedN a0 b0 c0) + N ≤ F.e + 1 + Sn * F.e := by
    have := Nat.mul_le_mul_right F.e hsEnd
    rw [Nat.add_mul] at this
    unfold physN; rw [hN]; omega
  have hsortN : sortedN s.1 s.2.1 s.2.2 = sortedN a0 b0 c0 :=
    Mathproof.Problem18P36LargePrefix20261004.sortedN_shape (sortOrder a0 b0 c0) a0 b0 c0
  have e6 : σ6.vars canonical.e = F.e := by rw [k6 _ (by decide) (by decide) (by decide)]; exact hG3.e_reg
  have hw6 : (tensorWords rA rB rC).evalB W σ6 = some N := by
    rw [← hNs]; exact tensorWords_eval F hA6 hB6 hC6 e6 hpos.1 hpos.2.1 hpos.2.2 (by rw [hNs]; exact hNW)
  have ho2_6 : σ6.vars o2 = 2 * cw := by
    rw [k6 _ (by decide) (by decide) (by decide), k3 _ (by decide) (by decide) (by decide)]; exact h2
  have hsb6 : sortedBase.evalB W σ6 = some (physN F.e (sortedN a0 b0 c0)) :=
    sortedBase_eval F (by rw [k6 _ (by decide) (by decide) (by decide)]; exact ha3)
      (by rw [k6 _ (by decide) (by decide) (by decide)]; exact hb3')
      (by rw [k6 _ (by decide) (by decide) (by decide)]; exact hc3') e6 ha0 hb0 hc0 (by omega)
  obtain ⟨σ7, hr7, hv7, ha7, hl7, hd7, hi7, ho7⟩ := copyBlock_run (B := W) canonical.mem bank
    (Ne.symm bank_ne_mem) σ6 (s := sortedBase) (d := .var o2) (n := tensorWords rA rB rC)
    (sv := physN F.e (sortedN a0 b0 c0)) (dv := 2 * cw) (nv := N)
    (clean_of_reads _ (by decide)) (clean_var o2 (by decide)) (clean_of_reads _ (by decide))
    hsb6 (by rw [← ho2_6]; exact evalB_var (by rw [ho2_6]; omega)) hw6
    (by rw [harr6, hlen3]; exact hphysEnd) (by rw [harr6, hG3.bank_len]; omega)
    (by rw [harr6]; exact hG3.mem_word) (by rw [harr6, hG3.bank_len]; exact hbW)
    (fun j hj => lt_trans (hPG3.valid.coefficients _ (by rw [hlen3]; omega)) hpW) hB2
  have hG7 : Glob F W Sn bankLen σ7 := glob_of_copy F
    (Glob.transfer F hG3 (k6 _ (by decide) (by decide) (by decide))
      (k6 _ (by decide) (by decide) (by decide)) (k6 _ (by decide) (by decide) (by decide))
      (fun _ => rfl) (fun _ => rfl)) hv7 (ha7 _ (Ne.symm bank_ne_mem))
    (fun arr => by by_cases h : arr = bank
                   · subst h; exact hl7
                   · rw [ha7 arr h])
  have hTAs7 : TensorAt F bank σ7 (2 * cw) (tensorEquiv (sortOrder a0 b0 c0) A) := by
    intro j hj
    have hj' : j < N := by rw [← hNs]; exact hj
    rw [hd7, if_pos ⟨by omega, by omega⟩, show 2 * cw + j - 2 * cw = j by omega,
      harr6]
    have := hPG3.sorted j hj
    rw [hsortN] at this
    exact this
  have hTT7 : TensorAt F bank σ7 cw T := by
    intro j hj
    rw [hd7, if_neg (by omega), harr6, hb3]; exact hTT2 j hj
  -- (6) sort the target
  have kv7 : ∀ v, v ∉ wcRegs → σ7.vars v = σ6.vars v := hv7
  have k37 : ∀ v, v ∉ wcRegs → v ∉ ["a", "b", "c", gtotal] →
      v ∉ scalarWrites sortedTensorProgram → v ≠ rA → v ≠ rB → v ≠ rC → σ7.vars v = σ.vars v :=
    fun v h1 h2 h3 h4 h5 h6 => (kv7 v h1).trans ((k6 v h4 h5 h6).trans (k3 v h1 h2 h3))
  have hhd7 : σ7.vars "a" = a0 ∧ σ7.vars "b" = b0 ∧ σ7.vars "c" = c0 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [kv7 _ (by decide), k6 _ (by decide) (by decide) (by decide)]
    · exact ha3
    · exact hb3'
    · exact hc3'
  have hGS7 : GStore F W gLen σ7 := gstore_of F hGS3 (by rw [ha7 _ (Ne.symm bank_ne_gmem)]; rfl)
  obtain ⟨σ8, hr8, hPG8, hG8, hGS8, hb8, hk8, ha8, hb8', hc8', hi8, ho8⟩ := gatherStage_run F
    o1 "a" "b" "c" hG7 (k37 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) |>.trans htail) hGS7 T hTT7 (by omega)
    (k37 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h1)
    hhd7.1 hhd7.2.1 hhd7.2.2 (by omega) ha0 hb0 hc0
    (k37 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hu)
    (k37 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hq)
    hqW hfit hSnW (by decide) (by decide) (by decide) (by decide)
  have k8 : ∀ v, v ∉ wcRegs → v ∉ ["a", "b", "c", gtotal] →
      v ∉ scalarWrites sortedTensorProgram → σ8.vars v = σ7.vars v := hk8
  have hA8 : σ8.vars rA = s.1 := by
    rw [k8 _ (by decide) (by decide) (by decide), kv7 _ (by decide)]; exact hA6
  have hB8 : σ8.vars rB = s.2.1 := by
    rw [k8 _ (by decide) (by decide) (by decide), kv7 _ (by decide)]; exact hB6
  have hC8 : σ8.vars rC = s.2.2 := by
    rw [k8 _ (by decide) (by decide) (by decide), kv7 _ (by decide)]; exact hC6
  have e8 : σ8.vars canonical.e = F.e := hG8.e_reg
  have hw8 : (tensorWords rA rB rC).evalB W σ8 = some N := by
    rw [← hNs]; exact tensorWords_eval F hA8 hB8 hC8 e8 hpos.1 hpos.2.1 hpos.2.2 (by rw [hNs]; exact hNW)
  have ho3_8 : σ8.vars o3 = 3 * cw := by
    rw [k8 _ (by decide) (by decide) (by decide)]
    exact k37 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h3
  have hsb8 : sortedBase.evalB W σ8 = some (physN F.e (sortedN a0 b0 c0)) :=
    sortedBase_eval F ha8 hb8' hc8' e8 ha0 hb0 hc0 (by omega)
  have hlen8 := hG8.mem_len
  obtain ⟨σ9, hr9, hv9, ha9, hl9, hd9, hi9, ho9⟩ := copyBlock_run (B := W) canonical.mem bank
    (Ne.symm bank_ne_mem) σ8 (s := sortedBase) (d := .var o3) (n := tensorWords rA rB rC)
    (sv := physN F.e (sortedN a0 b0 c0)) (dv := 3 * cw) (nv := N)
    (clean_of_reads _ (by decide)) (clean_var o3 (by decide)) (clean_of_reads _ (by decide))
    hsb8 (by rw [← ho3_8]; exact evalB_var (by rw [ho3_8]; omega)) hw8
    (by rw [hlen8]; exact hphysEnd) (by rw [hG8.bank_len]; omega)
    hG8.mem_word (by rw [hG8.bank_len]; exact hbW)
    (fun j hj => lt_trans (hPG8.valid.coefficients _ (by rw [hlen8]; omega)) hpW) hB2
  have hG9 : Glob F W Sn bankLen σ9 := glob_of_copy F hG8 hv9 (ha9 _ (Ne.symm bank_ne_mem))
    (fun arr => by by_cases h : arr = bank
                   · subst h; exact hl9
                   · rw [ha9 arr h])
  have hTTs9 : TensorAt F bank σ9 (3 * cw) (tensorEquiv (sortOrder a0 b0 c0) T) := by
    intro j hj
    have hj' : j < N := by rw [← hNs]; exact hj
    rw [hd9, if_pos ⟨by omega, by omega⟩, show 3 * cw + j - 3 * cw = j by omega]
    have := hPG8.sorted j hj
    rw [hsortN] at this
    exact this
  have hTAs9 : TensorAt F bank σ9 (2 * cw) (tensorEquiv (sortOrder a0 b0 c0) A) := by
    intro j hj
    have hj' : j < N := by rw [← hNs]; exact hj
    rw [hd9, if_neg (by omega), hb8]
    exact hTAs7 j hj
  have hall := hr1.seq (hr2.seq (hr3.seq (r4.seq (r5.seq (r6.seq (hr7.seq (hr8.seq hr9)))))))
  refine ⟨σ9, hall.mono ?_, hG9, gstore_of F hGS8 (by rw [ha9 _ (Ne.symm bank_ne_gmem)]),
    hTAs9, hTTs9, ?_, ?_, ?_, ?_, ?_, ?_, (run_frame hall).1, ?_, ?_, ?_⟩
  · simp only [sortCost, gatherCost, hdrWords, tensorWords, Expr.size]
    rw [hN]
    omega
  · rw [hv9 _ (by decide)]; exact hA8
  · rw [hv9 _ (by decide)]; exact hB8
  · rw [hv9 _ (by decide)]; exact hC8
  · rw [hv9 _ (by decide)]; exact ha8
  · rw [hv9 _ (by decide)]; exact hb8'
  · rw [hv9 _ (by decide)]; exact hc8'
  · intro j hj
    rw [hd9, if_neg (by omega), hb8, hd7, if_neg (by omega)]
    show (σ3.arrs bank).getD j 0 = _
    rw [hb3, hd2, if_neg (by omega), hd1, if_neg (by omega)]
  · rw [hi9, hi8, hi7]; show σ3.inp = σ.inp; rw [hi3, hi2, hi1]
  · rw [ho9, ho8, ho7]; show σ3.out = σ.out; rw [ho3, ho2, ho1]

end

end Mathproof.Problem18PairLargeSort20261004
end

-- Module 1557/1686: Mathproof.Meta.Problem18PairLargeAsmInv20261004
section
/-!
# PAIR-LARGE: the stage-boundary invariant of the assembled program

`Inv` collects the facts that hold between any two stages: the fixed array
lengths and modulus (`Glob`), the gather array, the reset register, the work
array of the helper stages, and the layout registers computed by `setupCom`.
Every stage preserves it as soon as it does not syntactically write an
invariant register and keeps the array lengths.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairLargeAsmInv20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeInter20261004
open Mathproof.Problem18PairLargeGather20261004 Mathproof.Problem18PairLargeFirst20261004
open Mathproof.Problem18PairLargeSetup20261004

def oName : Nat → String
  | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | 4 => o4 | 5 => o5 | 6 => o6 | 7 => o7
  | 8 => o8 | 9 => o9 | 10 => o10 | 11 => o11 | 12 => o12 | 13 => o13 | _ => o14

def invRegs : List String :=
  ["u", "q", rA, rB, rC, rFree, rSb, rTb, memTail,
   o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14]

theorem oName_mem (k : Nat) : oName k ∈ invRegs := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [oName, invRegs]

variable {K : Type} [Field K] (F : FieldPresentation K)

structure Inv (W Sn bankLen gLen workLen : Nat) (u : Bool) (q a b c cw L sb tb : Nat)
    (σ : Env) : Prop where
  glob : Glob F W Sn bankLen σ
  gstore : GStore F W gLen σ
  tail : σ.vars memTail = 1 + Sn * F.e
  wlen : (σ.arrs Problem18PairLargeFinalEval20261004.work).length = workLen
  wword : workLen < W
  u_reg : σ.vars "u" = u.toNat
  q_reg : σ.vars "q" = q
  rA_reg : σ.vars rA = a
  rB_reg : σ.vars rB = b
  rC_reg : σ.vars rC = c
  free_reg : σ.vars rFree = L
  sb_reg : σ.vars rSb = sb
  tb_reg : σ.vars rTb = tb
  regions : ∀ k ≤ 14, σ.vars (oName k) = k * cw

/-- Transport of the invariant along any step that keeps the invariant registers,
the modulus words and every array length. -/
theorem Inv.transfer {W Sn bankLen gLen workLen : Nat} {u : Bool} {q a b c cw L sb tb : Nat}
    {σ τ : Env} (h : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb σ)
    (hG : Glob F W Sn bankLen τ) (hgs : GStore F W gLen τ)
    (hregs : ∀ x ∈ invRegs, τ.vars x = σ.vars x)
    (hw : (τ.arrs Problem18PairLargeFinalEval20261004.work).length =
      (σ.arrs Problem18PairLargeFinalEval20261004.work).length) :
    Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb τ where
  glob := hG
  gstore := hgs
  tail := (hregs _ (by simp [invRegs])).trans h.tail
  wlen := hw.trans h.wlen
  wword := h.wword
  u_reg := (hregs _ (by simp [invRegs])).trans h.u_reg
  q_reg := (hregs _ (by simp [invRegs])).trans h.q_reg
  rA_reg := (hregs _ (by simp [invRegs])).trans h.rA_reg
  rB_reg := (hregs _ (by simp [invRegs])).trans h.rB_reg
  rC_reg := (hregs _ (by simp [invRegs])).trans h.rC_reg
  free_reg := (hregs _ (by simp [invRegs])).trans h.free_reg
  sb_reg := (hregs _ (by simp [invRegs])).trans h.sb_reg
  tb_reg := (hregs _ (by simp [invRegs])).trans h.tb_reg
  regions := fun k hk => (hregs _ (oName_mem k)).trans (h.regions k hk)

/-- Bank values are preserved when their words are. -/
theorem vals_keep {σ τ : Env} {off n : Nat} {v : Nat → K}
    (h : Vals F bank σ off n v)
    (hk : ∀ j, off ≤ j → j < off + F.e * n → (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) :
    Vals F bank τ off n v := by
  intro i hi t
  have := index_split (e := F.e) t.isLt hi
  rw [hk _ (by omega) (by omega)]; exact h i hi t

theorem tensorAt_keep {σ τ : Env} {off a b c : Nat} {Z : Problem18OrthogonalAssembly.RectTensor a b c K}
    (h : TensorAt F bank σ off Z)
    (hk : ∀ j, off ≤ j → j < off + a * b * c * F.e →
      (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) :
    TensorAt F bank τ off Z := by
  intro j hj; rw [hk _ (by omega) (by omega)]; exact h j hj

end Mathproof.Problem18PairLargeAsmInv20261004
end

-- Module 1558/1686: Mathproof.Meta.Problem18PairLargeAsmA20261004
section
/-!
# PAIR-LARGE assembly, phase A2: both first families and the first intertwiner

From the stage invariant with the sorted source `As` and target `Ts` in bank
regions 2 and 3: the raw-first families go to regions 4 and 5, and the dense
intertwiner decides `intertwiner (rawFirst u q As) (rawFirst u q Ts)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeAsmA20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18ClaudeIMPSlots20261001 Problem18LargeRootPredicate20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004 Mathproof.Problem18PairLargeInterStore20261004
open Mathproof.Problem18PairLargeSetup20261004 Mathproof.Problem18PairLargeAsmInv20261004
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36RoutedAssembly20261003

noncomputable section

def inter1List : List (String × Expr) :=
  [(iN, .var rB), (iM, .var rC), (iS, .var o4), (iT, .var o5)]

def phaseA2 : Com :=
  .seq (firstStage o2 rA rB rC o4) <|
  .seq (firstStage o3 rA rB rC o5) <|
  .seq (Mathproof.Problem18IMPAssignments20261002.program inter1List) <|
    interCore

theorem stageA_keeps : ∀ x ∈ invRegs, x ∉ scalarWrites (firstStage o2 rA rB rC o4) := by decide
theorem stageT_keeps : ∀ x ∈ invRegs, x ∉ scalarWrites (firstStage o3 rA rB rC o5) := by decide
theorem inter_keeps : ∀ x ∈ invRegs, x ∉ scalarWrites interCore := by decide
theorem inter1List_keeps : ∀ x ∈ invRegs, x ∉ inter1List.map Prod.fst := by decide
theorem inter1List_reads : ∀ p ∈ inter1List, ∀ r ∈ inter1List, p.1 ∉ reads r.2 := by decide
theorem inter1List_nodup : (inter1List.map Prod.fst).Nodup := by decide

theorem firstO_ok (o : String) (h : o = o4 ∨ o = o5) :
    ∀ v ∈ [o, rFree], v ∉ laneWrites ∧ v ∉ scalarWrites sortedTensorProgram ∧
      v ∉ scalarWrites prepCom ∧
      v ∉ scalarWrites Problem18P36LargeFirstController20261003.fullProgram := by
  rcases h with rfl | rfl <;> decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem gstore_of' {W gLen : Nat} {σ τ : Env} (h : GStore F W gLen σ)
    (hg : τ.arrs gmem = σ.arrs gmem) : GStore F W gLen τ :=
  ⟨by rw [hg]; exact h.len, h.word, fun x hx => by rw [hg]; exact h.vals x hx⟩

def phaseA2Cost (Sn a b c q : Nat) : Nat :=
  2 * firstCost F Sn a b c q + Mathproof.Problem18IMPAssignments20261002.cost inter1List +
    interCost F Sn b c

theorem phaseA2_run {W Sn bankLen gLen workLen a b c cw L sb tb : Nat} {u : Bool} {q : Nat}
    {σ : Env} (As Ts : RectTensor a b c K)
    (hI : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb σ)
    (hAs : TensorAt F bank σ (2 * cw) As) (hTs : TensorAt F bank σ (3 * cw) Ts)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcw1 : a * b * c * F.e ≤ cw) (hcw2 : F.e * (c * (b * b)) ≤ cw) (hbank : 16 * cw ≤ bankLen)
    (hgl : a * b * c * F.e ≤ gLen) (hfitL : layoutEndN a b c ≤ L) (hLS : L + c * (b * b) ≤ Sn)
    (hSnW : Sn < W) (hqW : q < W)
    (hsb3 : 3 ≤ sb) (hsbT : sb + c * (b * b) ≤ tb) (htbS : tb + c * (b * b) ≤ Sn)
    (hbS : 5 + b * b * (c * (b * b)) ≤ sb)
    (hcap : (b * b + 1) * Problem18IMPIntertwinerScan20261001.blockSize (c * (b * b)) (b * b) ≤ Sn) :
    ∃ τ, Run W phaseA2 σ τ (phaseA2Cost F Sn a b c q) ∧
      Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb τ ∧
      TensorAt F bank τ (2 * cw) As ∧ TensorAt F bank τ (3 * cw) Ts ∧
      Vals F bank τ (4 * cw) (c * (b * b)) (flat3 (rawFirst u q As)) ∧
      Vals F bank τ (5 * cw) (c * (b * b)) (flat3 (rawFirst u q Ts)) ∧
      Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W τ ∧
      τ.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1 ∧
      (Problem18IMPKernelWitness20261001.decoded F (c * (b * b)) (b * b) τ).map
        Problem18EliminationWords20260929.encoding.symm =
        Problem18ExecutableIntertwiner20261001.intertwiner (rawFirst u q As) (rawFirst u q Ts) ∧
      τ.vars iN = b ∧ τ.vars iM = c ∧
      (∀ j, (j < 4 * cw ∨ 6 * cw ≤ j) → (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hcbb1 : 1 ≤ c * (b * b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbW := hI.glob.bank_word
  -- first family of the source
  obtain ⟨σ1, hr1, hG1, hGS1, hV4, hbf1, -, -, -, hi1, ho1⟩ :=
    firstStage_run F o2 rA rB rC o4 hI.glob hI.tail hI.gstore As hAs (by omega)
      (hI.regions 2 (by norm_num)) hI.rA_reg hI.rB_reg hI.rC_reg (hI.regions 4 (by norm_num))
      hI.free_reg hgl (by omega) hab hbc hI.u_reg hI.q_reg hqW hfitL hLS hSnW (by omega)
      (by decide) (by decide) (by decide) (by decide) (firstO_ok o4 (Or.inl rfl))
  have hfr1 := run_frame hr1
  have hI1 := hI.transfer F hG1 hGS1 (fun x hx => hfr1.1 x (stageA_keeps x hx)) (hfr1.2.2.1 _)
  have hAs1 : TensorAt F bank σ1 (2 * cw) As :=
    tensorAt_keep F hAs (fun j h1 h2 => hbf1 j (Or.inl (by omega)))
  have hTs1 : TensorAt F bank σ1 (3 * cw) Ts :=
    tensorAt_keep F hTs (fun j h1 h2 => hbf1 j (Or.inl (by omega)))
  -- first family of the target
  obtain ⟨σ2, hr2, hG2, hGS2, hV5, hbf2, -, -, -, hi2, ho2⟩ :=
    firstStage_run F o3 rA rB rC o5 hI1.glob hI1.tail hI1.gstore Ts hTs1 (by omega)
      (hI1.regions 3 (by norm_num)) hI1.rA_reg hI1.rB_reg hI1.rC_reg (hI1.regions 5 (by norm_num))
      hI1.free_reg hgl (by omega) hab hbc hI1.u_reg hI1.q_reg hqW hfitL hLS hSnW (by omega)
      (by decide) (by decide) (by decide) (by decide) (firstO_ok o5 (Or.inr rfl))
  have hfr2 := run_frame hr2
  have hI2 := hI1.transfer F hG2 hGS2 (fun x hx => hfr2.1 x (stageT_keeps x hx)) (hfr2.2.2.1 _)
  have hAs2 : TensorAt F bank σ2 (2 * cw) As :=
    tensorAt_keep F hAs1 (fun j h1 h2 => hbf2 j (Or.inl (by omega)))
  have hTs2 : TensorAt F bank σ2 (3 * cw) Ts :=
    tensorAt_keep F hTs1 (fun j h1 h2 => hbf2 j (Or.inl (by omega)))
  have hV4' : Vals F bank σ2 (4 * cw) (c * (b * b)) (flat3 (rawFirst u q As)) :=
    vals_keep F hV4 (fun j h1 h2 => hbf2 j (Or.inl (by omega)))
  -- intertwiner registers
  have hbW' : b < W := by
    have := hI2.glob.mem_word; have := hI2.glob.mem_len
    have : b ≤ c * (b * b) := le_trans (Nat.le_mul_of_pos_left b hb0) (Nat.le_mul_of_pos_left _ hc0)
    have : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
    omega
  have hcW : c < W := by
    have := hI2.glob.mem_word; have := hI2.glob.mem_len
    have : c ≤ c * (b * b) := Nat.le_mul_of_pos_right c (Nat.mul_pos hb0 hb0)
    have : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
    omega
  have hcwW : 5 * cw < W := by omega
  let v : Expr → Nat := evalN σ2
  have heval : ∀ p ∈ inter1List, p.2.evalB W σ2 = some (v p.2) := by
    intro p hp
    simp only [inter1List, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [v, evalN] <;> apply evalB_var
    · rw [hI2.rB_reg]; exact hbW'
    · rw [hI2.rC_reg]; exact hcW
    · rw [show σ2.vars o4 = 4 * cw from hI2.regions 4 (by norm_num)]; omega
    · rw [show σ2.vars o5 = 5 * cw from hI2.regions 5 (by norm_num)]; omega
  have hr3 := Mathproof.Problem18IMPAssignments20261002.run_assignments inter1List v σ2 heval
    (fun p hp r hr => noVar_of_reads p.1 r.2 (inter1List_reads p hp r hr))
  set σ3 := Mathproof.Problem18IMPAssignments20261002.applyValues inter1List v σ2 with hσ3
  have get3 : ∀ x e, (x, e) ∈ inter1List → σ3.vars x = v e := fun x e hm =>
    Mathproof.Problem18P36LargeFirstPrep20261004.applyValues_get inter1List v σ2 x e hm
      inter1List_nodup
  have keep3 : ∀ x, x ∉ inter1List.map Prod.fst → σ3.vars x = σ2.vars x :=
    fun x hx => Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx
  have harr3 : σ3.arrs = σ2.arrs := Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have hG3 : Glob F W Sn bankLen σ3 :=
    Glob.transfer F hI2.glob (keep3 _ (by decide)) (keep3 _ (by decide)) (keep3 _ (by decide))
      (fun i => by rw [harr3]) (fun arr => by rw [harr3])
  obtain ⟨τ, hr4, hG4, hS4, hws4, hdec4, hb4, hp4, hi4, ho4⟩ := inter_run F (n := b) (m := c)
    (so := 4 * cw) (tO := 5 * cw) (sb := sb) (tb := tb) hG3
    ((keep3 _ (by decide)).trans hI2.tail)
    ((get3 iN (.var rB) (by simp [inter1List])).trans hI2.rB_reg)
    ((get3 iM (.var rC) (by simp [inter1List])).trans hI2.rC_reg)
    ((get3 iS (.var o4) (by simp [inter1List])).trans (hI2.regions 4 (by norm_num)))
    ((get3 iT (.var o5) (by simp [inter1List])).trans (hI2.regions 5 (by norm_num)))
    ((keep3 _ (by decide)).trans hI2.sb_reg) ((keep3 _ (by decide)).trans hI2.tb_reg)
    (rawFirst u q As) (rawFirst u q Ts)
    (by intro i hi t; rw [harr3]; exact hV4' i hi t)
    (by intro i hi t; rw [harr3]; exact hV5 i hi t)
    (by omega) (by omega) (by omega) (by omega) hsb3 hsbT htbS hbS hcap hSnW
  have hfr4 := run_frame hr4
  have hgm4 : τ.arrs gmem = σ2.arrs gmem := by
    rw [hfr4.2.1 _ (by decide), harr3]
  have hI4 : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb τ :=
    hI2.transfer F hG4 (gstore_of' F hI2.gstore hgm4)
      (fun x hx => (hfr4.1 x (inter_keeps x hx)).trans (keep3 x (inter1List_keeps x hx)))
      (by rw [hfr4.2.2.1, harr3])
  have hbk : τ.arrs bank = σ2.arrs bank := by rw [hb4, harr3]
  refine ⟨τ, ?_, hI4, ?_, ?_, ?_, ?_, hS4, hws4, hdec4, ?_, ?_, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq hr4))
    exact hall.mono (by simp only [phaseA2Cost]; omega)
  · intro j hj; rw [hbk]; exact hAs2 j hj
  · intro j hj; rw [hbk]; exact hTs2 j hj
  · intro i hi t; rw [hbk]; exact hV4' i hi t
  · intro i hi t; rw [hbk]; exact hV5 i hi t
  · rw [hp4 iN (by simp [pairRegs]), get3 iN (.var rB) (by simp [inter1List])]; exact hI2.rB_reg
  · rw [hp4 iM (by simp [pairRegs]), get3 iM (.var rC) (by simp [inter1List])]; exact hI2.rC_reg
  · intro j hj
    rw [hbk, hbf2 j (by omega), hbf1 j (by omega)]
  · rw [hi4, Mathproof.Problem18IMPAssignments20261002.applyValues_inp, hi2, hi1]
  · rw [ho4, Mathproof.Problem18IMPAssignments20261002.applyValues_out, ho2, ho1]

end

end Mathproof.Problem18PairLargeAsmA20261004
end

-- Module 1559/1686: Mathproof.Meta.Problem18PairLargeLayout20261004
section
/-!
# PAIR-LARGE: the layout inequalities

With `s = a+b+c+1` (header sum; the sorted dims have the same sum) every
capacity and separation premise of the stage lemmas follows from
`a, b, c ≤ s`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18PairLargeLayout20261004

open Mathproof.Problem18PairLargeSetup20261004
open Mathproof.Problem18P36LargeState20261004

theorem mono_pow {s : Nat} (hs : 1 ≤ s) {i j : Nat} (h : i ≤ j) : s ^ i ≤ s ^ j :=
  Nat.pow_le_pow_right hs h

theorem m2 {x y s : Nat} (hx : x ≤ s) (hy : y ≤ s) : x * y ≤ s ^ 2 := by
  have := Nat.mul_le_mul hx hy; nlinarith

theorem m3 {x y z s : Nat} (hx : x ≤ s) (hy : y ≤ s) (hz : z ≤ s) : x * y * z ≤ s ^ 3 := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz; nlinarith

theorem m4 {x y z w s : Nat} (hx : x ≤ s) (hy : y ≤ s) (hz : z ≤ s) (hw : w ≤ s) :
    x * y * (z * w) ≤ s ^ 4 := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hx hy) (Nat.mul_le_mul hz hw); nlinarith

theorem blockSize_le {N M s : Nat} (hN : N ≤ s ^ 4) (hM : M ≤ s ^ 2) (hs : 1 ≤ s) :
    Problem18IMPIntertwinerScan20261001.blockSize N M ≤ 12 * s ^ 6 := by
  simp only [Problem18IMPIntertwinerScan20261001.blockSize, Problem18ClaudeIMPPivot20261001.rowStart]
  have h24 := mono_pow hs (show 2 ≤ 4 by norm_num)
  have h46 := mono_pow hs (show 4 ≤ 6 by norm_num)
  have h0 := mono_pow hs (show 0 ≤ 2 by norm_num)
  have hpow : s ^ 2 * s ^ 4 = s ^ 6 := by rw [← pow_add]
  simp only [pow_zero] at h0
  have h1 : M * (N + 1 + M) ≤ s ^ 2 * (3 * s ^ 4) := Nat.mul_le_mul hM (by omega)
  have h3 : s ^ 2 * (3 * s ^ 4) = 3 * s ^ 6 := by ring
  have h6 : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hs
  omega

/-- All layout premises for sorted dims `a ≤ b ≤ c` with `a+b+c+1 = s`. -/
theorem layout_facts {a b c e s : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a + b + c + 1 = s) (he : 1 ≤ e) :
    let cw := cwOf e a b c
    -- note: cwOf/sbOf/... take the *header* dims but only through their sum
    a * b * c * e ≤ e * s ^ 4 ∧ e * (c * (b * b)) ≤ e * s ^ 4 ∧
    e * (b * b * (a * a)) ≤ e * s ^ 4 ∧ e * (b * b) ≤ e * s ^ 4 ∧ e ≤ e * s ^ 4 ∧
    layoutEndN a b c ≤ 10 ^ 20 * s ^ 20 ∧
    c * (b * b) ≤ s ^ 4 ∧ b * b * (a * a) ≤ s ^ 4 ∧
    b * b * (c * (b * b)) ≤ s ^ 6 ∧ a * a * (b * b * (a * a)) ≤ s ^ 6 ∧
    (b * b + 1) * Problem18IMPIntertwinerScan20261001.blockSize (c * (b * b)) (b * b) ≤ 30 * s ^ 8 ∧
    (a * a + 1) * Problem18IMPIntertwinerScan20261001.blockSize (b * b * (a * a)) (a * a) ≤
      30 * s ^ 8 ∧
    Problem18IMPIntertwinerScan20261001.blockSize (c * (b * b)) (b * b) + b * b ≤ 30 * s ^ 8 ∧
    Problem18IMPIntertwinerScan20261001.blockSize (b * b * (a * a)) (a * a) + a * a ≤ 30 * s ^ 8 ∧
    3 ≤ s := by
  intro cw
  have hs1 : 1 ≤ s := by omega
  have has : a ≤ s := by omega
  have hbs : b ≤ s := by omega
  have hcs : c ≤ s := by omega
  have p24 := mono_pow hs1 (show 2 ≤ 4 by norm_num)
  have p34 := mono_pow hs1 (show 3 ≤ 4 by norm_num)
  have p46 := mono_pow hs1 (show 4 ≤ 6 by norm_num)
  have p56 := mono_pow hs1 (show 5 ≤ 6 by norm_num)
  have p68 := mono_pow hs1 (show 6 ≤ 8 by norm_num)
  have p48 := mono_pow hs1 (show 4 ≤ 8 by norm_num)
  have p04 := mono_pow hs1 (show 0 ≤ 4 by norm_num)
  simp only [pow_zero] at p04
  have habc : a * b * c ≤ s ^ 3 := m3 has hbs hcs
  have hcbb : c * (b * b) ≤ s ^ 3 := by
    have := m3 hcs hbs hbs; nlinarith
  have hbbaa : b * b * (a * a) ≤ s ^ 4 := m4 hbs hbs has has
  have hbb : b * b ≤ s ^ 2 := m2 hbs hbs
  have haa : a * a ≤ s ^ 2 := m2 has has
  have h6a : b * b * (c * (b * b)) ≤ s ^ 6 := by
    have := Nat.mul_le_mul hbb hcbb
    have : s ^ 2 * s ^ 3 = s ^ 5 := by rw [← pow_add]
    nlinarith
  have h6b : a * a * (b * b * (a * a)) ≤ s ^ 6 := by
    have := Nat.mul_le_mul haa hbbaa
    have : s ^ 2 * s ^ 4 = s ^ 6 := by rw [← pow_add]
    nlinarith
  have hB1 := blockSize_le (N := c * (b * b)) (M := b * b) (by omega) hbb hs1
  have hB2 := blockSize_le (N := b * b * (a * a)) (M := a * a) hbbaa haa hs1
  have hs2 : s ^ 2 * s ^ 6 = s ^ 8 := by rw [← pow_add]
  have hcap1 : (b * b + 1) * Problem18IMPIntertwinerScan20261001.blockSize (c * (b * b)) (b * b)
      ≤ 30 * s ^ 8 := by
    have := Nat.mul_le_mul (show b * b + 1 ≤ 2 * s ^ 2 by
      have : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs1; omega) hB1
    nlinarith
  have hcap2 : (a * a + 1) * Problem18IMPIntertwinerScan20261001.blockSize (b * b * (a * a)) (a * a)
      ≤ 30 * s ^ 8 := by
    have := Nat.mul_le_mul (show a * a + 1 ≤ 2 * s ^ 2 by
      have : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs1; omega) hB2
    nlinarith
  have hlay := Mathproof.Problem18P36LargePrefix20261004.layoutEndN_le a b c s hs1 has hbs hcs
  refine ⟨?_, ?_, ?_, ?_, ?_, hlay, by omega, hbbaa, h6a, h6b, hcap1, hcap2, ?_, ?_, by omega⟩
  · have : a * b * c * e ≤ s ^ 3 * e := Nat.mul_le_mul_right _ habc
    have : s ^ 3 * e ≤ s ^ 4 * e := Nat.mul_le_mul_right _ p34
    nlinarith
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ hbbaa
  · exact Nat.mul_le_mul_left _ (by omega)
  · nlinarith
  · have : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hs1
    have : b * b ≤ s ^ 8 := by omega
    nlinarith
  · have : b * b * (a * a) ≤ s ^ 8 := by omega
    have : a * a ≤ s ^ 8 := by omega
    nlinarith

end Mathproof.Problem18PairLargeLayout20261004
end

-- Module 1560/1686: Mathproof.Meta.Problem18PairLargeAsmA1_20261004
section
/-!
# PAIR-LARGE assembly, phase A1: load, set up, sort

From the fresh initial environment of a P37 query: the P34 loader reads the
header, modulus and both payloads; `setupCom` installs every layout register;
`sortStage` stores the sorted source and target in bank regions 2 and 3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeAsmA1_20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004
open Mathproof.Problem18PairLargeSetup20261004 Mathproof.Problem18PairLargeAsmInv20261004
open Mathproof.Problem18PairLargeSort20261004
open Mathproof.Problem18RAMUniformRootRuntime20261001
open Mathproof.Problem18P36LargeState20261004

noncomputable section

def loader : Com := Problem18P34Input20261002Payload.program

def workLenOf (e a b c : Nat) : Nat := e * (100 * S1 a b c ^ 8)

/-- Array allocation chosen per query. -/
def extOf (e a b c : Nat) : String → Nat := fun arr =>
  if arr = canonical.mem then e + 1 + snOf a b c * e
  else if arr = canonical.scratch then 16 * (e + 1)
  else if arr = gmem then 2 * (a * b * c * e)
  else if arr = bank then bankLenOf e a b c
  else if arr = Problem18PairLargeFinalEval20261004.work then workLenOf e a b c
  else 0

theorem extOf_mem (e a b c : Nat) : extOf e a b c canonical.mem = e + 1 + snOf a b c * e := by
  unfold extOf; rw [if_pos rfl]
theorem extOf_scratch (e a b c : Nat) : extOf e a b c canonical.scratch = 16 * (e + 1) := by
  unfold extOf; rw [if_neg (by decide), if_pos rfl]
theorem extOf_gmem (e a b c : Nat) : extOf e a b c gmem = 2 * (a * b * c * e) := by
  unfold extOf; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem extOf_bank (e a b c : Nat) : extOf e a b c bank = bankLenOf e a b c := by
  unfold extOf; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem extOf_work (e a b c : Nat) :
    extOf e a b c Problem18PairLargeFinalEval20261004.work = workLenOf e a b c := by
  unfold extOf
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

def phaseA1 : Com := .seq loader (.seq setupCom sortStage)

theorem setup_keeps_loaderRegs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, "u", "q",
    "a", "b", "c"], x ∉ setupList.map Prod.fst := by decide

theorem sort_keeps : ∀ x ∈ invRegs, x ∉ [rA, rB, rC] → x ∉ scalarWrites sortStage := by decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem result_hdr (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K)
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

def phaseA1Cost (e a b c : Nat) : Nat :=
  100 * (e + 2 * (a * b * c * e) + 1) +
    Mathproof.Problem18IMPAssignments20261002.cost setupList + sortCost F (snOf a b c) a b c

theorem phaseA1_run {W a0 b0 c0 : Nat} (u : Bool) (q : Nat) (A T : RectTensor a0 b0 c0 K)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0)
    (hsetW : 2 * 10 ^ 20 * S1 a0 b0 c0 ^ 20 * (F.e + 1) + 1 < W)
    (hmemW : F.e + 1 + snOf a0 b0 c0 * F.e < W)
    (hbankW : bankLenOf F.e a0 b0 c0 < W) (hscrW : 16 * (F.e + 1) < W)
    (hgW : 2 * (a0 * b0 * c0 * F.e) < W)
    (hp2 : (F.p + 1) ^ 2 < W) (hpe : (F.p + 1) ^ (F.e + 1) < W) (hqW : q + 1 < W)
    (hwork : workLenOf F.e a0 b0 c0 < W) :
    let ext := extOf F.e a0 b0 c0
    let words := queryWords F u q A T
    let s := shape (sortOrder a0 b0 c0) a0 b0 c0
    ∃ σ, Run W phaseA1 (initEnv ext (words.length :: words)) σ (phaseA1Cost F F.e a0 b0 c0) ∧
      Inv F W (snOf a0 b0 c0) (bankLenOf F.e a0 b0 c0) (2 * (a0 * b0 * c0 * F.e))
        (workLenOf F.e a0 b0 c0) u q s.1 s.2.1 s.2.2 (cwOf F.e a0 b0 c0) (freeOf a0 b0 c0)
        (sbOf a0 b0 c0) (tbOf a0 b0 c0) σ ∧
      TensorAt F bank σ (2 * cwOf F.e a0 b0 c0) (tensorEquiv (sortOrder a0 b0 c0) A) ∧
      TensorAt F bank σ (3 * cwOf F.e a0 b0 c0) (tensorEquiv (sortOrder a0 b0 c0) T) ∧
      σ.inp = [] ∧ σ.out = [] := by
  intro ext words s
  have he := F.degree_pos
  have hpW : F.p < W := by
    have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  -- loader
  have hrun0 := Problem18P34Input20261002Payload.run F u q A T ext ha0 hb0 hc0 (by omega) hpW
    (by omega) (by simp only [ext, extOf_mem]; omega) (by simp only [ext, extOf_mem]; exact hmemW)
    (by simp only [ext]; rw [show Problem18IMPTensorGather20261002.memory = gmem from rfl, extOf_gmem])
    (by simp only [ext]; rw [show Problem18IMPTensorGather20261002.memory = gmem from rfl, extOf_gmem]; exact hgW)
  set σ0 := Problem18P34Input20261002Payload.result F u q A T ext with hσ0
  obtain ⟨fe, fp, fm, fu, fq⟩ := Problem18P34Input20261002Ready.fields F u q A T ext
  obtain ⟨fa, fb, fc⟩ := result_hdr F u q A T ext
  have hlen0 : ∀ arr, (σ0.arrs arr).length = ext arr :=
    Problem18P34Input20261002PayloadFacts.lengths F u q A T ext
  have hG0 : Glob F W (snOf a0 b0 c0) (bankLenOf F.e a0 b0 c0) σ0 := {
    e_reg := fe, p_reg := fp, mod_reg := fm
    modulus := fun i => Problem18P34Input20261002PayloadFacts.modulus_cells F u q A T ext
      (by simp only [ext, extOf_mem]; omega) i
    mem_len := by rw [hlen0]; simp only [ext, extOf_mem]
    mem_word := by rw [hlen0]; simp only [ext, extOf_mem]; exact hmemW
    scratch_fit := by rw [hlen0]; simp only [ext, extOf_scratch]; exact le_refl _
    scratch_word := by rw [hlen0]; simp only [ext, extOf_scratch]; exact hscrW
    bank_len := by rw [hlen0]; simp only [ext, extOf_bank]
    bank_word := hbankW
    arith := hp2
    inv := hpe }
  -- setup
  obtain ⟨hr1, hmt1, hfr1, hsb1, htb1, hreg1, hkeep1, harr1, hi1, ho1⟩ :=
    setup_run F (W := W) σ0 fa fb fc fe hsetW
  set σ1 := Mathproof.Problem18IMPAssignments20261002.applyValues setupList (evalN σ0) σ0 with hσ1
  have hk1 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, "u", "q", "a", "b", "c"],
      σ1.vars x = σ0.vars x := fun x hx => hkeep1 x (setup_keeps_loaderRegs x hx)
  have hG1 : Glob F W (snOf a0 b0 c0) (bankLenOf F.e a0 b0 c0) σ1 :=
    Glob.transfer F hG0 (hk1 _ (by simp)) (hk1 _ (by simp)) (hk1 _ (by simp))
      (fun i => by rw [harr1]) (fun arr => by rw [harr1])
  have hgl0 : (σ0.arrs gmem).length = 2 * (a0 * b0 * c0 * F.e) := by
    rw [hlen0]; simp only [ext, extOf_gmem]
  have hgm0 : ∀ j < 2 * (a0 * b0 * c0 * F.e), (σ0.arrs gmem).getD j 0 =
      (tensorCoordinates F A ++ tensorCoordinates F T).getD j 0 :=
    fun j hj => Problem18P34Input20261002PayloadFacts.payload_cells F u q A T ext
      (by simp only [ext]; rw [show Problem18IMPTensorGather20261002.memory = gmem from rfl,
        extOf_gmem]) j hj
  have hGS1 : GStore F W (2 * (a0 * b0 * c0 * F.e)) σ1 := {
    len := by rw [harr1]; exact hgl0
    word := hgW
    vals := by
      intro x hx
      rw [harr1, hgm0 x hx]
      exact coords_append_lt F A T x }
  have hcwle : a0 * b0 * c0 * F.e ≤ cwOf F.e a0 b0 c0 := by
    have h := (Mathproof.Problem18PairLargeLayout20261004.m3 (s := S1 a0 b0 c0)
      (show a0 ≤ S1 a0 b0 c0 by simp [S1]; omega) (show b0 ≤ S1 a0 b0 c0 by simp [S1]; omega)
      (show c0 ≤ S1 a0 b0 c0 by simp [S1]; omega))
    have h34 := Mathproof.Problem18PairLargeLayout20261004.mono_pow
      (show 1 ≤ S1 a0 b0 c0 by simp [S1]) (show 3 ≤ 4 by norm_num)
    simp only [cwOf]
    have := Nat.mul_le_mul_right F.e (le_trans h h34)
    nlinarith
  have hlayS : layoutEndN a0 b0 c0 ≤ snOf a0 b0 c0 := by
    have := Mathproof.Problem18P36LargePrefix20261004.layoutEndN_le a0 b0 c0 (S1 a0 b0 c0)
      (by simp [S1]) (by simp [S1]; omega) (by simp [S1]; omega) (by simp [S1]; omega)
    simp only [snOf]; omega
  -- sort
  obtain ⟨σ2, hr2, hG2, hGS2, hAs2, hTs2, hrA, hrB, hrC, -, -, -, hk2, -, hi2, ho2⟩ :=
    sortStage_run F (u := u) (q := q) A T hG1 (by rw [hmt1]; try ring) hGS1
      (by intro j hj; rw [harr1]; exact hgm0 j hj) le_rfl
      ((hk1 _ (by simp)).trans fa) ((hk1 _ (by simp)).trans fb) ((hk1 _ (by simp)).trans fc)
      ha0 hb0 hc0 (by rw [hreg1 0 (by norm_num) o0 (by simp [setupList])]; try ring)
      (by rw [hreg1 1 (by norm_num) o1 (by simp [setupList])]; try ring)
      (hreg1 2 (by norm_num) o2 (by simp [setupList]))
      (hreg1 3 (by norm_num) o3 (by simp [setupList]))
      hcwle (by simp only [bankLenOf]; omega)
      ((hk1 _ (by simp)).trans (by rw [fu]; try (cases u <;> rfl))) ((hk1 _ (by simp)).trans fq)
      (by omega) hlayS (by
        have : snOf a0 b0 c0 ≤ snOf a0 b0 c0 * F.e := Nat.le_mul_of_pos_right _ he
        omega)
  have hk2' : ∀ x ∈ invRegs, x ∉ [rA, rB, rC] → σ2.vars x = σ1.vars x :=
    fun x hx h => hk2 x (sort_keeps x hx h)
  refine ⟨σ2, (hrun0.seq (hr1.seq hr2)).mono (by simp only [phaseA1Cost]; omega), ?_, hAs2, hTs2,
    ?_, ?_⟩
  · refine {
      glob := hG2, gstore := hGS2,
      tail := by rw [hk2' _ (by simp [invRegs]) (by decide), hmt1]; try ring
      wlen := by
        rw [(run_frame hr2).2.2.1, harr1, hlen0]; simp only [ext, extOf_work]
      wword := hwork
      u_reg := by
        rw [hk2' _ (by simp [invRegs]) (by decide), hk1 _ (by simp), fu]
      q_reg := by rw [hk2' _ (by simp [invRegs]) (by decide), hk1 _ (by simp), fq]
      rA_reg := hrA, rB_reg := hrB, rC_reg := hrC
      free_reg := by rw [hk2' _ (by simp [invRegs]) (by decide), hfr1]
      sb_reg := by rw [hk2' _ (by simp [invRegs]) (by decide), hsb1]
      tb_reg := by rw [hk2' _ (by simp [invRegs]) (by decide), htb1]
      regions := by
        intro k hk
        interval_cases k <;>
        · rw [hk2' _ (oName_mem _) (by decide)]
          exact hreg1 _ (by norm_num) _ (by simp [setupList, oName]) }
  · rw [hi2, hi1]; exact (Problem18P34Input20261002PayloadFacts.tapes F u q A T ext).1
  · rw [ho2, ho1]; exact (Problem18P34Input20261002PayloadFacts.tapes F u q A T ext).2

end

end Mathproof.Problem18PairLargeAsmA1_20261004
end

-- Module 1562/1686: Mathproof.Meta.Problem18PairLargeMidProd20261004
section
/-!
# PAIR-LARGE-MID: a register-driven rectangular product stage

`prodStage arrL arrR`: reset native memory, load the row-major `m × n` operand from
`arrL[pL..]` and the `n × p` operand from `arrR[pR..]` into native slots, install the
layout registers of the audited P34 rectangular product routine, run it, and store
the `m × p` result into PAIR-LARGE-FINAL's `work` array at `work[pO..]`.
All of `m n p` and the offsets are registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeMidProd20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004
open Mathproof.Problem18PairLargeMidMath20261004

/-! ## Names and program -/

def pL : String := "P18.pair.mid.pL"
def pR : String := "P18.pair.mid.pR"
def pO : String := "P18.pair.mid.pO"
def pM : String := "P18.pair.mid.pM"
def pN : String := "P18.pair.mid.pN"
def pP : String := "P18.pair.mid.pP"
def mWS : String := "P18.pair.mid.ws"

def mnE : Expr := .mul (.var pM) (.var pN)
def npE : Expr := .mul (.var pN) (.var pP)
def mpE : Expr := .mul (.var pM) (.var pP)
def outE : Expr := ph (.add mnE npE)
def workE : Expr := ph (.add (.add mnE npE) mpE)

abbrev PLoop := Problem18IMPMatrixProductLoop20261001.routine

def setupList : List (String × Expr) :=
  [(canonical.aBase, ph (.lit 0)), (canonical.bBase, ph mnE), (canonical.outBase, outE),
   (Problem18IMPMatrixProductLoop20261001.workBase, workE),
   (Problem18IMPMatrixProductLoop20261001.rows, .var pM),
   (Problem18IMPMatrixDot20261001.count, .var pN),
   (Problem18IMPMatrixProductLoop20261001.columns, .var pP),
   (mWS, .add (.var canonical.e) (.lit 1)), (canonical.exp, .lit 0)]

def prodStage (arrL arrR : String) : Com :=
  .seq reset <|
  .seq (copyBlock arrL canonical.mem (.var pL) (ph (.lit 0)) (wo mnE)) <|
  .seq (copyBlock arrR canonical.mem (.var pR) (ph mnE) (wo npE)) <|
  .seq (Problem18IMPAssignments20261002.program setupList) <|
  .seq PLoop <|
    copyBlock canonical.mem work outE (.var pO) (wo mpE)

/-! ## Static facts -/

theorem setup_reads : ∀ p ∈ setupList, ∀ x ∈ reads p.2, x ∈ [pM, pN, pP, canonical.e] := by
  decide

theorem setup_targets_fresh : ∀ p ∈ setupList, p.1 ∉ [pM, pN, pP, canonical.e] := by decide

theorem setup_independent : Problem18IMPAssignments20261002.Independent setupList := by
  intro p hp q hq
  apply noVar_of_reads
  intro h
  exact setup_targets_fresh p hp (setup_reads q hq _ h)

theorem setup_fresh2 : ∀ x ∈ setupList.map Prod.fst,
    x ∉ [canonical.e, canonical.p, canonical.modBase, memTail, pL, pR, pO, pM, pN, pP] := by
  decide

theorem loop_keeps : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail,
    pL, pR, pO, pM, pN, pP, mWS], x ∉ scalarWrites PLoop := by decide

theorem loop_arrays : ∀ a ∈ arrayWrites PLoop, a = canonical.mem ∨ a = canonical.scratch := by
  decide

theorem mWS_reg : mWS ∉ regNames canonical := by decide

section
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem valid_applyValues {W : Nat} (xs : List (String × Expr)) (v : Expr → Nat) {σ : Env}
    (h : ValidMemory F W σ)
    (hx : ∀ p ∈ xs, canonical.e ≠ p.1 ∧ canonical.p ≠ p.1 ∧ canonical.modBase ≠ p.1) :
    ValidMemory F W (Problem18IMPAssignments20261002.applyValues xs v σ) := by
  induction xs generalizing σ with
  | nil => exact h
  | cons p xs ih =>
    rw [Problem18IMPAssignments20261002.applyValues_cons]
    apply ih
    · have := hx p (by simp)
      exact Problem18IMPMatrixDot20261001.validMemory_setVar F h _ _ this.1 this.2.1 this.2.2
    · intro q hq; exact hx q (by simp [hq])

end

/-! ## The run -/

section Run
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def prodCost (Sn m n p : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 + (20 * (F.e * (m * n)) + 30) + (20 * (F.e * (n * p)) + 30) +
    Problem18IMPAssignments20261002.cost setupList +
    Problem18IMPMatrixProductLoop20261001.cost F.e m n p + (20 * (F.e * (m * p)) + 40)

theorem prodStage_run {W Sn bankLen workLen : Nat} (arrL arrR : String)
    (hLm : arrL ≠ canonical.mem) (hRm : arrR ≠ canonical.mem)
    {m n p l r o LL LR : Nat} {fL fR : Nat → K} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (hl : σ.vars pL = l) (hr : σ.vars pR = r) (ho : σ.vars pO = o)
    (hm : σ.vars pM = m) (hn : σ.vars pN = n) (hp : σ.vars pP = p)
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hp1 : 1 ≤ p)
    (hLlen : (σ.arrs arrL).length = LL) (hLW : LL < W)
    (hRlen : (σ.arrs arrR).length = LR) (hRW : LR < W)
    (hvL : Vals F arrL σ l (m * n) fL) (hvR : Vals F arrR σ r (n * p) fR)
    (hlfit : l + F.e * (m * n) ≤ LL) (hrfit : r + F.e * (n * p) ≤ LR)
    (hofit : o + F.e * (m * p) ≤ workLen)
    (hcap : m * n + n * p + m * p + 3 ≤ Sn) :
    ∃ τ, Run W (prodStage arrL arrR) σ τ (prodCost F Sn m n p) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F work τ o (m * p) (prodVal fL fR n p) ∧
      (∀ j, (j < o ∨ o + F.e * (m * p) ≤ j) → (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites (prodStage arrL arrR) → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hG := hS.glob
  have hmemW := hS.mem_lt
  have hwW := hS.wword
  have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnp1 : 1 ≤ n * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmp1 : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcapE : F.e * (m * n) + F.e * (n * p) + F.e * (m * p) + 3 * F.e ≤ Sn * F.e := by
    have := Nat.mul_le_mul_left F.e hcap
    rw [Nat.mul_comm F.e Sn] at this; nlinarith
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hmnE : m * n ≤ F.e * (m * n) := Nat.le_mul_of_pos_left _ he
  have hnpE : n * p ≤ F.e * (n * p) := Nat.le_mul_of_pos_left _ he
  have hmpE : m * p ≤ F.e * (m * p) := Nat.le_mul_of_pos_left _ he
  have hmle : m ≤ m * n := Nat.le_mul_of_pos_right _ hn1
  have hnle : n ≤ n * p := Nat.le_mul_of_pos_right _ hp1
  have hple : p ≤ m * p := Nat.le_mul_of_pos_left _ hm1
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1, hi1, ho1⟩ := reset_run F hG hS.tail
  have k1 : ∀ x ∈ [pL, pR, pO, pM, pN, pP, memTail], σ1.vars x = σ.vars x :=
    fun x hx => hv1 x (by revert hx x; decide)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  -- load L
  have eL1 : (Expr.var pL).evalB W σ1 = some l := by
    rw [← hl, ← k1 pL (by simp)]; exact evalB_var (by rw [k1 pL (by simp), hl]; omega)
  have eD1 : (ph (.lit 0)).evalB W σ1 = some (F.e + 1 + F.e * 0) := by
    have := evalB_fine (B := W) (σ := σ1) (ph (.lit 0))
      (by simp only [Fine, ph, evalN, Bop.apply, he1]; omega)
    simpa [ph, evalN, he1] using this
  have eN1 : (wo mnE).evalB W σ1 = some (F.e * (m * n)) := by
    have := evalB_fine (B := W) (σ := σ1) (wo mnE)
      (by simp only [Fine, wo, mnE, evalN, Bop.apply, he1, k1 pM (by simp), k1 pN (by simp),
            hm, hn]; omega)
    simpa [wo, mnE, evalN, he1, k1 pM (by simp), k1 pN (by simp), hm, hn] using this
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := loadA_run F arrL hLm hG1 hV1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eL1 eD1 eN1
    (by rw [ha1 _ hLm]; exact hLlen) hLW (vals_frame F hvL (ha1 _ hLm)) hlfit (by omega)
    (by omega)
  have k2 : ∀ x ∈ [pL, pR, pO, pM, pN, pP, memTail], σ2.vars x = σ.vars x :=
    fun x hx => (hv2 x (by revert hx x; decide)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  -- load R
  have eR2 : (Expr.var pR).evalB W σ2 = some r := by
    rw [← hr, ← k2 pR (by simp)]; exact evalB_var (by rw [k2 pR (by simp), hr]; omega)
  have eD2 : (ph mnE).evalB W σ2 = some (F.e + 1 + F.e * (m * n)) := by
    have := evalB_fine (B := W) (σ := σ2) (ph mnE)
      (by simp only [Fine, ph, mnE, evalN, Bop.apply, he2, k2 pM (by simp), k2 pN (by simp),
            hm, hn]
          (repeat' apply And.intro) <;> omega)
    simpa [ph, mnE, evalN, he2, k2 pM (by simp), k2 pN (by simp), hm, hn] using this
  have eN2 : (wo npE).evalB W σ2 = some (F.e * (n * p)) := by
    have := evalB_fine (B := W) (σ := σ2) (wo npE)
      (by simp only [Fine, wo, npE, evalN, Bop.apply, he2, k2 pN (by simp), k2 pP (by simp),
            hn, hp]; omega)
    simpa [wo, npE, evalN, he2, k2 pN (by simp), k2 pP (by simp), hn, hp] using this
  have hRm2 : σ2.arrs arrR = σ.arrs arrR := (ha2 _ hRm).trans (ha1 _ hRm)
  obtain ⟨σ3, hr3, hG3, hV3, hM3, hf3, hv3, ha3, hi3, ho3⟩ := loadA_run F arrR hRm hG2 hV2
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eR2 eD2 eN2
    (by rw [hRm2]; exact hRlen) hRW (vals_frame F hvR hRm2) hrfit (by omega) (by omega)
  have k3 : ∀ x ∈ [pL, pR, pO, pM, pN, pP, memTail], σ3.vars x = σ.vars x :=
    fun x hx => (hv3 x (by revert hx x; decide)).trans (k2 x hx)
  have he3 : σ3.vars canonical.e = F.e := hG3.e_reg
  have hM2' : MemVals F σ3 (F.e + 1 + F.e * 0) (m * n) fL := by
    intro i hi
    rw [slice_frame F hf3 (Or.inl ?_)]
    · exact hM2 i hi
    · have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this; omega
  -- setup
  let v : Expr → Nat := evalN σ3
  have hv : ∀ q ∈ setupList, q.2.evalB W σ3 = some (v q.2) := by
    intro q hq
    apply evalB_fine
    simp only [setupList, List.mem_cons, List.not_mem_nil, or_false] at hq
    have h3m : σ3.vars pM = m := (k3 pM (by simp)).trans hm
    have h3n : σ3.vars pN = n := (k3 pN (by simp)).trans hn
    have h3p : σ3.vars pP = p := (k3 pP (by simp)).trans hp
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fine, ph, outE, workE, mnE, npE, mpE, evalN, Bop.apply, he3, h3m, h3n, h3p,
        Nat.mul_add] <;>
      (repeat' apply And.intro) <;> omega
  let σ4 := Problem18IMPAssignments20261002.applyValues setupList v σ3
  have hr4 : Run W (Problem18IMPAssignments20261002.program setupList) σ3 σ4
      (Problem18IMPAssignments20261002.cost setupList) :=
    Problem18IMPAssignments20261002.run_assignments setupList v σ3 hv setup_independent
  have harr4 : σ4.arrs = σ3.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have k4 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail, pL, pR, pO, pM, pN, pP],
      σ4.vars x = σ3.vars x := by
    intro x hx
    apply Problem18IMPAssignments20261002.applyValues_vars
    intro hx'
    exact setup_fresh2 x hx' hx
  have h3m : σ3.vars pM = m := (k3 pM (by simp)).trans hm
  have h3n : σ3.vars pN = n := (k3 pN (by simp)).trans hn
  have h3p : σ3.vars pP = p := (k3 pP (by simp)).trans hp
  have s4 : σ4.vars canonical.aBase = F.e + 1 + F.e * 0 ∧
      σ4.vars canonical.bBase = F.e + 1 + F.e * (m * n) ∧
      σ4.vars canonical.outBase = F.e + 1 + F.e * (m * n + n * p) ∧
      σ4.vars Problem18IMPMatrixProductLoop20261001.workBase =
        F.e + 1 + F.e * (m * n + n * p + m * p) ∧
      σ4.vars Problem18IMPMatrixProductLoop20261001.rows = m ∧
      σ4.vars Problem18IMPMatrixDot20261001.count = n ∧
      σ4.vars Problem18IMPMatrixProductLoop20261001.columns = p ∧
      σ4.vars mWS = F.e + 1 ∧ σ4.vars canonical.exp = 0 := by
    have he3' : σ3.vars "P18.e" = F.e := he3
    simp only [σ4, v, setupList, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [he3', ph, outE, workE, mnE, npE, mpE, evalN, Bop.apply, he3,
      h3m, h3n, h3p, canonical, Problem18IMPMatrixProductLoop20261001.workBase,
      Problem18IMPMatrixProductLoop20261001.rows, Problem18IMPMatrixDot20261001.count,
      Problem18IMPMatrixProductLoop20261001.columns, mWS]
  obtain ⟨sA, sB, sO, sW, sRo, sCo, sCl, sWS, sEx⟩ := s4
  have hV4 : ValidMemory F W σ4 :=
    valid_applyValues F setupList v hV3 (by decide)
  have hG4 : Glob F W Sn bankLen σ4 := Glob.transfer F hG3 (k4 _ (by simp)) (k4 _ (by simp))
    (k4 _ (by simp)) (fun _ => by rw [harr4]) (fun _ => by rw [harr4])
  have hSl4 : Slots F canonical mWS Sn W σ4 :=
    Mathproof.Problem18PairLargeFinalEval20261004.slots_of_valid F hV4
      (by rw [harr4]; exact hG3.mem_len) sWS (by rw [k4 _ (by simp)]; exact hG3.mod_reg)
      (by rw [harr4]; exact hG3.scratch_fit) (by rw [sEx]; omega) (by omega) mWS_reg
  have hpk : Problem18IMPRectangularProductLayout20261002.Packed F W m n p σ4 := {
    valid := hV4, rows_eq := sRo, inner_eq := sCo, cols_eq := sCl,
    rows_pos := hm1, inner_pos := hn1, cols_pos := hp1,
    rows_word := by omega, inner_word := by omega, cols_word := by omega,
    output_word := by omega, exponent := by rw [sEx]; omega,
    modulus_before := by rw [sA, k4 _ (by simp), hG3.mod_reg]; omega,
    left_before := by rw [sA, sB]; omega,
    right_before := by rw [sB, sO, Nat.mul_add]; omega,
    output_before := by rw [sO, sW, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega,
    work_fit := by
      rw [sW, harr4, hG3.mem_len, Nat.mul_add, Nat.mul_add]; omega }
  obtain ⟨σ5, hr5, hV5, -, hprod, hfr5, hk5, hl5, hi5, ho5⟩ :=
    Problem18P34AssemblyMatrixProduct20261003.run F σ4 hpk hSl4 (by decide)
  have k5 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail, pL, pR, pO, pM, pN, pP],
      σ5.vars x = σ3.vars x := by
    intro x hx
    rw [hk5 x (loop_keeps x (by revert hx x; decide)), k4 x hx]
  have hG5 : Glob F W Sn bankLen σ5 := by
    apply Glob.transfer F hG4
    · rw [hk5 _ (loop_keeps _ (by simp))]
    · rw [hk5 _ (loop_keeps _ (by simp))]
    · rw [hk5 _ (loop_keeps _ (by simp))]
    · intro i
      have hi := i.isLt
      apply hfr5
      · rw [harr4, hG3.mem_len]; omega
      · left; rw [sO]; omega
      · left; rw [sW]; omega
    · exact hl5
  have hlen4 : (σ4.arrs canonical.mem).length = F.e + 1 + Sn * F.e := by
    rw [harr4]; exact hG3.mem_len
  -- the product values
  have hOut : MemVals F σ5 (F.e + 1 + F.e * (m * n + n * p)) (m * p) (prodVal fL fR n p) := by
    intro t ht
    obtain ⟨i, j, rfl⟩ := decomp2 ht
    have h := congrFun (congrFun hprod i) j
    simp only [Problem18IMPMatrixMemory20261001.matrix, Problem18IMPMatrixMemory20261001.address,
      sO, sA, sB, Matrix.mul_apply] at h
    rw [h]
    unfold prodVal
    rw [idx2_div j.isLt, idx2_mod j.isLt]
    apply Finset.sum_congr rfl
    intro k _
    have hsl : ∀ base, slice F σ4 canonical base = slice F σ3 canonical base := by
      intro base; unfold slice; rw [harr4]
    rw [hsl, hsl, hM2' (i.val * n + k.val) (idx2_lt i.isLt k.isLt),
      hM3 (k.val * p + j.val) (idx2_lt k.isLt j.isLt)]
  -- store
  have he5 : σ5.vars canonical.e = F.e := (k5 _ (by simp)).trans he3
  have h5m : σ5.vars pM = m := (k5 pM (by simp)).trans h3m
  have h5n : σ5.vars pN = n := (k5 pN (by simp)).trans h3n
  have h5p : σ5.vars pP = p := (k5 pP (by simp)).trans h3p
  have eS5 : outE.evalB W σ5 = some (F.e + 1 + F.e * (m * n + n * p)) := by
    have := evalB_fine (B := W) (σ := σ5) outE
      (by simp only [Fine, outE, ph, mnE, npE, evalN, Bop.apply, he5, h5m, h5n, h5p, Nat.mul_add]
          (repeat' apply And.intro) <;> omega)
    simpa [outE, ph, mnE, npE, evalN, he5, h5m, h5n, h5p] using this
  have eO5 : (Expr.var pO).evalB W σ5 = some o := by
    have h5o : σ5.vars pO = o := ((k5 pO (by simp)).trans (k3 pO (by simp))).trans ho
    rw [← h5o]; exact evalB_var (by rw [h5o]; omega)
  have eN5 : (wo mpE).evalB W σ5 = some (F.e * (m * p)) := by
    have := evalB_fine (B := W) (σ := σ5) (wo mpE)
      (by simp only [Fine, wo, mpE, evalN, Bop.apply, he5, h5m, h5p]; omega)
    simpa [wo, mpE, evalN, he5, h5m, h5p] using this
  have hw5 : σ5.arrs work = σ.arrs work := by
    rw [(run_frame hr5).2.1 work (by
      intro h; rcases loop_arrays work h with h' | h' <;> exact absurd h' (by decide)), harr4,
      ha3 _ work_ne_mem, ha2 _ work_ne_mem, ha1 _ work_ne_mem]
  obtain ⟨σ6, hr6, hG6, hW6, hf6, hl6, hv6, ha6, hi6, ho6⟩ := storeA_run F work work_ne_mem
    work_ne_bank hG5 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    eS5 eO5 eN5 hOut (fun j hj => hV5.coefficients _ (by rw [hl5, hlen4]; rw [Nat.mul_add] at *; omega))
    (by rw [Nat.mul_add] at *; omega) (by rw [hw5]; exact hS.wlen) hwW hofit
  have hrun := hr1.seq (hr2.seq (hr3.seq (hr4.seq (hr5.seq hr6))))
  refine ⟨σ6, hrun.mono ?_, ?_, hW6, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · simp only [prodCost, outE, ph, wo, mnE, npE, mpE, Expr.size]; omega
  · refine FState.transfer F hS hG6 ?_ (by rw [hl6, hS.wlen])
    rw [hv6 _ (by decide), k5 _ (by simp), k3 _ (by simp)]
  · intro j hj; rw [hf6 j hj, hw5]
  · intro arr h1 h2 h3
    rw [ha6 arr h3, (run_frame hr5).2.1 arr (by
      intro h; rcases loop_arrays arr h with h' | h' <;> contradiction), harr4,
      ha3 _ h1, ha2 _ h1, ha1 _ h1]
  · rw [hi6, hi5, Problem18IMPAssignments20261002.applyValues_inp, hi3, hi2, hi1]
  · rw [ho6, ho5, Problem18IMPAssignments20261002.applyValues_out, ho3, ho2, ho1]

end Run

end Mathproof.Problem18PairLargeMidProd20261004
end

-- Module 1565/1686: Mathproof.Meta.Problem18PairLargeMidGram20261004
section
/-!
# PAIR-LARGE-MID: the Gram scalar stage

`gramCore`: for an `n × n` matrix `Z` stored row-major in the bank at `gZ`
(`n` in register `gN`), compute in the work array

* `work[0..)      = Z`,
* `work[e·n²..)   = Z^ex` (entrywise, `ex = if u then q else 1`, read from the registers
  `P18.pair.mid.u`, `P18.pair.mid.q`),
* `work[2e·n²..)  = Z^ex ∘ Z`, `work[3e·n²..) = 1` (n ones),
* `work[e(3n²+n)..) = 1ᵀ (Z^ex ∘ Z)` whose entry 0 is `rawGram u q Z`,

and copy that scalar into the bank at `gD`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeMidGram20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004
open Mathproof.Problem18PairLargeMidMath20261004 Mathproof.Problem18PairLargeMidProd20261004
open Problem18LargeRootDecision20261001

/-! ## Tools -/

section Tools
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem FState.applyValues {W Sn bankLen workLen : Nat} (xs : List (String × Expr))
    (v : Expr → Nat) {σ : Env} (h : FState F W Sn bankLen workLen σ)
    (hx : ∀ x ∈ xs.map Prod.fst, x ∉ [canonical.e, canonical.p, canonical.modBase, memTail]) :
    FState F W Sn bankLen workLen (Problem18IMPAssignments20261002.applyValues xs v σ) := by
  have hk : ∀ y ∈ [canonical.e, canonical.p, canonical.modBase, memTail],
      (Problem18IMPAssignments20261002.applyValues xs v σ).vars y = σ.vars y := by
    intro y hy
    apply Problem18IMPAssignments20261002.applyValues_vars
    intro hy'; exact hx y hy' hy
  refine FState.transfer F h (Glob.transfer F h.glob (hk _ (by simp)) (hk _ (by simp))
    (hk _ (by simp)) (fun _ => by simp) (fun _ => by simp)) (hk _ (by simp)) (by simp)

/-- Work words into the bank. -/
theorem toBank_run {W Sn bankLen workLen : Nat} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) {s d n : Expr} {sv dv nv : Nat} {v : Nat → K}
    (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB W σ = some sv) (hd : d.evalB W σ = some dv)
    (hn : n.evalB W σ = some (F.e * nv))
    (hv : Vals F work σ sv nv v) (hsl : sv + F.e * nv ≤ workLen)
    (hdl : dv + F.e * nv ≤ bankLen) :
    ∃ τ, Run W (copyBlock work bank s d n) σ τ
        (20 * (F.e * nv) + 13 + s.size + d.size + n.size) ∧
      FState F W Sn bankLen workLen τ ∧ Vals F bank τ dv nv v ∧
      (∀ j, (j < dv ∨ dv + F.e * nv ≤ j) → (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ bank → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hG := hS.glob
  have hB2 : 1 < W := by have := hS.mem_lt; have := F.degree_pos; pomega
  have hlt := vals_lt F hv
  have hpW := hS.p_lt
  obtain ⟨τ, hr, hvv, ha, hl, hdata, hi, ho⟩ := copyBlock_run (B := W) work bank
    work_ne_bank σ hcs hcd hcn hs hd hn (by rw [hS.wlen]; exact hsl)
    (by rw [hG.bank_len]; exact hdl) (by rw [hS.wlen]; exact hS.wword)
    (by rw [hG.bank_len]; exact hG.bank_word) (by intro j hj; have := hlt j hj; pomega) hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail], x ∉ wcRegs := by
    decide
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hvv _ (hregs _ (by simp))) (hvv _ (hregs _ (by simp))) (hvv _ (hregs _ (by simp)))
    (by intro i; rw [ha canonical.mem (Ne.symm bank_ne_mem)])
    (by intro a; by_cases ha' : a = bank
        · subst ha'; exact hl
        · rw [ha a ha'])
  refine ⟨τ, hr, FState.transfer F hS hG' (hvv _ (hregs _ (by simp)))
      (by rw [ha _ work_ne_bank]), vals_of_data F hv hdata, ?_, hvv, ha, hi, ho⟩
  intro j hj; rw [hdata, if_neg (by pomega)]

end Tools

/-! ## Program -/

def gN : String := "P18.pair.mid.gN"
def gZ : String := "P18.pair.mid.gZ"
def gD : String := "P18.pair.mid.gD"
def mU : String := "P18.pair.mid.u"
def mQ : String := "P18.pair.mid.q"

def gnn : Expr := .mul (.var gN) (.var gN)
def g2 : Expr := .add gnn gnn
def g3 : Expr := .add g2 gnn
def g3n : Expr := .add g3 (.var gN)
def exE : Expr := .add (.mul (.var mU) (.var mQ)) (.sub (.lit 1) (.var mU))

def gramProdSetup : List (String × Expr) :=
  [(pL, wo g3), (pR, wo g2), (pO, wo g3n), (pM, .lit 1), (pN, .var gN), (Mathproof.Problem18PairLargeMidProd20261004.pP, .var gN)]

def gramCore : Com :=
  .seq (.assign canonical.exp exE) <|
  .seq (copyBlock bank work (.var gZ) (.lit 0) (wo gnn)) <|
  .seq (opCall .power (.lit 0) (.lit 0) (wo gnn) gnn (.lit 1) (.lit 0)) <|
  .seq (opCall .multiply (wo gnn) (.lit 0) (wo g2) gnn gnn (.lit 1)) <|
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (opCall .power (.lit 0) (.lit 0) (wo g3) (.var gN) (.lit 1) (.lit 0)) <|
  .seq (Problem18IMPAssignments20261002.program gramProdSetup) <|
  .seq (prodStage work work) <|
    copyBlock work bank (wo g3n) (.var gD) (.var canonical.e)

theorem gramProdSetup_reads : ∀ p ∈ gramProdSetup, ∀ x ∈ reads p.2, x ∈ [gN, canonical.e] := by
  decide

theorem gramProdSetup_targets : ∀ p ∈ gramProdSetup, p.1 ∉ [gN, canonical.e] := by decide

theorem gramProdSetup_independent :
    Problem18IMPAssignments20261002.Independent gramProdSetup := by
  intro p hp q hq
  apply noVar_of_reads
  intro h
  exact gramProdSetup_targets p hp (gramProdSetup_reads q hq _ h)

theorem gramProdSetup_fresh : ∀ x ∈ gramProdSetup.map Prod.fst,
    x ∉ [canonical.e, canonical.p, canonical.modBase, memTail, gN, gZ, gD, mU, mQ] := by decide

/-- Registers of the stage that the reused machines never write. -/
def gKeep : List String := [gN, gZ, gD, mU, mQ, memTail]

theorem keep_wc : ∀ x ∈ gKeep, x ∉ wcRegs := by decide

section Run
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def gramCost (Sn n x : Nat) : Nat :=
  (1 + exE.size) + (20 * (F.e * (n * n)) + 13 + 1 + 1 + (wo gnn).size) +
  (setOpCost (.lit 0) (.lit 0) (wo gnn) gnn (.lit 1) (.lit 0) +
    opCost F Sn .power x (n * n) 1) +
  (setOpCost (wo gnn) (.lit 0) (wo g2) gnn gnn (.lit 1) +
    opCost F Sn .multiply x (n * n) (n * n)) + 2 +
  (setOpCost (.lit 0) (.lit 0) (wo g3) (.var gN) (.lit 1) (.lit 0) +
    opCost F Sn .power 0 n 1) +
  Problem18IMPAssignments20261002.cost gramProdSetup + prodCost F Sn 1 n n +
  (20 * (F.e * 1) + 13 + (wo g3n).size + 1 + 1)

theorem exE_eval (u : Bool) (q : Nat) (σ : Env) (hu : σ.vars mU = if u then 1 else 0)
    (hq : σ.vars mQ = q) : evalN σ exE = ex u q := by
  simp only [exE, evalN, Bop.apply, hu, hq, ex]
  cases u <;> simp

theorem gram_run {W Sn bankLen workLen n zo dO : Nat} {u : Bool} {q : Nat} (hn0 : 0 < n)
    (Z : Matrix (Fin n) (Fin n) K) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (hn : σ.vars gN = n) (hz : σ.vars gZ = zo) (hd : σ.vars gD = dO)
    (hu : σ.vars mU = if u then 1 else 0) (hq : σ.vars mQ = q) (hqW : q + 1 < W)
    (hvZ : Vals F bank σ zo (n * n) (flat2 Z))
    (hzfit : zo + F.e * (n * n) ≤ bankLen) (hdfit : dO + F.e ≤ bankLen)
    (hwork : F.e * (3 * (n * n) + 2 * n) ≤ workLen)
    (hcap : 3 * (n * n) + 2 * n + 3 ≤ Sn) :
    ∃ τ, Run W gramCore σ τ (gramCost F Sn n (ex u q)) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F work τ (F.e * (n * n)) (n * n) (fun i => flat2 Z i ^ ex u q) ∧
      Vals F work τ (F.e * (3 * (n * n) + n)) 1 (fun _ => rawGram hn0 u q Z) ∧
      Vals F bank τ dO 1 (fun _ => rawGram hn0 u q Z) ∧
      (∀ j, (j < dO ∨ dO + F.e ≤ j) → (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work → arr ≠ bank →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites gramCore → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hbW := hS.glob.bank_word
  have hmW := hS.mem_lt
  have hnn1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnle : n ≤ n * n := Nat.le_mul_of_pos_right _ hn0
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hwE : F.e * (n * n) + F.e * (n * n) + F.e * (n * n) + F.e * n + F.e * n ≤ workLen := by
    have : F.e * (3 * (n * n) + 2 * n) = F.e * (n * n) + F.e * (n * n) + F.e * (n * n) +
      F.e * n + F.e * n := by ring
    pomega
  have hnnE : n * n ≤ F.e * (n * n) := Nat.le_mul_of_pos_left _ he
  have hnE : n ≤ F.e * n := Nat.le_mul_of_pos_left _ he
  have heNN : F.e ≤ F.e * (n * n) := Nat.le_mul_of_pos_right _ (by pomega)
  have heN : F.e ≤ F.e * n := Nat.le_mul_of_pos_right _ hn0
  have hexq : ex u q ≤ q + 1 := by cases u <;> simp [ex] <;> pomega
  -- step 0: exp := ex
  have hex0 : exE.evalB W σ = some (ex u q) := by
    rw [← exE_eval u q σ hu hq]
    apply evalB_fine
    simp only [Fine, exE, evalN, Bop.apply, hu, hq]
    cases u <;> simp <;> pomega
  let σ0 := σ.setVar canonical.exp (ex u q)
  have r0 : Run W (.assign canonical.exp exE) σ σ0 (1 + exE.size) := Run.assign hex0
  have hS0 : FState F W Sn bankLen workLen σ0 :=
    FState.setVar F hS _ _ (by decide) (by decide) (by decide) (by decide)
  have k0 : ∀ x ∈ gKeep, σ0.vars x = σ.vars x := by
    intro x hx; simp only [σ0, vars_setVar]; rw [if_neg (by revert hx x; decide)]
  have e0 : σ0.vars canonical.e = F.e := hS0.glob.e_reg
  -- step 1: Z into work[0..)
  have ez1 : (Expr.var gZ).evalB W σ0 = some zo := by
    have h : σ0.vars gZ = zo := (k0 gZ (by simp [gKeep])).trans hz
    rw [← h]; exact evalB_var (by rw [h]; pomega)
  have en1 : (wo gnn).evalB W σ0 = some (F.e * (n * n)) := by
    have h : σ0.vars gN = n := (k0 gN (by simp [gKeep])).trans hn
    have := evalB_fine (B := W) (σ := σ0) (wo gnn)
      (by simp only [Fine, wo, gnn, evalN, Bop.apply, e0, h]; pomega)
    simpa [wo, gnn, evalN, e0, h] using this
  obtain ⟨τ1, r1, hS1, hv1, hf1, hk1, ha1, hi1, ho1⟩ := bankCopy_run F hS0
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    ez1 (evalB_lit (σ := σ0) (n := 0) (by pomega)) en1 (vals_eq F hvZ rfl) hzfit (by pomega)
  have k1 : ∀ x ∈ gKeep, τ1.vars x = σ.vars x :=
    fun x hx => (hk1 x (keep_wc x hx)).trans (k0 x hx)
  have e1 : τ1.vars canonical.e = F.e := hS1.glob.e_reg
  have n1 : τ1.vars gN = n := (k1 gN (by simp [gKeep])).trans hn
  have x1 : τ1.vars canonical.exp = ex u q := by
    rw [hk1 _ (by decide)]; simp [σ0]
  -- step 2: Zp = Z^ex into work[e n²..)
  obtain ⟨τ2, r2, hS2, hv2, hf2, ha2, hk2, hi2, ho2⟩ := opCall_run F .power
    (.lit 0) (.lit 0) (wo gnn) gnn (.lit 1) (.lit 0)
    (av := 0) (bv := 0) (ov := F.e * (n * n)) (nv := n * n) (bcv := 1) (bsv := 0)
    (va := flat2 Z) (vb := flat2 Z) hS1 (by decide)
    (by simp only [Fine]; pomega) (by simp only [Fine]; pomega)
    (by simp only [Fine, wo, gnn, evalN, Bop.apply, e1, n1]; pomega)
    (by simp only [Fine, gnn, evalN, Bop.apply, n1]; pomega)
    (by simp only [Fine]; pomega) (by simp only [Fine]; pomega)
    rfl rfl (by simp [wo, gnn, evalN, e1, n1]) (by simp [gnn, evalN, n1]) rfl rfl
    (Or.inr ⟨rfl, rfl⟩) hnn1 hv1 (by intro i hi t; exact hv1 i (by pomega) t)
    (by pomega) (by pomega) (by pomega) (by pomega) (by rw [x1]; pomega)
  rw [x1] at hv2
  have k2 : ∀ x ∈ gKeep, τ2.vars x = σ.vars x :=
    fun x hx => (hk2 x (by revert hx x; decide)).trans (k1 x hx)
  have e2 : τ2.vars canonical.e = F.e := hS2.glob.e_reg
  have n2 : τ2.vars gN = n := (k2 gN (by simp [gKeep])).trans hn
  have x2 : τ2.vars canonical.exp = ex u q := by
    rw [hk2 _ (by decide), x1]
  have vz2 : Vals F work τ2 0 (n * n) (flat2 Z) := vals_keep F hv1 hf2 (by pomega)
  -- step 3: E = Zp ∘ Z into work[2 e n²..)
  obtain ⟨τ3, r3, hS3, hv3, hf3, ha3, hk3, hi3, ho3⟩ := opCall_run F .multiply
    (wo gnn) (.lit 0) (wo g2) gnn gnn (.lit 1)
    (av := F.e * (n * n)) (bv := 0) (ov := F.e * (n * n + n * n)) (nv := n * n) (bcv := n * n)
    (bsv := 1)
    (va := fun i => Primitive.value .power (ex u q) (flat2 Z i) (flat2 Z (0 * i)))
    (vb := flat2 Z) hS2 (by decide)
    (by simp only [Fine, wo, gnn, evalN, Bop.apply, e2, n2]; pomega) (by simp only [Fine]; pomega)
    (by simp only [Fine, wo, g2, gnn, evalN, Bop.apply, e2, n2, Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine, gnn, evalN, Bop.apply, n2]; pomega)
    (by simp only [Fine, gnn, evalN, Bop.apply, n2]; pomega) (by simp only [Fine]; pomega)
    (by simp [wo, gnn, evalN, e2, n2]) rfl (by simp [wo, g2, gnn, evalN, e2, n2])
    (by simp [gnn, evalN, n2]) (by simp [gnn, evalN, n2]) rfl
    (Or.inl ⟨rfl, rfl⟩) hnn1 hv2 vz2
    (by pomega) (by pomega) (by rw [Nat.mul_add]; pomega) (by pomega) (by rw [x2]; pomega)
  rw [x2] at hv3
  have k3 : ∀ x ∈ gKeep, τ3.vars x = σ.vars x :=
    fun x hx => (hk3 x (by revert hx x; decide)).trans (k2 x hx)
  have e3 : τ3.vars canonical.e = F.e := hS3.glob.e_reg
  have n3 : τ3.vars gN = n := (k3 gN (by simp [gKeep])).trans hn
  have vz3 : Vals F work τ3 0 (n * n) (flat2 Z) :=
    vals_keep F vz2 hf3 (by rw [Nat.mul_add]; pomega)
  have vp3 : Vals F work τ3 (F.e * (n * n)) (n * n)
      (fun i => Primitive.value .power (ex u q) (flat2 Z i) (flat2 Z (0 * i))) :=
    vals_keep F hv2 hf3 (by rw [Nat.mul_add]; pomega)
  -- step 4: exp := 0, ones
  let τ3' := τ3.setVar canonical.exp 0
  have r3' : Run W (.assign canonical.exp (.lit 0)) τ3 τ3' 2 := Run.assign (evalB_lit (by pomega))
  have hS3' : FState F W Sn bankLen workLen τ3' :=
    FState.setVar F hS3 _ _ (by decide) (by decide) (by decide) (by decide)
  have e3' : τ3'.vars canonical.e = F.e := hS3'.glob.e_reg
  have n3' : τ3'.vars gN = n := by simp only [τ3', vars_setVar]; rw [if_neg (by decide)]; exact n3
  obtain ⟨τ4, r4, hS4, hv4, hf4, ha4, hk4, hi4, ho4⟩ := opCall_run F .power
    (.lit 0) (.lit 0) (wo g3) (.var gN) (.lit 1) (.lit 0)
    (av := 0) (bv := 0) (ov := F.e * (n * n + n * n + n * n)) (nv := n) (bcv := 1) (bsv := 0)
    (va := flat2 Z) (vb := flat2 Z) hS3' (by decide)
    (by simp only [Fine]; pomega) (by simp only [Fine]; pomega)
    (by simp only [Fine, wo, g3, g2, gnn, evalN, Bop.apply, e3', n3', Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine, n3']; pomega)
    (by simp only [Fine]; pomega) (by simp only [Fine]; pomega)
    rfl rfl (by simp [wo, g3, g2, gnn, evalN, e3', n3']) (by simp [evalN, n3']) rfl rfl
    (Or.inr ⟨rfl, rfl⟩) (by pomega) (by intro i hi t; exact vz3 i (Nat.lt_of_lt_of_le hi (Nat.le_mul_self n)) t)
    (by intro i hi t; exact vz3 i (by pomega) t)
    (by pomega) (by pomega) (by rw [Nat.mul_add, Nat.mul_add]; pomega) (by pomega)
    (by simp [τ3']; pomega)
  have x4 : τ3'.vars canonical.exp = 0 := by simp [τ3']
  rw [x4] at hv4
  have k4 : ∀ x ∈ gKeep, τ4.vars x = σ.vars x := by
    intro x hx
    rw [hk4 x (by revert hx x; decide)]
    simp only [τ3', vars_setVar]; rw [if_neg (by revert hx x; decide)]; exact k3 x hx
  have e4 : τ4.vars canonical.e = F.e := hS4.glob.e_reg
  have n4 : τ4.vars gN = n := (k4 gN (by simp [gKeep])).trans hn
  have ve4 : Vals F work τ4 (F.e * (n * n + n * n)) (n * n)
      (fun i => Primitive.value .multiply (ex u q)
        (Primitive.value .power (ex u q) (flat2 Z i) (flat2 Z (0 * i))) (flat2 Z (1 * i))) :=
    vals_keep F (vals_eq F hv3 rfl) hf4 (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
  -- step 5: product registers
  let v5 : Expr → Nat := evalN τ4
  have hv5 : ∀ p ∈ gramProdSetup, p.2.evalB W τ4 = some (v5 p.2) := by
    intro p hp
    apply evalB_fine
    simp only [gramProdSetup, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fine, wo, g3n, g3, g2, gnn, evalN, Bop.apply, e4, n4, Nat.mul_add] <;>
      (repeat' apply And.intro) <;> pomega
  let τ5 := Problem18IMPAssignments20261002.applyValues gramProdSetup v5 τ4
  have r5 : Run W (Problem18IMPAssignments20261002.program gramProdSetup) τ4 τ5
      (Problem18IMPAssignments20261002.cost gramProdSetup) :=
    Problem18IMPAssignments20261002.run_assignments gramProdSetup v5 τ4 hv5
      gramProdSetup_independent
  have hS5 : FState F W Sn bankLen workLen τ5 :=
    FState.applyValues F gramProdSetup v5 hS4 (by
      intro x hx hx'
      apply gramProdSetup_fresh x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl <;> simp)
  have harr5 : τ5.arrs = τ4.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have k5 : ∀ x ∈ gKeep, τ5.vars x = σ.vars x := by
    intro x hx
    rw [Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ (fun h' =>
      gramProdSetup_fresh x h' (by
        simp only [gKeep, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))]
    exact k4 x hx
  have s5 : τ5.vars pL = F.e * (n * n + n * n + n * n) ∧
      τ5.vars pR = F.e * (n * n + n * n) ∧
      τ5.vars pO = F.e * (n * n + n * n + n * n + n) ∧
      τ5.vars pM = 1 ∧ τ5.vars pN = n ∧ τ5.vars Mathproof.Problem18PairLargeMidProd20261004.pP = n := by
    have he4' : τ4.vars "P18.e" = F.e := e4
    have hn4' : τ4.vars "P18.pair.mid.gN" = n := n4
    simp only [τ5, v5, gramProdSetup, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [he4', hn4', wo, g3n, g3, g2, gnn, evalN, Bop.apply,
      canonical, gN, pL, pR, pO, pM, pN, Mathproof.Problem18PairLargeMidProd20261004.pP]
  obtain ⟨sL, sR, sO, sM, sN, sP⟩ := s5
  -- step 6: the 1 × n by n × n product
  obtain ⟨τ6, r6, hS6, hv6, hf6, ha6, hk6, hi6, ho6⟩ := prodStage_run F work work work_ne_mem
    work_ne_mem (fL := fun i => Primitive.value .power 0 (flat2 Z i) (flat2 Z (0 * i)))
    (fR := fun i => Primitive.value .multiply (ex u q)
        (Primitive.value .power (ex u q) (flat2 Z i) (flat2 Z (0 * i))) (flat2 Z (1 * i)))
    hS5 sL sR sO sM sN sP (le_refl 1) (by pomega) (by pomega) hS5.wlen hWw hS5.wlen hWw
    (by rw [Nat.one_mul]; exact vals_eq F hv4 (by rw [harr5]))
    (vals_eq F ve4 (by rw [harr5]))
    (by rw [Nat.one_mul, Nat.mul_add, Nat.mul_add]; pomega)
    (by rw [Nat.mul_add]; pomega)
    (by rw [Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by pomega)
  have k6 : ∀ x ∈ gKeep, τ6.vars x = σ.vars x :=
    fun x hx => (hk6 x (by revert hx x; decide)).trans (k5 x hx)
  have e6 : τ6.vars canonical.e = F.e := hS6.glob.e_reg
  have n6 : τ6.vars gN = n := (k6 gN (by simp [gKeep])).trans hn
  have hgram : prodVal (fun i => Primitive.value .power 0 (flat2 Z i) (flat2 Z (0 * i)))
      (fun i => Primitive.value .multiply (ex u q)
        (Primitive.value .power (ex u q) (flat2 Z i) (flat2 Z (0 * i))) (flat2 Z (1 * i)))
      n n 0 = rawGram hn0 u q Z := by
    rw [gram_eq hn0 u q Z]
    simp [prodVal, Primitive.value]
  have vd6 : Vals F work τ6 (F.e * (n * n + n * n + n * n + n)) 1
      (fun _ => rawGram hn0 u q Z) := by
    have := vals_one F hv6 0 (by pomega)
    rw [Nat.mul_zero, Nat.add_zero] at this
    exact vals_congr_fun F this (fun _ _ => hgram)
  -- step 7: into the bank
  have es7 : (wo g3n).evalB W τ6 = some (F.e * (n * n + n * n + n * n + n)) := by
    have := evalB_fine (B := W) (σ := τ6) (wo g3n)
      (by simp only [Fine, wo, g3n, g3, g2, gnn, evalN, Bop.apply, e6, n6, Nat.mul_add]
          (repeat' apply And.intro) <;> pomega)
    simpa [wo, g3n, g3, g2, gnn, evalN, e6, n6] using this
  have ed7 : (Expr.var gD).evalB W τ6 = some dO := by
    have h : τ6.vars gD = dO := (k6 gD (by simp [gKeep])).trans hd
    rw [← h]; exact evalB_var (by rw [h]; pomega)
  have ee7 : (Expr.var canonical.e).evalB W τ6 = some (F.e * 1) := by
    rw [Nat.mul_one, ← e6]; exact evalB_var (by rw [e6]; pomega)
  obtain ⟨τ7, r7, hS7, hv7, hf7, hk7, ha7, hi7, ho7⟩ := toBank_run F hS6
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) es7 ed7 ee7 vd6
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega) (by pomega)
  have hrun := r0.seq (r1.seq (r2.seq (r3.seq (r3'.seq (r4.seq (r5.seq (r6.seq r7)))))))
  refine ⟨τ7, hrun.mono ?_, hS7, ?_, ?_, ?_, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · rw [x1, x2, x4]
    simp only [gramCost, Expr.size]; pomega
  · -- Zp survives
    have h6 : Vals F work τ6 (F.e * (n * n)) (n * n)
        (fun i => Primitive.value .power (ex u q) (flat2 Z i) (flat2 Z (0 * i))) :=
      vals_keep F (vals_eq F (vals_keep F vp3 hf4 (by rw [Nat.mul_add, Nat.mul_add]; pomega))
        (by rw [harr5])) hf6 (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul]; pomega)
    exact vals_congr_fun F (vals_eq F h6 (ha7 _ work_ne_bank)) (fun i _ => by simp [Primitive.value])
  · rw [show 3 * (n * n) + n = n * n + n * n + n * n + n by ring]
    exact vals_eq F vd6 (ha7 _ work_ne_bank)
  · exact hv7
  · intro j hj
    rw [hf7 j (by simpa using hj)]
    rw [ha6 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank), harr5,
      ha4 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank)]
    show (τ3.arrs bank).getD j 0 = _
    rw [ha3 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank),
      ha2 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank), ha1 _ (Ne.symm work_ne_bank)]
    rfl
  · intro arr h1 h2 h3 h4
    rw [ha7 arr h4, ha6 arr h1 h2 h3, harr5, ha4 arr h1 h2 h3]
    show τ3.arrs arr = σ.arrs arr
    rw [ha3 arr h1 h2 h3, ha2 arr h1 h2 h3, ha1 arr h3]; rfl
  · rw [hi7, hi6, Problem18IMPAssignments20261002.applyValues_inp, hi4]
    show τ3.inp = σ.inp
    rw [hi3, hi2, hi1]; rfl
  · rw [ho7, ho6, Problem18IMPAssignments20261002.applyValues_out, ho4]
    show τ3.out = σ.out
    rw [ho3, ho2, ho1]; rfl

end Run

end Mathproof.Problem18PairLargeMidGram20261004
end

-- Module 1566/1686: Mathproof.Meta.Problem18PairLargeMidUndo20261004
section
/-!
# PAIR-LARGE-MID: the UNDO stage

`undoProgram`: with `X` (`b × b`, row-major, bank at `mX`) and `T` (sorted target
tensor, PAIR-LARGE's `TensorAt` layout, bank at `mT`):

1. `dx := rawGram hb u q X` (`gramCore`), stored to the bank at `mDx`;
2. `M := X^ex * dx⁻¹` entrywise (`opCall .inverse`, `opCall .multiply`);
3. `T' := T_(ca × b) * M` (`prodStage bank work`), stored to the bank at `mTp`.

Under the first Gram identity (`PairLargeSemantic.first_gram`), `T' = undoFirst T X`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeMidUndo20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Problem18ClaudeIMPSlots20261001
open Problem18OrthogonalAssembly (RectTensor)
open Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004
open Mathproof.Problem18PairLargeMidMath20261004 Mathproof.Problem18PairLargeMidGram20261004

abbrev qL := Mathproof.Problem18PairLargeMidProd20261004.pL
abbrev qR := Mathproof.Problem18PairLargeMidProd20261004.pR
abbrev qO := Mathproof.Problem18PairLargeMidProd20261004.pO
abbrev qM := Mathproof.Problem18PairLargeMidProd20261004.pM
abbrev qN := Mathproof.Problem18PairLargeMidProd20261004.pN
abbrev qP := Mathproof.Problem18PairLargeMidProd20261004.pP

/-- Input registers set by PAIR-LARGE. -/
def mA : String := "P18.pair.mid.a"
def mB : String := "P18.pair.mid.b"
def mC : String := "P18.pair.mid.c"
def mX : String := "P18.pair.mid.X"
def mT : String := "P18.pair.mid.T"
def mDx : String := "P18.pair.mid.dx"
def mTp : String := "P18.pair.mid.Tp"

def dinvS : Expr := .add g3n (.var gN)
def mS : Expr := .add dinvS (.lit 1)
def tS : Expr := .add mS gnn
def caE : Expr := .mul (.var mC) (.var mA)
def cabE : Expr := .mul caE (.var mB)

def undoGramSetup : List (String × Expr) := [(gN, .var mB), (gZ, .var mX), (gD, .var mDx)]

def undoProdSetup : List (String × Expr) :=
  [(qL, .var mT), (qR, wo mS), (qO, wo tS), (qM, caE), (qN, .var gN), (qP, .var gN)]

def undoProgram : Com :=
  .seq (Problem18IMPAssignments20261002.program undoGramSetup) <|
  .seq gramCore <|
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (opCall .inverse (wo g3n) (wo g3n) (wo dinvS) (.lit 1) (.lit 1) (.lit 0)) <|
  .seq (opCall .multiply (wo gnn) (wo dinvS) (wo mS) gnn (.lit 1) (.lit 0)) <|
  .seq (Problem18IMPAssignments20261002.program undoProdSetup) <|
  .seq (Mathproof.Problem18PairLargeMidProd20261004.prodStage bank work) <|
    copyBlock work bank (wo tS) (.var mTp) (wo cabE)

theorem undoGramSetup_independent :
    Problem18IMPAssignments20261002.Independent undoGramSetup := by
  intro p hp q hq
  apply noVar_of_reads
  revert p q; decide

theorem undoProdSetup_independent :
    Problem18IMPAssignments20261002.Independent undoProdSetup := by
  intro p hp q hq
  apply noVar_of_reads
  revert p q; decide

/-- Registers this stage relies on across its sub-machines. -/
def uKeep : List String := [mA, mB, mC, mX, mT, mDx, mTp, mU, mQ, memTail]

theorem undoGramSetup_fresh : ∀ x ∈ undoGramSetup.map Prod.fst,
    x ∉ uKeep ++ [canonical.e, canonical.p, canonical.modBase] := by decide

theorem undoProdSetup_fresh : ∀ x ∈ undoProdSetup.map Prod.fst,
    x ∉ uKeep ++ [canonical.e, canonical.p, canonical.modBase, gN, gZ, gD] := by decide

section Run
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def undoCost (Sn a b c x : Nat) : Nat :=
  Problem18IMPAssignments20261002.cost undoGramSetup + gramCost F Sn b x + 2 +
  (setOpCost (wo g3n) (wo g3n) (wo dinvS) (.lit 1) (.lit 1) (.lit 0) +
    opCost F Sn .inverse 0 1 1) +
  (setOpCost (wo gnn) (wo dinvS) (wo mS) gnn (.lit 1) (.lit 0) +
    opCost F Sn .multiply 0 (b * b) 1) +
  Problem18IMPAssignments20261002.cost undoProdSetup +
  Mathproof.Problem18PairLargeMidProd20261004.prodCost F Sn (c * a) b b +
  (20 * (F.e * (c * a * b)) + 13 + (wo tS).size + 1 + (wo cabE).size)

/-- Work words used by the stage. -/
def undoWords (a b c : Nat) : Nat := 4 * (b * b) + 2 * b + 1 + c * a * b

/-- Native slots used by the stage. -/
def undoSlots (a b c : Nat) : Nat := 3 * (b * b) + 2 * b + 3 + 2 * (c * a * b)

theorem undo_run {W Sn bankLen workLen a b c xo tO dxo tpo : Nat} {u : Bool} {q : Nat}
    (hb0 : 0 < b) (X : Matrix (Fin b) (Fin b) K) (T : RectTensor a b c K) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (ha : σ.vars mA = a) (hbr : σ.vars mB = b) (hc : σ.vars mC = c)
    (hu : σ.vars mU = if u then 1 else 0) (hq : σ.vars mQ = q)
    (hx : σ.vars mX = xo) (ht : σ.vars mT = tO) (hdx : σ.vars mDx = dxo) (htp : σ.vars mTp = tpo)
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c) (hqW : q + 1 < W)
    (hvX : Vals F bank σ xo (b * b) (flat2 X)) (hT : TensorAt F bank σ tO T)
    (hxfit : xo + F.e * (b * b) ≤ bankLen) (htfit : tO + F.e * (c * (a * b)) ≤ bankLen)
    (hdxfit : dxo + F.e ≤ bankLen) (htpfit : tpo + F.e * (c * (a * b)) ≤ bankLen)
    (hsep : dxo + F.e ≤ tO ∨ tO + F.e * (c * (a * b)) ≤ dxo)
    (hsep' : dxo + F.e ≤ tpo ∨ tpo + F.e * (c * (a * b)) ≤ dxo)
    (hwork : F.e * undoWords a b c ≤ workLen) (hcap : undoSlots a b c ≤ Sn)
    (hgram : rawAdjoint u q X * X = rawGram hb0 u q X • 1) (hd : rawGram hb0 u q X ≠ 0) :
    ∃ τ, Run W undoProgram σ τ (undoCost F Sn a b c (ex u q)) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F bank τ dxo 1 (fun _ => rawGram hb0 u q X) ∧
      TensorAt F bank τ tpo (Problem18TwoIntertwinerRecovery20261001.undoFirst T X) ∧
      (∀ j, (j < dxo ∨ dxo + F.e ≤ j) → (j < tpo ∨ tpo + F.e * (c * (a * b)) ≤ j) →
        (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work → arr ≠ bank →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites undoProgram → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hbW := hS.glob.bank_word
  have hmW := hS.mem_lt
  have hb1 : 1 ≤ b := hb0
  have hbb1 : 1 ≤ b * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hca1 : 1 ≤ c * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcab1 : 1 ≤ c * a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcab : c * (a * b) = c * a * b := by ring
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hbble : b ≤ b * b := Nat.le_mul_of_pos_right _ hb0
  have hcable : c * a ≤ c * a * b := Nat.le_mul_of_pos_right _ hb0
  have hwE : F.e * (b * b) + F.e * (b * b) + F.e * (b * b) + F.e * (b * b) + F.e * b + F.e * b +
      F.e + F.e * (c * a * b) ≤ workLen := by
    have : F.e * undoWords a b c = F.e * (b * b) + F.e * (b * b) + F.e * (b * b) +
      F.e * (b * b) + F.e * b + F.e * b + F.e + F.e * (c * a * b) := by
      simp only [undoWords]; ring
    pomega
  have hbbE : b * b ≤ F.e * (b * b) := Nat.le_mul_of_pos_left _ he
  have hcabE : c * a * b ≤ F.e * (c * a * b) := Nat.le_mul_of_pos_left _ he
  have heB : F.e ≤ F.e * b := Nat.le_mul_of_pos_right _ hb0
  have hcabE' : F.e * (c * (a * b)) = F.e * (c * a * b) := by rw [hcab]
  have hcle : c ≤ c * a := Nat.le_mul_of_pos_right _ (by pomega)
  have hale : a ≤ c * a := Nat.le_mul_of_pos_left _ (by pomega)
  have hbE : b ≤ F.e * b := Nat.le_mul_of_pos_left _ he
  have hcapS : 3 * (b * b) + 2 * b + 3 + 2 * (c * a * b) ≤ Sn := hcap
  -- step 0: gram registers
  let v0 : Expr → Nat := evalN σ
  have hv0 : ∀ p ∈ undoGramSetup, p.2.evalB W σ = some (v0 p.2) := by
    intro p hp
    apply evalB_fine
    simp only [undoGramSetup, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Fine, hbr, hx, hdx] <;> pomega
  let σ0 := Problem18IMPAssignments20261002.applyValues undoGramSetup v0 σ
  have r0 : Run W (Problem18IMPAssignments20261002.program undoGramSetup) σ σ0
      (Problem18IMPAssignments20261002.cost undoGramSetup) :=
    Problem18IMPAssignments20261002.run_assignments undoGramSetup v0 σ hv0
      undoGramSetup_independent
  have hS0 : FState F W Sn bankLen workLen σ0 :=
    FState.applyValues F undoGramSetup v0 hS (by
      intro x hx hx'
      apply undoGramSetup_fresh x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl <;> simp [uKeep])
  have k0 : ∀ x ∈ uKeep, σ0.vars x = σ.vars x := by
    intro x hx
    apply Problem18IMPAssignments20261002.applyValues_vars
    intro h'; exact undoGramSetup_fresh x h' (by simp [hx])
  have s0 : σ0.vars gN = b ∧ σ0.vars gZ = xo ∧ σ0.vars gD = dxo := by
    simp only [σ0, v0, undoGramSetup, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [evalN, hbr, hx, hdx, gN, gZ, gD]
  -- step 1: gram
  obtain ⟨σ1, r1, hS1, vp1, vd1, vb1, hf1, ha1', hk1, hi1, ho1⟩ := gram_run F hb0 X hS0
    s0.1 s0.2.1 s0.2.2 ((k0 mU (by simp [uKeep])).trans hu) ((k0 mQ (by simp [uKeep])).trans hq)
    hqW (vals_eq F hvX rfl) hxfit hdxfit
    (by have : F.e * (3 * (b * b) + 2 * b) = F.e * (b * b) + F.e * (b * b) + F.e * (b * b) +
          F.e * b + F.e * b := by ring
        pomega)
    (by pomega)
  have kk1 : ∀ x ∈ uKeep, σ1.vars x = σ.vars x := by
    intro x hx; rw [hk1 x (by revert hx x; decide)]; exact k0 x hx
  have n1 : σ1.vars gN = b := by rw [hk1 _ (by decide)]; exact s0.1
  have e1 : σ1.vars canonical.e = F.e := hS1.glob.e_reg
  set d := rawGram hb0 u q X with hdef
  -- step 2: exp := 0, d⁻¹
  let σ1' := σ1.setVar canonical.exp 0
  have r1' : Run W (.assign canonical.exp (.lit 0)) σ1 σ1' 2 := Run.assign (evalB_lit (by pomega))
  have hS1' : FState F W Sn bankLen workLen σ1' :=
    FState.setVar F hS1 _ _ (by decide) (by decide) (by decide) (by decide)
  have e1' : σ1'.vars canonical.e = F.e := hS1'.glob.e_reg
  have n1' : σ1'.vars gN = b := by simp only [σ1', vars_setVar]; rw [if_neg (by decide)]; exact n1
  have vd1' : Vals F work σ1' (F.e * (b * b + b * b + b * b + b)) 1 (fun _ => d) := by
    rw [show b * b + b * b + b * b + b = 3 * (b * b) + b by ring]; exact vd1
  obtain ⟨σ2, r2, hS2, hv2, hf2, ha2, hk2, hi2, ho2⟩ := opCall_run F .inverse
    (wo g3n) (wo g3n) (wo dinvS) (.lit 1) (.lit 1) (.lit 0)
    (av := F.e * (b * b + b * b + b * b + b)) (bv := F.e * (b * b + b * b + b * b + b))
    (ov := F.e * (b * b + b * b + b * b + b + b)) (nv := 1) (bcv := 1) (bsv := 0)
    (va := fun _ => d) (vb := fun _ => d) hS1' (by decide)
    (by simp only [Fine, wo, g3n, g3, g2, gnn, evalN, Bop.apply, e1', n1', Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine, wo, g3n, g3, g2, gnn, evalN, Bop.apply, e1', n1', Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine, wo, dinvS, g3n, g3, g2, gnn, evalN, Bop.apply, e1', n1', Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine]; pomega) (by simp only [Fine]; pomega) (by simp only [Fine]; pomega)
    (by simp [wo, g3n, g3, g2, gnn, evalN, e1', n1'])
    (by simp [wo, g3n, g3, g2, gnn, evalN, e1', n1'])
    (by simp [wo, dinvS, g3n, g3, g2, gnn, evalN, e1', n1']) rfl rfl rfl
    (Or.inr ⟨rfl, rfl⟩) le_rfl vd1' vd1'
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega) (by pomega)
    (by simp [σ1']; pomega)
  have e2 : σ2.vars canonical.e = F.e := hS2.glob.e_reg
  have kk2 : ∀ x ∈ uKeep, σ2.vars x = σ.vars x := by
    intro x hx
    rw [hk2 x (by revert hx x; decide)]
    simp only [σ1', vars_setVar]; rw [if_neg (by revert hx x; decide)]; exact kk1 x hx
  have n2 : σ2.vars gN = b := by
    rw [hk2 _ (by decide)]; exact n1'
  have x2 : σ2.vars canonical.exp = 0 := by rw [hk2 _ (by decide)]; simp [σ1']
  have vi2 : Vals F work σ2 (F.e * (b * b + b * b + b * b + b + b)) 1 (fun _ => d⁻¹) := by
    have h := hv2; simp only [Primitive.value] at h; exact h
  have vp2 : Vals F work σ2 (F.e * (b * b)) (b * b) (fun i => flat2 X i ^ ex u q) :=
    vals_keep F (vals_eq F vp1 rfl) hf2
      (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
  -- step 3: M = Zp * d⁻¹
  obtain ⟨σ3, r3, hS3, hv3, hf3, ha3, hk3, hi3, ho3⟩ := opCall_run F .multiply
    (wo gnn) (wo dinvS) (wo mS) gnn (.lit 1) (.lit 0)
    (av := F.e * (b * b)) (bv := F.e * (b * b + b * b + b * b + b + b))
    (ov := F.e * (b * b + b * b + b * b + b + b + 1)) (nv := b * b) (bcv := 1) (bsv := 0)
    (va := fun i => flat2 X i ^ ex u q) (vb := fun _ => d⁻¹) hS2 (by decide)
    (by simp only [Fine, wo, gnn, evalN, Bop.apply, e2, n2]; pomega)
    (by simp only [Fine, wo, dinvS, g3n, g3, g2, gnn, evalN, Bop.apply, e2, n2, Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine, wo, mS, dinvS, g3n, g3, g2, gnn, evalN, Bop.apply, e2, n2, Nat.mul_add]
        (repeat' apply And.intro) <;> pomega)
    (by simp only [Fine, gnn, evalN, Bop.apply, n2]; pomega) (by simp only [Fine]; pomega)
    (by simp only [Fine]; pomega)
    (by simp [wo, gnn, evalN, e2, n2]) (by simp [wo, dinvS, g3n, g3, g2, gnn, evalN, e2, n2])
    (by simp [wo, mS, dinvS, g3n, g3, g2, gnn, evalN, e2, n2]) (by simp [gnn, evalN, n2]) rfl rfl
    (Or.inr ⟨rfl, rfl⟩) hbb1 vp2 vi2
    (by pomega) (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by pomega) (by rw [x2]; pomega)
  have e3 : σ3.vars canonical.e = F.e := hS3.glob.e_reg
  have kk3 : ∀ x ∈ uKeep, σ3.vars x = σ.vars x :=
    fun x hx => (hk3 x (by revert hx x; decide)).trans (kk2 x hx)
  have n3 : σ3.vars gN = b := by rw [hk3 _ (by decide)]; exact n2
  have vM3 : Vals F work σ3 (F.e * (b * b + b * b + b * b + b + b + 1)) (b * b)
      (fun i => flat2 X i ^ ex u q * d⁻¹) := by
    have h := hv3; simp only [Primitive.value] at h; exact h
  -- step 4: product registers
  have hbank3 : σ3.arrs bank = σ1.arrs bank := by
    rw [ha3 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank),
      ha2 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank)]; rfl
  let v4 : Expr → Nat := evalN σ3
  have h3a : σ3.vars mA = a := (kk3 mA (by simp [uKeep])).trans ha
  have h3c : σ3.vars mC = c := (kk3 mC (by simp [uKeep])).trans hc
  have h3t : σ3.vars mT = tO := (kk3 mT (by simp [uKeep])).trans ht
  have hv4 : ∀ p ∈ undoProdSetup, p.2.evalB W σ3 = some (v4 p.2) := by
    intro p hp
    apply evalB_fine
    simp only [undoProdSetup, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fine, wo, tS, mS, dinvS, g3n, g3, g2, gnn, caE, evalN, Bop.apply, e3, n3, h3a,
        h3c, h3t, Nat.mul_add] <;>
      (repeat' apply And.intro) <;> pomega
  let σ4 := Problem18IMPAssignments20261002.applyValues undoProdSetup v4 σ3
  have r4 : Run W (Problem18IMPAssignments20261002.program undoProdSetup) σ3 σ4
      (Problem18IMPAssignments20261002.cost undoProdSetup) :=
    Problem18IMPAssignments20261002.run_assignments undoProdSetup v4 σ3 hv4
      undoProdSetup_independent
  have hS4 : FState F W Sn bankLen workLen σ4 :=
    FState.applyValues F undoProdSetup v4 hS3 (by
      intro x hx hx'
      apply undoProdSetup_fresh x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl <;> simp [uKeep])
  have harr4 : σ4.arrs = σ3.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have kk4 : ∀ x ∈ uKeep, σ4.vars x = σ.vars x := by
    intro x hx
    rw [Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ (fun h' =>
      undoProdSetup_fresh x h' (by simp [hx]))]
    exact kk3 x hx
  have s4 : σ4.vars qL = tO ∧ σ4.vars qR = F.e * (b * b + b * b + b * b + b + b + 1) ∧
      σ4.vars qO = F.e * (b * b + b * b + b * b + b + b + 1 + b * b) ∧
      σ4.vars qM = c * a ∧ σ4.vars qN = b ∧ σ4.vars qP = b := by
    have he3' : σ3.vars "P18.e" = F.e := e3
    have hn3' : σ3.vars "P18.pair.mid.gN" = b := n3
    have ha3' : σ3.vars "P18.pair.mid.a" = a := h3a
    have hc3' : σ3.vars "P18.pair.mid.c" = c := h3c
    have ht3' : σ3.vars "P18.pair.mid.T" = tO := h3t
    simp only [σ4, v4, undoProdSetup, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [he3', hn3', ha3', hc3', ht3', wo, tS, mS, dinvS, g3n,
      g3, g2, gnn, caE, evalN, Bop.apply, canonical, gN, mA, mC, mT, qL, qR, qO, qM, qN, qP,
      Mathproof.Problem18PairLargeMidProd20261004.pL, Mathproof.Problem18PairLargeMidProd20261004.pR,
      Mathproof.Problem18PairLargeMidProd20261004.pO, Mathproof.Problem18PairLargeMidProd20261004.pM,
      Mathproof.Problem18PairLargeMidProd20261004.pN, Mathproof.Problem18PairLargeMidProd20261004.pP]
  obtain ⟨sL, sR, sO, sM, sN, sP⟩ := s4
  -- T in the bank, as flat values
  have hTv : Vals F bank σ tO (c * (a * b)) (tflat T) := (tensorAt_iff_vals F bank σ tO T).mp hT
  have hTv1 : Vals F bank σ1 tO (c * (a * b)) (tflat T) := by
    intro i hi t
    have := index_split (e := F.e) t.isLt hi
    rw [hf1 _ (by
      rcases hsep with h | h
      · exact Or.inr (by pomega)
      · exact Or.inl (by pomega))]
    rw [Problem18IMPAssignments20261002.applyValues_arrs]
    exact hTv i hi t
  have hTv4 : Vals F bank σ4 tO (c * a * b) (tflat T) := by
    rw [← hcab]; exact vals_eq F hTv1 (by rw [harr4, hbank3])
  have vM4 : Vals F work σ4 (F.e * (b * b + b * b + b * b + b + b + 1)) (b * b)
      (fun i => flat2 X i ^ ex u q * d⁻¹) := vals_eq F vM3 (by rw [harr4])
  -- step 5: the product
  obtain ⟨σ5, r5, hS5, hv5, hf5, ha5, hk5, hi5, ho5⟩ :=
    Mathproof.Problem18PairLargeMidProd20261004.prodStage_run F bank work bank_ne_mem work_ne_mem
    (fL := tflat T) (fR := fun i => flat2 X i ^ ex u q * d⁻¹)
    hS4 sL sR sO sM sN sP hca1 hb1 hb1 hS4.glob.bank_len hbW hS4.wlen hWw hTv4 vM4
    (by rw [← hcab]; exact htfit)
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by pomega)
  have e5 : σ5.vars canonical.e = F.e := hS5.glob.e_reg
  have kk5 : ∀ x ∈ uKeep, σ5.vars x = σ.vars x :=
    fun x hx => (hk5 x (by revert hx x; decide)).trans (kk4 x hx)
  have n5 : σ5.vars gN = b := by
    rw [hk5 _ (by decide), Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ (by decide)]
    exact n3
  have h5a : σ5.vars mA = a := (kk5 mA (by simp [uKeep])).trans ha
  have h5b : σ5.vars mB = b := (kk5 mB (by simp [uKeep])).trans hbr
  have h5c : σ5.vars mC = c := (kk5 mC (by simp [uKeep])).trans hc
  have h5tp : σ5.vars mTp = tpo := (kk5 mTp (by simp [uKeep])).trans htp
  -- step 6: T' into the bank
  have es6 : (wo tS).evalB W σ5 = some (F.e * (b * b + b * b + b * b + b + b + 1 + b * b)) := by
    have := evalB_fine (B := W) (σ := σ5) (wo tS)
      (by simp only [Fine, wo, tS, mS, dinvS, g3n, g3, g2, gnn, evalN, Bop.apply, e5, n5,
            Nat.mul_add]
          (repeat' apply And.intro) <;> pomega)
    simpa [wo, tS, mS, dinvS, g3n, g3, g2, gnn, evalN, e5, n5] using this
  have ed6 : (Expr.var mTp).evalB W σ5 = some tpo := by
    rw [← h5tp]; exact evalB_var (by rw [h5tp]; pomega)
  have en6 : (wo cabE).evalB W σ5 = some (F.e * (c * a * b)) := by
    have := evalB_fine (B := W) (σ := σ5) (wo cabE)
      (by simp only [Fine, wo, cabE, caE, evalN, Bop.apply, e5, h5a, h5b, h5c]
          (repeat' apply And.intro) <;> pomega)
    simpa [wo, cabE, caE, evalN, e5, h5a, h5b, h5c] using this
  obtain ⟨σ6, r6, hS6, hv6, hf6, hk6, ha6, hi6, ho6⟩ := toBank_run F hS5
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) es6 ed6 en6 hv5
    (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; pomega)
    (by rw [← hcab]; exact htpfit)
  -- bank history
  have hbank5 : σ5.arrs bank = σ1.arrs bank := by
    rw [ha5 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank), harr4, hbank3]
  have hrun := r0.seq (r1.seq (r1'.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))))
  refine ⟨σ6, hrun.mono ?_, hS6, ?_, ?_, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · have hx1' : σ1'.vars canonical.exp = 0 := by simp [σ1']
    rw [hx1', x2]
    simp only [undoCost, Expr.size]; pomega
  · intro i hi t
    rw [hf6 _ (by
      have := index_split (e := F.e) t.isLt hi
      rcases hsep' with h | h
      · exact Or.inl (by pomega)
      · exact Or.inr (by pomega)), hbank5]
    exact vb1 i hi t
  · rw [tensorAt_iff_vals]
    have h := vals_congr_fun F hv6 (fun t ht =>
      (undo_eq hb0 u q T X hgram hd t (by rw [hcab]; exact ht)).symm)
    rw [hcab]; exact h
  · intro j h1 h2
    rw [hf6 j (by rw [← hcab]; exact h2), hbank5, hf1 j h1, Problem18IMPAssignments20261002.applyValues_arrs]
  · intro arr h1 h2 h3 h4
    rw [ha6 arr h4, ha5 arr h1 h2 h3, harr4, ha3 arr h1 h2 h3, ha2 arr h1 h2 h3]
    show σ1.arrs arr = σ.arrs arr
    rw [ha1' arr h1 h2 h3 h4, Problem18IMPAssignments20261002.applyValues_arrs]
  · rw [hi6, hi5, Problem18IMPAssignments20261002.applyValues_inp, hi3, hi2]
    show σ1.inp = σ.inp
    rw [hi1, Problem18IMPAssignments20261002.applyValues_inp]
  · rw [ho6, ho5, Problem18IMPAssignments20261002.applyValues_out, ho3, ho2]
    show σ1.out = σ.out
    rw [ho1, Problem18IMPAssignments20261002.applyValues_out]

end Run

end Mathproof.Problem18PairLargeMidUndo20261004
end

-- Module 1567/1686: Mathproof.Meta.Problem18PairLargeMidScale20261004
section
/-!
# PAIR-LARGE-MID: the SCALE stage

`scaleProgram`: the second family `G` of `T'` (`b²` generators of size `a × a`,
PAIR-LARGE's `flat3` layout, bank at `mG`) is multiplied entrywise by the stored
scalar `dx` (bank at `mDx`), and the result `fun t => dx • G t` is stored to the bank
at `mGs`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeMidScale20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004
open Mathproof.Problem18PairLargeMidMath20261004 Mathproof.Problem18PairLargeMidGram20261004
open Mathproof.Problem18PairLargeMidUndo20261004

def mG : String := "P18.pair.mid.G"
def mGs : String := "P18.pair.mid.Gs"

def fE : Expr := .mul (.mul (.var mB) (.var mB)) (.mul (.var mA) (.var mA))
def f1E : Expr := .add fE (.lit 1)

def scaleProgram : Com :=
  .seq (copyBlock bank work (.var mG) (.lit 0) (wo fE)) <|
  .seq (copyBlock bank work (.var mDx) (wo fE) (.var canonical.e)) <|
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (opCall .multiply (.lit 0) (wo fE) (wo f1E) fE (.lit 1) (.lit 0)) <|
    copyBlock work bank (wo f1E) (.var mGs) (wo fE)

def sKeep : List String := [mA, mB, mG, mGs, mDx, memTail]

section Run
variable {K : Type} [Field K] [DecidableEq K] (F : FieldPresentation K)

def scaleCost (Sn a b : Nat) : Nat :=
  (20 * (F.e * (b * b * (a * a))) + 13 + 1 + 1 + (wo fE).size) +
  (20 * (F.e * 1) + 13 + 1 + (wo fE).size + 1) + 2 +
  (setOpCost (.lit 0) (wo fE) (wo f1E) fE (.lit 1) (.lit 0) +
    opCost F Sn .multiply 0 (b * b * (a * a)) 1) +
  (20 * (F.e * (b * b * (a * a))) + 13 + (wo f1E).size + 1 + (wo fE).size)

theorem scale_run {W Sn bankLen workLen a b go gso dxo : Nat}
    (G : Fin (b * b) → Matrix (Fin a) (Fin a) K) (d : K) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (ha : σ.vars mA = a) (hb : σ.vars mB = b) (hg : σ.vars mG = go) (hgs : σ.vars mGs = gso)
    (hdx : σ.vars mDx = dxo) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hvG : Vals F bank σ go (b * b * (a * a)) (flat3 G))
    (hvd : Vals F bank σ dxo 1 (fun _ => d))
    (hgfit : go + F.e * (b * b * (a * a)) ≤ bankLen) (hdfit : dxo + F.e ≤ bankLen)
    (hgsfit : gso + F.e * (b * b * (a * a)) ≤ bankLen)
    (hwork : F.e * (2 * (b * b * (a * a)) + 1) ≤ workLen)
    (hcap : 3 * (b * b * (a * a)) ≤ Sn) :
    ∃ τ, Run W scaleProgram σ τ (scaleCost F Sn a b) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F bank τ gso (b * b * (a * a)) (flat3 (fun t => d • G t)) ∧
      (∀ j, (j < gso ∨ gso + F.e * (b * b * (a * a)) ≤ j) →
        (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work → arr ≠ bank →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites scaleProgram → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hbW := hS.glob.bank_word
  have hmW := hS.mem_lt
  have hN1 : 1 ≤ b * b * (a * a) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNE : b * b * (a * a) ≤ F.e * (b * b * (a * a)) := Nat.le_mul_of_pos_left _ he
  have heN : F.e ≤ F.e * (b * b * (a * a)) := Nat.le_mul_of_pos_right _ hN1
  have hwE : F.e * (b * b * (a * a)) + F.e * (b * b * (a * a)) + F.e ≤ workLen := by
    have : F.e * (2 * (b * b * (a * a)) + 1) =
      F.e * (b * b * (a * a)) + F.e * (b * b * (a * a)) + F.e := by ring
    omega
  have hbb : b * b ≤ b * b * (a * a) := Nat.le_mul_of_pos_right _ (by positivity)
  have haa : a * a ≤ b * b * (a * a) := Nat.le_mul_of_pos_left _ (by positivity)
  have hble : b ≤ b * b := Nat.le_mul_of_pos_right _ hb1
  have hale : a ≤ a * a := Nat.le_mul_of_pos_right _ ha1
  have e0 : σ.vars canonical.e = F.e := hS.glob.e_reg
  -- step 1: G into work[0..)
  have eg1 : (Expr.var mG).evalB W σ = some go := by
    rw [← hg]; exact evalB_var (by rw [hg]; omega)
  have en1 : (wo fE).evalB W σ = some (F.e * (b * b * (a * a))) := by
    have := evalB_fine (B := W) (σ := σ) (wo fE)
      (by simp only [Fine, wo, fE, evalN, Bop.apply, e0, ha, hb]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, fE, evalN, e0, ha, hb] using this
  obtain ⟨τ1, r1, hS1, hv1, hf1, hk1, ha1', hi1, ho1⟩ := bankCopy_run F hS
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    eg1 (evalB_lit (σ := σ) (n := 0) (by omega)) en1 hvG hgfit (by omega)
  have k1 : ∀ x ∈ sKeep, τ1.vars x = σ.vars x := fun x hx => hk1 x (by revert hx x; decide)
  have e1 : τ1.vars canonical.e = F.e := hS1.glob.e_reg
  have h1a : τ1.vars mA = a := (k1 mA (by simp [sKeep])).trans ha
  have h1b : τ1.vars mB = b := (k1 mB (by simp [sKeep])).trans hb
  -- step 2: d into work[e N..)
  have ed2 : (Expr.var mDx).evalB W τ1 = some dxo := by
    have h : τ1.vars mDx = dxo := (k1 mDx (by simp [sKeep])).trans hdx
    rw [← h]; exact evalB_var (by rw [h]; omega)
  have en2 : (wo fE).evalB W τ1 = some (F.e * (b * b * (a * a))) := by
    have := evalB_fine (B := W) (σ := τ1) (wo fE)
      (by simp only [Fine, wo, fE, evalN, Bop.apply, e1, h1a, h1b]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, fE, evalN, e1, h1a, h1b] using this
  have ee2 : (Expr.var canonical.e).evalB W τ1 = some (F.e * 1) := by
    rw [Nat.mul_one, ← e1]; exact evalB_var (by rw [e1]; omega)
  obtain ⟨τ2, r2, hS2, hv2, hf2, hk2, ha2, hi2, ho2⟩ := bankCopy_run F hS1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    ed2 en2 ee2 (vals_eq F hvd (ha1' _ (Ne.symm work_ne_bank))) (by omega) (by omega)
  have k2 : ∀ x ∈ sKeep, τ2.vars x = σ.vars x :=
    fun x hx => (hk2 x (by revert hx x; decide)).trans (k1 x hx)
  have vG2 : Vals F work τ2 0 (b * b * (a * a)) (flat3 G) := vals_keep F hv1 hf2 (by omega)
  -- step 3: exp := 0, multiply
  let τ2' := τ2.setVar canonical.exp 0
  have r2' : Run W (.assign canonical.exp (.lit 0)) τ2 τ2' 2 := Run.assign (evalB_lit (by omega))
  have hS2' : FState F W Sn bankLen workLen τ2' :=
    FState.setVar F hS2 _ _ (by decide) (by decide) (by decide) (by decide)
  have e2' : τ2'.vars canonical.e = F.e := hS2'.glob.e_reg
  have k2' : ∀ x ∈ sKeep, τ2'.vars x = σ.vars x := by
    intro x hx; simp only [τ2', vars_setVar]; rw [if_neg (by revert hx x; decide)]; exact k2 x hx
  have h2a : τ2'.vars mA = a := (k2' mA (by simp [sKeep])).trans ha
  have h2b : τ2'.vars mB = b := (k2' mB (by simp [sKeep])).trans hb
  obtain ⟨τ3, r3, hS3, hv3, hf3, ha3, hk3, hi3, ho3⟩ := opCall_run F .multiply
    (.lit 0) (wo fE) (wo f1E) fE (.lit 1) (.lit 0)
    (av := 0) (bv := F.e * (b * b * (a * a))) (ov := F.e * (b * b * (a * a) + 1))
    (nv := b * b * (a * a)) (bcv := 1) (bsv := 0)
    (va := flat3 G) (vb := fun _ => d) hS2' (by decide)
    (by simp only [Fine]; omega)
    (by simp only [Fine, wo, fE, evalN, Bop.apply, e2', h2a, h2b]
        (repeat' apply And.intro) <;> omega)
    (by simp only [Fine, wo, f1E, fE, evalN, Bop.apply, e2', h2a, h2b, Nat.mul_add]
        (repeat' apply And.intro) <;> omega)
    (by simp only [Fine, fE, evalN, Bop.apply, h2a, h2b]
        (repeat' apply And.intro) <;> omega)
    (by simp only [Fine]; omega) (by simp only [Fine]; omega)
    rfl (by simp [wo, fE, evalN, e2', h2a, h2b]) (by simp [wo, f1E, fE, evalN, e2', h2a, h2b])
    (by simp [fE, evalN, h2a, h2b]) rfl rfl
    (Or.inr ⟨rfl, rfl⟩) hN1 vG2 hv2 (by omega) (by omega) (by rw [Nat.mul_add]; omega)
    (by omega) (by simp [τ2']; omega)
  have k3 : ∀ x ∈ sKeep, τ3.vars x = σ.vars x :=
    fun x hx => (hk3 x (by revert hx x; decide)).trans (k2' x hx)
  have e3 : τ3.vars canonical.e = F.e := hS3.glob.e_reg
  have h3a : τ3.vars mA = a := (k3 mA (by simp [sKeep])).trans ha
  have h3b : τ3.vars mB = b := (k3 mB (by simp [sKeep])).trans hb
  have h3g : τ3.vars mGs = gso := (k3 mGs (by simp [sKeep])).trans hgs
  have vs3 : Vals F work τ3 (F.e * (b * b * (a * a) + 1)) (b * b * (a * a))
      (flat3 (fun t => d • G t)) :=
    vals_congr_fun F hv3 (fun i _ => by simp only [Primitive.value]; rw [scale_eq])
  -- step 4: into the bank
  have es4 : (wo f1E).evalB W τ3 = some (F.e * (b * b * (a * a) + 1)) := by
    have := evalB_fine (B := W) (σ := τ3) (wo f1E)
      (by simp only [Fine, wo, f1E, fE, evalN, Bop.apply, e3, h3a, h3b, Nat.mul_add]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, f1E, fE, evalN, e3, h3a, h3b] using this
  have ed4 : (Expr.var mGs).evalB W τ3 = some gso := by
    rw [← h3g]; exact evalB_var (by rw [h3g]; omega)
  have en4 : (wo fE).evalB W τ3 = some (F.e * (b * b * (a * a))) := by
    have := evalB_fine (B := W) (σ := τ3) (wo fE)
      (by simp only [Fine, wo, fE, evalN, Bop.apply, e3, h3a, h3b]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, fE, evalN, e3, h3a, h3b] using this
  obtain ⟨τ4, r4, hS4, hv4, hf4, hk4, ha4, hi4, ho4⟩ := toBank_run F hS3
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) es4 ed4 en4 vs3
    (by rw [Nat.mul_add]; omega) hgsfit
  have hbank3 : τ3.arrs bank = σ.arrs bank := by
    rw [ha3 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank)]
    show τ2.arrs bank = σ.arrs bank
    rw [ha2 _ (Ne.symm work_ne_bank), ha1' _ (Ne.symm work_ne_bank)]
  have hrun := r1.seq (r2.seq (r2'.seq (r3.seq r4)))
  refine ⟨τ4, hrun.mono ?_, hS4, hv4, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · have hx : τ2'.vars canonical.exp = 0 := by simp [τ2']
    rw [hx]; simp only [scaleCost, Expr.size]; omega
  · intro j hj; rw [hf4 j hj, hbank3]
  · intro arr h1 h2 h3 h4
    rw [ha4 arr h4, ha3 arr h1 h2 h3]
    show τ2.arrs arr = σ.arrs arr
    rw [ha2 arr h3, ha1' arr h3]
  · rw [hi4, hi3]; show τ2.inp = σ.inp; rw [hi2, hi1]
  · rw [ho4, ho3]; show τ2.out = σ.out; rw [ho2, ho1]

end Run

end Mathproof.Problem18PairLargeMidScale20261004
end

-- Module 1568/1686: Mathproof.Meta.Problem18PairLargeAsmB20261004
section
/-!
# PAIR-LARGE assembly, phase B: undo, both second families, the second intertwiner

On the success branch of the first intertwiner: store `X`, compute `dx` and
`T' = undoFirst Ts X` (MID), the raw-second families of `As` and `T'`, scale the
latter by `dx` (MID), and run the dense intertwiner on them.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeAsmB20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18ClaudeIMPSlots20261001 Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004 Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFirst20261004 Mathproof.Problem18PairLargeInterStore20261004
open Mathproof.Problem18PairLargeSecond20261004
open Mathproof.Problem18PairLargeSetup20261004 Mathproof.Problem18PairLargeAsmInv20261004
open Mathproof.Problem18PairLargeAsmA20261004
open Mathproof.Problem18PairLargeMidMath20261004
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36RoutedAssembly20261003

noncomputable section

abbrev mA := Mathproof.Problem18PairLargeMidUndo20261004.mA
abbrev mB := Mathproof.Problem18PairLargeMidUndo20261004.mB
abbrev mC := Mathproof.Problem18PairLargeMidUndo20261004.mC
abbrev mX := Mathproof.Problem18PairLargeMidUndo20261004.mX
abbrev mT := Mathproof.Problem18PairLargeMidUndo20261004.mT
abbrev mDx := Mathproof.Problem18PairLargeMidUndo20261004.mDx
abbrev mTp := Mathproof.Problem18PairLargeMidUndo20261004.mTp
abbrev mU := Mathproof.Problem18PairLargeMidGram20261004.mU
abbrev mQ := Mathproof.Problem18PairLargeMidGram20261004.mQ
abbrev mG := Mathproof.Problem18PairLargeMidScale20261004.mG
abbrev mGs := Mathproof.Problem18PairLargeMidScale20261004.mGs

def undoList : List (String × Expr) :=
  [(mA, .var rA), (mB, .var rB), (mC, .var rC), (mU, .var "u"), (mQ, .var "q"),
   (mX, .var o6), (mT, .var o3), (mDx, .var o7), (mTp, .var o8)]

def scaleList : List (String × Expr) :=
  [(mA, .var rA), (mB, .var rB), (mG, .var o10), (mGs, .var o11), (mDx, .var o7)]

def inter2List : List (String × Expr) :=
  [(iN, .var rA), (iM, .mul (.var rB) (.var rB)), (iS, .var o9), (iT, .var o11)]

def phaseB : Com :=
  .seq (storeX o6) <|
  .seq (Mathproof.Problem18IMPAssignments20261002.program undoList) <|
  .seq Mathproof.Problem18PairLargeMidUndo20261004.undoProgram <|
  .seq (secondStage o2 rA rB rC o9) <|
  .seq (secondStage o8 rA rB rC o10) <|
  .seq (Mathproof.Problem18IMPAssignments20261002.program scaleList) <|
  .seq Mathproof.Problem18PairLargeMidScale20261004.scaleProgram <|
  .seq (Mathproof.Problem18IMPAssignments20261002.program inter2List) <|
    interCore

theorem undoList_ok : (∀ p ∈ undoList, ∀ r ∈ undoList, p.1 ∉ reads r.2) ∧
    (undoList.map Prod.fst).Nodup ∧ (∀ x ∈ invRegs, x ∉ undoList.map Prod.fst) := by decide
theorem scaleList_ok : (∀ p ∈ scaleList, ∀ r ∈ scaleList, p.1 ∉ reads r.2) ∧
    (scaleList.map Prod.fst).Nodup ∧ (∀ x ∈ invRegs, x ∉ scaleList.map Prod.fst) := by decide
theorem inter2List_ok : (∀ p ∈ inter2List, ∀ r ∈ inter2List, p.1 ∉ reads r.2) ∧
    (inter2List.map Prod.fst).Nodup ∧ (∀ x ∈ invRegs, x ∉ inter2List.map Prod.fst) := by decide

theorem undo_keeps : ∀ x ∈ invRegs,
    x ∉ scalarWrites Mathproof.Problem18PairLargeMidUndo20261004.undoProgram := by decide
theorem scale_keeps : ∀ x ∈ invRegs,
    x ∉ scalarWrites Mathproof.Problem18PairLargeMidScale20261004.scaleProgram := by decide
theorem second9_keeps : ∀ x ∈ invRegs, x ∉ scalarWrites (secondStage o2 rA rB rC o9) := by decide
theorem second10_keeps : ∀ x ∈ invRegs, x ∉ scalarWrites (secondStage o8 rA rB rC o10) := by decide

theorem secondO_ok (o : String) (h : o = o9 ∨ o = o10) :
    o ∉ laneWrites ∧ o ∉ scalarWrites sortedTensorProgram ∧
      o ∉ scalarWrites secondFamilyProgram := by
  rcases h with rfl | rfl <;> decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def phaseBCost (Sn a b c q : Nat) (u : Bool) : Nat :=
  (20 * (F.e * (b * b)) + 13 + (physE bsE).size + 1 + nnWords.size) +
  Mathproof.Problem18IMPAssignments20261002.cost undoList +
  Mathproof.Problem18PairLargeMidUndo20261004.undoCost F Sn a b c
    (Mathproof.Problem18PairLargeMidMath20261004.ex u q) +
  2 * secondCost F Sn a b c q u +
  Mathproof.Problem18IMPAssignments20261002.cost scaleList +
  Mathproof.Problem18PairLargeMidScale20261004.scaleCost F Sn a b +
  Mathproof.Problem18IMPAssignments20261002.cost inter2List + interCost F Sn a (b * b)

/-- Assignment lists whose right-hand sides are plain registers or a product of two. -/
theorem assign_list_run {W : Nat} (xs : List (String × Expr)) (σ : Env)
    (hreads : ∀ p ∈ xs, ∀ r ∈ xs, p.1 ∉ reads r.2) (hnd : (xs.map Prod.fst).Nodup)
    (heval : ∀ p ∈ xs, p.2.evalB W σ = some (evalN σ p.2)) :
    let τ := Mathproof.Problem18IMPAssignments20261002.applyValues xs (evalN σ) σ
    Run W (Mathproof.Problem18IMPAssignments20261002.program xs) σ τ
        (Mathproof.Problem18IMPAssignments20261002.cost xs) ∧
      (∀ x e, (x, e) ∈ xs → τ.vars x = evalN σ e) ∧
      (∀ x, x ∉ xs.map Prod.fst → τ.vars x = σ.vars x) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out :=
  ⟨Mathproof.Problem18IMPAssignments20261002.run_assignments xs (evalN σ) σ heval
      (fun p hp r hr => noVar_of_reads p.1 r.2 (hreads p hp r hr)),
    fun x e hm => Mathproof.Problem18P36LargeFirstPrep20261004.applyValues_get xs (evalN σ) σ x e hm hnd,
    fun x hx => Mathproof.Problem18IMPAssignments20261002.applyValues_vars _ _ _ x hx,
    Mathproof.Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_inp _ _ _,
    Mathproof.Problem18IMPAssignments20261002.applyValues_out _ _ _⟩

theorem Inv.fstate {W Sn bankLen gLen workLen : Nat} {u : Bool} {q a b c cw L sb tb : Nat}
    {σ : Env} (h : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb σ) :
    Problem18PairLargeFinalEval20261004.FState F W Sn bankLen workLen σ :=
  ⟨h.glob, h.tail, h.wlen, h.wword⟩

theorem phaseB_run {W Sn bankLen gLen workLen a b c cw L sb tb : Nat} {u : Bool} {q : Nat}
    {σ : Env} (As Ts : RectTensor a b c K) (X : Matrix (Fin b) (Fin b) K)
    (hI : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb σ)
    (hAs : TensorAt F bank σ (2 * cw) As) (hTs : TensorAt F bank σ (3 * cw) Ts)
    (hS : Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W σ)
    (hws : σ.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1)
    (hdec : (Problem18IMPKernelWitness20261001.decoded F (c * (b * b)) (b * b) σ).map
      Problem18EliminationWords20260929.encoding.symm = some X)
    (hiN : σ.vars iN = b) (hiM : σ.vars iM = c)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hb0 : 0 < b)
    (hgram : rawAdjoint u q X * X = rawGram hb0 u q X • 1) (hd : rawGram hb0 u q X ≠ 0)
    (hcw1 : a * b * c * F.e ≤ cw) (hcw2 : F.e * (b * b * (a * a)) ≤ cw)
    (hcw3 : F.e * (b * b) ≤ cw) (hbank : 16 * cw ≤ bankLen)
    (hgl : a * b * c * F.e ≤ gLen) (hfit : layoutEndN a b c ≤ Sn) (hSnW : Sn < W)
    (hqW : q + 1 < W)
    (hcapX : Problem18IMPIntertwinerScan20261001.blockSize (c * (b * b)) (b * b) + b * b ≤ Sn)
    (hworkU : F.e * Mathproof.Problem18PairLargeMidUndo20261004.undoWords a b c ≤ workLen)
    (hcapU : Mathproof.Problem18PairLargeMidUndo20261004.undoSlots a b c ≤ Sn)
    (hworkS : F.e * (2 * (b * b * (a * a)) + 1) ≤ workLen) (hcapS : 3 * (b * b * (a * a)) ≤ Sn)
    (hsb3 : 3 ≤ sb) (hsbT : sb + b * b * (a * a) ≤ tb) (htbS : tb + b * b * (a * a) ≤ Sn)
    (hbS : 5 + a * a * (b * b * (a * a)) ≤ sb)
    (hcap2 : (a * a + 1) *
      Problem18IMPIntertwinerScan20261001.blockSize (b * b * (a * a)) (a * a) ≤ Sn) :
    ∃ τ, Run W phaseB σ τ (phaseBCost F Sn a b c q u) ∧
      Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb τ ∧
      TensorAt F bank τ (2 * cw) As ∧ TensorAt F bank τ (3 * cw) Ts ∧
      Vals F bank τ (6 * cw) (b * b) (flat2 X) ∧
      Vals F bank τ (7 * cw) 1 (fun _ => rawGram hb0 u q X) ∧
      Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W τ ∧
      τ.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1 ∧
      (Problem18IMPKernelWitness20261001.decoded F (b * b * (a * a)) (a * a) τ).map
        Problem18EliminationWords20260929.encoding.symm =
        Problem18ExecutableIntertwiner20261001.intertwiner
          (Problem18LargeRootDecision20261001.rawSecondIndexed u q As)
          (fun t => rawGram hb0 u q X • Problem18LargeRootDecision20261001.rawSecondIndexed u q
            (Problem18TwoIntertwinerRecovery20261001.undoFirst Ts X) t) ∧
      τ.vars iN = a ∧ τ.vars iM = b * b ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hc0 : 0 < c := by omega
  have ha0 : 0 < a := by omega
  have hbW := hI.glob.bank_word
  have hmemL := hI.glob.mem_len
  have hmemW := hI.glob.mem_word
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hcwW : 15 * cw < W := by omega
  have hbb1 : 1 ≤ b * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have haa1 : 1 ≤ a * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcbb : c ≤ c * (b * b) := Nat.le_mul_of_pos_right _ hbb1
  have hbbc : b * b ≤ c * (b * b) := Nat.le_mul_of_pos_left _ hc0
  have hbbb : b ≤ b * b := Nat.le_mul_of_pos_left _ hb0
  have haaa : a ≤ a * a := Nat.le_mul_of_pos_left _ ha0
  have hbbaa : b * b ≤ b * b * (a * a) := Nat.le_mul_of_pos_right _ haa1
  have hcabe : F.e * (c * (a * b)) ≤ cw := by
    have : F.e * (c * (a * b)) = a * b * c * F.e := by ring
    omega
  have heCw : F.e ≤ cw := by
    have : F.e ≤ F.e * (b * b) := Nat.le_mul_of_pos_right _ hbb1
    omega
  have hcW : c < W := by
    have : c ≤ a * b * c * F.e := by
      have h1 : c ≤ a * b * c := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha0 hb0)
      have h2 : a * b * c ≤ a * b * c * F.e := Nat.le_mul_of_pos_right _ he
      omega
    omega
  have hbW' : b < W := by omega
  have haW : a < W := by omega
  have hbbW : b * b < W := by omega
  have hqW' : q < W := by omega
  have hu1 : u.toNat ≤ 1 := by cases u <;> simp
  have hreg : ∀ k ≤ 14, σ.vars (oName k) = k * cw := hI.regions
  -- (1) store X
  obtain ⟨σ1, hr1, hG1, hX1, hbf1, hv1, ha1, hi1, ho1⟩ := storeX_run F o6 X hI.glob hS hws hdec
    hiN hiM (hreg 6 (by norm_num)) (by omega) (by omega) hcapX (by omega) (by decide)
  have hwc : ∀ x ∈ invRegs, x ∉ wcRegs := by decide
  have hI1 := hI.transfer F hG1 (gstore_of' F hI.gstore (ha1 _ (Ne.symm bank_ne_gmem)))
    (fun x hx => hv1 x (hwc x hx)) (by rw [ha1 _ (by decide)])
  have hAs1 := tensorAt_keep F hAs (fun j h1 h2 => hbf1 j (Or.inl (by omega)))
  have hTs1 := tensorAt_keep F hTs (fun j h1 h2 => hbf1 j (Or.inl (by omega)))
  -- (2) undo registers
  obtain ⟨hr2, hget2, hkeep2, harr2, hi2, ho2⟩ := assign_list_run (W := W) undoList σ1
    undoList_ok.1 undoList_ok.2.1 (by
      intro p hp
      simp only [undoList, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [evalN] <;> apply evalB_var
      · rw [hI1.rA_reg]; exact haW
      · rw [hI1.rB_reg]; exact hbW'
      · rw [hI1.rC_reg]; exact hcW
      · rw [hI1.u_reg]; omega
      · rw [hI1.q_reg]; exact hqW'
      · rw [show σ1.vars o6 = 6 * cw from hI1.regions 6 (by norm_num)]; omega
      · rw [show σ1.vars o3 = 3 * cw from hI1.regions 3 (by norm_num)]; omega
      · rw [show σ1.vars o7 = 7 * cw from hI1.regions 7 (by norm_num)]; omega
      · rw [show σ1.vars o8 = 8 * cw from hI1.regions 8 (by norm_num)]; omega)
  set σ2 := Mathproof.Problem18IMPAssignments20261002.applyValues undoList (evalN σ1) σ1 with hσ2
  have hI2 := hI1.transfer F
    (Glob.transfer F hI1.glob (hkeep2 _ (by decide)) (hkeep2 _ (by decide)) (hkeep2 _ (by decide))
      (fun i => by rw [harr2]) (fun arr => by rw [harr2]))
    (gstore_of' F hI1.gstore (by rw [harr2]))
    (fun x hx => hkeep2 x (undoList_ok.2.2 x hx)) (by rw [harr2])
  -- (3) undo
  obtain ⟨σ3, hr3, hFS3, hdx3, hTp3, hbf3, harr3, hvr3, hi3, ho3⟩ :=
    Mathproof.Problem18PairLargeMidUndo20261004.undo_run F (a := a) (c := c) (xo := 6 * cw)
      (tO := 3 * cw) (dxo := 7 * cw) (tpo := 8 * cw) (u := u) (q := q) hb0 X Ts (Inv.fstate F hI2)
      ((hget2 mA (.var rA) (by simp [undoList])).trans hI1.rA_reg)
      ((hget2 mB (.var rB) (by simp [undoList])).trans hI1.rB_reg)
      ((hget2 mC (.var rC) (by simp [undoList])).trans hI1.rC_reg)
      ((hget2 mU (.var "u") (by simp [undoList])).trans (by rw [show evalN σ1 (.var "u") = σ1.vars "u" from rfl, hI1.u_reg]; cases u <;> rfl))
      ((hget2 mQ (.var "q") (by simp [undoList])).trans hI1.q_reg)
      ((hget2 mX (.var o6) (by simp [undoList])).trans (hI1.regions 6 (by norm_num)))
      ((hget2 mT (.var o3) (by simp [undoList])).trans (hI1.regions 3 (by norm_num)))
      ((hget2 mDx (.var o7) (by simp [undoList])).trans (hI1.regions 7 (by norm_num)))
      ((hget2 mTp (.var o8) (by simp [undoList])).trans (hI1.regions 8 (by norm_num)))
      ha (by omega) hqW (by intro i hi t; rw [harr2]; exact hX1 i hi t)
      (by intro j hj; rw [harr2]; exact hTs1 j hj)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega)) hworkU hcapU hgram hd
  have hI3 := hI2.transfer F hFS3.glob (gstore_of' F hI2.gstore (harr3 _ (by decide) (by decide)
      (by decide) (by decide))) (fun x hx => hvr3 x (undo_keeps x hx)) (hFS3.wlen.trans hI2.wlen.symm)
  have hbk3 : ∀ j, (j < 7 * cw ∨ 8 * cw + F.e * (c * (a * b)) ≤ j) →
      (σ3.arrs bank).getD j 0 = (σ1.arrs bank).getD j 0 := by
    intro j hj
    rw [hbf3 j (by omega) (by omega), harr2]
  have hAs3 := tensorAt_keep F (by intro j hj; rw [harr2]; exact hAs1 j hj : TensorAt F bank σ2 (2 * cw) As)
    (fun j h1 h2 => by rw [hbf3 j (by omega) (by omega)])
  have hTs3 := tensorAt_keep F (by intro j hj; rw [harr2]; exact hTs1 j hj : TensorAt F bank σ2 (3 * cw) Ts)
    (fun j h1 h2 => by rw [hbf3 j (by omega) (by omega)])
  have hX3 := vals_keep F (by intro i hi t; rw [harr2]; exact hX1 i hi t : Vals F bank σ2 (6 * cw) (b * b) (flat2 X))
    (fun j h1 h2 => by rw [hbf3 j (by omega) (by omega)])
  have hlay : layoutEndN a b c ≤ Sn := hfit
  -- (4) second family of the source
  obtain ⟨σ4, hr4, hG4, hGS4, hSA4, hbf4, -, -, -, hi4, ho4⟩ :=
    secondStage_run F o2 rA rB rC o9 hI3.glob hI3.tail hI3.gstore As hAs3 (by omega)
      (hI3.regions 2 (by norm_num)) hI3.rA_reg hI3.rB_reg hI3.rC_reg (hI3.regions 9 (by norm_num))
      hgl ha0 hab hbc hI3.u_reg hI3.q_reg hqW' hlay hSnW (by omega)
      (by decide) (by decide) (by decide) (by decide) (secondO_ok o9 (Or.inl rfl))
  have hfr4 := run_frame hr4
  have hI4 := hI3.transfer F hG4 hGS4 (fun x hx => hfr4.1 x (second9_keeps x hx)) (hfr4.2.2.1 _)
  -- (5) second family of T'
  have hTp4 := tensorAt_keep F hTp3 (fun j h1 h2 => hbf4 j (Or.inl (by
    have : F.e * (c * (a * b)) = a * b * c * F.e := by ring
    omega)))
  obtain ⟨σ5, hr5, hG5, hGS5, hG10, hbf5, -, -, -, hi5, ho5⟩ :=
    secondStage_run F o8 rA rB rC o10 hI4.glob hI4.tail hI4.gstore
      (Problem18TwoIntertwinerRecovery20261001.undoFirst Ts X) hTp4 (by omega)
      (hI4.regions 8 (by norm_num)) hI4.rA_reg hI4.rB_reg hI4.rC_reg (hI4.regions 10 (by norm_num))
      hgl ha0 hab hbc hI4.u_reg hI4.q_reg hqW' hlay hSnW (by omega)
      (by decide) (by decide) (by decide) (by decide) (secondO_ok o10 (Or.inr rfl))
  have hfr5 := run_frame hr5
  have hI5 := hI4.transfer F hG5 hGS5 (fun x hx => hfr5.1 x (second10_keeps x hx)) (hfr5.2.2.1 _)
  have hSA5 := vals_keep F hSA4 (fun j h1 h2 => hbf5 j (Or.inl (by omega)))
  have hdx5 : Vals F bank σ5 (7 * cw) 1 (fun _ => rawGram hb0 u q X) :=
    vals_keep F (vals_keep F hdx3 (fun j h1 h2 => hbf4 j (Or.inl (by omega))))
      (fun j h1 h2 => hbf5 j (Or.inl (by omega)))
  -- (6) scale registers and (7) scale
  obtain ⟨hr6, hget6, hkeep6, harr6, hi6, ho6⟩ := assign_list_run (W := W) scaleList σ5
    scaleList_ok.1 scaleList_ok.2.1 (by
      intro p hp
      simp only [scaleList, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [evalN] <;> apply evalB_var
      · rw [hI5.rA_reg]; exact haW
      · rw [hI5.rB_reg]; exact hbW'
      · rw [show σ5.vars o10 = 10 * cw from hI5.regions 10 (by norm_num)]; omega
      · rw [show σ5.vars o11 = 11 * cw from hI5.regions 11 (by norm_num)]; omega
      · rw [show σ5.vars o7 = 7 * cw from hI5.regions 7 (by norm_num)]; omega)
  set σ6 := Mathproof.Problem18IMPAssignments20261002.applyValues scaleList (evalN σ5) σ5 with hσ6
  have hI6 := hI5.transfer F
    (Glob.transfer F hI5.glob (hkeep6 _ (by decide)) (hkeep6 _ (by decide)) (hkeep6 _ (by decide))
      (fun i => by rw [harr6]) (fun arr => by rw [harr6]))
    (gstore_of' F hI5.gstore (by rw [harr6]))
    (fun x hx => hkeep6 x (scaleList_ok.2.2 x hx)) (by rw [harr6])
  obtain ⟨σ7, hr7, hFS7, hST7, hbf7, harr7, hvr7, hi7, ho7⟩ :=
    Mathproof.Problem18PairLargeMidScale20261004.scale_run F (go := 10 * cw) (gso := 11 * cw)
      (dxo := 7 * cw)
      (Problem18LargeRootDecision20261001.rawSecondIndexed u q
        (Problem18TwoIntertwinerRecovery20261001.undoFirst Ts X))
      (rawGram hb0 u q X) (Inv.fstate F hI6)
      ((hget6 mA (.var rA) (by simp [scaleList])).trans hI5.rA_reg)
      ((hget6 mB (.var rB) (by simp [scaleList])).trans hI5.rB_reg)
      ((hget6 mG (.var o10) (by simp [scaleList])).trans (hI5.regions 10 (by norm_num)))
      ((hget6 mGs (.var o11) (by simp [scaleList])).trans (hI5.regions 11 (by norm_num)))
      ((hget6 mDx (.var o7) (by simp [scaleList])).trans (hI5.regions 7 (by norm_num)))
      ha (by omega)
      (by intro i hi t; rw [harr6]; exact hG10 i hi t)
      (by intro i hi t; rw [harr6]; exact hdx5 i hi t)
      (by omega) (by omega) (by omega) hworkS hcapS
  have hI7 := hI6.transfer F hFS7.glob (gstore_of' F hI6.gstore (harr7 _ (by decide) (by decide)
      (by decide) (by decide))) (fun x hx => hvr7 x (scale_keeps x hx)) (hFS7.wlen.trans hI6.wlen.symm)
  have hbk7 : ∀ j, (j < 11 * cw ∨ 11 * cw + F.e * (b * b * (a * a)) ≤ j) →
      (σ7.arrs bank).getD j 0 = (σ5.arrs bank).getD j 0 := by
    intro j hj; rw [hbf7 j hj, harr6]
  -- (8) intertwiner registers
  have hbbW2 : b * b < W := hbbW
  obtain ⟨hr8, hget8, hkeep8, harr8, hi8, ho8⟩ := assign_list_run (W := W) inter2List σ7
    inter2List_ok.1 inter2List_ok.2.1 (by
      intro p hp
      simp only [inter2List, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [evalN]; apply evalB_var; rw [hI7.rA_reg]; exact haW
      · apply evalB_mono
        · simp only [Mono, evalN, hI7.rB_reg]; exact ⟨trivial, trivial, hb0, hb0⟩
        · simp only [evalN, Bop.apply, hI7.rB_reg]; exact hbbW
      · simp only [evalN]; apply evalB_var
        rw [show σ7.vars o9 = 9 * cw from hI7.regions 9 (by norm_num)]; omega
      · simp only [evalN]; apply evalB_var
        rw [show σ7.vars o11 = 11 * cw from hI7.regions 11 (by norm_num)]; omega)
  set σ8 := Mathproof.Problem18IMPAssignments20261002.applyValues inter2List (evalN σ7) σ7 with hσ8
  have hG8 : Glob F W Sn bankLen σ8 :=
    Glob.transfer F hI7.glob (hkeep8 _ (by decide)) (hkeep8 _ (by decide)) (hkeep8 _ (by decide))
      (fun i => by rw [harr8]) (fun arr => by rw [harr8])
  have hSA7 := vals_keep F hSA5 (fun j h1 h2 => by
    rw [hbf7 j (Or.inl (by omega)), harr6])
  -- (9) the second intertwiner
  obtain ⟨τ, hr9, hG9, hS9, hws9, hdec9, hb9, hp9, hi9, ho9⟩ := inter_run F (n := a) (m := b * b)
    (so := 9 * cw) (tO := 11 * cw) (sb := sb) (tb := tb) hG8
    ((hkeep8 _ (by decide)).trans hI7.tail)
    ((hget8 iN (.var rA) (by simp [inter2List])).trans hI7.rA_reg)
    ((hget8 iM (.mul (.var rB) (.var rB)) (by simp [inter2List])).trans
      (by simp only [evalN, Bop.apply, hI7.rB_reg]))
    ((hget8 iS (.var o9) (by simp [inter2List])).trans (hI7.regions 9 (by norm_num)))
    ((hget8 iT (.var o11) (by simp [inter2List])).trans (hI7.regions 11 (by norm_num)))
    ((hkeep8 _ (by decide)).trans hI7.sb_reg) ((hkeep8 _ (by decide)).trans hI7.tb_reg)
    (Problem18LargeRootDecision20261001.rawSecondIndexed u q As)
    (fun t => rawGram hb0 u q X • Problem18LargeRootDecision20261001.rawSecondIndexed u q
      (Problem18TwoIntertwinerRecovery20261001.undoFirst Ts X) t)
    (by intro i hi t; rw [harr8]; exact hSA7 i hi t)
    (by intro i hi t; rw [harr8]; exact hST7 i hi t)
    (by omega) (by omega) (by omega) (by omega) hsb3 hsbT htbS hbS hcap2 hSnW
  have hfr9 := run_frame hr9
  have hI9 : Inv F W Sn bankLen gLen workLen u q a b c cw L sb tb τ :=
    hI7.transfer F hG9 (gstore_of' F hI7.gstore (by rw [hfr9.2.1 _ (by decide), harr8]))
      (fun x hx => (hfr9.1 x (inter_keeps x hx)).trans (hkeep8 x (inter2List_ok.2.2 x hx)))
      (by rw [hfr9.2.2.1, harr8])
  have hbk9 : τ.arrs bank = σ7.arrs bank := by rw [hb9, harr8]
  -- bank facts at the end
  have keep_to5 : ∀ j, (j < 11 * cw ∨ 12 * cw ≤ j) →
      (τ.arrs bank).getD j 0 = (σ5.arrs bank).getD j 0 := by
    intro j hj; rw [hbk9, hbk7 j (by omega)]
  have keep_5to3 : ∀ j, (j < 9 * cw ∨ 11 * cw ≤ j) →
      (σ5.arrs bank).getD j 0 = (σ3.arrs bank).getD j 0 := by
    intro j hj
    rw [hbf5 j (by omega), hbf4 j (by omega)]
  refine ⟨τ, ?_, hI9, ?_, ?_, ?_, ?_, hS9, hws9, hdec9, ?_, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq (hr4.seq (hr5.seq (hr6.seq (hr7.seq (hr8.seq hr9)))))))
    exact hall.mono (by simp only [phaseBCost]; omega)
  · exact tensorAt_keep F hAs3 (fun j h1 h2 => by
      rw [keep_to5 j (by omega), keep_5to3 j (by omega)])
  · exact tensorAt_keep F hTs3 (fun j h1 h2 => by
      rw [keep_to5 j (by omega), keep_5to3 j (by omega)])
  · exact vals_keep F hX3 (fun j h1 h2 => by
      rw [keep_to5 j (by omega), keep_5to3 j (by omega)])
  · exact vals_keep F hdx5 (fun j h1 h2 => by rw [keep_to5 j (by omega)])
  · rw [hp9 iN (by simp [pairRegs]), hget8 iN (.var rA) (by simp [inter2List])]; exact hI7.rA_reg
  · rw [hp9 iM (by simp [pairRegs]), hget8 iM (.mul (.var rB) (.var rB)) (by simp [inter2List])]
    simp only [evalN, Bop.apply, hI7.rB_reg]
  · rw [hi9, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1]
  · rw [ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1]

end

end Mathproof.Problem18PairLargeAsmB20261004
end

-- Module 1569/1686: Mathproof.Meta.Problem18PairLargeMidKron20261004
section
/-!
# PAIR-LARGE-MID: the Kronecker materialization stage

`kronStage`: reset native memory, load `Y` (`a × a`) and `X` (`b × b`) from the bank,
run one `FieldMap.mapLoop .multiply` over `idx < (ab)²` whose address expressions
compute `K2[idx] = Y[yI idx] * X[xI idx]` (row-major `(Y ⊗ X)ᵀ`), and store the
`(ab)²` products into `work[kO..]`.  `a`, `b` and all offsets are registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeMidKron20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004
open Mathproof.Problem18PairLargeMidMath20261004 Mathproof.Problem18PairLargeMidProd20261004

def kA : String := "P18.pair.mid.kA"
def kB : String := "P18.pair.mid.kB"
def kY : String := "P18.pair.mid.kY"
def kX : String := "P18.pair.mid.kX"
def kO : String := "P18.pair.mid.kO"

def NE : Expr := .mul (.var kA) (.var kB)
def rE : Expr := .div (.var mIdx) NE
def sE : Expr := .sub (.var mIdx) (.mul rE NE)
def yIE : Expr := .add (.mul (.div sE (.var kB)) (.var kA)) (.div rE (.var kB))
def xIE : Expr := .add (.mul (.sub sE (.mul (.div sE (.var kB)) (.var kB))) (.var kB))
  (.sub rE (.mul (.div rE (.var kB)) (.var kB)))
def aaE : Expr := .mul (.var kA) (.var kA)
def bbK : Expr := .mul (.var kB) (.var kB)
def faK : Expr := ph yIE
def fbK : Expr := ph (.add aaE xIE)
def oK : Expr := ph (.add aaE bbK)
def nnE : Expr := .mul NE NE

def kronSetup : List (String × Expr) := [(mOut, oK), (mCnt, nnE), (canonical.exp, .lit 0)]

def kronStage : Com :=
  .seq reset <|
  .seq (copyBlock bank canonical.mem (.var kY) (ph (.lit 0)) (wo aaE)) <|
  .seq (copyBlock bank canonical.mem (.var kX) (ph aaE) (wo bbK)) <|
  .seq (Problem18IMPAssignments20261002.program kronSetup) <|
  .seq (mapLoop .multiply faK fbK) <|
    copyBlock canonical.mem work oK (.var kO) (wo nnE)

theorem kronSetup_reads : ∀ p ∈ kronSetup, ∀ x ∈ reads p.2, x ∈ [kA, kB, canonical.e] := by
  decide

theorem kronSetup_fresh : ∀ x ∈ kronSetup.map Prod.fst,
    x ∉ [canonical.e, canonical.p, canonical.modBase, memTail, kA, kB, kY, kX, kO] := by decide

theorem kronSetup_targets : ∀ p ∈ kronSetup, p.1 ∉ [kA, kB, canonical.e] := by decide

theorem kronSetup_independent : Problem18IMPAssignments20261002.Independent kronSetup := by
  intro p hp q hq
  apply noVar_of_reads
  intro h
  exact kronSetup_targets p hp (kronSetup_reads q hq _ h)

/-! ## Address arithmetic -/

theorem kron_facts {a b i : Nat} (ha : 0 < a) (hb : 0 < b) (hi : i < a * b * (a * b)) :
    i / (a * b) < a * b ∧ i / (a * b) * (a * b) ≤ i ∧
    i - i / (a * b) * (a * b) < a * b ∧
    (i - i / (a * b) * (a * b)) / b < a ∧
    (i - i / (a * b) * (a * b)) / b * b ≤ i - i / (a * b) * (a * b) ∧
    i / (a * b) / b < a ∧ i / (a * b) / b * b ≤ i / (a * b) ∧
    (i - i / (a * b) * (a * b)) / b * a + i / (a * b) / b < a * a ∧
    i - i / (a * b) * (a * b) - (i - i / (a * b) * (a * b)) / b * b < b ∧
    i / (a * b) - i / (a * b) / b * b < b ∧
    (i - i / (a * b) * (a * b) - (i - i / (a * b) * (a * b)) / b * b) * b +
      (i / (a * b) - i / (a * b) / b * b) < b * b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have h1 : i / (a * b) < a * b := (Nat.div_lt_iff_lt_mul hab).mpr hi
  have h2 : i / (a * b) * (a * b) ≤ i := Nat.div_mul_le_self _ _
  have h3 : i < i / (a * b) * (a * b) + a * b := Nat.lt_div_mul_add hab
  have h3' : i - i / (a * b) * (a * b) < a * b := by omega
  set s := i - i / (a * b) * (a * b) with hs
  set r := i / (a * b) with hr
  have h4 : s / b < a := (Nat.div_lt_iff_lt_mul hb).mpr h3'
  have h5 : s / b * b ≤ s := Nat.div_mul_le_self _ _
  have h6 : r / b < a := (Nat.div_lt_iff_lt_mul hb).mpr h1
  have h7 : r / b * b ≤ r := Nat.div_mul_le_self _ _
  have h8 : s / b * a + r / b < a * a := by
    have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt h4)
    rw [Nat.succ_mul] at this; omega
  have h9 : s < s / b * b + b := Nat.lt_div_mul_add hb
  have h10 : r < r / b * b + b := Nat.lt_div_mul_add hb
  have h11 : (s - s / b * b) * b + (r - r / b * b) < b * b := by
    have hx : s - s / b * b < b := by omega
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hx)
    rw [Nat.succ_mul] at this; omega
  exact ⟨h1, h2, h3', h4, h5, h6, h7, h8, by omega, by omega, h11⟩

theorem yI_lt {a b i : Nat} (ha : 0 < a) (hb : 0 < b) (hi : i < a * b * (a * b)) :
    yI a b i < a * a := (kron_facts ha hb hi).2.2.2.2.2.2.2.1

theorem xI_lt {a b i : Nat} (ha : 0 < a) (hb : 0 < b) (hi : i < a * b * (a * b)) :
    xI a b i < b * b := (kron_facts ha hb hi).2.2.2.2.2.2.2.2.2.2

section Run
variable {K : Type} [Field K] (F : FieldPresentation K)

def kronCost (Sn a b : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 + (20 * (F.e * (a * a)) + 30) + (20 * (F.e * (b * b)) + 30) +
    Problem18IMPAssignments20261002.cost kronSetup +
    mapCost F .multiply faK fbK 0 (a * b * (a * b)) + (20 * (F.e * (a * b * (a * b))) + 40)

theorem kronStage_run {W Sn bankLen workLen : Nat} {a b yo xo o : Nat}
    (Y : Matrix (Fin a) (Fin a) K) (X : Matrix (Fin b) (Fin b) K) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (ha : σ.vars kA = a) (hb : σ.vars kB = b) (hy : σ.vars kY = yo) (hx : σ.vars kX = xo)
    (ho : σ.vars kO = o) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hvY : Vals F bank σ yo (a * a) (flat2 Y)) (hvX : Vals F bank σ xo (b * b) (flat2 X))
    (hyfit : yo + F.e * (a * a) ≤ bankLen) (hxfit : xo + F.e * (b * b) ≤ bankLen)
    (hofit : o + F.e * (a * b * (a * b)) ≤ workLen)
    (hcap : a * a + b * b + a * b * (a * b) ≤ Sn) :
    ∃ τ, Run W kronStage σ τ (kronCost F Sn a b) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F work τ o (a * b * (a * b)) (kflat a b Y X) ∧
      (∀ j, (j < o ∨ o + F.e * (a * b * (a * b)) ≤ j) →
        (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites kronStage → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hG := hS.glob
  have hmemW := hS.mem_lt
  have hwW := hS.wword
  have hbW := hG.bank_word
  have haa1 : 1 ≤ a * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbb1 : 1 ≤ b * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnn1 : 1 ≤ a * b * (a * b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcapE : F.e * (a * a) + F.e * (b * b) + F.e * (a * b * (a * b)) ≤ Sn * F.e := by
    have := Nat.mul_le_mul_left F.e hcap
    rw [Nat.mul_comm F.e Sn] at this; nlinarith
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hle1 : a ≤ a * a := Nat.le_mul_of_pos_right _ (by omega)
  have hle2 : b ≤ b * b := Nat.le_mul_of_pos_right _ (by omega)
  have hle3 : a * b ≤ a * b * (a * b) := Nat.le_mul_of_pos_right _ (by omega)
  have hle4 : a * a ≤ F.e * (a * a) := Nat.le_mul_of_pos_left _ he
  have hle5 : b * b ≤ F.e * (b * b) := Nat.le_mul_of_pos_left _ he
  have hle6 : a * b * (a * b) ≤ F.e * (a * b * (a * b)) := Nat.le_mul_of_pos_left _ he
  have hle7 : a * a + b * b ≤ F.e * (a * a + b * b) := Nat.le_mul_of_pos_left _ he
  have hdist : F.e * (a * a + b * b) = F.e * (a * a) + F.e * (b * b) := Nat.mul_add _ _ _
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1', hi1, ho1⟩ := reset_run F hG hS.tail
  have k1 : ∀ x ∈ [kA, kB, kY, kX, kO, memTail], σ1.vars x = σ.vars x :=
    fun x hx => hv1 x (by revert hx x; decide)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  have hb1' : σ1.arrs bank = σ.arrs bank := ha1' _ bank_ne_mem
  -- load Y
  have eY1 : (Expr.var kY).evalB W σ1 = some yo := by
    rw [← hy, ← k1 kY (by simp)]; exact evalB_var (by rw [k1 kY (by simp), hy]; omega)
  have eD1 : (ph (.lit 0)).evalB W σ1 = some (F.e + 1 + F.e * 0) := by
    have := evalB_fine (B := W) (σ := σ1) (ph (.lit 0))
      (by simp only [Fine, ph, evalN, Bop.apply, he1]; omega)
    simpa [ph, evalN, he1] using this
  have eN1 : (wo aaE).evalB W σ1 = some (F.e * (a * a)) := by
    have := evalB_fine (B := W) (σ := σ1) (wo aaE)
      (by simp only [Fine, wo, aaE, evalN, Bop.apply, he1, k1 kA (by simp), ha]; omega)
    simpa [wo, aaE, evalN, he1, k1 kA (by simp), ha] using this
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := loadA_run F bank bank_ne_mem hG1
    hV1 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eY1 eD1 eN1
    (by rw [hb1']; exact hG.bank_len) hbW (vals_frame F hvY hb1') hyfit (by omega) (by omega)
  have k2 : ∀ x ∈ [kA, kB, kY, kX, kO, memTail], σ2.vars x = σ.vars x :=
    fun x hx => (hv2 x (by revert hx x; decide)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  have hb2 : σ2.arrs bank = σ.arrs bank := (ha2 _ bank_ne_mem).trans hb1'
  -- load X
  have eX2 : (Expr.var kX).evalB W σ2 = some xo := by
    rw [← hx, ← k2 kX (by simp)]; exact evalB_var (by rw [k2 kX (by simp), hx]; omega)
  have eD2 : (ph aaE).evalB W σ2 = some (F.e + 1 + F.e * (a * a)) := by
    have := evalB_fine (B := W) (σ := σ2) (ph aaE)
      (by simp only [Fine, ph, aaE, evalN, Bop.apply, he2, k2 kA (by simp), ha]
          (repeat' apply And.intro) <;> omega)
    simpa [ph, aaE, evalN, he2, k2 kA (by simp), ha] using this
  have eN2 : (wo bbK).evalB W σ2 = some (F.e * (b * b)) := by
    have := evalB_fine (B := W) (σ := σ2) (wo bbK)
      (by simp only [Fine, wo, bbK, evalN, Bop.apply, he2, k2 kB (by simp), hb]; omega)
    simpa [wo, bbK, evalN, he2, k2 kB (by simp), hb] using this
  obtain ⟨σ3, hr3, hG3, hV3, hM3, hf3, hv3, ha3, hi3, ho3⟩ := loadA_run F bank bank_ne_mem hG2
    hV2 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eX2 eD2 eN2
    (by rw [hb2]; exact hG.bank_len) hbW (vals_frame F hvX hb2) hxfit (by omega) (by omega)
  have k3 : ∀ x ∈ [kA, kB, kY, kX, kO, memTail], σ3.vars x = σ.vars x :=
    fun x hx => (hv3 x (by revert hx x; decide)).trans (k2 x hx)
  have he3 : σ3.vars canonical.e = F.e := hG3.e_reg
  have hM2' : MemVals F σ3 (F.e + 1 + F.e * 0) (a * a) (flat2 Y) := by
    intro i hi
    rw [slice_frame F hf3 (Or.inl ?_)]
    · exact hM2 i hi
    · have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this; omega
  have h3a : σ3.vars kA = a := (k3 kA (by simp)).trans ha
  have h3b : σ3.vars kB = b := (k3 kB (by simp)).trans hb
  -- setup
  let v : Expr → Nat := evalN σ3
  have hv : ∀ q ∈ kronSetup, q.2.evalB W σ3 = some (v q.2) := by
    intro q hq
    apply evalB_fine
    simp only [kronSetup, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [Fine, oK, nnE, NE, ph, aaE, bbK, evalN, Bop.apply, he3, h3a, h3b] <;>
      (repeat' apply And.intro) <;> omega
  let σ4 := Problem18IMPAssignments20261002.applyValues kronSetup v σ3
  have hr4 : Run W (Problem18IMPAssignments20261002.program kronSetup) σ3 σ4
      (Problem18IMPAssignments20261002.cost kronSetup) :=
    Problem18IMPAssignments20261002.run_assignments kronSetup v σ3 hv kronSetup_independent
  have harr4 : σ4.arrs = σ3.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have k4 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail, kA, kB, kY, kX, kO],
      σ4.vars x = σ3.vars x := by
    intro x hx
    apply Problem18IMPAssignments20261002.applyValues_vars
    intro hx'
    exact kronSetup_fresh x hx' hx
  have s4 : σ4.vars mOut = F.e + 1 + F.e * (a * a + b * b) ∧
      σ4.vars mCnt = a * b * (a * b) ∧ σ4.vars canonical.exp = 0 := by
    have he3' : σ3.vars "P18.e" = F.e := he3
    simp only [σ4, v, kronSetup, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [he3', oK, nnE, NE, ph, aaE, bbK, evalN, Bop.apply,
      h3a, h3b, canonical, mOut, mCnt]
  obtain ⟨sO, sC, sEx⟩ := s4
  have hV4 : ValidMemory F W σ4 :=
    valid_applyValues F kronSetup v hV3 (by decide)
  have hG4 : Glob F W Sn bankLen σ4 := Glob.transfer F hG3 (k4 _ (by simp)) (k4 _ (by simp))
    (k4 _ (by simp)) (fun _ => by rw [harr4]) (fun _ => by rw [harr4])
  have h4a : σ4.vars kA = a := (k4 kA (by simp)).trans h3a
  have h4b : σ4.vars kB = b := (k4 kB (by simp)).trans h3b
  have h4e : σ4.vars canonical.e = F.e := (k4 _ (by simp)).trans he3
  -- the map
  let A : Nat → Nat := fun i => F.e + 1 + F.e * yI a b i
  let Bf : Nat → Nat := fun i => F.e + 1 + F.e * (a * a + xI a b i)
  have hyb : ∀ i < a * b * (a * b), F.e * yI a b i + F.e ≤ F.e * (a * a) := by
    intro i hi
    have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt (yI_lt (by omega) (by omega) hi))
    rw [Nat.mul_succ] at this; exact this
  have hxb : ∀ i < a * b * (a * b), F.e * (a * a + xI a b i) + F.e ≤ F.e * (a * a + b * b) := by
    intro i hi
    have := Nat.mul_le_mul_left F.e (show a * a + xI a b i + 1 ≤ a * a + b * b by
      have := xI_lt (by omega) (by omega) hi; omega)
    rw [Nat.mul_succ] at this; exact this
  have hagree : ∀ ρ, Agree σ4 ρ → ρ.vars canonical.e = F.e ∧ ρ.vars kA = a ∧ ρ.vars kB = b := by
    intro ρ hρ
    exact ⟨(hρ _ (by decide) (by decide)).trans h4e, (hρ _ (by decide) (by decide)).trans h4a,
      (hρ _ (by decide) (by decide)).trans h4b⟩
  obtain ⟨σ5, hr5, hG5, hV5, hv5, ha5, hi5, ho5, hf5, hval5⟩ := map_glob F .multiply faK fbK
    (A := A) (Bf := Bf) (n := a * b * (a * b)) (o := F.e + 1 + F.e * (a * a + b * b)) hG4 hV4
    sC sO (by rw [sEx]; omega) (by omega) (by omega)
    (fun i hi => by have := hyb i hi; simp only [A]; omega)
    (fun i hi => by have := hxb i hi; simp only [Bf]; omega)
    (fun i hi => by have := hyb i hi; simp only [A]; omega)
    (fun i hi => by have := hxb i hi; simp only [Bf]; omega)
    (by
      intro ρ hρ hi
      obtain ⟨hre, hra, hrb⟩ := hagree ρ hρ
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
        kron_facts (a := a) (b := b) (by omega) (by omega) hi
      have hyb' := hyb _ hi
      simp only [yI, sI, rI] at hyb'
      have := evalB_fine (B := W) (σ := ρ) faK
        (by simp only [Fine, faK, ph, yIE, sE, rE, NE, evalN, Bop.apply, hre, hra, hrb]
            (repeat' apply And.intro) <;>
              first | omega | exact lt_of_le_of_lt (Nat.le_add_right _ _) (lt_trans f8 (by omega)))
      simpa [faK, ph, yIE, sE, rE, NE, evalN, hre, hra, hrb, A, yI, sI, rI] using this)
    (by
      intro ρ hρ hi
      obtain ⟨hre, hra, hrb⟩ := hagree ρ hρ
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
        kron_facts (a := a) (b := b) (by omega) (by omega) hi
      have hxb' := hxb _ hi
      simp only [xI, sI, rI] at hxb'
      have := evalB_fine (B := W) (σ := ρ) fbK
        (by simp only [Fine, fbK, ph, aaE, xIE, sE, rE, NE, evalN, Bop.apply, hre, hra, hrb]
            (repeat' apply And.intro) <;> omega)
      simpa [fbK, ph, aaE, xIE, sE, rE, NE, evalN, hre, hra, hrb, Bf, xI, sI, rI] using this)
  have k5 : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail, kA, kB, kY, kX, kO],
      σ5.vars x = σ3.vars x := by
    intro x hx
    rw [hv5 x (by revert hx x; decide) (by revert hx x; decide), k4 x hx]
  have hsl : ∀ base, slice F σ4 canonical base = slice F σ3 canonical base := by
    intro base; unfold slice; rw [harr4]
  have hOut : MemVals F σ5 (F.e + 1 + F.e * (a * a + b * b)) (a * b * (a * b)) (kflat a b Y X) := by
    intro i hi
    rw [hval5 i hi, hsl, hsl]
    simp only [Primitive.value, A, Bf, kflat]
    congr 1
    · have := hM2' (yI a b i) (yI_lt (by omega) (by omega) hi)
      rw [Nat.mul_zero, Nat.add_zero] at this; exact this
    · have := hM3 (xI a b i) (xI_lt (by omega) (by omega) hi)
      rw [Nat.mul_add, ← Nat.add_assoc]; exact this
  -- store
  have he5 : σ5.vars canonical.e = F.e := (k5 _ (by simp)).trans he3
  have h5a : σ5.vars kA = a := (k5 kA (by simp)).trans h3a
  have h5b : σ5.vars kB = b := (k5 kB (by simp)).trans h3b
  have eS5 : oK.evalB W σ5 = some (F.e + 1 + F.e * (a * a + b * b)) := by
    have := evalB_fine (B := W) (σ := σ5) oK
      (by simp only [Fine, oK, ph, aaE, bbK, evalN, Bop.apply, he5, h5a, h5b]
          (repeat' apply And.intro) <;> omega)
    simpa [oK, ph, aaE, bbK, evalN, he5, h5a, h5b] using this
  have eO5 : (Expr.var kO).evalB W σ5 = some o := by
    have h5o : σ5.vars kO = o := ((k5 kO (by simp)).trans (k3 kO (by simp))).trans ho
    rw [← h5o]; exact evalB_var (by rw [h5o]; omega)
  have eN5 : (wo nnE).evalB W σ5 = some (F.e * (a * b * (a * b))) := by
    have := evalB_fine (B := W) (σ := σ5) (wo nnE)
      (by simp only [Fine, wo, nnE, NE, evalN, Bop.apply, he5, h5a, h5b]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, nnE, NE, evalN, he5, h5a, h5b] using this
  have hw5 : σ5.arrs work = σ.arrs work := by
    rw [ha5 work work_ne_mem work_ne_scratch, harr4, ha3 _ work_ne_mem, ha2 _ work_ne_mem,
      ha1' _ work_ne_mem]
  obtain ⟨σ6, hr6, hG6, hW6, hf6, hl6, hv6, ha6, hi6, ho6⟩ := storeA_run F work work_ne_mem
    work_ne_bank hG5 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    eS5 eO5 eN5 hOut (fun j hj => hV5.coefficients _ (by rw [hG5.mem_len]; omega))
    (by omega) (by rw [hw5]; exact hS.wlen) hwW hofit
  have hrun := hr1.seq (hr2.seq (hr3.seq (hr4.seq (hr5.seq hr6))))
  refine ⟨σ6, hrun.mono ?_, ?_, hW6, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · rw [sEx]
    simp only [kronCost, oK, ph, wo, aaE, bbK, nnE, NE, Expr.size]; omega
  · refine FState.transfer F hS hG6 ?_ (by rw [hl6, hS.wlen])
    rw [hv6 _ (by decide), k5 _ (by simp), k3 _ (by simp)]
  · intro j hj; rw [hf6 j hj, hw5]
  · intro arr h1 h2 h3
    rw [ha6 arr h3, ha5 arr h1 h2, harr4, ha3 _ h1, ha2 _ h1, ha1' _ h1]
  · rw [hi6, hi5, Problem18IMPAssignments20261002.applyValues_inp, hi3, hi2, hi1]
  · rw [ho6, ho5, Problem18IMPAssignments20261002.applyValues_out, ho3, ho2, ho1]

end Run

end Mathproof.Problem18PairLargeMidKron20261004
end

-- Module 1570/1686: Mathproof.Meta.Problem18PairLargeMidKronH20261004
section
/-!
# PAIR-LARGE-MID: the KRON/H stage

`kronHProgram`: with `X` (`b × b`, bank at `mX`), `Y` (`a × a`, bank at `mY`) and the
sorted source `A` (PAIR-LARGE's `TensorAt`, bank at `mAo`):

1. `K2 = (Y ⊗ X)ᵀ` into work (`kronStage`);
2. `H = A_(c × ab) * K2` (`prodStage bank work`), stored to the bank at `mH`;
3. `dy = rawGram ha u q Y` (`gramCore`), stored to the bank at `mDy`.

`H = outerImage A Y X` (`MidMath.outer_eq`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeMidKronH20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Problem18ClaudeIMPSlots20261001
open Problem18OrthogonalAssembly (RectTensor)
open Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeGather20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeMidMath20261004 Mathproof.Problem18PairLargeMidGram20261004
open Mathproof.Problem18PairLargeMidUndo20261004 Mathproof.Problem18PairLargeMidKron20261004

def mY : String := "P18.pair.mid.Y"
def mAo : String := "P18.pair.mid.A"
def mH : String := "P18.pair.mid.H"
def mDy : String := "P18.pair.mid.dy"

def abE : Expr := .mul (.var mA) (.var mB)
def NNE : Expr := .mul abE abE
def cabH : Expr := .mul (.var mC) abE

def kronSetup2 : List (String × Expr) :=
  [(kA, .var mA), (kB, .var mB), (kY, .var mY), (kX, .var mX), (kO, .lit 0)]

def hProdSetup : List (String × Expr) :=
  [(qL, .var mAo), (qR, .lit 0), (qO, wo NNE), (qM, .var mC), (qN, abE), (qP, abE)]

def dyGramSetup : List (String × Expr) := [(gN, .var mA), (gZ, .var mY), (gD, .var mDy)]

def kronHProgram : Com :=
  .seq (Problem18IMPAssignments20261002.program kronSetup2) <|
  .seq kronStage <|
  .seq (Problem18IMPAssignments20261002.program hProdSetup) <|
  .seq (Mathproof.Problem18PairLargeMidProd20261004.prodStage bank work) <|
  .seq (copyBlock work bank (wo NNE) (.var mH) (wo cabH)) <|
  .seq (Problem18IMPAssignments20261002.program dyGramSetup) <|
    gramCore

theorem kronSetup2_independent : Problem18IMPAssignments20261002.Independent kronSetup2 := by
  intro p hp q hq; apply noVar_of_reads; revert p q; decide

theorem hProdSetup_independent : Problem18IMPAssignments20261002.Independent hProdSetup := by
  intro p hp q hq; apply noVar_of_reads; revert p q; decide

theorem dyGramSetup_independent : Problem18IMPAssignments20261002.Independent dyGramSetup := by
  intro p hp q hq; apply noVar_of_reads; revert p q; decide

def hKeep : List String := [mA, mB, mC, mX, mY, mAo, mH, mDy, mU, mQ, memTail]

theorem kronSetup2_fresh : ∀ x ∈ kronSetup2.map Prod.fst,
    x ∉ hKeep ++ [canonical.e, canonical.p, canonical.modBase] := by decide

theorem hProdSetup_fresh : ∀ x ∈ hProdSetup.map Prod.fst,
    x ∉ hKeep ++ [canonical.e, canonical.p, canonical.modBase] := by decide

theorem dyGramSetup_fresh : ∀ x ∈ dyGramSetup.map Prod.fst,
    x ∉ hKeep ++ [canonical.e, canonical.p, canonical.modBase] := by decide

section Run
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def kronHCost (Sn a b c x : Nat) : Nat :=
  Problem18IMPAssignments20261002.cost kronSetup2 + kronCost F Sn a b +
  Problem18IMPAssignments20261002.cost hProdSetup +
  Mathproof.Problem18PairLargeMidProd20261004.prodCost F Sn c (a * b) (a * b) +
  (20 * (F.e * (c * (a * b))) + 13 + (wo NNE).size + 1 + (wo cabH).size) +
  Problem18IMPAssignments20261002.cost dyGramSetup + gramCost F Sn a x

def kronHWords (a b c : Nat) : Nat := a * b * (a * b) + c * (a * b) + 3 * (a * a) + 2 * a

def kronHSlots (a b c : Nat) : Nat :=
  a * a + b * b + a * b * (a * b) + 2 * (c * (a * b)) + 3 * (a * a) + 2 * a + 3

theorem kronH_run {W Sn bankLen workLen a b c xo yo ao ho dyo : Nat} {u : Bool} {q : Nat}
    (ha0 : 0 < a) (X : Matrix (Fin b) (Fin b) K) (Y : Matrix (Fin a) (Fin a) K)
    (A : RectTensor a b c K) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (ha : σ.vars mA = a) (hbr : σ.vars mB = b) (hc : σ.vars mC = c)
    (hu : σ.vars mU = if u then 1 else 0) (hq : σ.vars mQ = q)
    (hx : σ.vars mX = xo) (hy : σ.vars mY = yo) (hao : σ.vars mAo = ao) (hh : σ.vars mH = ho)
    (hdy : σ.vars mDy = dyo)
    (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hqW : q + 1 < W)
    (hvX : Vals F bank σ xo (b * b) (flat2 X)) (hvY : Vals F bank σ yo (a * a) (flat2 Y))
    (hA : TensorAt F bank σ ao A)
    (hxfit : xo + F.e * (b * b) ≤ bankLen) (hyfit : yo + F.e * (a * a) ≤ bankLen)
    (hafit : ao + F.e * (c * (a * b)) ≤ bankLen) (hhfit : ho + F.e * (c * (a * b)) ≤ bankLen)
    (hdyfit : dyo + F.e ≤ bankLen)
    (hsepY : yo + F.e * (a * a) ≤ ho ∨ ho + F.e * (c * (a * b)) ≤ yo)
    (hsepD : dyo + F.e ≤ ho ∨ ho + F.e * (c * (a * b)) ≤ dyo)
    (hwork : F.e * kronHWords a b c ≤ workLen) (hcap : kronHSlots a b c ≤ Sn) :
    ∃ τ, Run W kronHProgram σ τ (kronHCost F Sn a b c (ex u q)) ∧
      FState F W Sn bankLen workLen τ ∧
      TensorAt F bank τ ho (Problem18LargeRecoveryCriterion20261001.outerImage A Y X) ∧
      Vals F bank τ dyo 1 (fun _ => rawGram ha0 u q Y) ∧
      (∀ j, (j < ho ∨ ho + F.e * (c * (a * b)) ≤ j) → (j < dyo ∨ dyo + F.e ≤ j) →
        (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work → arr ≠ bank →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites kronHProgram → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hbW := hS.glob.bank_word
  have hmW := hS.mem_lt
  have ha1 : 1 ≤ a := ha0
  have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNN1 : 1 ≤ a * b * (a * b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcab1 : 1 ≤ c * (a * b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hable : a * b ≤ a * b * (a * b) := Nat.le_mul_of_pos_right _ hab1
  have hcle : c ≤ c * (a * b) := Nat.le_mul_of_pos_right _ hab1
  have hale : a ≤ a * b := Nat.le_mul_of_pos_right _ hb1
  have hble : b ≤ a * b := Nat.le_mul_of_pos_left _ ha1
  have hNNE : a * b * (a * b) ≤ F.e * (a * b * (a * b)) := Nat.le_mul_of_pos_left _ he
  have hcabE : c * (a * b) ≤ F.e * (c * (a * b)) := Nat.le_mul_of_pos_left _ he
  have hwE : F.e * (a * b * (a * b)) + F.e * (c * (a * b)) + F.e * (3 * (a * a) + 2 * a) ≤
      workLen := by
    have : F.e * kronHWords a b c = F.e * (a * b * (a * b)) + F.e * (c * (a * b)) +
      F.e * (3 * (a * a) + 2 * a) := by simp only [kronHWords]; ring
    omega
  have hcapS : a * a + b * b + a * b * (a * b) + 2 * (c * (a * b)) + 3 * (a * a) + 2 * a + 3 ≤
    Sn := hcap
  -- step 0: kron registers
  let v0 : Expr → Nat := evalN σ
  have hv0 : ∀ p ∈ kronSetup2, p.2.evalB W σ = some (v0 p.2) := by
    intro p hp
    apply evalB_fine
    simp only [kronSetup2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Fine, ha, hbr, hx, hy] <;> omega
  let σ0 := Problem18IMPAssignments20261002.applyValues kronSetup2 v0 σ
  have r0 : Run W (Problem18IMPAssignments20261002.program kronSetup2) σ σ0
      (Problem18IMPAssignments20261002.cost kronSetup2) :=
    Problem18IMPAssignments20261002.run_assignments kronSetup2 v0 σ hv0 kronSetup2_independent
  have hS0 : FState F W Sn bankLen workLen σ0 :=
    FState.applyValues F kronSetup2 v0 hS (by
      intro x hx hx'; exact kronSetup2_fresh x hx (by revert hx'; simp [hKeep]; tauto))
  have k0 : ∀ x ∈ hKeep, σ0.vars x = σ.vars x := by
    intro x hx
    apply Problem18IMPAssignments20261002.applyValues_vars
    intro h'; exact kronSetup2_fresh x h' (by simp [hx])
  have s0 : σ0.vars kA = a ∧ σ0.vars kB = b ∧ σ0.vars kY = yo ∧ σ0.vars kX = xo ∧
      σ0.vars kO = 0 := by
    have ha' : σ.vars "P18.pair.mid.a" = a := ha
    have hb' : σ.vars "P18.pair.mid.b" = b := hbr
    have hx' : σ.vars "P18.pair.mid.X" = xo := hx
    have hy' : σ.vars "P18.pair.mid.Y" = yo := hy
    simp only [σ0, v0, kronSetup2, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [evalN, ha', hb', hx', hy', kA, kB, kY, kX, kO, mA, mB,
      mX, mY]
  obtain ⟨sA, sB, sY, sX, sO⟩ := s0
  -- step 1: K2
  obtain ⟨σ1, r1, hS1, hK1, hf1, ha1', hk1, hi1, ho1⟩ := kronStage_run F Y X hS0 sA sB sY sX sO
    ha1 hb1 (vals_eq F hvY rfl) (vals_eq F hvX rfl) hyfit hxfit
    (by simp only [Nat.zero_add]; omega) (by omega)
  have kk1 : ∀ x ∈ hKeep, σ1.vars x = σ.vars x :=
    fun x hx => (hk1 x (by revert hx x; decide)).trans (k0 x hx)
  have e1 : σ1.vars canonical.e = F.e := hS1.glob.e_reg
  have hbank1 : σ1.arrs bank = σ.arrs bank := by
    rw [ha1' _ bank_ne_mem (by decide) (Ne.symm work_ne_bank)]; rfl
  -- step 2: product registers
  have h1a : σ1.vars mA = a := (kk1 mA (by simp [hKeep])).trans ha
  have h1b : σ1.vars mB = b := (kk1 mB (by simp [hKeep])).trans hbr
  have h1c : σ1.vars mC = c := (kk1 mC (by simp [hKeep])).trans hc
  have h1ao : σ1.vars mAo = ao := (kk1 mAo (by simp [hKeep])).trans hao
  let v2 : Expr → Nat := evalN σ1
  have hv2 : ∀ p ∈ hProdSetup, p.2.evalB W σ1 = some (v2 p.2) := by
    intro p hp
    apply evalB_fine
    simp only [hProdSetup, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fine, wo, NNE, abE, evalN, Bop.apply, e1, h1a, h1b, h1c, h1ao] <;>
      (repeat' apply And.intro) <;> omega
  let σ2 := Problem18IMPAssignments20261002.applyValues hProdSetup v2 σ1
  have r2 : Run W (Problem18IMPAssignments20261002.program hProdSetup) σ1 σ2
      (Problem18IMPAssignments20261002.cost hProdSetup) :=
    Problem18IMPAssignments20261002.run_assignments hProdSetup v2 σ1 hv2 hProdSetup_independent
  have hS2 : FState F W Sn bankLen workLen σ2 :=
    FState.applyValues F hProdSetup v2 hS1 (by
      intro x hx hx'; exact hProdSetup_fresh x hx (by revert hx'; simp [hKeep]; tauto))
  have harr2 : σ2.arrs = σ1.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have kk2 : ∀ x ∈ hKeep, σ2.vars x = σ.vars x := by
    intro x hx
    rw [Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ (fun h' =>
      hProdSetup_fresh x h' (by simp [hx]))]
    exact kk1 x hx
  have s2 : σ2.vars qL = ao ∧ σ2.vars qR = 0 ∧ σ2.vars qO = F.e * (a * b * (a * b)) ∧
      σ2.vars qM = c ∧ σ2.vars qN = a * b ∧ σ2.vars qP = a * b := by
    have he1' : σ1.vars "P18.e" = F.e := e1
    have ha' : σ1.vars "P18.pair.mid.a" = a := h1a
    have hb' : σ1.vars "P18.pair.mid.b" = b := h1b
    have hc' : σ1.vars "P18.pair.mid.c" = c := h1c
    have hao' : σ1.vars "P18.pair.mid.A" = ao := h1ao
    simp only [σ2, v2, hProdSetup, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [he1', ha', hb', hc', hao', wo, NNE, abE, evalN,
      Bop.apply, canonical, mA, mB, mC, mAo, qL, qR, qO, qM, qN, qP,
      Mathproof.Problem18PairLargeMidProd20261004.pL, Mathproof.Problem18PairLargeMidProd20261004.pR,
      Mathproof.Problem18PairLargeMidProd20261004.pO, Mathproof.Problem18PairLargeMidProd20261004.pM,
      Mathproof.Problem18PairLargeMidProd20261004.pN, Mathproof.Problem18PairLargeMidProd20261004.pP]
  obtain ⟨sL, sR, sO', sM, sN, sP⟩ := s2
  -- step 3: H = A * K2
  have hAv : Vals F bank σ2 ao (c * (a * b)) (tflat A) := by
    have := (tensorAt_iff_vals F bank σ ao A).mp hA
    exact vals_eq F this (by rw [harr2, hbank1])
  obtain ⟨σ3, r3, hS3, hv3, hf3, ha3, hk3, hi3, ho3⟩ :=
    Mathproof.Problem18PairLargeMidProd20261004.prodStage_run F bank work bank_ne_mem work_ne_mem
    (fL := tflat A) (fR := kflat a b Y X)
    hS2 sL sR sO' sM sN sP hc1 hab1 hab1 hS2.glob.bank_len hbW hS2.wlen hWw hAv
    (vals_eq F hK1 (by rw [harr2]))
    hafit (by omega) (by omega) (by omega)
  have e3 : σ3.vars canonical.e = F.e := hS3.glob.e_reg
  have kk3 : ∀ x ∈ hKeep, σ3.vars x = σ.vars x :=
    fun x hx => (hk3 x (by revert hx x; decide)).trans (kk2 x hx)
  have h3a : σ3.vars mA = a := (kk3 mA (by simp [hKeep])).trans ha
  have h3b : σ3.vars mB = b := (kk3 mB (by simp [hKeep])).trans hbr
  have h3c : σ3.vars mC = c := (kk3 mC (by simp [hKeep])).trans hc
  have h3h : σ3.vars mH = ho := (kk3 mH (by simp [hKeep])).trans hh
  -- step 4: H into the bank
  have es4 : (wo NNE).evalB W σ3 = some (F.e * (a * b * (a * b))) := by
    have := evalB_fine (B := W) (σ := σ3) (wo NNE)
      (by simp only [Fine, wo, NNE, abE, evalN, Bop.apply, e3, h3a, h3b]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, NNE, abE, evalN, e3, h3a, h3b] using this
  have ed4 : (Expr.var mH).evalB W σ3 = some ho := by
    rw [← h3h]; exact evalB_var (by rw [h3h]; omega)
  have en4 : (wo cabH).evalB W σ3 = some (F.e * (c * (a * b))) := by
    have := evalB_fine (B := W) (σ := σ3) (wo cabH)
      (by simp only [Fine, wo, cabH, abE, evalN, Bop.apply, e3, h3a, h3b, h3c]
          (repeat' apply And.intro) <;> omega)
    simpa [wo, cabH, abE, evalN, e3, h3a, h3b, h3c] using this
  obtain ⟨σ4, r4, hS4, hv4, hf4, hk4, ha4, hi4, ho4⟩ := toBank_run F hS3
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) es4 ed4 en4 hv3
    (by omega) hhfit
  have kk4 : ∀ x ∈ hKeep, σ4.vars x = σ.vars x :=
    fun x hx => (hk4 x (by revert hx x; decide)).trans (kk3 x hx)
  have hbank3 : σ3.arrs bank = σ.arrs bank := by
    rw [ha3 _ bank_ne_mem (by decide) (Ne.symm work_ne_bank), harr2, hbank1]
  -- step 5: gram registers
  have h4a : σ4.vars mA = a := (kk4 mA (by simp [hKeep])).trans ha
  have h4y : σ4.vars mY = yo := (kk4 mY (by simp [hKeep])).trans hy
  have h4d : σ4.vars mDy = dyo := (kk4 mDy (by simp [hKeep])).trans hdy
  let v5 : Expr → Nat := evalN σ4
  have hv5 : ∀ p ∈ dyGramSetup, p.2.evalB W σ4 = some (v5 p.2) := by
    intro p hp
    apply evalB_fine
    simp only [dyGramSetup, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Fine, h4a, h4y, h4d] <;> omega
  let σ5 := Problem18IMPAssignments20261002.applyValues dyGramSetup v5 σ4
  have r5 : Run W (Problem18IMPAssignments20261002.program dyGramSetup) σ4 σ5
      (Problem18IMPAssignments20261002.cost dyGramSetup) :=
    Problem18IMPAssignments20261002.run_assignments dyGramSetup v5 σ4 hv5 dyGramSetup_independent
  have hS5 : FState F W Sn bankLen workLen σ5 :=
    FState.applyValues F dyGramSetup v5 hS4 (by
      intro x hx hx'; exact dyGramSetup_fresh x hx (by revert hx'; simp [hKeep]; tauto))
  have harr5 : σ5.arrs = σ4.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have kk5 : ∀ x ∈ hKeep, σ5.vars x = σ.vars x := by
    intro x hx
    rw [Problem18IMPAssignments20261002.applyValues_vars _ _ _ _ (fun h' =>
      dyGramSetup_fresh x h' (by simp [hx]))]
    exact kk4 x hx
  have s5 : σ5.vars gN = a ∧ σ5.vars gZ = yo ∧ σ5.vars gD = dyo := by
    have ha' : σ4.vars "P18.pair.mid.a" = a := h4a
    have hy' : σ4.vars "P18.pair.mid.Y" = yo := h4y
    have hd' : σ4.vars "P18.pair.mid.dy" = dyo := h4d
    simp only [σ5, v5, dyGramSetup, Problem18IMPAssignments20261002.applyValues, List.foldl,
      vars_setVar]
    simp (config := { decide := true }) [evalN, ha', hy', hd', gN, gZ, gD, mA, mY, mDy]
  -- Y survives
  have hvY5 : Vals F bank σ5 yo (a * a) (flat2 Y) := by
    intro i hi t
    have := index_split (e := F.e) t.isLt hi
    rw [harr5, hf4 _ (by
      rcases hsepY with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)), hbank3]
    exact hvY i hi t
  -- step 6: dy
  obtain ⟨σ6, r6, hS6, -, -, vb6, hf6, ha6, hk6, hi6, ho6⟩ := gram_run F ha0 Y hS5
    s5.1 s5.2.1 s5.2.2 ((kk5 mU (by simp [hKeep])).trans hu) ((kk5 mQ (by simp [hKeep])).trans hq)
    hqW hvY5 hyfit hdyfit
    (by have : F.e * (3 * (a * a) + 2 * a) ≤ workLen := by omega
        exact this)
    (by omega)
  have hrun := r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6)))))
  refine ⟨σ6, hrun.mono ?_, hS6, ?_, vb6, ?_, ?_, (run_frame hrun).1, ?_, ?_⟩
  · simp only [kronHCost, Expr.size]; omega
  · rw [tensorAt_iff_vals]
    intro i hi t
    have := index_split (e := F.e) t.isLt hi
    rw [hf6 _ (by
      rcases hsepD with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)), harr5]
    rw [outer_eq A Y X i hi]
    exact hv4 i hi t
  · intro j h1 h2
    rw [hf6 j h2, harr5, hf4 j h1, hbank3]
  · intro arr h1 h2 h3 h4
    rw [ha6 arr h1 h2 h3 h4, harr5, ha4 arr h4, ha3 arr h1 h2 h3, harr2, ha1' arr h1 h2 h3]
    rfl
  · rw [hi6, Problem18IMPAssignments20261002.applyValues_inp, hi4, hi3,
      Problem18IMPAssignments20261002.applyValues_inp, hi1,
      Problem18IMPAssignments20261002.applyValues_inp]
  · rw [ho6, Problem18IMPAssignments20261002.applyValues_out, ho4, ho3,
      Problem18IMPAssignments20261002.applyValues_out, ho1,
      Problem18IMPAssignments20261002.applyValues_out]

end Run

end Mathproof.Problem18PairLargeMidKronH20261004
end

-- Module 1577/1686: Mathproof.Meta.Problem18PairLargeFinalProgram20261004
section
/-!
# PAIR-LARGE-FINAL: the assembled program, its input contract and frame lemmas

`finalProgram` reads every dimension from registers.  Work-array layout (in values, each
`e` words): `0..8` scalars; `8` H; `8+P` B; `8+2P` Gram(H); `+N²` scaled Gram(H);
`+N²` Gram(B); `+N²` P' = [s•H | 1^w]; `+c(N+1)` Q' = [B | 1^w]; with `N = a*b`, `P = c*N`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeFinalProgram20261004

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

noncomputable section

def rK1 : String := "P18.pair.final.k1"

abbrev asg := Problem18IMPAssignments20261002.program

def nnE : Expr := .mul (.var rN) (.var rN)
def iHW : Expr := .lit 8
def iBW : Expr := .add (.lit 8) cNe
def iGH : Expr := .add iBW cNe
def iGHs : Expr := .add iGH nnE
def iGB : Expr := .add iGHs nnE
def iP : Expr := .add iGB nnE
def iQ : Expr := .add iP (.mul (.var rC) (.add (.var rN) (.lit 1)))

def modeU : List (String × Expr) := [(rW, .lit 0), (rSi, .lit 7), (rEx, .var rQ), (rNf, .lit 1)]
def modeT : List (String × Expr) := [(rW, .lit 1), (rSi, .lit 6), (rEx, .lit 1), (rNf, .lit 1)]
def modeO : List (String × Expr) := [(rW, .lit 0), (rSi, .lit 7), (rEx, .lit 1)]

def modeSel : Com :=
  .ite (.eq (.var rU) (.lit 1)) (asg modeU)
    (.ite (.eq (.var canonical.p) (.lit 2)) (asg modeT) (asg modeO))

def gB : List (String × Expr) := [(canonical.exp, .var rEx), (gS, wo iBW), (gO, wo iGB)]

def aB : List (String × Expr) := [(canonical.exp, .lit 0), (aS, wo iBW), (aSc, wo (.lit 7)),
  (aO, wo iQ)]
def k1 : List (String × Expr) := [(canonical.exp, .lit 0), (pP, wo iP), (pQ, wo iQ)]
def k2 : List (String × Expr) := [(pP, wo iQ), (pQ, wo iP)]

def resE : Expr := .mul (.mul (.var rNf) (.var rKf)) (.mul (.var rK1) (.var rGf))

def scaleCall : Com := opCall .multiply (wo iGH) (wo (.lit 2)) (wo iGHs) nnE (.lit 1) (.lit 0)

def stInit : Com := .seq (.assign rN (.mul (.var rA) (.var rB))) (.seq scalStage modeSel)
def stCopy : Com :=
  .seq (copyBlock bank work (.var rH) (wo iHW) (wo cNe))
    (copyBlock bank work (.var rT) (wo iBW) (wo cNe))
def gramStep (S O : Expr) : Com :=
  .seq (asg [(canonical.exp, .var rEx), (gS, wo S), (gO, wo O)]) gramCore
def stCmp : Com :=
  .seq (.assign canonical.exp (.lit 0)) <| .seq scaleCall <| .seq (.assign rGf (.lit 1)) <|
    cmpV rGf (wo iGHs) (wo iGB) (wo nnE)
def augStep (S SC O : Expr) : Com :=
  .seq (asg [(canonical.exp, .lit 0), (aS, wo S), (aSc, wo SC), (aO, wo O)]) augCore
def kleStep (P Q : Expr) : Com :=
  .seq (asg [(canonical.exp, .lit 0), (pP, wo P), (pQ, wo Q)]) kleStage

/-- Scalars, mode, Gram matrices and their comparison. -/
def partA : Com :=
  .seq stInit (.seq stCopy (.seq (gramStep iHW iGH) (.seq (gramStep iBW iGB) stCmp)))

/-- Augmentation, both kernel inclusions and the result. -/
def partB : Com :=
  .seq (augStep iHW (.var rSi) iP) <| .seq (augStep iBW (.lit 7) iQ) <|
  .seq (kleStep iP iQ) <| .seq (.assign rK1 (.var rKf)) <| .seq (kleStep iQ iP) <|
    .assign rRes resE

/-- The final-checks program.  No dimension, field size or profile literal occurs. -/
def finalProgram : Com := .seq partA partB

/-! ## Syntactic frames -/

/-- Registers of the final program that later stages read. -/
def ALL : List String := [rA, rB, rC, rU, rQ, rH, rT, rN, rW, rSi, rEx, rNf, rGf, rK1, memTail]

theorem scal_keeps : ∀ x ∈ ALL, x ≠ rNf → x ∉ scalarWrites scalStage := by decide
theorem gram_keeps : ∀ x ∈ ALL, x ∉ scalarWrites gramCore := by decide
theorem scale_keeps : ∀ x ∈ ALL, x ∉ scalarWrites scaleCall := by decide

theorem aug_keeps : ∀ x ∈ ALL, x ∉ scalarWrites augCore := by decide
theorem kle_keeps : ∀ x ∈ ALL, x ∉ scalarWrites kleStage := by decide

theorem asg_run {W : Nat} (xs : List (String × Expr)) (σ : Env)
    (hf : ∀ p ∈ xs, Fine W σ p.2) (hr : ∀ p ∈ xs, ∀ x ∈ reads p.2, x ∉ xs.map Prod.fst)
    (hnd : (xs.map Prod.fst).Nodup) :
    ∃ τ, Run W (asg xs) σ τ (Problem18IMPAssignments20261002.cost xs) ∧
      (∀ x e, (x, e) ∈ xs → τ.vars x = evalN σ e) ∧
      (∀ x, x ∉ xs.map Prod.fst → τ.vars x = σ.vars x) ∧ τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out :=
  ⟨_, assigns_run xs σ hr hf,
    fun x e h => applyValues_of_mem xs (evalN σ) σ hnd x e h,
    fun x hx => Problem18IMPAssignments20261002.applyValues_vars xs (evalN σ) σ x hx,
    Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
    Problem18IMPAssignments20261002.applyValues_inp _ _ _,
    Problem18IMPAssignments20261002.applyValues_out _ _ _⟩

/-! ## The mode selection -/

open Mathproof.Problem18PairLargeFinalMath20261004 in
theorem modeSel_run {W : Nat} {σ : Env} (u : Bool) (p q : Nat)
    (hu : σ.vars rU = if u then 1 else 0) (hp : σ.vars canonical.p = p) (hq : σ.vars rQ = q)
    (hqW : q < W) (hpW : p < W) (h7 : 7 < W) :
    ∃ τ, Run W modeSel σ τ 40 ∧ τ.vars rW = widthOf u p ∧
      τ.vars rSi = (if twoMode u p then 6 else 7) ∧ τ.vars rEx = expOf u q ∧
      τ.vars rNf = (if oddMode u p then σ.vars rNf else 1) ∧
      (∀ x, x ∉ [rW, rSi, rEx, rNf] → τ.vars x = σ.vars x) ∧ τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hfine : ∀ (xs : List (String × Expr)), (∀ p ∈ xs, Fine W σ p.2) →
      (∀ p ∈ xs, ∀ x ∈ reads p.2, x ∉ xs.map Prod.fst) → (xs.map Prod.fst).Nodup →
      ∃ τ, Run W (asg xs) σ τ (Problem18IMPAssignments20261002.cost xs) ∧
        (∀ x e, (x, e) ∈ xs → τ.vars x = evalN σ e) ∧
        (∀ x, x ∉ xs.map Prod.fst → τ.vars x = σ.vars x) ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out := by
    intro xs hf hr hnd
    exact ⟨_, assigns_run xs σ hr hf,
      fun x e h => applyValues_of_mem xs (evalN σ) σ hnd x e h,
      fun x hx => Problem18IMPAssignments20261002.applyValues_vars xs (evalN σ) σ x hx,
      Problem18IMPAssignments20261002.applyValues_arrs _ _ _,
      Problem18IMPAssignments20261002.applyValues_inp _ _ _,
      Problem18IMPAssignments20261002.applyValues_out _ _ _⟩
  have hc1 := evalB_condEq (B := W) (σ := σ) (evalB_var (x := rU) (by rw [hu]; split_ifs <;> omega))
    (evalB_lit (n := 1) (by omega))
  have hc2 := evalB_condEq (B := W) (σ := σ) (evalB_var (x := canonical.p) (by rw [hp]; exact hpW))
    (evalB_lit (n := 2) (by omega))
  cases u with
  | true =>
    have hT : (Cond.eq (.var rU) (.lit 1)).evalB W σ = some true := by rw [hc1, hu]; rfl
    obtain ⟨τ, r, hv, ho, ha, hi, hout⟩ := hfine modeU
      (by intro p hp'; simp only [modeU, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl <;> simp only [Fine, hq] <;> omega)
      (by decide) (by decide)
    refine ⟨τ, (Run.ite_true hT r).mono (by simp [modeU, Cond.size, Expr.size,
      Problem18IMPAssignments20261002.cost]), ?_, ?_, ?_, ?_, ?_, ha, hi, hout⟩
    · rw [hv rW (.lit 0) (by simp [modeU])]; simp [evalN, widthOf, twoMode]
    · rw [hv rSi (.lit 7) (by simp [modeU])]; simp [evalN, twoMode]
    · rw [hv rEx (.var rQ) (by simp [modeU])]; simp [evalN, expOf, hq]
    · rw [hv rNf (.lit 1) (by simp [modeU])]; simp [evalN, oddMode]
    · intro x hx; exact ho x (by simpa [modeU] using hx)
  | false =>
    have hF : (Cond.eq (.var rU) (.lit 1)).evalB W σ = some false := by rw [hc1, hu]; rfl
    by_cases hp2 : p = 2
    · have hT2 : (Cond.eq (.var canonical.p) (.lit 2)).evalB W σ = some true := by
        rw [hc2, hp, hp2]; rfl
      obtain ⟨τ, r, hv, ho, ha, hi, hout⟩ := hfine modeT
        (by intro p hp'; simp only [modeT, List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl | rfl <;> simp only [Fine] <;> omega)
        (by decide) (by decide)
      refine ⟨τ, (Run.ite_false hF (Run.ite_true hT2 r)).mono (by simp [modeT, Cond.size,
        Expr.size, Problem18IMPAssignments20261002.cost]), ?_, ?_, ?_, ?_, ?_, ha, hi, hout⟩
      · rw [hv rW (.lit 1) (by simp [modeT])]; simp [evalN, widthOf, twoMode, hp2]
      · rw [hv rSi (.lit 6) (by simp [modeT])]; simp [evalN, twoMode, hp2]
      · rw [hv rEx (.lit 1) (by simp [modeT])]; simp [evalN, expOf]
      · rw [hv rNf (.lit 1) (by simp [modeT])]; simp [evalN, oddMode, hp2]
      · intro x hx; exact ho x (by simpa [modeT] using hx)
    · have hF2 : (Cond.eq (.var canonical.p) (.lit 2)).evalB W σ = some false := by
        rw [hc2, hp]; simp [hp2]
      obtain ⟨τ, r, hv, ho, ha, hi, hout⟩ := hfine modeO
        (by intro p hp'; simp only [modeO, List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl <;> simp only [Fine] <;> omega)
        (by decide) (by decide)
      have hnf : τ.vars rNf = σ.vars rNf := ho rNf (by decide)
      refine ⟨τ, (Run.ite_false hF (Run.ite_false hF2 r)).mono (by simp [modeO, Cond.size,
        Expr.size, Problem18IMPAssignments20261002.cost]), ?_, ?_, ?_, ?_, ?_, ha, hi, hout⟩
      · rw [hv rW (.lit 0) (by simp [modeO])]; simp [evalN, widthOf, twoMode, hp2]
      · rw [hv rSi (.lit 7) (by simp [modeO])]; simp [evalN, twoMode, hp2]
      · rw [hv rEx (.lit 1) (by simp [modeO])]; simp [evalN, expOf]
      · rw [hnf]; simp [oddMode, hp2]
      · intro x hx; apply ho x; intro h; apply hx
        simp only [modeO, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

/-! ## Capacity arithmetic -/

theorem cap_facts {N c w Sn : Nat} (hw : w ≤ 1) (h : 10 * (N + c + 4) ^ 3 ≤ Sn) :
    9 ≤ Sn ∧ 2 * (c * N) + N * N + 3 ≤ Sn ∧ 3 * (N * N) ≤ Sn ∧
    2 + c * N + c * (N + w) ≤ Sn ∧
    (c + 2) * Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) ≤ Sn := by
  have hb : Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) =
      5 + ((N + w + 1) + (c + 1)) + (c + 1) * ((N + w + 1) + (c + 1)) := rfl
  set X := N + c + 4 with hX
  have hX4 : 4 ≤ X := by omega
  have hX3 : X ^ 3 = X * (X * X) := by ring
  rw [hX3] at h
  have hXX : X ≤ X * X := Nat.le_mul_of_pos_left _ (by omega)
  have hXXX : X * X ≤ X * (X * X) := Nat.le_mul_of_pos_left _ (by omega)
  have hcN : c * N ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have hNN : N * N ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have hcNw : c * (N + w) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have hm : (c + 1) * ((N + w + 1) + (c + 1)) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have hbs : Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) ≤ 3 * (X * X) := by
    rw [hb]
    have : 16 ≤ X * X := by nlinarith
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  calc (c + 2) * Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1)
      ≤ X * (3 * (X * X)) := Nat.mul_le_mul (by omega) hbs
    _ ≤ Sn := by nlinarith

/-! ## The input contract -/

/-- Native slots used by the largest stage. -/
def finalSlots (a b c : Nat) : Nat := 10 * (a * b + c + 4) ^ 3

/-- Work-array values used. -/
def finalWords (a b c : Nat) : Nat :=
  8 + 2 * (c * (a * b)) + 3 * ((a * b) * (a * b)) + 2 * (c * (a * b + 1))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

structure FinalInput (F : FieldPresentation K) (W Sn bankLen workLen : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (H B : RectTensor a b c K) (dx dy : K) (hO tO xO yO : Nat)
    (vH vB : Nat → K) (σ : Env) : Prop where
  state : FState F W Sn bankLen workLen σ
  ra : σ.vars rA = a
  rb : σ.vars rB = b
  rc : σ.vars rC = c
  ru : σ.vars rU = if u then 1 else 0
  rq : σ.vars rQ = q
  rh : σ.vars rH = hO
  rt : σ.vars rT = tO
  rdx : σ.vars rDx = xO
  rdy : σ.vars rDy = yO
  qword : q < W
  bankH : Vals F bank σ hO (c * (a * b)) vH
  specH : FlatSpec H vH
  bankB : Vals F bank σ tO (c * (a * b)) vB
  specB : FlatSpec B vB
  bankDx : Vals F bank σ xO 1 (fun _ => dx)
  bankDy : Vals F bank σ yO 1 (fun _ => dy)
  fitH : hO + F.e * (c * (a * b)) ≤ bankLen
  fitB : tO + F.e * (c * (a * b)) ≤ bankLen
  fitDx : xO + F.e ≤ bankLen
  fitDy : yO + F.e ≤ bankLen
  posA : 1 ≤ a
  posB : 1 ≤ b
  posC : 1 ≤ c
  cap : finalSlots a b c ≤ Sn
  wcap : F.e * finalWords a b c ≤ workLen

end

end Mathproof.Problem18PairLargeFinalProgram20261004
end

