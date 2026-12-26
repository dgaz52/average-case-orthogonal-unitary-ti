/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0822
public import TI.M0859

@[expose] public section
set_option linter.all false

-- Module 855/1686: Mathproof.Meta.Problem18P36LargeSecondRuntime20261004
section
/-!
# P36 direct raw-second runtime closure

Execution and refinement for the fixed runtime direct-dot controller.  The
controller writes the raw-second family in the contiguous P33 order
`(l,m,i,j)`; it does not reinterpret the row-major full Gram buffer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeSecondRuntime20261004

open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldCalls20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixFieldCall20261001
open Problem18IMPMatrixDot20261001
open Problem18LargeRootPredicate20261001
open Problem18P36LargeCovariantController20261003
open scoped BigOperators

variable {K : Type} [Field K] (F : FieldPresentation K)

/-! ## Literal installer trace -/

def s1 (sigma : Env) (c : Nat) : Env := sigma.setVar count c
def s2 (sigma : Env) (c left : Nat) : Env := (s1 sigma c).setVar baseA left
def s3 (sigma : Env) (c left right : Nat) : Env :=
  (s2 sigma c left).setVar baseB right
def s4 (sigma : Env) (c left right stride : Nat) : Env :=
  (s3 sigma c left right).setVar strideA stride
def s5 (sigma : Env) (c left right stride : Nat) : Env :=
  (s4 sigma c left right stride).setVar strideB stride
def s6 (sigma : Env) (c left right stride scratch : Nat) : Env :=
  (s5 sigma c left right stride).setVar acc scratch
def s7 (sigma : Env) (c left right stride scratch prodAddr : Nat) : Env :=
  (s6 sigma c left right stride scratch).setVar prod prodAddr
def installed (sigma : Env) (c left right stride scratch prodAddr nextAddr : Nat) : Env :=
  (s7 sigma c left right stride scratch prodAddr).setVar next nextAddr

@[simp] theorem installed_count (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars count = c := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_baseA (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars baseA = left := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_baseB (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars baseB = right := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_strideA (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars strideA = stride := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_strideB (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars strideB = stride := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_acc (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars acc = scratch := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_prod (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars prod = prodAddr := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_next (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars next = nextAddr := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]
/-- Concrete expression evaluations for the eight assignments in `installDot`.
This is an arithmetic ABI, not an execution premise. -/
structure Installable (B : Nat) (sigma : Env)
    (c left right stride scratch prodAddr nextAddr output : Nat) : Prop where
  count_eval : exC.evalB B sigma = some c
  left_eval : (tensorEntry sourceBase iExpr lExpr).evalB B (s1 sigma c) = some left
  right_eval : (tensorEntry poweredBase jExpr mExpr).evalB B
    (s2 sigma c left) = some right
  strideA_eval : strideExpr.evalB B (s3 sigma c left right) = some stride
  strideB_eval : strideExpr.evalB B (s4 sigma c left right stride) = some stride
  acc_eval : (Expr.var scratchBase).evalB B
    (s5 sigma c left right stride) = some scratch
  prod_eval : (Expr.add (.var scratchBase) (.var canonical.e)).evalB B
    (s6 sigma c left right stride scratch) = some prodAddr
  next_eval : (Expr.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e))).evalB B
    (s7 sigma c left right stride scratch prodAddr) = some nextAddr
  output_eval : outputEntry.evalB B
    (installed sigma c left right stride scratch prodAddr nextAddr) = some output

/-- Exact cost of the eight scalar assignments. -/
def installCost : Nat :=
  (1 + exC.size) +
  ((1 + (tensorEntry sourceBase iExpr lExpr).size) +
  ((1 + (tensorEntry poweredBase jExpr mExpr).size) +
  ((1 + strideExpr.size) +
  ((1 + strideExpr.size) +
  ((1 + (Expr.var scratchBase).size) +
  ((1 + (Expr.add (.var scratchBase) (.var canonical.e)).size) +
   (1 + (Expr.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e))).size)))))))

/-- The literal installer reaches the exact state named by `installed`. -/
theorem installDot_run {B c left right stride scratch prodAddr nextAddr output : Nat}
    {sigma : Env}
    (h : Installable B sigma c left right stride scratch prodAddr nextAddr output) :
    Run B installDot sigma
      (installed sigma c left right stride scratch prodAddr nextAddr) installCost := by
  have h1 : Run B (.assign count exC) sigma (s1 sigma c) (1+exC.size) :=
    Run.assign h.count_eval
  have h2 : Run B (.assign baseA (tensorEntry sourceBase iExpr lExpr))
      (s1 sigma c) (s2 sigma c left)
      (1+(tensorEntry sourceBase iExpr lExpr).size) :=
    Run.assign h.left_eval
  have h3 : Run B (.assign baseB (tensorEntry poweredBase jExpr mExpr))
      (s2 sigma c left) (s3 sigma c left right)
      (1+(tensorEntry poweredBase jExpr mExpr).size) :=
    Run.assign h.right_eval
  have h4 : Run B (.assign strideA strideExpr)
      (s3 sigma c left right) (s4 sigma c left right stride)
      (1+strideExpr.size) := Run.assign h.strideA_eval
  have h5 : Run B (.assign strideB strideExpr)
      (s4 sigma c left right stride) (s5 sigma c left right stride)
      (1+strideExpr.size) := Run.assign h.strideB_eval
  have h6 : Run B (.assign acc (.var scratchBase))
      (s5 sigma c left right stride) (s6 sigma c left right stride scratch)
      (1+(Expr.var scratchBase).size) := Run.assign h.acc_eval
  have h7 : Run B (.assign prod (.add (.var scratchBase) (.var canonical.e)))
      (s6 sigma c left right stride scratch)
      (s7 sigma c left right stride scratch prodAddr)
      (1+(Expr.add (.var scratchBase) (.var canonical.e)).size) :=
    Run.assign h.prod_eval
  have h8 : Run B (.assign next (.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e))))
      (s7 sigma c left right stride scratch prodAddr)
      (installed sigma c left right stride scratch prodAddr nextAddr)
      (1+(Expr.add (.var scratchBase)
        (.mul (.lit 2) (.var canonical.e))).size) :=
    Run.assign h.next_eval
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))).mono
    (by rfl)

/-! ## One exact family entry -/

/-- Allocation and separation contract for one installed direct dot and its
contiguous family write. -/
structure EntryInput (B : Nat) (sigma : Env)
    (c left right stride scratch prodAddr nextAddr output : Nat) : Prop where
  installable : Installable B sigma c left right stride scratch prodAddr nextAddr output
  dot : Problem18IMPMatrixDot20261001.Input F B
    (installed sigma c left right stride scratch prodAddr nextAddr)
  output_fit : Fits F (installed sigma c left right stride scratch prodAddr nextAddr) output
  output_work : ∀ x ∈ [acc,prod,next],
    Disjoint F output
      ((installed sigma c left right stride scratch prodAddr nextAddr).vars x)
  output_modulus : Disjoint F output
    ((installed sigma c left right stride scratch prodAddr nextAddr).vars canonical.modBase)

/-- Cost of one installed dot and the terminal field copy. -/
def entryCost (c : Nat) : Nat :=
  installCost +
    ((38+10000*(F.e+1)^2+2000*(F.e+1))*c+1000*(F.e+1)+12) +
    (3 + (Expr.var acc).size + (Expr.var acc).size + outputEntry.size +
      (Primitive.point .copy).cost F 0)

/-- One direct entry computes the installed strided dot, copies it to its
contiguous family cell, and preserves every memory word outside the output and
three work slices. -/
theorem entryProgram_run {B c left right stride scratch prodAddr nextAddr output : Nat}
    {sigma : Env}
    (h : EntryInput F B sigma c left right stride scratch prodAddr nextAddr output) :
    ∃ tau, Run B entryProgram sigma tau (entryCost F c) ∧
      ValidMemory F B tau ∧
      decode F (slice F tau canonical output) =
        ∑ i ∈ Finset.range c,
          Problem18IMPMatrixDot20261001.term F
            (installed sigma c left right stride scratch prodAddr nextAddr) i ∧
      (∀ j < (sigma.arrs canonical.mem).length,
        (j < output ∨ output + F.e ≤ j) →
        (∀ x ∈ [acc,prod,next],
          j < (installed sigma c left right stride scratch prodAddr nextAddr).vars x ∨
          (installed sigma c left right stride scratch prodAddr nextAddr).vars x + F.e ≤ j) →
        (tau.arrs canonical.mem).getD j 0 =
          (sigma.arrs canonical.mem).getD j 0) := by
  let pi := installed sigma c left right stride scratch prodAddr nextAddr
  obtain ⟨xi, hdot, hxi, hframe, hmemory, hvalue⟩ :=
    Problem18IMPMatrixDot20261001.routine_run F h.dot
  have hacc : xi.vars acc = pi.vars acc :=
    hframe.1 acc (by decide) (by decide)
  have houtReg : xi.vars familyBase = pi.vars familyBase :=
    hframe.1 familyBase (by decide) (by decide)
  have hcursor : xi.vars cursor = pi.vars cursor :=
    hframe.1 cursor (by decide) (by decide)
  have hdegree : xi.vars canonical.e = pi.vars canonical.e :=
    hframe.1 canonical.e (by decide) (by decide)
  have hmod : xi.vars canonical.modBase = pi.vars canonical.modBase :=
    hframe.1 canonical.modBase (by decide) (by decide)
  have hexp : xi.vars canonical.exp = pi.vars canonical.exp :=
    hframe.1 canonical.exp (by decide) (by decide)
  have houtput0 : outputEntry.evalB B xi = some output := by
    simpa [outputEntry,exT,Expr.evalB,houtReg,hcursor,hdegree] using
      h.installable.output_eval
  have haccB : xi.vars acc < B := by
    have hf := h.dot.buffers acc (by simp)
    have hw := h.dot.valid.memory_word
    rw [hacc]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (hf.trans_lt hw)
  have hea : (Expr.var acc).evalB B xi = some (pi.vars acc) := by
    simpa only [hacc] using
      (evalB_var haccB : (Expr.var acc).evalB B xi = some (xi.vars acc))
  have heb : (Expr.var acc).evalB B
      (xi.setVar canonical.aBase (pi.vars acc)) = some (pi.vars acc) := by
    simpa [Expr.evalB,acc,canonical] using hea
  have heo : outputEntry.evalB B
      ((xi.setVar canonical.aBase (pi.vars acc)).setVar canonical.bBase (pi.vars acc)) =
        some output := by
    simpa [outputEntry,exT,Expr.evalB,familyBase,cursor,canonical] using houtput0
  have haccFits : Fits F xi (pi.vars acc) := by
    unfold Fits
    rw [hframe.2.2.1]
    simpa only using h.dot.buffers acc (by simp)
  have houtFits : Fits F xi output := by
    unfold Fits
    rw [hframe.2.2.1]
    exact h.output_fit
  have hpow : xi.vars canonical.exp < B := by
    rw [hexp]
    exact h.dot.exponent
  obtain ⟨tau,hcopy,htau,hcopyValue,hcopyMem,-⟩ :=
    dynamic_call_run F (.point .copy) (.var acc) (.var acc) outputEntry hxi
      hea heb heo haccFits haccFits houtFits
      (h.output_work acc (by simp))
      (h.output_work acc (by simp))
      (by rw [hmod]; exact h.output_modulus) hpow
  refine ⟨tau,?_,htau,?_,?_⟩
  · have hall := (installDot_run h.installable).seq (hdot.seq hcopy)
    have hcount : pi.vars count = c := by simp [pi]
    rw [hcount] at hall
    apply hall.mono
    simp [entryCost,Primitive.cost] <;> omega
  · have hv : decode F (slice F tau canonical output) =
        decode F (slice F xi canonical (pi.vars acc)) := by
      simpa only [Primitive.value,fieldValue] using hcopyValue
    rw [hv,hvalue]
    rfl
  · intro j hj hout hwork
    have hjxi : j < (xi.arrs canonical.mem).length := by
      rw [hframe.2.2.1]
      exact hj
    apply (hcopyMem j hjxi hout).trans
    apply hmemory j hj
    intro x hx
    exact hwork x hx

/-! ## Full runtime family loop -/

def flatIndex {a b : Nat} (l m : Fin b) (i j : Fin a) : Nat :=
  ((l.val*b+m.val)*a+i.val)*a+j.val

def leftAt (sigma : Env) (a b t : Nat) : Nat :=
  sigma.vars sourceBase + F.e * (((t/a)%a)*b + t/(b*(a*a)))
def rightAt (sigma : Env) (a b t : Nat) : Nat :=
  sigma.vars poweredBase + F.e * ((t%a)*b + (t/(a*a))%b)
def strideAt (a b : Nat) : Nat := a*b
def scratchAt (sigma : Env) : Nat := sigma.vars scratchBase
def outputAt (sigma : Env) (t : Nat) : Nat :=
  sigma.vars familyBase + F.e*t

def protectedRegs : List String :=
  [dimA,dimB,dimC,sourceBase,poweredBase,familyBase,scratchBase,limit,
   canonical.e,canonical.modBase,canonical.exp]

def clobbers : List String :=
  callRegisters ++ [count,baseA,baseB,strideA,strideB,acc,prod,next,index,cursor]

/-- Everything used to address later family entries survives one body. -/
def Frame (sigma tau : Env) : Prop :=
  (∀ x, x ∈ protectedRegs → tau.vars x = sigma.vars x) ∧
  (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → tau.arrs a = sigma.arrs a) ∧
  (∀ a, (tau.arrs a).length = (sigma.arrs a).length) ∧
  tau.inp = sigma.inp ∧ tau.out = sigma.out

/-- Words outside the full family output and the three scratch field cells. -/
def Outside (sigma : Env) (familyLength j : Nat) : Prop :=
  (j < sigma.vars familyBase ∨
    sigma.vars familyBase + F.e*familyLength ≤ j) ∧
  (j < sigma.vars scratchBase ∨
    sigma.vars scratchBase + 3*F.e ≤ j)

def MemoryFrame (sigma tau : Env) (familyLength : Nat) : Prop :=
  ∀ j < (sigma.arrs canonical.mem).length,
    Outside F sigma familyLength j →
    (tau.arrs canonical.mem).getD j 0 =
      (sigma.arrs canonical.mem).getD j 0

/-- Concrete allocation and semantic contract for the entire direct loop.
`entry` contains no execution witness: it packages only expression evaluation,
word bounds and slice separation for the fixed program at a framed state. -/
structure LoopInput (B a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (sigma : Env) : Prop where
  valid : ValidMemory F B sigma
  a_pos : 0 < a
  b_pos : 0 < b
  dims : sigma.vars dimA = a ∧ sigma.vars dimB = b ∧ sigma.vars dimC = c
  cursor_zero : sigma.vars cursor = 0
  limit_eq : sigma.vars limit = b*b*a*a
  limit_word : b*b*a*a < B
  family_fit :
    sigma.vars familyBase + F.e*(b*b*a*a) ≤
      (sigma.arrs canonical.mem).length
  family_before_work :
    sigma.vars familyBase + F.e*(b*b*a*a) ≤ sigma.vars scratchBase
  entry : ∀ (rho : Env), ValidMemory F B rho → Frame sigma rho →
    rho.vars cursor < b*b*a*a →
    EntryInput F B rho c
      (leftAt F sigma a b (rho.vars cursor))
      (rightAt F sigma a b (rho.vars cursor))
      (strideAt a b)
      (scratchAt sigma)
      (scratchAt sigma + F.e)
      (scratchAt sigma + 2*F.e)
      (outputAt F sigma (rho.vars cursor))
  left_value : ∀ (rho : Env), Frame sigma rho →
    MemoryFrame F sigma rho (b*b*a*a) →
    ∀ (l m : Fin b) (i j : Fin a),
      flatIndex l m i j = rho.vars cursor →
      ∀ k (hk : k < c),
        decode F (slice F rho canonical
          (leftAt F sigma a b (rho.vars cursor) +
            F.e*(k*strideAt a b))) = A ⟨k,hk⟩ (i,l)
  right_value : ∀ (rho : Env), Frame sigma rho →
    MemoryFrame F sigma rho (b*b*a*a) →
    ∀ (l m : Fin b) (i j : Fin a),
      flatIndex l m i j = rho.vars cursor →
      ∀ k (hk : k < c),
        decode F (slice F rho canonical
          (rightAt F sigma a b (rho.vars cursor) +
            F.e*(k*strideAt a b))) =
          if u then A ⟨k,hk⟩ (j,m)^q
          else A ⟨k,hk⟩ (j,m)

private theorem body_writes_m0854 :
    scalarWrites Problem18P36LargeCovariantController20261003.body ⊆
      clobbers.toFinset := by decide

private theorem body_arrays_m0854 :
    arrayWrites Problem18P36LargeCovariantController20261003.body ⊆
      {canonical.mem,canonical.scratch} := by decide

private theorem protectedRegs_not_clobbered_m0854 :
    ∀ x ∈ protectedRegs, x ∉ clobbers := by decide

/-- Syntax-level frame of the unchanged direct body. -/
theorem body_frame {B cost : Nat} {sigma tau : Env}
    (h : Run B Problem18P36LargeCovariantController20261003.body sigma tau cost) :
    Frame sigma tau := by
  have hf := run_frame h
  refine ⟨?_,?_,hf.2.2.1,
    hf.2.2.2.1 (by repeat constructor),
    hf.2.2.2.2 (by repeat constructor)⟩
  · intro x hx
    apply hf.1 x
    intro hw
    exact protectedRegs_not_clobbered_m0854 x hx
      (List.mem_toFinset.mp (body_writes_m0854 hw))
  · intro a hm hs
    apply hf.2.1 a
    intro hw
    have hh := body_arrays_m0854 hw
    simpa only [Finset.mem_insert,Finset.mem_singleton,hm,hs,or_self] using hh

theorem frame_refl (sigma : Env) : Frame sigma sigma :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,rfl,rfl⟩

theorem frame_trans {sigma tau xi : Env}
    (h : Frame sigma tau) (g : Frame tau xi) : Frame sigma xi :=
  ⟨fun x hx => (g.1 x hx).trans (h.1 x hx),
   fun a hm hs => (g.2.1 a hm hs).trans (h.2.1 a hm hs),
   fun a => (g.2.2.1 a).trans (h.2.2.1 a),
   g.2.2.2.1.trans h.2.2.2.1,
   g.2.2.2.2.trans h.2.2.2.2⟩

theorem outer_frame_register {sigma tau : Env} (h : Frame sigma tau)
    (x : String) (hx : x ∈ protectedRegs) : tau.vars x = sigma.vars x :=
  h.1 x hx
/-- Pointwise loaded-buffer refinement is exactly the mathematical raw-second
contraction; no algebra or execution assumption remains in this step. -/
theorem installed_sum_eq_rawSecond {a b c : Nat} {u : Bool} {q : Nat}
    (A : RectTensor a b c K) (rho : Env)
    (left right stride scratch : Nat)
    (l m : Fin b) (i j : Fin a)
    (hterm : ∀ k (hk : k < c),
      Problem18IMPMatrixDot20261001.term F
        (installed rho c left right stride scratch
          (scratch+F.e) (scratch+2*F.e)) k =
        A ⟨k,hk⟩ (i,l) *
          (if u then A ⟨k,hk⟩ (j,m)^q
           else A ⟨k,hk⟩ (j,m))) :
    (∑ k ∈ Finset.range c,
      Problem18IMPMatrixDot20261001.term F
        (installed rho c left right stride scratch
          (scratch+F.e) (scratch+2*F.e)) k) =
      rawSecond u q A (l,m) i j := by
  rw [rawSecond_eq_strided_sum]
  let g : Nat → K := fun k =>
    if hk : k < c then
      A ⟨k,hk⟩ (i,l) *
        (if u then A ⟨k,hk⟩ (j,m)^q else A ⟨k,hk⟩ (j,m))
    else 0
  calc
    (∑ k ∈ Finset.range c,
        Problem18IMPMatrixDot20261001.term F
          (installed rho c left right stride scratch
            (scratch+F.e) (scratch+2*F.e)) k) =
        ∑ k ∈ Finset.range c, g k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkc := Finset.mem_range.mp hk
          simp only [g,dif_pos hkc]
          exact hterm k hkc
    _ = ∑ k : Fin c, g k :=
      (Fin.sum_univ_eq_sum_range g c).symm
    _ = ∑ k : Fin c, A k (i,l) *
        (if u then A k (j,m)^q else A k (j,m)) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [g,dif_pos k.isLt]
theorem memoryFrame_trans {sigma rho tau : Env} {N : Nat}
    (hf : Frame sigma rho)
    (h1 : MemoryFrame F sigma rho N)
    (h2 : MemoryFrame F rho tau N) : MemoryFrame F sigma tau N := by
  intro j hj hout
  apply (h2 j (by rw [hf.2.2.1]; exact hj) ?_).trans (h1 j hj hout)
  unfold Outside at hout ⊢
  rw [outer_frame_register hf familyBase (by simp [protectedRegs]),
      outer_frame_register hf scratchBase (by simp [protectedRegs])]
  exact hout

/-- Semantic invariant of the direct family loop. -/
structure Invariant {a b c : Nat} (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (B : Nat) (sigma tau : Env) : Prop where
  valid : ValidMemory F B tau
  frame : Frame sigma tau
  memory : MemoryFrame F sigma tau (b*b*a*a)
  progress : tau.vars cursor ≤ b*b*a*a
  values : ∀ (l m : Fin b) (i j : Fin a),
    flatIndex l m i j < tau.vars cursor →
    decode F (slice F tau canonical
      (outputAt F sigma (flatIndex l m i j))) = rawSecond u q A (l,m) i j

/-- One loop body installs the current dot, writes exactly one contiguous family
cell, and advances the flat `(l,m,i,j)` cursor. -/
def bodyCost (c : Nat) : Nat := entryCost F c + 4

theorem body_run {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma rho : Env}
    (h : LoopInput F B a b c u q A sigma)
    (hrho : Invariant F u q A B sigma rho)
    (hlt : rho.vars cursor < b*b*a*a) :
    ∃ tau, Run B Problem18P36LargeCovariantController20261003.body rho tau
        (bodyCost F c) ∧
      Invariant F u q A B sigma tau ∧
      tau.vars cursor = rho.vars cursor + 1 := by
  let t := rho.vars cursor
  let left := leftAt F sigma a b t
  let right := rightAt F sigma a b t
  let stride := strideAt a b
  let scratch := scratchAt sigma
  let out := outputAt F sigma t
  have hentry := h.entry rho hrho.valid hrho.frame hlt
  obtain ⟨xi,hxi,hvalid,hvalue,hmem⟩ := entryProgram_run F hentry
  have hcursorXi : xi.vars cursor = rho.vars cursor := by
    have hf := run_frame hxi
    apply hf.1 cursor
    decide
  have hcursorB : rho.vars cursor + 1 < B :=
    (Nat.succ_le_of_lt hlt).trans_lt h.limit_word
  have hinc : (Expr.add (.var cursor) (.lit 1)).evalB B xi =
      some (rho.vars cursor+1) := by
    have he := evalB_bin (op:=Bop.add)
      (evalB_var (by rw [hcursorXi]; omega) :
        (Expr.var cursor).evalB B xi = some (xi.vars cursor))
      (evalB_lit (by omega) : (Expr.lit 1).evalB B xi = some 1)
      (by rw [hcursorXi]; exact hcursorB)
    simpa only [hcursorXi,Bop.apply] using he
  let tau := xi.setVar cursor (rho.vars cursor+1)
  have htau : ValidMemory F B tau :=
    validMemory_setVar F hvalid cursor _ (by decide) (by decide) (by decide)
  have hassign : Run B (.assign cursor (.add (.var cursor) (.lit 1)))
      xi tau (1+(Expr.add (.var cursor) (.lit 1)).size) := Run.assign hinc
  have hrun : Run B Problem18P36LargeCovariantController20261003.body rho tau
      (bodyCost F c) := by
    apply (hxi.seq hassign).mono
    simp [Problem18P36LargeCovariantController20261003.body,bodyCost,Expr.size]
  have hframeRho : Frame rho tau := body_frame hrun
  have hframeTau : Frame sigma tau := frame_trans hrho.frame hframeRho
  have hmemoryStep : MemoryFrame F rho tau (b*b*a*a) := by
    intro x hx hout
    have hsreg : rho.vars scratchBase = sigma.vars scratchBase :=
      outer_frame_register hrho.frame scratchBase (by simp [protectedRegs])
    have he := hmem x hx
    apply he
    · rcases hout.1 with hbefore|hafter
      · left
        unfold outputAt
        have hb := outer_frame_register hrho.frame familyBase (by simp [protectedRegs])
        rw [←hb]
        exact lt_of_lt_of_le hbefore (Nat.le_add_right _ _)
      · right
        unfold outputAt
        have hb := outer_frame_register hrho.frame familyBase (by simp [protectedRegs])
        rw [←hb]
        have hnext : t+1 ≤ b*b*a*a := Nat.succ_le_of_lt hlt
        nlinarith
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · rw [installed_acc]
        rcases hout.2 with hw|hw
        · left; simpa [scratchAt,hsreg] using hw
        · right; simp [scratchAt,hsreg]; nlinarith [F.degree_pos]
      · rw [installed_prod]
        rcases hout.2 with hw|hw
        · left; simpa [scratchAt,hsreg] using
            (lt_of_lt_of_le hw (Nat.le_add_right _ _))
        · right; simp [scratchAt,hsreg]; nlinarith [F.degree_pos]
      · rw [installed_next]
        rcases hout.2 with hw|hw
        · left; simpa [scratchAt,hsreg] using
            (lt_of_lt_of_le hw (Nat.le_add_right _ _))
        · right; simp [scratchAt,hsreg]; nlinarith [F.degree_pos]
  have hmemoryTau : MemoryFrame F sigma tau (b*b*a*a) :=
    memoryFrame_trans F hrho.frame hrho.memory hmemoryStep
  refine ⟨tau,hrun,⟨htau,hframeTau,hmemoryTau,?_,?_⟩,by simp [tau]⟩
  · change rho.vars cursor+1 ≤ b*b*a*a
    omega
  · intro l m i j hflat
    by_cases hold : flatIndex l m i j < rho.vars cursor
    · have hv := hrho.values l m i j hold
      have houtside :
          (flatIndex l m i j < t ∨ t+1 ≤ flatIndex l m i j) := by
        left
        simpa [t] using hold
      have hlen : outputAt F sigma (flatIndex l m i j) + F.e ≤
          (rho.arrs canonical.mem).length := by
        rw [hrho.frame.2.2.1]
        unfold outputAt
        have hidx : flatIndex l m i j + 1 ≤ b*b*a*a := by
          exact Nat.succ_le_of_lt (hold.trans_le hrho.progress)
        calc
          sigma.vars familyBase + F.e*flatIndex l m i j + F.e =
              sigma.vars familyBase + F.e*(flatIndex l m i j+1) := by ring
          _ ≤ sigma.vars familyBase + F.e*(b*b*a*a) := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_left F.e hidx) _
          _ ≤ (sigma.arrs canonical.mem).length := h.family_fit
      rw [show slice F tau canonical (outputAt F sigma (flatIndex l m i j)) =
          slice F rho canonical (outputAt F sigma (flatIndex l m i j)) by
        funext z
        change (xi.arrs canonical.mem).getD
            (outputAt F sigma (flatIndex l m i j) + z.val) 0 =
          (rho.arrs canonical.mem).getD
            (outputAt F sigma (flatIndex l m i j) + z.val) 0
        apply hmem
        · have hz := z.isLt
          omega
        · rcases houtside with hs|hs
          · left
            unfold outputAt
            nlinarith [F.degree_pos,z.isLt]
          · right
            unfold outputAt
            nlinarith [F.degree_pos,z.isLt]
        · intro w hw
          have hfw := h.family_before_work
          have hidx : flatIndex l m i j < b*b*a*a :=
            hold.trans_le hrho.progress
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl|rfl|rfl
          · rw [installed_acc]
            left
            unfold outputAt scratchAt
            nlinarith [F.degree_pos,z.isLt]
          · rw [installed_prod]
            left
            unfold outputAt scratchAt
            nlinarith [F.degree_pos,z.isLt]
          · rw [installed_next]
            left
            unfold outputAt scratchAt
            nlinarith [F.degree_pos,z.isLt]]
      exact hv
    · have heq : flatIndex l m i j = rho.vars cursor := by
        change flatIndex l m i j < rho.vars cursor+1 at hflat
        omega
      have hterm : ∀ k (hk : k < c),
          Problem18IMPMatrixDot20261001.term F
            (installed rho c
              (leftAt F sigma a b (rho.vars cursor))
              (rightAt F sigma a b (rho.vars cursor))
              (strideAt a b) (scratchAt sigma)
              (scratchAt sigma+F.e) (scratchAt sigma+2*F.e)) k =
            A ⟨k,hk⟩ (i,l) *
              (if u then A ⟨k,hk⟩ (j,m)^q
               else A ⟨k,hk⟩ (j,m)) := by
        intro k hk
        unfold Problem18IMPMatrixDot20261001.term
        unfold Problem18IMPMatrixDot20261001.address
        simp only [installed_baseA,installed_baseB,installed_strideA,
          installed_strideB]
        change
          decode F (slice F rho canonical
            (leftAt F sigma a b (rho.vars cursor) +
              F.e*(k*strideAt a b))) *
          decode F (slice F rho canonical
            (rightAt F sigma a b (rho.vars cursor) +
              F.e*(k*strideAt a b))) = _
        rw [h.left_value rho hrho.frame hrho.memory l m i j heq k hk,
          h.right_value rho hrho.frame hrho.memory l m i j heq k hk]
      have hs := installed_sum_eq_rawSecond F A rho
        (leftAt F sigma a b (rho.vars cursor))
        (rightAt F sigma a b (rho.vars cursor))
        (strideAt a b) (scratchAt sigma) l m i j hterm
      rw [←hs,heq]
      change decode F (slice F xi canonical
        (outputAt F sigma (rho.vars cursor))) = _
      exact hvalue

/-- Exact full while-loop run, including every contiguous raw-second entry. -/
theorem loop_run {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (h : LoopInput F B a b c u q A sigma) :
    ∃ tau,
      Run B (.while (.lt (.var cursor) (.var limit))
        Problem18P36LargeCovariantController20261003.body)
        sigma tau ((bodyCost F c+4)*(b*b*a*a)+4) ∧
      Invariant F u q A B sigma tau ∧
      tau.vars cursor = b*b*a*a := by
  let I := Invariant F u q A B sigma
  let V := fun rho : Env => b*b*a*a-rho.vars cursor
  have hdef : ∀ rho, I rho →
      ∃ v, (Cond.lt (.var cursor) (.var limit)).evalB B rho = some v := by
    intro rho hrho
    have hl := outer_frame_register hrho.frame limit (by simp [protectedRegs])
    exact evalB_condLt_vars
      (hrho.progress.trans_lt h.limit_word)
      (by rw [hl,h.limit_eq]; exact h.limit_word)
  have hstep : ∀ rho, I rho →
      (Cond.lt (.var cursor) (.var limit)).evalB B rho = some true →
      ∃ tau, Run B Problem18P36LargeCovariantController20261003.body rho tau
          (bodyCost F c) ∧ I tau ∧ V tau < V rho := by
    intro rho hrho htrue
    have hl := outer_frame_register hrho.frame limit (by simp [protectedRegs])
    have htest := evalB_condLt
      (evalB_var (hrho.progress.trans_lt h.limit_word) :
        (Expr.var cursor).evalB B rho = some (rho.vars cursor))
      (evalB_var (by rw [hl,h.limit_eq]; exact h.limit_word) :
        (Expr.var limit).evalB B rho = some (rho.vars limit))
    rw [htrue,hl,h.limit_eq] at htest
    have hlt : rho.vars cursor < b*b*a*a := by simpa using htest.symm
    obtain ⟨tau,hr,htau,hcursor⟩ := body_run F h hrho hlt
    refine ⟨tau,hr,htau,?_⟩
    dsimp [V]
    rw [hcursor]
    omega
  have hstart : I sigma :=
    ⟨h.valid,frame_refl sigma,fun _ _ _ => rfl,
      by rw [h.cursor_zero]; omega,
      by intro l m i j hh; rw [h.cursor_zero] at hh; omega⟩
  obtain ⟨tau,hr,htau,hfalse⟩ := Run.while_count I V _ hdef hstep hstart
  have hl := outer_frame_register htau.frame limit (by simp [protectedRegs])
  have htest := evalB_condLt
    (evalB_var (htau.progress.trans_lt h.limit_word) :
      (Expr.var cursor).evalB B tau = some (tau.vars cursor))
    (evalB_var (by rw [hl,h.limit_eq]; exact h.limit_word) :
      (Expr.var limit).evalB B tau = some (tau.vars limit))
  rw [hfalse,hl,h.limit_eq] at htest
  have hdone : tau.vars cursor = b*b*a*a := by
    have hn : ¬tau.vars cursor < b*b*a*a := by simpa using htest.symm
    exact Nat.le_antisymm htau.progress (Nat.le_of_not_gt hn)
  refine ⟨tau,?_,htau,hdone⟩
  convert hr using 1 <;>
    simp only [V,h.cursor_zero,Nat.sub_zero,Cond.size,Expr.size] <;> ring

/-- The runtime family is contiguous in the exact P33 generator-major order. -/
theorem loop_family_loaded {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (h : LoopInput F B a b c u q A sigma) :
    ∃ tau,
      Run B (.while (.lt (.var cursor) (.var limit))
        Problem18P36LargeCovariantController20261003.body)
        sigma tau ((bodyCost F c+4)*(b*b*a*a)+4) ∧
      ValidMemory F B tau ∧
      (∀ (l m : Fin b) (i j : Fin a),
        decode F (slice F tau canonical
          (sigma.vars familyBase + F.e*flatIndex l m i j)) =
          rawSecond u q A (l,m) i j) ∧
      Frame sigma tau ∧ MemoryFrame F sigma tau (b*b*a*a) := by
  obtain ⟨tau,hr,htau,hdone⟩ := loop_run F h
  refine ⟨tau,hr,htau.valid,?_,htau.frame,htau.memory⟩
  intro l m i j
  have hflat : flatIndex l m i j < b*b*a*a := by
    unfold flatIndex
    have hl:=l.isLt
    have hm:=m.isLt
    have hi:=i.isLt
    have hj:=j.isLt
    have h1 : l.val*b+m.val < b*b := by nlinarith
    have h2 : (l.val*b+m.val)*a+i.val < b*b*a := by nlinarith
    have h3 : ((l.val*b+m.val)*a+i.val)*a+j.val < b*b*a*a := by nlinarith
    exact h3
  simpa [outputAt] using htau.values l m i j (by rw [hdone]; exact hflat)

/-! ## The two scalar initializers and the complete controller -/

def start1 (sigma : Env) : Env := sigma.setVar cursor 0
def loopStart (sigma : Env) (N : Nat) : Env := (start1 sigma).setVar limit N

def limitExpr : Expr := .mul (.mul exB exB) (.mul exA exA)

structure ProgramInput (B a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (sigma : Env) : Prop where
  limit_eval : limitExpr.evalB B (start1 sigma) = some (b*b*a*a)
  loop : LoopInput F B a b c u q A (loopStart sigma (b*b*a*a))

def programCost (a b c : Nat) : Nat :=
  2 + (1+limitExpr.size) + ((bodyCost F c+4)*(b*b*a*a)+4)

/-- Complete fixed controller execution, contiguous family semantics, frame,
and an explicit polynomial arithmetic-operation count. -/
theorem program_run {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (h : ProgramInput F B a b c u q A sigma) :
    ∃ tau,
      Run B Problem18P36LargeCovariantController20261003.program
        sigma tau (programCost F a b c) ∧
      ValidMemory F B tau ∧
      (∀ (l m : Fin b) (i j : Fin a),
        decode F (slice F tau canonical
          ((loopStart sigma (b*b*a*a)).vars familyBase +
            F.e*flatIndex l m i j)) =
          rawSecond u q A (l,m) i j) ∧
      Frame (loopStart sigma (b*b*a*a)) tau ∧
      MemoryFrame F (loopStart sigma (b*b*a*a)) tau (b*b*a*a) := by
  have hzero : (Expr.lit 0).evalB B sigma = some 0 :=
    evalB_lit (by
      have hw := h.loop.limit_word
      have ha := h.loop.a_pos
      have hb := h.loop.b_pos
      omega)
  have h1 : Run B (.assign cursor (.lit 0)) sigma (start1 sigma) 2 :=
    Run.assign hzero
  have h2 : Run B (.assign limit limitExpr) (start1 sigma)
      (loopStart sigma (b*b*a*a)) (1+limitExpr.size) :=
    Run.assign h.limit_eval
  obtain ⟨tau,hloop,hvalid,hfamily,hframe,hmemory⟩ :=
    loop_family_loaded F h.loop
  refine ⟨tau,?_,hvalid,hfamily,hframe,hmemory⟩
  have hall := h1.seq (h2.seq hloop)
  apply hall.mono
  simp [Problem18P36LargeCovariantController20261003.program,
    limitExpr,programCost]
  omega

/-- The direct controller is accepted by the finite IMP compiler with the
syntax-derived layout. -/
def layout : Lax13Proofs.Compile.Layout :=
  Mathproof.Problem18P34Machine20261002Layout.layout
    Problem18P36LargeCovariantController20261003.program

theorem program_ok : Lax13Proofs.Compile.Com.Ok layout
    Problem18P36LargeCovariantController20261003.program :=
  Mathproof.Problem18P34Machine20261002Layout.layout_ok _

end Mathproof.Problem18P36LargeSecondRuntime20261004
end

-- Module 873/1686: Mathproof.Meta.Problem18ConcreteSolverNames20261002
section
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcreteSolverNames20261002
open Problem18ConcreteSolverCoordinates20261002
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPFrobenius20261001 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeFieldMacros20261001

def names : Names where
  q := ⟨"P34.WS","P34.N","P34.c","P34.n","P34.u","P34.w","P34.j","P34.i","P34.pv","P34.f"⟩
  mn := ⟨"P34.mac.t","P34.mac.R","P34.mac.in","P34.mac.out"⟩
  an := ⟨"P34.cert.Nw","P34.cert.src","P34.cert.x","P34.cert.out","P34.cert.c",
    "P34.cert.m","P34.cert.a","P34.cert.b","P34.cert.z","P34.cert.k"⟩
  fn := ⟨"P34.frob.mj","P34.frob.xj","P34.frob.ci","P34.frob.t","P34.frob.s","P34.frob.k","P34.frob.b"⟩
  qr := "P34.Q"
  flag := "P34.all"

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 160000 in
theorem names_valid : names.Valid := by
  constructor
  · constructor
    · decide
    · simp [names,RNames.list,regNames,scalarNames,canonical,extraNames] <;> decide
  · constructor
    · decide
    · simp [names,MNames.list,regNames,scalarNames,canonical,extraNames] <;> decide
  · constructor
    · decide
    · simp [names,ANames.list,regNames,scalarNames,canonical,extraNames] <;> decide
  · simp [names,ANames.list]
  · constructor
    · decide
    · simp [names,FNames.list,regNames,scalarNames,canonical,extraNames] <;> decide
    · simp [names,FNames.list]
    · simp [names,FNames.list]
    · simp [names,FNames.list]
  · unfold Names.Stable; decide
  · decide
  · simp [names,Names.parameters,Names.Stable,regNames,scalarNames,canonical,extraNames,
      certMoving,FNames.list] <;> decide
  · unfold Names.Stable; decide
  · decide
  · decide

end Mathproof.Problem18ConcreteSolverNames20261002
end

-- Module 874/1686: Mathproof.Meta.Problem18RecursivePreparedCopy20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RecursivePreparedCopy20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001

def ix : String := "P34.recursive.copy.index"
def nr : String := "P34.recursive.copy.count"
def sr : String := "P34.recursive.copy.source"
def dr : String := "P34.recursive.copy.dest"
def work : List String := [ix,nr,sr,dr]
def Independent (a b c : Expr) : Prop :=
  ∀ x ∈ work, NoVar x a ∧ NoVar x b ∧ NoVar x c

def program (src dst : String) (a b c : Expr) : Com :=
  .seq (.assign sr a) (.seq (.assign dr b) (.seq (.assign nr c)
    (Problem18RecursiveBlockCopy20261002.program src dst ix nr sr dr)))

theorem run (src dst : String) (a b c : Expr) (B s d n : Nat) (σ : Env)
    (hind : Independent a b c) (hne : src ≠ dst)
    (ha : a.evalB B σ=some s) (hb : b.evalB B σ=some d) (hc : c.evalB B σ=some n)
    (hn : n < B) (hs : s+n < B) (hd : d+n < B)
    (hsrc : s+n ≤ (σ.arrs src).length) (hdst : d+n ≤ (σ.arrs dst).length)
    (hword : ∀ k, k < n → (σ.arrs src).getD (s+k) 0 < B) :
    ∃ τ, Run B (program src dst a b c) σ τ (a.size+b.size+c.size+16*n+9) ∧
      (∀ k, k < n → (τ.arrs dst).getD (d+k) 0=(σ.arrs src).getD (s+k) 0) ∧
      (∀ k, k < d ∨ d+n ≤ k → (τ.arrs dst).getD k 0=(σ.arrs dst).getD k 0) ∧
      (∀ z, z ≠ dst → τ.arrs z=σ.arrs z) ∧
      (∀ x, x ∉ work → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ1:=σ.setVar sr s
  let σ2:=σ1.setVar dr d
  let σ3:=σ2.setVar nr n
  have h1 : Run B (.assign sr a) σ σ1 (1+a.size) := Run.assign ha
  have h2 : Run B (.assign dr b) σ1 σ2 (1+b.size) := by
    apply Run.assign
    rw [evalB_setVar_noVar _ (hind sr (by simp [work]) |>.2.1)]
    exact hb
  have h3 : Run B (.assign nr c) σ2 σ3 (1+c.size) := by
    apply Run.assign
    rw [evalB_setVar_noVar _ (hind dr (by simp [work]) |>.2.2),
      evalB_setVar_noVar _ (hind sr (by simp [work]) |>.2.2)]
    exact hc
  obtain ⟨τ,hr,hcopy,hout,harr,hvars,hi,ho⟩ :=
    Problem18RecursiveBlockCopy20261002.run src dst ix nr sr dr hne (by decide)
      (by decide) (by decide) B n s d σ3 hn hs hd
      (by simp [σ3]) (by simp [σ3,σ2,σ1,nr,dr,sr]) (by simp [σ3,σ2,nr,dr])
      hsrc hdst hword
  refine ⟨τ,?_,hcopy,hout,harr,?_,hi,ho⟩
  · apply (h1.seq (h2.seq (h3.seq hr))).mono
    omega
  · intro x hx
    have hx' : x ≠ ix ∧ x ≠ nr ∧ x ≠ sr ∧ x ≠ dr := by simpa [work] using hx
    rw [hvars x hx'.1]
    simp [σ3,σ2,σ1,hx'.2.1,hx'.2.2.1,hx'.2.2.2]
end Mathproof.Problem18RecursivePreparedCopy20261002
end

-- Module 875/1686: Mathproof.Meta.Problem18RecursiveSameArrayCopy20261003
section
/-!
# Forward, nonoverlapping copy inside one runtime array

This certifies the existing recursive block-copy program when source and
destination are regions of the same array. The extra fact needed is the
forward-separation inequality source-plus-count at most destination, hence no
write can alter a source word before it is read.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Mathproof.Problem18RecursiveSameArrayCopy20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001

theorem getD_set' (l : List Nat) (i v j : Nat) :
    (l.set i v).getD j 0 =
      if j = i ∧ i < l.length then v else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

theorem run (bank idx count source dest : String)
    (hic : idx ≠ count) (his : idx ≠ source) (hid : idx ≠ dest)
    (B n s d : Nat) (σ : Env)
    (hn : n < B) (hs : s+n < B) (hd : d+n < B)
    (hc : σ.vars count=n) (hsource : σ.vars source=s)
    (hdest : σ.vars dest=d) (hsep : s+n ≤ d)
    (hsrc : s+n ≤ (σ.arrs bank).length)
    (hdst : d+n ≤ (σ.arrs bank).length)
    (hword : ∀ k, k < n → (σ.arrs bank).getD (s+k) 0 < B) :
    ∃ τ,
      Run B
        (Problem18RecursiveBlockCopy20261002.program
          bank bank idx count source dest)
        σ τ (16*n+6) ∧
      (∀ k, k < n →
        (τ.arrs bank).getD (d+k) 0 =
          (σ.arrs bank).getD (s+k) 0) ∧
      (∀ k, k < n →
        (τ.arrs bank).getD (s+k) 0 =
          (σ.arrs bank).getD (s+k) 0) ∧
      (∀ k, k < d ∨ d+n ≤ k →
        (τ.arrs bank).getD k 0 = (σ.arrs bank).getD k 0) ∧
      (∀ a, a ≠ bank → τ.arrs a = σ.arrs a) ∧
      (∀ x, x ≠ idx → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let I : Env → Prop := fun ρ =>
    ρ.vars idx ≤ n ∧
    ρ.vars count = n ∧
    ρ.vars source = s ∧
    ρ.vars dest = d ∧
    (ρ.arrs bank).length = (σ.arrs bank).length ∧
    (∀ k, k < n →
      (ρ.arrs bank).getD (s+k) 0 =
        (σ.arrs bank).getD (s+k) 0) ∧
    (∀ k, k < ρ.vars idx →
      (ρ.arrs bank).getD (d+k) 0 =
        (σ.arrs bank).getD (s+k) 0) ∧
    (∀ k, k < d ∨ d+ρ.vars idx ≤ k →
      (ρ.arrs bank).getD k 0 = (σ.arrs bank).getD k 0)
  let V : Env → Nat := fun ρ => n-ρ.vars idx
  have hdef : ∀ ρ, I ρ →
      ∃ v, (Cond.lt (.var idx) (.var count)).evalB B ρ = some v := by
    intro ρ h
    exact evalB_condLt_vars (by have := h.1; omega)
      (by rw [h.2.1]; exact hn)
  have hstep : ∀ ρ, I ρ →
      (Cond.lt (.var idx) (.var count)).evalB B ρ = some true →
      ∃ τ,
        Run B
          (Problem18RecursiveBlockCopy20261002.body
            bank bank idx source dest)
          ρ τ 12 ∧ I τ ∧ V τ < V ρ := by
    intro ρ h ht
    obtain ⟨hi,hcρ,hsρ,hdρ,hlen,hsourceρ,hpre,hout⟩ := h
    have htest := evalB_condLt
      (evalB_var (by omega : ρ.vars idx < B))
      (evalB_var (by omega : ρ.vars count < B))
    rw [ht,hcρ] at htest
    have hlt : ρ.vars idx < n := by simpa using htest.symm
    let v := (σ.arrs bank).getD (s+ρ.vars idx) 0
    have hv : v < B := hword _ hlt
    have hcur : (ρ.arrs bank).getD (s+ρ.vars idx) 0 = v :=
      hsourceρ _ hlt
    have hslen : s+ρ.vars idx < (ρ.arrs bank).length := by
      rw [hlen]
      omega
    have hget : (ρ.arrs bank)[s+ρ.vars idx]? = some v := by
      have hv' : (ρ.arrs bank)[s+ρ.vars idx] = v := by
        simpa [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hslen] using hcur
      simpa [List.getElem?_eq_getElem hslen] using congrArg some hv'
    have heS :
        (Expr.bin .add (.var source) (.var idx)).evalB B ρ =
          some (s+ρ.vars idx) := by
      simpa only [hsρ, Bop.apply] using
        evalB_bin
          (evalB_var (by omega : ρ.vars source < B))
          (evalB_var (by omega : ρ.vars idx < B))
          (by change ρ.vars source+ρ.vars idx < B; omega)
    have heD :
        (Expr.bin .add (.var dest) (.var idx)).evalB B ρ =
          some (d+ρ.vars idx) := by
      simpa only [hdρ, Bop.apply] using
        evalB_bin
          (evalB_var (by omega : ρ.vars dest < B))
          (evalB_var (by omega : ρ.vars idx < B))
          (by change ρ.vars dest+ρ.vars idx < B; omega)
    let ρ1 := ρ.setArr bank (d+ρ.vars idx) v
    let τ := ρ1.setVar idx (ρ.vars idx+1)
    have hr1 := Run.store (a:=bank) heD
      (evalB_get heS hget hv) (by rw [hlen]; omega)
    have he :
        (Expr.bin .add (.var idx) (.lit 1)).evalB B ρ1 =
          some (ρ.vars idx+1) :=
      evalB_bin
        (evalB_var (by change ρ.vars idx < B; omega))
        (evalB_lit (by omega))
        (by change ρ.vars idx+1 < B; omega)
    refine ⟨τ, ?_, ?_, ?_⟩
    · simpa only [Problem18RecursiveBlockCopy20261002.body,ρ1,τ,
        Expr.size,Nat.reduceAdd] using
        hr1.seq (Run.assign (x:=idx) he)
    · refine ⟨by simp [τ]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [τ,ρ1,hic.symm] using hcρ
      · simpa [τ,ρ1,his.symm] using hsρ
      · simpa [τ,ρ1,hid.symm] using hdρ
      · simpa [τ,ρ1] using hlen
      · intro k hk
        have hne : d+ρ.vars idx ≠ s+k := by omega
        have hquery : s+k ≠ d+ρ.vars idx := Ne.symm hne
        rw [show (τ.arrs bank).getD (s+k) 0 =
            (ρ.arrs bank).getD (s+k) 0 by
          simp only [τ,ρ1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [getD_set']
          rw [if_neg]
          intro h
          exact hquery h.1]
        exact hsourceρ k hk
      · intro k hk
        by_cases heq : ρ.vars idx = k
        · subst k
          simp only [τ,ρ1,arrs_setVar,arrs_setArr,if_pos rfl]
          simp [List.getD,
            List.getElem?_set_self
              (by rw [hlen]; omega : d+ρ.vars idx < (ρ.arrs bank).length),
            v]
        · have hk' : k < ρ.vars idx+1 := by simpa [τ] using hk
          have hne : d+ρ.vars idx ≠ d+k := by omega
          have hquery : d+k ≠ d+ρ.vars idx := Ne.symm hne
          have hkne : k ≠ ρ.vars idx := Ne.symm heq
          rw [show (τ.arrs bank).getD (d+k) 0 =
              (ρ.arrs bank).getD (d+k) 0 by
            simp only [τ,ρ1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set']
            rw [if_neg]
            intro h
            exact hkne (Nat.add_left_cancel h.1)]
          exact hpre k (by omega)
      · intro k hk
        have hk' : k < d ∨ d+(ρ.vars idx+1) ≤ k := by
          simpa [τ] using hk
        have hne : d+ρ.vars idx ≠ k := by
          rcases hk' with hk' | hk' <;> omega
        have hquery : k ≠ d+ρ.vars idx := Ne.symm hne
        rw [show (τ.arrs bank).getD k 0 =
            (ρ.arrs bank).getD k 0 by
          simp only [τ,ρ1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [getD_set']
          rw [if_neg]
          intro h
          exact hquery h.1]
        apply hout k
        rcases hk' with hk' | hk'
        · exact Or.inl hk'
        · exact Or.inr (by omega)
    · simp [V,τ]
      omega
  have hI : I (σ.setVar idx 0) := by
    refine ⟨by simp, ?_, ?_, ?_, rfl, fun _ _ => rfl,
      by simp, fun _ _ => rfl⟩
    · simpa [hic.symm] using hc
    · simpa [his.symm] using hsource
    · simpa [hid.symm] using hdest
  obtain ⟨τ,hr,hτ,hfalse⟩ := Run.while_count I V 12 hdef hstep hI
  have ht := evalB_condLt
    (evalB_var (by have := hτ.1; omega : τ.vars idx < B))
    (evalB_var (by rw [hτ.2.1]; exact hn : τ.vars count < B))
  rw [hfalse,hτ.2.1] at ht
  have hi : τ.vars idx=n := by
    have hh : ¬τ.vars idx<n := by simpa using ht.symm
    have := hτ.1
    omega
  have hrun :
      Run B
        (Problem18RecursiveBlockCopy20261002.program
          bank bank idx count source dest)
        σ τ (16*n+6) := by
    have hh :=
      (Run.assign (σ:=σ) (x:=idx)
        (evalB_lit (by omega : 0 < B))).seq hr
    convert hh using 1 <;>
      simp only [Problem18RecursiveBlockCopy20261002.program,V,
        vars_setVar,if_pos rfl,ite_true,Nat.sub_zero,Cond.size,Expr.size] <;>
      omega
  refine ⟨τ,hrun,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    exact hτ.2.2.2.2.2.2.1 k (by omega)
  · intro k hk
    exact hτ.2.2.2.2.2.1 k hk
  · intro k hk
    exact hτ.2.2.2.2.2.2.2 k (by omega)
  · intro a ha
    apply (run_frame hrun).2.1 a
    simp [Problem18RecursiveBlockCopy20261002.program,
      Problem18RecursiveBlockCopy20261002.body,arrayWrites,ha]
  · intro x hx
    apply (run_frame hrun).1 x
    simp [Problem18RecursiveBlockCopy20261002.program,
      Problem18RecursiveBlockCopy20261002.body,scalarWrites,hx]
  · exact (run_frame hrun).2.2.2.1
      (by simp [Problem18RecursiveBlockCopy20261002.program,
        Problem18RecursiveBlockCopy20261002.body,noRead])
  · exact (run_frame hrun).2.2.2.2
      (by simp [Problem18RecursiveBlockCopy20261002.program,
        Problem18RecursiveBlockCopy20261002.body,Com.NoWrite])

theorem prepared_run (bank : String) (a b c : Expr)
    (B s d n : Nat) (σ : Env)
    (hind : Problem18RecursivePreparedCopy20261002.Independent a b c)
    (ha : a.evalB B σ=some s) (hb : b.evalB B σ=some d)
    (hc : c.evalB B σ=some n)
    (hn : n < B) (hs : s+n < B) (hd : d+n < B)
    (hsep : s+n ≤ d)
    (hsrc : s+n ≤ (σ.arrs bank).length)
    (hdst : d+n ≤ (σ.arrs bank).length)
    (hword : ∀ k, k < n → (σ.arrs bank).getD (s+k) 0 < B) :
    ∃ τ,
      Run B
        (Problem18RecursivePreparedCopy20261002.program bank bank a b c)
        σ τ (a.size+b.size+c.size+16*n+9) ∧
      (∀ k, k < n →
        (τ.arrs bank).getD (d+k) 0 =
          (σ.arrs bank).getD (s+k) 0) ∧
      (∀ k, k < n →
        (τ.arrs bank).getD (s+k) 0 =
          (σ.arrs bank).getD (s+k) 0) ∧
      (∀ k, k < d ∨ d+n ≤ k →
        (τ.arrs bank).getD k 0 = (σ.arrs bank).getD k 0) ∧
      (∀ z, z ≠ bank → τ.arrs z=σ.arrs z) ∧
      (∀ x, x ∉ Problem18RecursivePreparedCopy20261002.work →
        τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ1 := σ.setVar Problem18RecursivePreparedCopy20261002.sr s
  let σ2 := σ1.setVar Problem18RecursivePreparedCopy20261002.dr d
  let σ3 := σ2.setVar Problem18RecursivePreparedCopy20261002.nr n
  have h1 :
      Run B (.assign Problem18RecursivePreparedCopy20261002.sr a)
        σ σ1 (1+a.size) := Run.assign ha
  have h2 :
      Run B (.assign Problem18RecursivePreparedCopy20261002.dr b)
        σ1 σ2 (1+b.size) := by
    apply Run.assign
    rw [evalB_setVar_noVar _
      (hind Problem18RecursivePreparedCopy20261002.sr
        (by simp [Problem18RecursivePreparedCopy20261002.work]) |>.2.1)]
    exact hb
  have h3 :
      Run B (.assign Problem18RecursivePreparedCopy20261002.nr c)
        σ2 σ3 (1+c.size) := by
    apply Run.assign
    rw [evalB_setVar_noVar _
        (hind Problem18RecursivePreparedCopy20261002.dr
          (by simp [Problem18RecursivePreparedCopy20261002.work]) |>.2.2),
      evalB_setVar_noVar _
        (hind Problem18RecursivePreparedCopy20261002.sr
          (by simp [Problem18RecursivePreparedCopy20261002.work]) |>.2.2)]
    exact hc
  obtain ⟨τ,hr,hcopy,hsourceKeep,hout,harr,hvars,hi,ho⟩ :=
    run bank
      Problem18RecursivePreparedCopy20261002.ix
      Problem18RecursivePreparedCopy20261002.nr
      Problem18RecursivePreparedCopy20261002.sr
      Problem18RecursivePreparedCopy20261002.dr
      (by decide) (by decide) (by decide)
      B n s d σ3 hn hs hd
      (by simp [σ3])
      (by simp [σ3,σ2,σ1,
        Problem18RecursivePreparedCopy20261002.nr,
        Problem18RecursivePreparedCopy20261002.dr,
        Problem18RecursivePreparedCopy20261002.sr])
      (by simp [σ3,σ2,
        Problem18RecursivePreparedCopy20261002.nr,
        Problem18RecursivePreparedCopy20261002.dr])
      hsep hsrc hdst hword
  refine ⟨τ,?_,hcopy,hsourceKeep,hout,harr,?_,hi,ho⟩
  · apply (h1.seq (h2.seq (h3.seq hr))).mono
    omega
  · intro x hx
    have hx' :
        x ≠ Problem18RecursivePreparedCopy20261002.ix ∧
        x ≠ Problem18RecursivePreparedCopy20261002.nr ∧
        x ≠ Problem18RecursivePreparedCopy20261002.sr ∧
        x ≠ Problem18RecursivePreparedCopy20261002.dr := by
      simpa [Problem18RecursivePreparedCopy20261002.work] using hx
    rw [hvars x hx'.1]
    simp [σ3,σ2,σ1,hx'.2.1,hx'.2.2.1,hx'.2.2.2]

end Mathproof.Problem18RecursiveSameArrayCopy20261003
end

-- Module 876/1686: Mathproof.Meta.Problem18P35PartialTrace20261003
section
/-! Literal partial-trace entry computation for the large P35 covariants.
A two-slot accumulator uses the certified field-circuit compiler. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P35PartialTrace20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open scoped BigOperators
variable {K : Type} [Field K] {a b : Nat}
abbrev Cell (a : Nat) := Fin a ⊕ Fin 2

def acc : Cell a := .inr 0
def temp : Cell a := .inr 1
def seed : Instruction (Cell a) := ⟨.point .sub,temp,temp,acc⟩
def add (i : Fin a) : Instruction (Cell a) := ⟨.point .add,acc,.inl i,temp⟩
def copy : Instruction (Cell a) := ⟨.point .copy,temp,temp,acc⟩
def steps : List (Fin a) → List (Instruction (Cell a))
  | [] => []
  | i::is => add i :: copy :: steps is

def instructions (a : Nat) : List (Instruction (Cell a)) := seed :: steps (List.finRange a)

def inputReg : String := "P18.large.trace.input"
def workReg : String := "P18.large.trace.work"
def locations (r s : Fin b) : Cell a→Location
  | .inl i => ⟨inputReg,(i.val*b+r.val)*(a*b)+(i.val*b+s.val)⟩
  | .inr j => ⟨workReg,j.val⟩
def program (a : Nat) {b : Nat} (r s : Fin b) : Com :=
  programCode (locations (a:=a) r s) (instructions a)

end Mathproof.Problem18P35PartialTrace20261003
end

-- Module 877/1686: Mathproof.Meta.Problem18P35FirstCovariant20261003
section
/-! Reducing the first covariant construction to one Gram matrix, its powers,
and the existing partial-trace entry program. Rectangular shapes are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P35FirstCovariant20261003
open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18LargeRootPredicate20261001
open Problem18OrthogonalAssembly
open scoped BigOperators
variable {K : Type} [Field K] {a b c : Nat}

theorem rectangular_sandwich_power {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (B : Matrix n m K) (t : Nat) :
    B*(A*B)^t*A=(B*A)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc B*(A*B)^(t+1)*A = (B*(A*B)^t*A)*(B*A) := by
          rw [pow_succ]
          simp only [Matrix.mul_assoc]
      _ = (B*A)^(t+1)*(B*A) := by rw [ih]
      _ = (B*A)^(t+1+1) := (pow_succ _ _).symm

theorem rawFirst_gram (u : Bool) (q : Nat) (A : RectTensor a b c K) (t : Fin c) :
    rawFirst u q A t=FiniteFieldOrthogonalUnitaryTI.partialTraceRight
      (((rawAdjoint u q A*A)^(t.val+1)).transpose) := by
  unfold rawFirst
  rw [rectangular_sandwich_power]

theorem rawFirst_entry (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (t : Fin c) (r s : Fin b) :
    rawFirst u q A t r s=FiniteFieldOrthogonalUnitaryTI.partialTraceRight
      ((rawAdjoint u q A*A)^(t.val+1)) s r := by
  rw [rawFirst_gram]
  rfl

end Mathproof.Problem18P35FirstCovariant20261003
end

-- Module 878/1686: Mathproof.Meta.Problem18P36LargeFirstController20261003
section
/-!
# P36 large branch: fixed runtime raw-first extractor

This is the runtime-dimension counterpart of the profile-specialized P35 partial
trace.  It materializes uniformly strided powered Gram matrices at runtime.
One fixed strided-dot loop reads the diagonal blocks, multiplies by the stored
field one, and writes the complete `rawFirst` family in generator-major order.
No tensor dimension occurs in the syntax.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36LargeFirstController20261003

open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldCalls20261001 Problem18IMPMatrixDot20261001
open Problem18LargeRootPredicate20261001
open scoped BigOperators

def dimA : String := "P36.large.a"
def dimB : String := "P36.large.b"
def dimC : String := "P36.large.c"
def poweredGramBase : String := "P36.large.first.powers"
def familyBase : String := "P36.large.first.family"
def oneBase : String := "P36.large.first.one"
def scratchBase : String := "P36.large.first.scratch"
def cursor : String := "P36.large.first.cursor"
def limit : String := "P36.large.first.limit"

def exA : Expr := .var dimA
def exB : Expr := .var dimB
def exC : Expr := .var dimC
def exN : Expr := .mul exA exB
def exT : Expr := .var cursor
def remExpr (x y : Expr) : Expr := .sub x (.mul (.div x y) y)
def rExpr : Expr := remExpr exT exB
def sExpr : Expr := remExpr (.div exT exB) exB
def tExpr : Expr := .div exT (.mul exB exB)

/-- Entry `((0,s),(0,r))` in the `t`-th powered Gram block. -/
def traceBase : Expr :=
  .add (.var poweredGramBase)
    (.mul (.var canonical.e)
      (.add (.mul tExpr (.mul (.lit 2) (.mul exN exN)))
        (.add (.mul sExpr exN) rExpr)))

/-- Moving `i` to `i+1` adds `b*n+b = b*(n+1)` field elements. -/
def traceStride : Expr := .mul exB (.add exN (.lit 1))

def outputEntry : Expr :=
  .add (.var familyBase) (.mul (.var canonical.e) exT)

def installDot : Com :=
  .seq (.assign count exA) <|
  .seq (.assign baseA traceBase) <|
  .seq (.assign baseB (.var oneBase)) <|
  .seq (.assign strideA traceStride) <|
  .seq (.assign strideB (.lit 0)) <|
  .seq (.assign acc (.var scratchBase)) <|
  .seq (.assign prod (.add (.var scratchBase) (.var canonical.e))) <|
    .assign next (.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e)))

def storeResult : Com :=
  call canonical (.var acc) (.var acc) outputEntry
    (Primitive.point .copy).code

def entryProgram : Com :=
  .seq installDot <| .seq Problem18IMPMatrixDot20261001.routine storeResult

def body : Com :=
  .seq entryProgram (.assign cursor (.add (.var cursor) (.lit 1)))

/-- One literal program for every runtime `(a,b,c)`. -/
def program : Com :=
  .seq (.assign cursor (.lit 0)) <|
  .seq (.assign limit (.mul exC (.mul exB exB))) <|
    .while (.lt (.var cursor) (.var limit)) body

theorem program_fixed (a b c : Nat) : program = program := rfl

variable {K : Type} [Field K]

/-- The strided sum extracted from the powered Gram is exactly one raw-first
entry.  This is the semantic endpoint consumed by the outer runtime loop. -/
theorem rawFirst_eq_trace_sum {a b c : Nat} (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (t : Fin c) (r s : Fin b) :
    rawFirst u q A t r s =
      ∑ i : Fin a,
        ((rawAdjoint u q A * A) ^ (t.val+1)) (i,s) (i,r) := by
  rw [Problem18P35FirstCovariant20261003.rawFirst_entry]
  rfl

/-! ### Runtime Gram powers -/

def gramBase : String := "P36.large.first.gram"
def productWork : String := "P36.large.first.productWork"
def powerCursor : String := "P36.large.first.powerCursor"

def blockSize : Expr := .mul (.mul exN exN) (.var canonical.e)
/-- Powers occupy every second matrix block.  The intervening block stores a
fresh copy of the Gram matrix, putting each multiplication in the already
certified ordered `left < right < output < work` layout. -/
def powerStride : Expr := .mul (.lit 2) blockSize
def powerAddress (k : Expr) : Expr :=
  .add (.var poweredGramBase) (.mul k powerStride)
def gramCopyAddress (k : Expr) : Expr :=
  .sub (powerAddress k) blockSize

def copyGram : Com :=
  Mathproof.Problem18RecursivePreparedCopy20261002.program
    canonical.mem canonical.mem (.var gramBase) (.var poweredGramBase) blockSize

def copyCurrentGram : Com :=
  Mathproof.Problem18RecursivePreparedCopy20261002.program
    canonical.mem canonical.mem (.var gramBase)
      (gramCopyAddress (.var powerCursor)) blockSize

def installProduct : Com :=
  .seq (.assign canonical.aBase
      (powerAddress (.sub (.var powerCursor) (.lit 1)))) <|
  .seq (.assign canonical.bBase
      (gramCopyAddress (.var powerCursor))) <|
  .seq (.assign canonical.outBase (powerAddress (.var powerCursor))) <|
  .seq (.assign Mathproof.Problem18IMPMatrixProductLoop20261001.rows exN) <|
  .seq (.assign Mathproof.Problem18IMPMatrixProductLoop20261001.columns exN) <|
  .seq (.assign Problem18IMPMatrixDot20261001.count exN) <|
    .assign Mathproof.Problem18IMPMatrixProductLoop20261001.workBase
      (.var productWork)

def installCost : Nat :=
  1 + (powerAddress (.sub (.var powerCursor) (.lit 1))).size +
  1 + (gramCopyAddress (.var powerCursor)).size +
  1 + (powerAddress (.var powerCursor)).size +
  3 * (1 + exN.size) + 2
def productS1 (sigma : Env) (left : Nat) : Env :=
  sigma.setVar canonical.aBase left
def productS2 (sigma : Env) (left right : Nat) : Env :=
  (productS1 sigma left).setVar canonical.bBase right
def productS3 (sigma : Env) (left right out : Nat) : Env :=
  (productS2 sigma left right).setVar canonical.outBase out
def productS4 (sigma : Env) (left right out n : Nat) : Env :=
  (productS3 sigma left right out).setVar
    Mathproof.Problem18IMPMatrixProductLoop20261001.rows n
def productS5 (sigma : Env) (left right out n : Nat) : Env :=
  (productS4 sigma left right out n).setVar
    Mathproof.Problem18IMPMatrixProductLoop20261001.columns n
def productS6 (sigma : Env) (left right out n : Nat) : Env :=
  (productS5 sigma left right out n).setVar
    Problem18IMPMatrixDot20261001.count n
def productInstalled (sigma : Env) (left right out n work : Nat) : Env :=
  (productS6 sigma left right out n).setVar
    Mathproof.Problem18IMPMatrixProductLoop20261001.workBase work
/-- Exact execution of the seven runtime-address assignments preceding every
power multiplication. -/
theorem installProduct_run {B left right out n work : Nat} {sigma : Env}
    (hleft : (powerAddress (.sub (.var powerCursor) (.lit 1))).evalB B sigma =
      some left)
    (hright : (gramCopyAddress (.var powerCursor)).evalB B
      (productS1 sigma left) = some right)
    (hout : (powerAddress (.var powerCursor)).evalB B
      (productS2 sigma left right) = some out)
    (hn1 : exN.evalB B (productS3 sigma left right out) = some n)
    (hn2 : exN.evalB B (productS4 sigma left right out n) = some n)
    (hn3 : exN.evalB B (productS5 sigma left right out n) = some n)
    (hwork : (Expr.var productWork).evalB B
      (productS6 sigma left right out n) = some work) :
    Run B installProduct sigma (productInstalled sigma left right out n work) installCost := by
  have h1 : Run B (.assign canonical.aBase
      (powerAddress (.sub (.var powerCursor) (.lit 1)))) sigma
      (productS1 sigma left) (1+(powerAddress (.sub (.var powerCursor) (.lit 1))).size) :=
    Run.assign hleft
  have h2 : Run B (.assign canonical.bBase
      (gramCopyAddress (.var powerCursor))) (productS1 sigma left)
      (productS2 sigma left right) (1+(gramCopyAddress (.var powerCursor)).size) :=
    Run.assign hright
  have h3 : Run B (.assign canonical.outBase (powerAddress (.var powerCursor)))
      (productS2 sigma left right) (productS3 sigma left right out)
      (1+(powerAddress (.var powerCursor)).size) := Run.assign hout
  have h4 : Run B (.assign Mathproof.Problem18IMPMatrixProductLoop20261001.rows exN)
      (productS3 sigma left right out) (productS4 sigma left right out n)
      (1+exN.size) := Run.assign hn1
  have h5 : Run B (.assign Mathproof.Problem18IMPMatrixProductLoop20261001.columns exN)
      (productS4 sigma left right out n) (productS5 sigma left right out n)
      (1+exN.size) := Run.assign hn2
  have h6 : Run B (.assign Problem18IMPMatrixDot20261001.count exN)
      (productS5 sigma left right out n) (productS6 sigma left right out n)
      (1+exN.size) := Run.assign hn3
  have h7 : Run B (.assign Mathproof.Problem18IMPMatrixProductLoop20261001.workBase
      (.var productWork)) (productS6 sigma left right out n)
      (productInstalled sigma left right out n work) 2 := Run.assign hwork
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))).mono (by
    simp [installCost] <;> omega)
/-- At iteration `k`, the previous power, copied Gram, and new power occur in
that strict order.  This is the arithmetic fact which lets us reuse the full
P33 packed-product proof without modifying it. -/
theorem power_regions_order (base block k : Nat) (hk : 1 <= k) :
    base + (k-1)*(2*block) + block <= base + (2*k-1)*block /\
    base + (2*k-1)*block + block <= base + 2*k*block := by
  rcases k with _ | k
  · omega
  constructor <;> simp [Nat.add_mul, Nat.mul_add] <;> ring_nf <;> omega

def powerBody : Com :=
  .seq copyCurrentGram <|
  .seq installProduct <|
  .seq Mathproof.Problem18IMPMatrixProductLoop20261001.routine <|
    .assign powerCursor (.add (.var powerCursor) (.lit 1))

/-- Starting from the already materialized Gram matrix, store
`G, G^2, ..., G^c` in uniformly strided blocks. The code is independent of `c` and of
the square size `a*b`. -/
def powerProgram : Com :=
  .seq copyGram <|
  .seq (.assign powerCursor (.lit 1)) <|
    .while (.lt (.var powerCursor) exC) powerBody

def fullProgram : Com := .seq powerProgram program

theorem fullProgram_fixed (a b c : Nat) : fullProgram = fullProgram := rfl

end Mathproof.Problem18P36LargeFirstController20261003
end

-- Module 879/1686: Mathproof.Meta.Problem18P36LargeFirstLayout20261003
section
/-!
# P36 large raw-first runtime layout

This module contains the concrete numeric layout and semantic loop invariant for
the fixed runtime power controller.  It reuses the audited square-product
controller and the audited forward same-array copy; no execution callback is a
premise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeFirstLayout20261003

open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001
open Problem18P36LargeFirstController20261003
open scoped BigOperators

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Number of machine words occupied by one runtime n-by-n matrix. -/
def blockWords (n : Nat) : Nat := F.e * (n*n)

/-- Address of G^(k+1), with one copied-Gram block between consecutive powers. -/
def powerAt (base n k : Nat) : Nat :=
  base + k * (2 * blockWords F n)

/-- Temporary copied-Gram address used by power iteration k, for k at least one. -/
def gramCopyAt (base n k : Nat) : Nat :=
  base + (2*k-1) * blockWords F n

/-- The complete numeric allocation contract needed by every power iteration. -/
structure PowerLayout (B n c base work : Nat) (sigma : Env) : Prop where
  valid : ValidMemory F B sigma
  n_pos : 0 < n
  n_word : n < B
  square_word : n*n < B
  c_word : c < B
  exponent : sigma.vars canonical.exp < B
  modulus_before : sigma.vars canonical.modBase + F.e <= base
  powers_before_work :
    base + c * (2 * blockWords F n) <= work
  work_fit :
    work + 3*F.e <= (sigma.arrs canonical.mem).length

private theorem installed_valid_m0878 {B n c base work : Nat} {sigma : Env}
    (h : PowerLayout F B n c base work sigma)
    (left right out : Nat) :
    ValidMemory F B
      (productInstalled sigma left right out n work) := by
  unfold productInstalled productS6 productS5 productS4 productS3 productS2 productS1
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact h.valid | decide

/-- The alternating power/copy layout instantiates the existing audited packed
square-product contract at every actual loop iteration. -/
theorem packed_at {B n c base work k : Nat} {sigma : Env}
    (h : PowerLayout F B n c base work sigma)
    (hk : 1 <= k) (hkc : k < c) :
    Problem18IMPAlgebraProductLayout20261001.Packed F B n
      (productInstalled sigma
        (powerAt F base n (k-1))
        (gramCopyAt F base n k)
        (powerAt F base n k) n work) := by
  let block := blockWords F n
  have hregions :=
    power_regions_order base block k hk
  have hmod :
      sigma.vars canonical.modBase + F.e <= powerAt F base n (k-1) := by
    unfold powerAt
    exact h.modulus_before.trans (Nat.le_add_right _ _)
  have hvector :
      gramCopyAt F base n k + blockWords F n <= powerAt F base n k := by
    dsimp [gramCopyAt,powerAt,blockWords,block] at hregions ⊢
    convert hregions.2 using 1 <;> ring
  have hout :
      powerAt F base n k + blockWords F n <= work := by
    have hb : block <= 2*block := by omega
    calc
      powerAt F base n k + blockWords F n
          = base + k*(2*block) + block := by simp [powerAt,blockWords,block]
      _ <= base + k*(2*block) + 2*block :=
        Nat.add_le_add_left hb _
      _ = base + (k+1)*(2*block) := by ring
      _ <= base + c*(2*block) := by
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_right (2*block) (Nat.succ_le_of_lt hkc)) base
      _ <= work := by simpa [block,blockWords] using h.powers_before_work
  refine {
    valid := installed_valid_m0878 F h _ _ _
    rows_eq := ?_
    inner_eq := ?_
    cols_eq := ?_
    n_word := h.n_word
    square_word := h.square_word
    exponent := ?_
    modulus_before := ?_
    matrix_before := ?_
    vector_before := ?_
    output_before := ?_
    work_fit := ?_ }
  · simp [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical]
  · simp [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical]
  · simp [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical]
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical] using h.exponent
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical] using hmod
  · dsimp [powerAt,gramCopyAt,blockWords,block] at hregions ⊢
    exact hregions.1
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical,blockWords] using hvector
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical,
      blockWords] using hout
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,rows,columns,count,workBase,canonical] using h.work_fit

/-- Decoded matrix occupying a power block. -/
noncomputable def powerMatrix (n base k : Nat) (sigma : Env) :
    Matrix (Fin n) (Fin n) K :=
  Problem18IMPMatrixMemory20261001.matrix F sigma
    (powerAt F base n k) n n

/-- Exact semantic invariant of the outer runtime power loop. -/
structure PowerInvariant (B n base gram k : Nat)
    (G : Matrix (Fin n) (Fin n) K) (sigma : Env) : Prop where
  valid : ValidMemory F B sigma
  cursor_eq : sigma.vars powerCursor = k
  gram_eq :
    Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G
  powers :
    forall j, j < k -> powerMatrix F n base j sigma = G^(j+1)

/-- Initial invariant after the literal Gram copy and cursor assignment. -/
theorem invariant_one {B n base gram : Nat}
    {G : Matrix (Fin n) (Fin n) K} {sigma : Env}
    (hv : ValidMemory F B sigma)
    (hc : sigma.vars powerCursor = 1)
    (hg : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G)
    (hp : powerMatrix F n base 0 sigma = G) :
    PowerInvariant F (B:=B) n base gram 1 G sigma := by
  refine ⟨hv,hc,hg,?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  simpa using hp

/-- One concrete product result and its concrete pre-output memory frame extend
the invariant from k to k+1.  These are exactly the two conclusions returned by
the imported packed-product theorem, rather than an abstract execution hook. -/
theorem invariant_succ {B n base gram k : Nat}
    {G : Matrix (Fin n) (Fin n) K} {rho tau : Env}
    (hk : 1 <= k)
    (hrho : PowerInvariant F (B:=B) n base gram k G rho)
    (hv : ValidMemory F B tau)
    (hc : tau.vars powerCursor = k+1)
    (hg : Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G)
    (hold : forall j, j < k ->
      powerMatrix F n base j tau = powerMatrix F n base j rho)
    (hnew :
      powerMatrix F n base k tau =
        powerMatrix F n base (k-1) rho * G) :
    PowerInvariant F (B:=B) n base gram (k+1) G tau := by
  refine ⟨hv,hc,hg,?_⟩
  intro j hj
  by_cases hjk : j < k
  · rw [hold j hjk]
    exact hrho.powers j hjk
  · have hjeq : j = k := by omega
    subst j
    rw [hnew,hrho.powers (k-1) (by omega)]
    simpa [Nat.sub_add_cancel hk] using (pow_succ G k).symm

/-- Wordwise copy equality promotes to equality of decoded square matrices. -/
theorem matrix_of_word_copy {n src dst : Nat} {sigma tau : Env}
    (hcopy : ∀ x, x < blockWords F n →
      (tau.arrs canonical.mem).getD (dst+x) 0 =
        (sigma.arrs canonical.mem).getD (src+x) 0) :
    Problem18IMPMatrixMemory20261001.matrix F tau dst n n =
      Problem18IMPMatrixMemory20261001.matrix F sigma src n n := by
  funext i j
  apply congrArg (decode F)
  funext t
  have hij := Problem18IMPMatrixMemory20261001.index_lt i j
  have hscaled := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hij)
  have ht := t.isLt
  change (tau.arrs canonical.mem).getD
      (dst + F.e*(i.val*n+j.val) + t.val) 0 =
    (sigma.arrs canonical.mem).getD
      (src + F.e*(i.val*n+j.val) + t.val) 0
  have hentry : F.e*(i.val*n+j.val)+t.val < blockWords F n := by
    dsimp [blockWords]
    nlinarith
  simpa only [Nat.add_assoc] using
    hcopy (F.e*(i.val*n+j.val)+t.val) hentry
/-- The exact imported packed product used by a power iteration. -/
theorem packed_product_run {B n c base work k : Nat} {sigma : Env}
    (h : PowerLayout F B n c base work sigma)
    (hk : 1 <= k) (hkc : k < c) :
    exists tau,
      Run B Problem18IMPMatrixProductLoop20261001.routine
        (productInstalled sigma
          (powerAt F base n (k-1))
          (gramCopyAt F base n k)
          (powerAt F base n k) n work)
        tau (Problem18IMPMatrixProductLoop20261001.cost F.e n n n) /\
      ValidMemory F B tau /\
      Problem18IMPMatrixMemory20261001.matrix F tau
          (powerAt F base n k) n n =
        Problem18IMPMatrixMemory20261001.matrix F
            (productInstalled sigma
              (powerAt F base n (k-1))
              (gramCopyAt F base n k)
              (powerAt F base n k) n work)
            (powerAt F base n (k-1)) n n *
          Problem18IMPMatrixMemory20261001.matrix F
            (productInstalled sigma
              (powerAt F base n (k-1))
              (gramCopyAt F base n k)
              (powerAt F base n k) n work)
            (gramCopyAt F base n k) n n /\
      (∀ x, x < (sigma.arrs canonical.mem).length →
        x < powerAt F base n k ->
        (tau.arrs canonical.mem).getD x 0 =
          (sigma.arrs canonical.mem).getD x 0) ∧
      (∀ x, x ∉ scalarWrites Problem18IMPMatrixProductLoop20261001.routine →
        tau.vars x =
          (productInstalled sigma
            (powerAt F base n (k-1))
            (gramCopyAt F base n k)
            (powerAt F base n k) n work).vars x) := by
  obtain ⟨tau,hr,hv,hprod,hmem,hregs⟩ :=
    Problem18IMPAlgebraProductLayout20261001.packed_mul_run F
      (packed_at F h hk hkc)
  refine ⟨tau,hr,hv,hprod,?_,hregs⟩
  intro x hx hxo
  apply hmem x
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1] using hx
  · simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,canonical,rows,columns,count,workBase] using hxo

/-- The actual same-array prepared copy preserves the complete field-memory
invariant.  This is the concrete validity bridge needed at both the initial Gram
copy and every outer power-loop iteration. -/
theorem prepared_copy_valid (a b c : Expr)
    {B s d n : Nat} {sigma : Env}
    (hv : ValidMemory F B sigma)
    (hind : Problem18RecursivePreparedCopy20261002.Independent a b c)
    (ha : a.evalB B sigma = some s) (hb : b.evalB B sigma = some d)
    (hc : c.evalB B sigma = some n)
    (hn : n < B) (hsB : s+n < B) (hdB : d+n < B)
    (hsep : s+n <= d)
    (hmodsep : sigma.vars canonical.modBase + F.e <= d)
    (hsrc : s+n <= (sigma.arrs canonical.mem).length)
    (hdst : d+n <= (sigma.arrs canonical.mem).length) :
    ∃ tau,
      Run B (Problem18RecursivePreparedCopy20261002.program
        canonical.mem canonical.mem a b c) sigma tau
        (a.size+b.size+c.size+16*n+9) ∧
      ValidMemory F B tau ∧
      (∀ k, k < n →
        (tau.arrs canonical.mem).getD (d+k) 0 =
          (sigma.arrs canonical.mem).getD (s+k) 0) ∧
      (∀ k, k < d ∨ d+n <= k →
        (tau.arrs canonical.mem).getD k 0 =
          (sigma.arrs canonical.mem).getD k 0) ∧
      (∀ x, x ∉ Problem18RecursivePreparedCopy20261002.work →
        tau.vars x = sigma.vars x) := by
  have hprime : ∀ k, k < n →
      (sigma.arrs canonical.mem).getD (s+k) 0 < F.p := by
    intro k hk
    exact hv.coefficients (s+k) (by omega)
  have hword : ∀ k, k < n →
      (sigma.arrs canonical.mem).getD (s+k) 0 < B := by
    intro k hk
    have hp := hprime k hk
    have hB := hv.arithmetic_word
    nlinarith
  obtain ⟨tau,hr,hcopy,_,hout,harr,hvars,_,_⟩ :=
    Problem18RecursiveSameArrayCopy20261003.prepared_run
      canonical.mem a b c B s d n sigma hind ha hb hc hn hsB hdB
        hsep hsrc hdst hword
  have hlen : (tau.arrs canonical.mem).length =
      (sigma.arrs canonical.mem).length := (run_frame hr).2.2.1 _
  have hscratch : tau.arrs canonical.scratch =
      sigma.arrs canonical.scratch := harr _ (by decide)
  have he : tau.vars canonical.e = sigma.vars canonical.e :=
    hvars _ (by decide)
  have hp : tau.vars canonical.p = sigma.vars canonical.p :=
    hvars _ (by decide)
  have hmod : tau.vars canonical.modBase = sigma.vars canonical.modBase :=
    hvars _ (by decide)
  have hvalid : ValidMemory F B tau := by
    refine {
      degree := he.trans hv.degree
      prime := hp.trans hv.prime
      arithmetic_word := hv.arithmetic_word
      inverse_word := hv.inverse_word
      memory_word := by rw [hlen]; exact hv.memory_word
      scratch_word := by rw [hscratch]; exact hv.scratch_word
      scratch_fit := by rw [hscratch]; exact hv.scratch_fit
      modulus_fit := by rw [hmod,hlen]; exact hv.modulus_fit
      modulus_value := ?_
      coefficients := ?_ }
    · intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      rw [hmod,hout]
      · exact hv.modulus_value i
      · left
        have hi := i.isLt
        omega
    · intro j hj
      by_cases hlo : j < d
      · rw [hout j (Or.inl hlo)]
        exact hv.coefficients j (by rw [←hlen]; exact hj)
      by_cases hhi : d+n <= j
      · rw [hout j (Or.inr hhi)]
        exact hv.coefficients j (by rw [←hlen]; exact hj)
      · let k := j-d
        have hk : k < n := by dsimp [k]; omega
        have hjk : d+k = j := by dsimp [k]; omega
        rw [←hjk,hcopy k hk]
        exact hprime k hk
  exact ⟨tau,hr,hvalid,hcopy,hout,hvars⟩
end Mathproof.Problem18P36LargeFirstLayout20261003
end

-- Module 880/1686: Mathproof.Meta.Problem18P36LargeFirstExecution20261004
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeFirstExecution20261004

open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001
open Problem18P36LargeFirstController20261003
open Problem18P36LargeFirstLayout20261003
open scoped BigOperators

variable {K : Type} [Field K] (F : FieldPresentation K)

structure RuntimeLayout (B a b c n gram base work : Nat) (sigma : Env) : Prop where
  packed : PowerLayout F B n c base work sigma
  n_eq : n = a*b
  a_word : a < B
  b_word : b < B
  c_pos : 0 < c
  c_word : c < B
  gram_word : gram < B
  base_word : base < B
  work_word : work < B
  block_word : blockWords F n < B
  stride_word : 2 * blockWords F n < B
  powers_word : base + c*(2*blockWords F n) < B
  gram_fit : gram + blockWords F n <= (sigma.arrs canonical.mem).length
  gram_before : gram + blockWords F n <= base
  dimA_eq : sigma.vars dimA = a
  dimB_eq : sigma.vars dimB = b
  dimC_eq : sigma.vars dimC = c
  gram_eq : sigma.vars gramBase = gram
  base_eq : sigma.vars poweredGramBase = base
  work_eq : sigma.vars productWork = work

private theorem exN_eval {B a b n : Nat} {sigma : Env}
    (ha : sigma.vars dimA = a) (hb : sigma.vars dimB = b)
    (hn : n = a*b) (haB : a<B) (hbB : b<B) (hnB : n<B) :
    exN.evalB B sigma = some n := by
  subst n
  simp only [exN,exA,exB,Expr.mul,evalB_bin_iff,evalB_var_iff]
  exact ⟨a,b,⟨ha.symm,by simpa [ha] using haB⟩,
    ⟨hb.symm,by simpa [hb] using hbB⟩,rfl,hnB⟩

/-- All runtime arithmetic needed by the initial Gram copy is derived from the
numeric machine layout; no execution premise is hidden in the interface. -/
theorem initial_copy_evals {B a b c n gram base work : Nat} {sigma : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma) :
    (Expr.var gramBase).evalB B sigma = some gram ∧
    (Expr.var poweredGramBase).evalB B sigma = some base ∧
    blockSize.evalB B sigma = some (blockWords F n) := by
  have hblock : blockSize.evalB B sigma = some (blockWords F n) := by
    have hn := exN_eval h.dimA_eq h.dimB_eq h.n_eq
      h.a_word h.b_word h.packed.n_word
    have he : (Expr.var canonical.e).evalB B sigma = some F.e := by
      have hh := evalB_var (B:=B) (x:=canonical.e) (σ:=sigma)
        (by rw [h.packed.valid.degree]; exact h.packed.valid.degree_word)
      simpa [h.packed.valid.degree] using hh
    have hsq : (Expr.mul exN exN).evalB B sigma = some (n*n) := by
      exact evalB_bin hn hn (by simpa only [Bop.apply] using h.packed.square_word)
    have hmul := evalB_bin (op:=Bop.mul) hsq he
      (show (n*n)*F.e < B by
        simpa [blockWords,Nat.mul_comm] using h.block_word)
    simpa [blockSize,blockWords,Nat.mul_comm] using hmul
  refine ⟨?_,?_,hblock⟩
  · simpa [evalB_var_iff,h.gram_eq] using h.gram_word
  · simpa [evalB_var_iff,h.base_eq] using h.base_word

private theorem power_address_eval {B a b c n gram base work k : Nat} {sigma : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hcursor : sigma.vars powerCursor = k) (hkc : k < c) :
    (powerAddress (.var powerCursor)).evalB B sigma =
      some (powerAt F base n k) := by
  have hblock := (initial_copy_evals F h).2.2
  have hkB : k < B := lt_trans hkc h.c_word
  have hcur : (Expr.var powerCursor).evalB B sigma = some k := by
    simpa [evalB_var_iff,hcursor] using hkB
  have htwoB : 2 < B := by
    have hh := h.packed.valid.arithmetic_word
    have hp := F.prime.two_le
    nlinarith
  have htwo : (Expr.lit 2).evalB B sigma = some 2 := evalB_lit htwoB
  have hstride : powerStride.evalB B sigma = some (2*blockWords F n) := by
    unfold powerStride
    exact evalB_bin (op:=Bop.mul) htwo hblock h.stride_word
  have hmul : (Expr.mul (.var powerCursor) powerStride).evalB B sigma =
      some (k*(2*blockWords F n)) := by
    apply evalB_bin (op:=Bop.mul) hcur hstride
    simp only [Bop.apply]
    have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
    have hh := h.powers_word
    omega
  have hbase : (Expr.var poweredGramBase).evalB B sigma = some base := by
    simpa [evalB_var_iff,h.base_eq] using h.base_word
  unfold powerAddress powerAt
  apply evalB_bin (op:=Bop.add) hbase hmul
  simp only [Bop.apply]
  have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
  have hh := h.powers_word
  omega

private theorem power_address_of_eval {B a b c n gram base work k : Nat}
    {sigma : Env} (q : Expr)
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hq : q.evalB B sigma = some k) (hkc : k < c) :
    (powerAddress q).evalB B sigma = some (powerAt F base n k) := by
  have hblock := (initial_copy_evals F h).2.2
  have htwoB : 2 < B := by
    have hh := h.packed.valid.arithmetic_word
    have hp := F.prime.two_le
    nlinarith
  have htwo : (Expr.lit 2).evalB B sigma = some 2 := evalB_lit htwoB
  have hstride : powerStride.evalB B sigma = some (2*blockWords F n) := by
    unfold powerStride
    exact evalB_bin (op:=Bop.mul) htwo hblock h.stride_word
  have hmul : (Expr.mul q powerStride).evalB B sigma =
      some (k*(2*blockWords F n)) := by
    apply evalB_bin (op:=Bop.mul) hq hstride
    simp only [Bop.apply]
    have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
    have hh := h.powers_word
    omega
  have hbase : (Expr.var poweredGramBase).evalB B sigma = some base := by
    simpa [evalB_var_iff,h.base_eq] using h.base_word
  unfold powerAddress powerAt
  apply evalB_bin (op:=Bop.add) hbase hmul
  simp only [Bop.apply]
  have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
  have hh := h.powers_word
  omega
/-- Runtime arithmetic for the copied-Gram destination at loop cursor k. -/
theorem current_copy_evals {B a b c n gram base work k : Nat} {sigma : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hk : 1 <= k) (hkc : k < c)
    (hcursor : sigma.vars powerCursor = k) :
    (Expr.var gramBase).evalB B sigma = some gram ∧
    (gramCopyAddress (.var powerCursor)).evalB B sigma =
      some (gramCopyAt F base n k) ∧
    blockSize.evalB B sigma = some (blockWords F n) := by
  have hinit := initial_copy_evals F h
  have hp := power_address_eval F h hcursor hkc
  refine ⟨hinit.1,?_,hinit.2.2⟩
  have heq : powerAt F base n k - blockWords F n =
      gramCopyAt F base n k := by
    rcases k with _ | k
    · omega
    · let w := blockWords F n
      have hrewrite : (k+1)*(2*w) = w + (2*k+1)*w := by ring
      dsimp [w] at hrewrite
      dsimp [powerAt,gramCopyAt]
      rw [hrewrite]
      have : 2*(k+1)-1 = 2*k+1 := by omega
      rw [this]
      omega
  have hbound : powerAt F base n k - blockWords F n < B := by
    have hpB := h.powers_word
    have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
    dsimp [powerAt]
    omega
  unfold gramCopyAddress
  have hev := evalB_bin (op:=Bop.sub) hp hinit.2.2 hbound
  simpa only [Bop.apply,heq] using hev

/-- The literal seven-assignment product installer executes at every power cursor. -/
theorem install_product_at_run {B a b c n gram base work k : Nat} {sigma : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hk : 1 <= k) (hkc : k < c)
    (hcursor : sigma.vars powerCursor = k) :
    Run B installProduct sigma
      (productInstalled sigma (powerAt F base n (k-1))
        (gramCopyAt F base n k) (powerAt F base n k) n work)
      installCost := by
  have hcur : (Expr.var powerCursor).evalB B sigma = some k := by
    have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=sigma)
      (by rw [hcursor]; exact lt_trans hkc h.c_word)
    simpa [hcursor] using hh
  have hone : (Expr.lit 1).evalB B sigma = some 1 := by
    apply evalB_lit
    have hh := h.packed.valid.arithmetic_word
    have hp := F.prime.two_le
    nlinarith
  have hsub : (Expr.sub (.var powerCursor) (.lit 1)).evalB B sigma =
      some (k-1) := by
    apply evalB_bin (op:=Bop.sub) hcur hone
    simp only [Bop.apply]
    exact lt_trans (Nat.sub_lt (by omega) (by omega)) (lt_trans hkc h.c_word)
  have hleft := power_address_of_eval F _ h hsub (by omega : k-1<c)
  have hnow := current_copy_evals F h hk hkc hcursor
  have hout := power_address_eval F h hcursor hkc
  have hn0 := exN_eval h.dimA_eq h.dimB_eq h.n_eq
    h.a_word h.b_word h.packed.n_word
  have hn1 : exN.evalB B
      (productS3 sigma (powerAt F base n (k-1))
        (gramCopyAt F base n k) (powerAt F base n k)) = some n := by
    simpa [productS3,productS2,productS1,exN,exA,exB,dimA,dimB,Env.setVar,
      canonical] using hn0
  have hn2 : exN.evalB B
      (productS4 sigma (powerAt F base n (k-1))
        (gramCopyAt F base n k) (powerAt F base n k) n) = some n := by
    simpa [productS4,productS3,productS2,productS1,exN,exA,exB,
      Env.setVar,canonical,rows,dimA,dimB] using hn0
  have hn3 : exN.evalB B
      (productS5 sigma (powerAt F base n (k-1))
        (gramCopyAt F base n k) (powerAt F base n k) n) = some n := by
    simpa [productS5,productS4,productS3,productS2,productS1,
      exN,exA,exB,Env.setVar,canonical,rows,columns,dimA,dimB] using hn0
  have hwB : (productS6 sigma (powerAt F base n (k-1))
      (gramCopyAt F base n k) (powerAt F base n k) n).vars productWork < B := by
    simpa [productS6,productS5,productS4,productS3,productS2,productS1,
      Env.setVar,canonical,rows,columns,count,productWork] using
      (show sigma.vars productWork < B by rw [h.work_eq]; exact h.work_word)
  have hw0 := evalB_var (B:=B) (x:=productWork)
    (σ:=productS6 sigma (powerAt F base n (k-1))
      (gramCopyAt F base n k) (powerAt F base n k) n) hwB
  have hwEq : (productS6 sigma (powerAt F base n (k-1))
      (gramCopyAt F base n k) (powerAt F base n k) n).vars productWork = work := by
    simpa [productS6,productS5,productS4,productS3,productS2,productS1,
      Env.setVar,canonical,rows,columns,count,productWork] using h.work_eq
  have hw : (Expr.var productWork).evalB B
      (productS6 sigma (powerAt F base n (k-1))
        (gramCopyAt F base n k) (powerAt F base n k) n) = some work := by
    rw [←hwEq]
    exact hw0
  have hright : (gramCopyAddress (.var powerCursor)).evalB B
      (productS1 sigma (powerAt F base n (k-1))) =
        some (gramCopyAt F base n k) := by
    unfold productS1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    · exact hnow.2.1
    · simp [Problem18ClaudeIMPSlots20261001.NoVar,gramCopyAddress,
        powerAddress,powerStride,blockSize,exN,exA,exB,canonical,
        poweredGramBase,powerCursor,dimA,dimB]
  have hout' : (powerAddress (.var powerCursor)).evalB B
      (productS2 sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)) =
        some (powerAt F base n k) := by
    unfold productS2 productS1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar,
      Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar]
    · exact hout
    all_goals simp [Problem18ClaudeIMPSlots20261001.NoVar,powerAddress,
      powerStride,blockSize,exN,exA,exB,canonical,poweredGramBase,
      powerCursor,dimA,dimB]
  exact installProduct_run hleft hright hout'
    hn1 hn2 hn3 hw
private theorem copyGram_independent :
    Problem18RecursivePreparedCopy20261002.Independent
      (.var gramBase) (.var poweredGramBase) blockSize := by
  intro x hx
  simp only [Problem18RecursivePreparedCopy20261002.work,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [Problem18ClaudeIMPSlots20261001.NoVar,blockSize,exN,exA,exB,
      gramBase,poweredGramBase,Problem18RecursivePreparedCopy20261002.ix,
      Problem18RecursivePreparedCopy20261002.nr,
      Problem18RecursivePreparedCopy20261002.sr,
      Problem18RecursivePreparedCopy20261002.dr,dimA,dimB,canonical]

private theorem copyCurrent_independent :
    Problem18RecursivePreparedCopy20261002.Independent
      (.var gramBase) (gramCopyAddress (.var powerCursor)) blockSize := by
  intro x hx
  simp only [Problem18RecursivePreparedCopy20261002.work,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [Problem18ClaudeIMPSlots20261001.NoVar,gramCopyAddress,powerAddress,
      powerStride,blockSize,exN,exA,exB,gramBase,poweredGramBase,powerCursor,
      Problem18RecursivePreparedCopy20261002.ix,
      Problem18RecursivePreparedCopy20261002.nr,
      Problem18RecursivePreparedCopy20261002.sr,
      Problem18RecursivePreparedCopy20261002.dr,dimA,dimB,canonical]
private theorem runtime_of_product
    {B a b c n gram base work k : Nat} {sigma tau : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hr : Run B Problem18IMPMatrixProductLoop20261001.routine
      (productInstalled sigma (powerAt F base n (k-1))
        (gramCopyAt F base n k) (powerAt F base n k) n work)
      tau (Problem18IMPMatrixProductLoop20261001.cost F.e n n n))
    (hv : ValidMemory F B tau)
    (hregs : ∀ x, x ∉ scalarWrites Problem18IMPMatrixProductLoop20261001.routine →
      tau.vars x =
        (productInstalled sigma (powerAt F base n (k-1))
          (gramCopyAt F base n k) (powerAt F base n k) n work).vars x) :
    RuntimeLayout F B a b c n gram base work tau := by
  have hlen : (tau.arrs canonical.mem).length =
      (sigma.arrs canonical.mem).length := by
    simpa [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1] using (run_frame hr).2.2.1 canonical.mem
  have reg (x : String)
      (hx : x ∉ scalarWrites Problem18IMPMatrixProductLoop20261001.routine)
      (ha : x ≠ canonical.aBase) (hb : x ≠ canonical.bBase)
      (ho : x ≠ canonical.outBase) (hrw : x ≠ rows)
      (hcol : x ≠ columns) (hcnt : x ≠ count) (hwork : x ≠ workBase) :
      tau.vars x = sigma.vars x := by
    rw [hregs x hx]
    simp [productInstalled,productS6,productS5,productS4,productS3,
      productS2,productS1,Env.setVar,ha,hb,ho,hrw,hcol,hcnt,hwork]
  have re (x : String) (hx : x ∉ scalarWrites Problem18IMPMatrixProductLoop20261001.routine)
      (ha : x ≠ canonical.aBase) (hb : x ≠ canonical.bBase)
      (ho : x ≠ canonical.outBase) (hrw : x ≠ rows)
      (hcol : x ≠ columns) (hcnt : x ≠ count) (hwork : x ≠ workBase) :=
    reg x hx ha hb ho hrw hcol hcnt hwork
  refine {
    packed := {
      valid := hv
      n_pos := h.packed.n_pos
      n_word := h.packed.n_word
      square_word := h.packed.square_word
      c_word := h.packed.c_word
      exponent := by rw [re canonical.exp (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.packed.exponent
      modulus_before := by rw [re canonical.modBase (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.packed.modulus_before
      powers_before_work := h.packed.powers_before_work
      work_fit := by rw [hlen]; exact h.packed.work_fit }
    n_eq := h.n_eq
    a_word := h.a_word
    b_word := h.b_word
    c_pos := h.c_pos
    c_word := h.c_word
    gram_word := h.gram_word
    base_word := h.base_word
    work_word := h.work_word
    block_word := h.block_word
    stride_word := h.stride_word
    powers_word := h.powers_word
    gram_fit := by rw [hlen]; exact h.gram_fit
    gram_before := h.gram_before
    dimA_eq := by rw [re dimA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.dimA_eq
    dimB_eq := by rw [re dimB (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.dimB_eq
    dimC_eq := by rw [re dimC (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.dimC_eq
    gram_eq := by rw [re gramBase (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.gram_eq
    base_eq := by rw [re poweredGramBase (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.base_eq
    work_eq := by rw [re productWork (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.work_eq }
private theorem runtime_of_prepared_copy (u v z : Expr)
    {B a b c n gram base work : Nat} {sigma tau : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hv : ValidMemory F B tau)
    (hr : Run B (Problem18RecursivePreparedCopy20261002.program
      canonical.mem canonical.mem u v z)
      sigma tau (u.size+v.size+z.size+16*blockWords F n+9))
    (hvars : ∀ x, x ∉ Problem18RecursivePreparedCopy20261002.work →
      tau.vars x = sigma.vars x) :
    RuntimeLayout F B a b c n gram base work tau := by
  have hlen : (tau.arrs canonical.mem).length =
      (sigma.arrs canonical.mem).length := (run_frame hr).2.2.1 _
  have reg (x : String)
      (hx : x ∉ Problem18RecursivePreparedCopy20261002.work) :
      tau.vars x = sigma.vars x := hvars x hx
  refine {
    packed := {
      valid := hv
      n_pos := h.packed.n_pos
      n_word := h.packed.n_word
      square_word := h.packed.square_word
      c_word := h.packed.c_word
      exponent := by rw [reg canonical.exp (by decide)]; exact h.packed.exponent
      modulus_before := by rw [reg canonical.modBase (by decide)]; exact h.packed.modulus_before
      powers_before_work := h.packed.powers_before_work
      work_fit := by rw [hlen]; exact h.packed.work_fit }
    n_eq := h.n_eq
    a_word := h.a_word
    b_word := h.b_word
    c_pos := h.c_pos
    c_word := h.c_word
    gram_word := h.gram_word
    base_word := h.base_word
    work_word := h.work_word
    block_word := h.block_word
    stride_word := h.stride_word
    powers_word := h.powers_word
    gram_fit := by rw [hlen]; exact h.gram_fit
    gram_before := h.gram_before
    dimA_eq := by rw [reg dimA (by decide)]; exact h.dimA_eq
    dimB_eq := by rw [reg dimB (by decide)]; exact h.dimB_eq
    dimC_eq := by rw [reg dimC (by decide)]; exact h.dimC_eq
    gram_eq := by rw [reg gramBase (by decide)]; exact h.gram_eq
    base_eq := by rw [reg poweredGramBase (by decide)]; exact h.base_eq
    work_eq := by rw [reg productWork (by decide)]; exact h.work_eq }

private theorem runtime_set_cursor
    {B a b c n gram base work v : Nat} {sigma : Env}
    (h : RuntimeLayout F B a b c n gram base work sigma) :
    RuntimeLayout F B a b c n gram base work
      (sigma.setVar powerCursor v) := by
  have hv := Problem18IMPMatrixDot20261001.validMemory_setVar F
    h.packed.valid powerCursor v (by decide) (by decide) (by decide)
  refine {
    packed := {
      valid := hv
      n_pos := h.packed.n_pos
      n_word := h.packed.n_word
      square_word := h.packed.square_word
      c_word := h.packed.c_word
      exponent := by simpa [Env.setVar,canonical,powerCursor] using h.packed.exponent
      modulus_before := by simpa [Env.setVar,canonical,powerCursor] using h.packed.modulus_before
      powers_before_work := h.packed.powers_before_work
      work_fit := by simpa [Env.setVar] using h.packed.work_fit }
    n_eq := h.n_eq
    a_word := h.a_word
    b_word := h.b_word
    c_pos := h.c_pos
    c_word := h.c_word
    gram_word := h.gram_word
    base_word := h.base_word
    work_word := h.work_word
    block_word := h.block_word
    stride_word := h.stride_word
    powers_word := h.powers_word
    gram_fit := by simpa [Env.setVar] using h.gram_fit
    gram_before := h.gram_before
    dimA_eq := by simpa [Env.setVar,dimA,powerCursor] using h.dimA_eq
    dimB_eq := by simpa [Env.setVar,dimB,powerCursor] using h.dimB_eq
    dimC_eq := by simpa [Env.setVar,dimC,powerCursor] using h.dimC_eq
    gram_eq := by simpa [Env.setVar,gramBase,powerCursor] using h.gram_eq
    base_eq := by simpa [Env.setVar,poweredGramBase,powerCursor] using h.base_eq
    work_eq := by simpa [Env.setVar,productWork,powerCursor] using h.work_eq }
/-- Exact executable initialization of the power loop: copy G into the first
power block and install cursor one. -/
theorem power_initial_run {B a b c n gram base work : Nat} {sigma : Env}
    {G : Matrix (Fin n) (Fin n) K}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hG : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G) :
    ∃ rho cost,
      Run B (.seq copyGram (.assign powerCursor (.lit 1))) sigma rho cost ∧
      RuntimeLayout F B a b c n gram base work rho ∧
      PowerInvariant F B n base gram 1 G rho := by
  have he := initial_copy_evals F h
  have hgramB : gram + blockWords F n < B := by
    have hf := h.gram_fit
    have hm := h.packed.valid.memory_word
    omega
  have hbaseFit : base + blockWords F n <=
      (sigma.arrs canonical.mem).length := by
    have hb : blockWords F n <= 2*blockWords F n := by omega
    have hc : 2*blockWords F n <= c*(2*blockWords F n) := by
      have := Nat.mul_le_mul_right (2*blockWords F n) h.c_pos
      simpa using this
    have hp := h.packed.powers_before_work
    have hw := h.packed.work_fit
    omega
  obtain ⟨tau,hcopyRun,hv,hcopy,houtside,hvars⟩ :=
    prepared_copy_valid F (.var gramBase) (.var poweredGramBase) blockSize
      h.packed.valid
      copyGram_independent
      he.1 he.2.1 he.2.2 h.block_word hgramB
      (by have hm := h.packed.valid.memory_word; have hb := hbaseFit; omega) h.gram_before
      h.packed.modulus_before h.gram_fit hbaseFit
  have htau := runtime_of_prepared_copy F (.var gramBase)
    (.var poweredGramBase) blockSize h hv hcopyRun hvars
  have hpow : powerMatrix F n base 0 tau = G := by
    unfold powerMatrix powerAt
    simp only [Nat.zero_mul,Nat.add_zero]
    rw [matrix_of_word_copy F hcopy]
    exact hG
  let rho := tau.setVar powerCursor 1
  have hB1 : 1 < B := by
    have hh := h.packed.valid.arithmetic_word
    have hp := F.prime.two_le
    nlinarith
  have hassign : Run B (.assign powerCursor (.lit 1)) tau rho 2 :=
    Run.assign (evalB_lit hB1)
  have hrho : RuntimeLayout F B a b c n gram base work rho := by
    exact runtime_set_cursor F htau
  have hvalid : ValidMemory F B rho := hrho.packed.valid
  have hgramtau : Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G := by
    rw [matrix_of_word_copy F (src:=gram) (dst:=gram)
      (fun x hx => houtside (gram+x) (Or.inl (by
        have hs := h.gram_before
        omega)))]
    exact hG
  have hgramrho : Problem18IMPMatrixMemory20261001.matrix F rho gram n n = G := by
    change Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G
    exact hgramtau
  have hpowrho : powerMatrix F n base 0 rho = G := by
    change powerMatrix F n base 0 tau = G
    exact hpow
  refine ⟨rho,_,hcopyRun.seq hassign,hrho,?_⟩
  exact invariant_one F hvalid (by simp [rho]) hgramrho hpowrho

def powerCopyCost (F : FieldPresentation K) (n : Nat) : Nat :=
  (Expr.var gramBase).size + (gramCopyAddress (.var powerCursor)).size +
    blockSize.size + 16*blockWords F n + 9

def powerStepCost (F : FieldPresentation K) (n : Nat) : Nat :=
  powerCopyCost F n + installCost +
    Problem18IMPMatrixProductLoop20261001.cost F.e n n n + 4
/-- One literal outer-loop iteration: copy the resident Gram block, install the
square-product ABI, run the certified product, and increment the cursor. -/
theorem power_iteration_run {B a b c n gram base work k : Nat}
    {rho : Env} {G : Matrix (Fin n) (Fin n) K}
    (h : RuntimeLayout F B a b c n gram base work rho)
    (hI : PowerInvariant F B n base gram k G rho)
    (hk : 1 <= k) (hkc : k < c) :
    ∃ ups,
      Run B powerBody rho ups (powerStepCost F n) ∧
      RuntimeLayout F B a b c n gram base work ups ∧
      PowerInvariant F B n base gram (k+1) G ups := by
  let block := blockWords F n
  let dest := gramCopyAt F base n k
  let out := powerAt F base n k
  have he := current_copy_evals F h hk hkc hI.cursor_eq
  have hregions := power_regions_order base block k hk
  have houtB : out < B := by
    have hm := Nat.mul_le_mul_right (2*block) (Nat.le_of_lt hkc)
    have hp := h.powers_word
    dsimp [block] at hm hp
    dsimp [out,powerAt,block]
    omega
  have hdestOut : dest + block <= out := by
    have hh := hregions.2
    dsimp [dest,out,powerAt,gramCopyAt,block]
    dsimp [block] at hh
    convert hh using 1 <;> ring
  have hdestB : dest + block < B := hdestOut.trans_lt houtB
  have hgramB : gram + block < B := by
    have hf := h.gram_fit
    have hm := h.packed.valid.memory_word
    omega
  have houtFit : out <= (rho.arrs canonical.mem).length := by
    have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
    have hp := h.packed.powers_before_work
    have hw := h.packed.work_fit
    dsimp [out,powerAt,block]
    omega
  have hdestFit : dest + block <= (rho.arrs canonical.mem).length :=
    hdestOut.trans houtFit
  have hbaseDest : base <= dest := by
    dsimp [dest,gramCopyAt,block]
    exact Nat.le_add_right _ _
  have hsep : gram + block <= dest := by
    dsimp [block]
    exact h.gram_before.trans hbaseDest
  have hmodsep : rho.vars canonical.modBase + F.e <= dest :=
    h.packed.modulus_before.trans hbaseDest
  obtain ⟨xi,hcopyRun,hvxi,hcopy,houtside,hcopyVars⟩ :=
    prepared_copy_valid F (.var gramBase)
      (gramCopyAddress (.var powerCursor)) blockSize h.packed.valid
      copyCurrent_independent he.1 he.2.1 he.2.2 h.block_word
      hgramB hdestB hsep hmodsep h.gram_fit hdestFit
  have hxi : RuntimeLayout F B a b c n gram base work xi :=
    runtime_of_prepared_copy F (.var gramBase)
      (gramCopyAddress (.var powerCursor)) blockSize h hvxi hcopyRun hcopyVars
  have hcursorXi : xi.vars powerCursor = k := by
    rw [hcopyVars powerCursor (by decide)]
    exact hI.cursor_eq
  have hinstall := install_product_at_run F hxi hk hkc hcursorXi
  obtain ⟨tau,hprodRun,hvtau,hprod,hmem,hprodVars⟩ :=
    packed_product_run F hxi.packed hk hkc
  have htau : RuntimeLayout F B a b c n gram base work tau :=
    runtime_of_product F hxi hprodRun hvtau hprodVars
  have hprevXi : powerMatrix F n base (k-1) xi =
      powerMatrix F n base (k-1) rho := by
    unfold powerMatrix
    apply matrix_of_word_copy F
    intro x hx
    apply houtside
    left
    have hh := hregions.1
    dsimp [dest,block,powerAt,gramCopyAt] at hh ⊢
    omega
  have hcopied : Problem18IMPMatrixMemory20261001.matrix F xi dest n n = G := by
    rw [matrix_of_word_copy F hcopy]
    exact hI.gram_eq
  have hprod' : powerMatrix F n base k tau =
      powerMatrix F n base (k-1) xi *
        Problem18IMPMatrixMemory20261001.matrix F xi dest n n := by
    unfold powerMatrix
    dsimp [dest,out]
    change Problem18IMPMatrixMemory20261001.matrix F tau (powerAt F base n k) n n =
      Problem18IMPMatrixMemory20261001.matrix F xi (powerAt F base n (k-1)) n n *
        Problem18IMPMatrixMemory20261001.matrix F xi (gramCopyAt F base n k) n n
    change _ = _ at hprod
    exact hprod
  have hnew : powerMatrix F n base k tau =
      powerMatrix F n base (k-1) rho * G := by
    rw [hprod',hprevXi,hcopied]
  have holdTau : ∀ j, j < k →
      powerMatrix F n base j tau = powerMatrix F n base j rho := by
    intro j hj
    have hjle : j <= k-1 := by omega
    have hmono := Nat.mul_le_mul_right (2*block) hjle
    dsimp [block] at hmono
    have hjdest : powerAt F base n j + block <= dest := by
      have hh := hregions.1
      dsimp [block] at hregions
      dsimp [dest,powerAt,gramCopyAt,block] at hh ⊢
      omega
    have hjlen : powerAt F base n j + block <=
        (xi.arrs canonical.mem).length := by
      have hf := hdestFit
      have hlen := (run_frame hcopyRun).2.2.1 canonical.mem
      rw [hlen]
      omega
    have htx : powerMatrix F n base j tau = powerMatrix F n base j xi := by
      unfold powerMatrix
      apply matrix_of_word_copy F
      intro x hx
      apply hmem
      · have := hjlen
        omega
      · have := hjdest
        have := hdestOut
        omega
    have hxr : powerMatrix F n base j xi = powerMatrix F n base j rho := by
      unfold powerMatrix
      apply matrix_of_word_copy F
      intro x hx
      apply houtside
      left
      have := hjdest
      omega
    exact htx.trans hxr
  have hgramTau : Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G := by
    have hgxi : Problem18IMPMatrixMemory20261001.matrix F xi gram n n = G := by
      rw [matrix_of_word_copy F (src:=gram) (dst:=gram)
        (fun x hx => houtside (gram+x) (Or.inl (by
          have hs := hsep
          omega)))]
      exact hI.gram_eq
    rw [matrix_of_word_copy F (src:=gram) (dst:=gram)
      (fun x hx => hmem (gram+x) (by
        have hf := h.gram_fit
        have hlen := (run_frame hcopyRun).2.2.1 canonical.mem
        rw [hlen]
        omega) (by
          have hs := h.gram_before
          dsimp [out,powerAt]
          omega))]
    exact hgxi
  have hcursorTau : tau.vars powerCursor = k := by
    rw [hprodVars powerCursor (by decide)]
    change xi.vars powerCursor = k
    exact hcursorXi
  let ups := tau.setVar powerCursor (k+1)
  have hk1B : k+1 < B := lt_of_le_of_lt (Nat.succ_le_of_lt hkc) h.c_word
  have hinc : Run B (.assign powerCursor
      (.add (.var powerCursor) (.lit 1))) tau ups 4 := by
    apply Run.assign
    have hc0 := evalB_var (B:=B) (x:=powerCursor) (σ:=tau)
      (by rw [hcursorTau]; exact lt_trans hkc h.c_word)
    have hc : (Expr.var powerCursor).evalB B tau = some k := by
      simpa [hcursorTau] using hc0
    exact evalB_bin hc (evalB_lit (by omega)) hk1B
  have hups := runtime_set_cursor F (v:=k+1) htau
  have hgramUps : Problem18IMPMatrixMemory20261001.matrix F ups gram n n = G := by
    change Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G
    exact hgramTau
  have holdUps : ∀j, j<k →
      powerMatrix F n base j ups = powerMatrix F n base j rho := by
    intro j hj
    change powerMatrix F n base j tau = powerMatrix F n base j rho
    exact holdTau j hj
  have hnewUps : powerMatrix F n base k ups =
      powerMatrix F n base (k-1) rho * G := by
    change powerMatrix F n base k tau = _
    exact hnew
  have hIups : PowerInvariant F B n base gram (k+1) G ups :=
    invariant_succ F hk hI hups.packed.valid (by simp [ups]) hgramUps
      holdUps hnewUps
  refine ⟨ups,?_,hups,hIups⟩
  apply (hcopyRun.seq (hinstall.seq (hprodRun.seq hinc))).mono
  simp [powerBody,copyCurrentGram,powerStepCost,powerCopyCost]
  omega

/-- Complete execution and semantic refinement of the runtime Gram-power loop. -/
theorem powerProgram_run {B a b c n gram base work : Nat} {sigma : Env}
    {G : Matrix (Fin n) (Fin n) K}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hG : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G) :
    ∃ tau cost,
      Run B powerProgram sigma tau cost ∧
      RuntimeLayout F B a b c n gram base work tau ∧
      PowerInvariant F B n base gram c G tau := by
  obtain ⟨rho,c0,hinit,hR,hI⟩ := power_initial_run F h hG
  let Inv : Env → Prop := fun z =>
    ∃ k, 1 <= k ∧ k <= c ∧ z.vars powerCursor = k ∧
      RuntimeLayout F B a b c n gram base work z ∧
      PowerInvariant F B n base gram k G z
  let V : Env → Nat := fun z => c-z.vars powerCursor
  have hdef : ∀ z, Inv z →
      ∃ v, (Cond.lt (.var powerCursor) exC).evalB B z = some v := by
    intro z hz
    obtain ⟨k,hk,hkc,hcur,hzR,hzI⟩ := hz
    have ec : (Expr.var powerCursor).evalB B z = some k := by
      have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=z)
        (by rw [hcur]; exact lt_of_le_of_lt hkc hzR.c_word)
      simpa [hcur] using hh
    have eC : exC.evalB B z = some c := by
      simpa [exC,evalB_var_iff,hzR.dimC_eq] using hzR.c_word
    exact ⟨decide (k<c),evalB_condLt ec eC⟩
  have hstep : ∀ z, Inv z →
      (Cond.lt (.var powerCursor) exC).evalB B z = some true →
      ∃ w, Run B powerBody z w (powerStepCost F n) ∧ Inv w ∧ V w < V z := by
    intro z hz hcond
    obtain ⟨k,hk,hkc,hcur,hzR,hzI⟩ := hz
    have ec : (Expr.var powerCursor).evalB B z = some k := by
      have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=z)
        (by rw [hcur]; exact lt_of_le_of_lt hkc hzR.c_word)
      simpa [hcur] using hh
    have eC : exC.evalB B z = some c := by
      simpa [exC,evalB_var_iff,hzR.dimC_eq] using hzR.c_word
    have ht := evalB_condLt ec eC
    rw [hcond] at ht
    have hlt : k<c := by simpa using ht.symm
    obtain ⟨w,hrw,hwR,hwI⟩ := power_iteration_run F hzR hzI hk hlt
    refine ⟨w,hrw,?_,?_⟩
    · exact ⟨k+1,by omega,by omega,hwI.cursor_eq,hwR,hwI⟩
    · dsimp [V]
      rw [hwI.cursor_eq,hcur]
      omega
  have hInvRho : Inv rho := ⟨1,by omega,h.c_pos,hI.cursor_eq,hR,hI⟩
  obtain ⟨tau,hloop,hTau,hfalse⟩ :=
    Run.while_count Inv V (powerStepCost F n) hdef hstep hInvRho
  obtain ⟨k,hk,hkc,hcur,hTR,hTI⟩ := hTau
  have ec : (Expr.var powerCursor).evalB B tau = some k := by
    have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=tau)
      (by rw [hcur]; exact lt_of_le_of_lt hkc hTR.c_word)
    simpa [hcur] using hh
  have eC : exC.evalB B tau = some c := by
    simpa [exC,evalB_var_iff,hTR.dimC_eq] using hTR.c_word
  have ht := evalB_condLt ec eC
  rw [hfalse] at ht
  have hkcEq : k=c := by
    have hnlt : ¬k<c := by simpa using ht.symm
    omega
  have hTIc : PowerInvariant F B n base gram c G tau := by
    rw [←hkcEq]
    exact hTI
  let loopCost :=
    (1 + (Cond.lt (.var powerCursor) exC).size + powerStepCost F n) * V rho +
      1 + (Cond.lt (.var powerCursor) exC).size
  refine ⟨tau,c0+loopCost,?_,hTR,hTIc⟩
  dsimp [loopCost]
  simpa [powerProgram] using
    Problem18IMPMatrixProductStep20261001.run_seq_assoc (hinit.seq hloop)
/-! ## Explicit-cost versions (added 2026-10-04 by LARGE; statements above unchanged) -/

/-- Exact cost of the initial Gram copy and cursor installation. -/
def powerInitialCost (n : Nat) : Nat :=
  ((Expr.var gramBase).size + (Expr.var poweredGramBase).size + blockSize.size +
    16*blockWords F n + 9) + 2

/-- Exact cost of the complete runtime Gram-power program. -/
def powerProgramCost (n c : Nat) : Nat :=
  powerInitialCost F n +
    ((1 + (Cond.lt (.var powerCursor) exC).size + powerStepCost F n) * (c-1) +
      1 + (Cond.lt (.var powerCursor) exC).size)

/-! ## Native-memory frame of the literal power program (added by LARGE) -/

/-- Native words outside the power blocks and the product work cells are unchanged. -/
def NativeFrame (n c base work : Nat) (sigma tau : Env) : Prop :=
  ∀ j < (sigma.arrs canonical.mem).length,
    (j < base ∨ base + c*(2*blockWords F n) ≤ j) →
    (j < work ∨ work + 3*F.e ≤ j) →
    (tau.arrs canonical.mem).getD j 0 = (sigma.arrs canonical.mem).getD j 0

theorem nativeFrame_trans {n c base work : Nat} {sigma tau ups : Env}
    (h1 : NativeFrame F n c base work sigma tau)
    (h2 : NativeFrame F n c base work tau ups)
    (hlen : (tau.arrs canonical.mem).length = (sigma.arrs canonical.mem).length) :
    NativeFrame F n c base work sigma ups := by
  intro j hj hp hw
  rw [h2 j (by rw [hlen]; exact hj) hp hw]
  exact h1 j hj hp hw

/-- Exact native-memory frame of one packed power product. -/
theorem packed_product_frame {B n c base work k t : Nat} {sigma tau : Env}
    (h : PowerLayout F B n c base work sigma) (hk : 1 <= k) (hkc : k < c)
    (hr : Run B Problem18IMPMatrixProductLoop20261001.routine
      (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
        (powerAt F base n k) n work) tau t)
    (j : Nat) (hj : j < (sigma.arrs canonical.mem).length)
    (hout : j < powerAt F base n k ∨ powerAt F base n k + F.e*(n*n) ≤ j)
    (hwork : j < work ∨ work + 3*F.e ≤ j) :
    (tau.arrs canonical.mem).getD j 0 = (sigma.arrs canonical.mem).getD j 0 := by
  have P := packed_at F h hk hkc
  have he := F.degree_pos
  have hm := P.valid.memory_word
  have ha := P.matrix_before
  have hb := P.vector_before
  have ho := P.output_before
  have hw := P.work_fit
  have hA : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars canonical.aBase < B := by nlinarith
  have hB : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars canonical.bBase < B := by nlinarith
  have hO : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars canonical.outBase < B := by nlinarith
  have hW : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars Problem18IMPMatrixProductLoop20261001.workBase
      + 2*F.e < B := by nlinarith
  have hrows : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars Problem18IMPMatrixProductLoop20261001.rows < B := by
    rw [P.rows_eq]; exact P.n_word
  have hcols : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars Problem18IMPMatrixProductLoop20261001.columns < B := by
    rw [P.cols_eq]; exact P.n_word
  have htotal : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars Problem18IMPMatrixProductLoop20261001.rows *
      (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars Problem18IMPMatrixProductLoop20261001.columns < B := by
    rw [P.rows_eq, P.cols_eq]; exact P.square_word
  have hmem0 : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).arrs canonical.mem = sigma.arrs canonical.mem := by
    simp [productInstalled,productS6,productS5,productS4,productS3,productS2,productS1,
      Env.setVar]
  have hout0 : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars canonical.outBase = powerAt F base n k := by
    simp [productInstalled,productS6,productS5,productS4,productS3,productS2,productS1,
      canonical,Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,count,
      Problem18IMPMatrixProductLoop20261001.workBase]
  have hwork0 : (productInstalled sigma (powerAt F base n (k-1)) (gramCopyAt F base n k)
      (powerAt F base n k) n work).vars Problem18IMPMatrixProductLoop20261001.workBase
      = work := by
    simp [productInstalled,productS6,productS5,productS4,productS3,productS2,productS1,
      canonical,Problem18IMPMatrixProductLoop20261001.rows,
      Problem18IMPMatrixProductLoop20261001.columns,count,
      Problem18IMPMatrixProductLoop20261001.workBase]
  have hfr := Problem18IMPMatrixProductFrame20261001.routine_memory_frame F P.valid.degree
    hA hB hO hW hrows hcols htotal
    (Problem18IMPAlgebraProductLayout20261001.packed_loopInput F P) hr j
    (by rw [hmem0]; exact hj)
    (by rw [hout0, P.rows_eq, P.cols_eq]; exact hout)
    (by rw [hwork0]; exact hwork)
  rw [hfr, hmem0]

theorem power_initial_run_frame {B a b c n gram base work : Nat} {sigma : Env}
    {G : Matrix (Fin n) (Fin n) K}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hG : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G) :
    ∃ rho,
      Run B (.seq copyGram (.assign powerCursor (.lit 1))) sigma rho
        (powerInitialCost F n) ∧
      RuntimeLayout F B a b c n gram base work rho ∧
      PowerInvariant F B n base gram 1 G rho ∧
      NativeFrame F n c base work sigma rho ∧
      (rho.arrs canonical.mem).length = (sigma.arrs canonical.mem).length := by
  have he := initial_copy_evals F h
  have hgramB : gram + blockWords F n < B := by
    have hf := h.gram_fit
    have hm := h.packed.valid.memory_word
    omega
  have hbaseFit : base + blockWords F n <=
      (sigma.arrs canonical.mem).length := by
    have hb : blockWords F n <= 2*blockWords F n := by omega
    have hc : 2*blockWords F n <= c*(2*blockWords F n) := by
      have := Nat.mul_le_mul_right (2*blockWords F n) h.c_pos
      simpa using this
    have hp := h.packed.powers_before_work
    have hw := h.packed.work_fit
    omega
  obtain ⟨tau,hcopyRun,hv,hcopy,houtside,hvars⟩ :=
    prepared_copy_valid F (.var gramBase) (.var poweredGramBase) blockSize
      h.packed.valid
      copyGram_independent
      he.1 he.2.1 he.2.2 h.block_word hgramB
      (by have hm := h.packed.valid.memory_word; have hb := hbaseFit; omega) h.gram_before
      h.packed.modulus_before h.gram_fit hbaseFit
  have htau := runtime_of_prepared_copy F (.var gramBase)
    (.var poweredGramBase) blockSize h hv hcopyRun hvars
  have hpow : powerMatrix F n base 0 tau = G := by
    unfold powerMatrix powerAt
    simp only [Nat.zero_mul,Nat.add_zero]
    rw [matrix_of_word_copy F hcopy]
    exact hG
  let rho := tau.setVar powerCursor 1
  have hB1 : 1 < B := by
    have hh := h.packed.valid.arithmetic_word
    have hp := F.prime.two_le
    nlinarith
  have hassign : Run B (.assign powerCursor (.lit 1)) tau rho 2 :=
    Run.assign (evalB_lit hB1)
  have hrho : RuntimeLayout F B a b c n gram base work rho := by
    exact runtime_set_cursor F htau
  have hvalid : ValidMemory F B rho := hrho.packed.valid
  have hgramtau : Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G := by
    rw [matrix_of_word_copy F (src:=gram) (dst:=gram)
      (fun x hx => houtside (gram+x) (Or.inl (by
        have hs := h.gram_before
        omega)))]
    exact hG
  have hgramrho : Problem18IMPMatrixMemory20261001.matrix F rho gram n n = G := by
    change Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G
    exact hgramtau
  have hpowrho : powerMatrix F n base 0 rho = G := by
    change powerMatrix F n base 0 tau = G
    exact hpow
  refine ⟨rho,?_,hrho,?_,?_,?_⟩
  · exact (hcopyRun.seq hassign).mono (by unfold powerInitialCost; omega)
  · exact invariant_one F hvalid (by simp [rho]) hgramrho hpowrho
  · intro j _ hp _
    change (tau.arrs canonical.mem).getD j 0 = _
    apply houtside
    rcases hp with hp | hp
    · exact Or.inl hp
    · right
      have hc1 : 1*(2*blockWords F n) ≤ c*(2*blockWords F n) :=
        Nat.mul_le_mul_right _ h.c_pos
      omega
  · exact (run_frame hcopyRun).2.2.1 canonical.mem

theorem power_iteration_run_frame {B a b c n gram base work k : Nat}
    {rho : Env} {G : Matrix (Fin n) (Fin n) K}
    (h : RuntimeLayout F B a b c n gram base work rho)
    (hI : PowerInvariant F B n base gram k G rho)
    (hk : 1 <= k) (hkc : k < c) :
    ∃ ups,
      Run B powerBody rho ups (powerStepCost F n) ∧
      RuntimeLayout F B a b c n gram base work ups ∧
      PowerInvariant F B n base gram (k+1) G ups ∧
      NativeFrame F n c base work rho ups ∧
      (ups.arrs canonical.mem).length = (rho.arrs canonical.mem).length := by
  let block := blockWords F n
  let dest := gramCopyAt F base n k
  let out := powerAt F base n k
  have he := current_copy_evals F h hk hkc hI.cursor_eq
  have hregions := power_regions_order base block k hk
  have houtB : out < B := by
    have hm := Nat.mul_le_mul_right (2*block) (Nat.le_of_lt hkc)
    have hp := h.powers_word
    dsimp [block] at hm hp
    dsimp [out,powerAt,block]
    omega
  have hdestOut : dest + block <= out := by
    have hh := hregions.2
    dsimp [dest,out,powerAt,gramCopyAt,block]
    dsimp [block] at hh
    convert hh using 1 <;> ring
  have hdestB : dest + block < B := hdestOut.trans_lt houtB
  have hgramB : gram + block < B := by
    have hf := h.gram_fit
    have hm := h.packed.valid.memory_word
    omega
  have houtFit : out <= (rho.arrs canonical.mem).length := by
    have hmono := Nat.mul_le_mul_right (2*blockWords F n) (Nat.le_of_lt hkc)
    have hp := h.packed.powers_before_work
    have hw := h.packed.work_fit
    dsimp [out,powerAt,block]
    omega
  have hdestFit : dest + block <= (rho.arrs canonical.mem).length :=
    hdestOut.trans houtFit
  have hbaseDest : base <= dest := by
    dsimp [dest,gramCopyAt,block]
    exact Nat.le_add_right _ _
  have hsep : gram + block <= dest := by
    dsimp [block]
    exact h.gram_before.trans hbaseDest
  have hmodsep : rho.vars canonical.modBase + F.e <= dest :=
    h.packed.modulus_before.trans hbaseDest
  obtain ⟨xi,hcopyRun,hvxi,hcopy,houtside,hcopyVars⟩ :=
    prepared_copy_valid F (.var gramBase)
      (gramCopyAddress (.var powerCursor)) blockSize h.packed.valid
      copyCurrent_independent he.1 he.2.1 he.2.2 h.block_word
      hgramB hdestB hsep hmodsep h.gram_fit hdestFit
  have hxi : RuntimeLayout F B a b c n gram base work xi :=
    runtime_of_prepared_copy F (.var gramBase)
      (gramCopyAddress (.var powerCursor)) blockSize h hvxi hcopyRun hcopyVars
  have hcursorXi : xi.vars powerCursor = k := by
    rw [hcopyVars powerCursor (by decide)]
    exact hI.cursor_eq
  have hinstall := install_product_at_run F hxi hk hkc hcursorXi
  obtain ⟨tau,hprodRun,hvtau,hprod,hmem,hprodVars⟩ :=
    packed_product_run F hxi.packed hk hkc
  have htau : RuntimeLayout F B a b c n gram base work tau :=
    runtime_of_product F hxi hprodRun hvtau hprodVars
  have hprevXi : powerMatrix F n base (k-1) xi =
      powerMatrix F n base (k-1) rho := by
    unfold powerMatrix
    apply matrix_of_word_copy F
    intro x hx
    apply houtside
    left
    have hh := hregions.1
    dsimp [dest,block,powerAt,gramCopyAt] at hh ⊢
    omega
  have hcopied : Problem18IMPMatrixMemory20261001.matrix F xi dest n n = G := by
    rw [matrix_of_word_copy F hcopy]
    exact hI.gram_eq
  have hprod' : powerMatrix F n base k tau =
      powerMatrix F n base (k-1) xi *
        Problem18IMPMatrixMemory20261001.matrix F xi dest n n := by
    unfold powerMatrix
    dsimp [dest,out]
    change Problem18IMPMatrixMemory20261001.matrix F tau (powerAt F base n k) n n =
      Problem18IMPMatrixMemory20261001.matrix F xi (powerAt F base n (k-1)) n n *
        Problem18IMPMatrixMemory20261001.matrix F xi (gramCopyAt F base n k) n n
    change _ = _ at hprod
    exact hprod
  have hnew : powerMatrix F n base k tau =
      powerMatrix F n base (k-1) rho * G := by
    rw [hprod',hprevXi,hcopied]
  have holdTau : ∀ j, j < k →
      powerMatrix F n base j tau = powerMatrix F n base j rho := by
    intro j hj
    have hjle : j <= k-1 := by omega
    have hmono := Nat.mul_le_mul_right (2*block) hjle
    dsimp [block] at hmono
    have hjdest : powerAt F base n j + block <= dest := by
      have hh := hregions.1
      dsimp [block] at hregions
      dsimp [dest,powerAt,gramCopyAt,block] at hh ⊢
      omega
    have hjlen : powerAt F base n j + block <=
        (xi.arrs canonical.mem).length := by
      have hf := hdestFit
      have hlen := (run_frame hcopyRun).2.2.1 canonical.mem
      rw [hlen]
      omega
    have htx : powerMatrix F n base j tau = powerMatrix F n base j xi := by
      unfold powerMatrix
      apply matrix_of_word_copy F
      intro x hx
      apply hmem
      · have := hjlen
        omega
      · have := hjdest
        have := hdestOut
        omega
    have hxr : powerMatrix F n base j xi = powerMatrix F n base j rho := by
      unfold powerMatrix
      apply matrix_of_word_copy F
      intro x hx
      apply houtside
      left
      have := hjdest
      omega
    exact htx.trans hxr
  have hgramTau : Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G := by
    have hgxi : Problem18IMPMatrixMemory20261001.matrix F xi gram n n = G := by
      rw [matrix_of_word_copy F (src:=gram) (dst:=gram)
        (fun x hx => houtside (gram+x) (Or.inl (by
          have hs := hsep
          omega)))]
      exact hI.gram_eq
    rw [matrix_of_word_copy F (src:=gram) (dst:=gram)
      (fun x hx => hmem (gram+x) (by
        have hf := h.gram_fit
        have hlen := (run_frame hcopyRun).2.2.1 canonical.mem
        rw [hlen]
        omega) (by
          have hs := h.gram_before
          dsimp [out,powerAt]
          omega))]
    exact hgxi
  have hcursorTau : tau.vars powerCursor = k := by
    rw [hprodVars powerCursor (by decide)]
    change xi.vars powerCursor = k
    exact hcursorXi
  let ups := tau.setVar powerCursor (k+1)
  have hk1B : k+1 < B := lt_of_le_of_lt (Nat.succ_le_of_lt hkc) h.c_word
  have hinc : Run B (.assign powerCursor
      (.add (.var powerCursor) (.lit 1))) tau ups 4 := by
    apply Run.assign
    have hc0 := evalB_var (B:=B) (x:=powerCursor) (σ:=tau)
      (by rw [hcursorTau]; exact lt_trans hkc h.c_word)
    have hc : (Expr.var powerCursor).evalB B tau = some k := by
      simpa [hcursorTau] using hc0
    exact evalB_bin hc (evalB_lit (by omega)) hk1B
  have hups := runtime_set_cursor F (v:=k+1) htau
  have hgramUps : Problem18IMPMatrixMemory20261001.matrix F ups gram n n = G := by
    change Problem18IMPMatrixMemory20261001.matrix F tau gram n n = G
    exact hgramTau
  have holdUps : ∀j, j<k →
      powerMatrix F n base j ups = powerMatrix F n base j rho := by
    intro j hj
    change powerMatrix F n base j tau = powerMatrix F n base j rho
    exact holdTau j hj
  have hnewUps : powerMatrix F n base k ups =
      powerMatrix F n base (k-1) rho * G := by
    change powerMatrix F n base k tau = _
    exact hnew
  have hIups : PowerInvariant F B n base gram (k+1) G ups :=
    invariant_succ F hk hI hups.packed.valid (by simp [ups]) hgramUps
      holdUps hnewUps
  have hlenXi : (xi.arrs canonical.mem).length = (rho.arrs canonical.mem).length :=
    (run_frame hcopyRun).2.2.1 canonical.mem
  have hlenTau : (tau.arrs canonical.mem).length = (xi.arrs canonical.mem).length := by
    have := (run_frame hprodRun).2.2.1 canonical.mem
    rw [this]
    simp [productInstalled,productS6,productS5,productS4,productS3,productS2,productS1,
      Env.setVar]
  have hkc1 : (k+1)*(2*blockWords F n) ≤ c*(2*blockWords F n) :=
    Nat.mul_le_mul_right _ hkc
  have hksplit : (k+1)*(2*blockWords F n) = k*(2*blockWords F n) + 2*blockWords F n := by
    ring
  have hdo : gramCopyAt F base n k + blockWords F n ≤ powerAt F base n k := hdestOut
  have hbd : base ≤ gramCopyAt F base n k := hbaseDest
  have hframeUps : NativeFrame F n c base work rho ups := by
    intro j hj hp hw
    change (tau.arrs canonical.mem).getD j 0 = _
    have hout' : j < powerAt F base n k ∨ powerAt F base n k + F.e*(n*n) ≤ j := by
      rcases hp with hp | hp
      · left
        omega
      · right
        have hbw : F.e*(n*n) = blockWords F n := rfl
        rw [hbw]
        unfold powerAt
        omega
    rw [packed_product_frame F hxi.packed hk hkc hprodRun j (by rw [hlenXi]; exact hj)
      hout' hw]
    apply houtside
    rcases hp with hp | hp
    · left
      omega
    · right
      have hdo' := hdo
      unfold powerAt at hdo'
      omega
  refine ⟨ups,?_,hups,hIups,hframeUps,?_⟩
  · apply (hcopyRun.seq (hinstall.seq (hprodRun.seq hinc))).mono
    simp [powerBody,copyCurrentGram,powerStepCost,powerCopyCost]
    omega
  · change (tau.arrs canonical.mem).length = _
    rw [hlenTau, hlenXi]

theorem powerProgram_run_frame {B a b c n gram base work : Nat} {sigma : Env}
    {G : Matrix (Fin n) (Fin n) K}
    (h : RuntimeLayout F B a b c n gram base work sigma)
    (hG : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G) :
    ∃ tau,
      Run B powerProgram sigma tau (powerProgramCost F n c) ∧
      RuntimeLayout F B a b c n gram base work tau ∧
      PowerInvariant F B n base gram c G tau ∧
      NativeFrame F n c base work sigma tau := by
  obtain ⟨rho,hinit,hR,hI,hF0,hL0⟩ := power_initial_run_frame F h hG
  let Inv : Env → Prop := fun z =>
    ∃ k, 1 <= k ∧ k <= c ∧ z.vars powerCursor = k ∧
      RuntimeLayout F B a b c n gram base work z ∧
      PowerInvariant F B n base gram k G z ∧
      NativeFrame F n c base work sigma z ∧
      (z.arrs canonical.mem).length = (sigma.arrs canonical.mem).length
  let V : Env → Nat := fun z => c-z.vars powerCursor
  have hdef : ∀ z, Inv z →
      ∃ v, (Cond.lt (.var powerCursor) exC).evalB B z = some v := by
    intro z hz
    obtain ⟨k,hk,hkc,hcur,hzR,hzI,-,-⟩ := hz
    have ec : (Expr.var powerCursor).evalB B z = some k := by
      have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=z)
        (by rw [hcur]; exact lt_of_le_of_lt hkc hzR.c_word)
      simpa [hcur] using hh
    have eC : exC.evalB B z = some c := by
      simpa [exC,evalB_var_iff,hzR.dimC_eq] using hzR.c_word
    exact ⟨decide (k<c),evalB_condLt ec eC⟩
  have hstep : ∀ z, Inv z →
      (Cond.lt (.var powerCursor) exC).evalB B z = some true →
      ∃ w, Run B powerBody z w (powerStepCost F n) ∧ Inv w ∧ V w < V z := by
    intro z hz hcond
    obtain ⟨k,hk,hkc,hcur,hzR,hzI,hzF,hzL⟩ := hz
    have ec : (Expr.var powerCursor).evalB B z = some k := by
      have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=z)
        (by rw [hcur]; exact lt_of_le_of_lt hkc hzR.c_word)
      simpa [hcur] using hh
    have eC : exC.evalB B z = some c := by
      simpa [exC,evalB_var_iff,hzR.dimC_eq] using hzR.c_word
    have ht := evalB_condLt ec eC
    rw [hcond] at ht
    have hlt : k<c := by simpa using ht.symm
    obtain ⟨w,hrw,hwR,hwI,hwF,hwL⟩ := power_iteration_run_frame F hzR hzI hk hlt
    refine ⟨w,hrw,?_,?_⟩
    · exact ⟨k+1,by omega,by omega,hwI.cursor_eq,hwR,hwI,
        nativeFrame_trans F hzF hwF hzL, hwL.trans hzL⟩
    · dsimp [V]
      rw [hwI.cursor_eq,hcur]
      omega
  have hInvRho : Inv rho := ⟨1,by omega,h.c_pos,hI.cursor_eq,hR,hI,hF0,hL0⟩
  obtain ⟨tau,hloop,hTau,hfalse⟩ :=
    Run.while_count Inv V (powerStepCost F n) hdef hstep hInvRho
  obtain ⟨k,hk,hkc,hcur,hTR,hTI,hTF,-⟩ := hTau
  have ec : (Expr.var powerCursor).evalB B tau = some k := by
    have hh := evalB_var (B:=B) (x:=powerCursor) (σ:=tau)
      (by rw [hcur]; exact lt_of_le_of_lt hkc hTR.c_word)
    simpa [hcur] using hh
  have eC : exC.evalB B tau = some c := by
    simpa [exC,evalB_var_iff,hTR.dimC_eq] using hTR.c_word
  have ht := evalB_condLt ec eC
  rw [hfalse] at ht
  have hkcEq : k=c := by
    have hnlt : ¬k<c := by simpa using ht.symm
    omega
  have hTIc : PowerInvariant F B n base gram c G tau := by
    rw [←hkcEq]
    exact hTI
  have hV : V rho = c-1 := by
    dsimp [V]
    rw [hI.cursor_eq]
  refine ⟨tau,?_,hTR,hTIc,hTF⟩
  have hall := Problem18IMPMatrixProductStep20261001.run_seq_assoc (hinit.seq hloop)
  rw [hV] at hall
  simpa [powerProgram,powerProgramCost] using hall

end Mathproof.Problem18P36LargeFirstExecution20261004
end

-- Module 881/1686: Mathproof.Meta.Problem18P36LargeFirstFullExecution20261004
section
/-!
# P36 raw-first trace runtime closure

Execution and refinement for the fixed runtime trace controller.  The
controller writes the raw-second family in the contiguous P33 order
`(l,m,i,j)`; it does not reinterpret the row-major full Gram buffer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeFirstFullExecution20261004

open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldCalls20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixFieldCall20261001
open Problem18IMPMatrixDot20261001
open Problem18LargeRootPredicate20261001
open Problem18P36LargeFirstController20261003
open Problem18P36LargeFirstLayout20261003
open Problem18P36LargeFirstExecution20261004
open scoped BigOperators

variable {K : Type} [Field K] (F : FieldPresentation K)

/-! ## Literal installer trace -/

def s1 (sigma : Env) (c : Nat) : Env := sigma.setVar count c
def s2 (sigma : Env) (c left : Nat) : Env := (s1 sigma c).setVar baseA left
def s3 (sigma : Env) (c left right : Nat) : Env :=
  (s2 sigma c left).setVar baseB right
def s4 (sigma : Env) (c left right stride : Nat) : Env :=
  (s3 sigma c left right).setVar strideA stride
def s5 (sigma : Env) (c left right stride : Nat) : Env :=
  (s4 sigma c left right stride).setVar strideB 0
def s6 (sigma : Env) (c left right stride scratch : Nat) : Env :=
  (s5 sigma c left right stride).setVar acc scratch
def s7 (sigma : Env) (c left right stride scratch prodAddr : Nat) : Env :=
  (s6 sigma c left right stride scratch).setVar prod prodAddr
def installed (sigma : Env) (c left right stride scratch prodAddr nextAddr : Nat) : Env :=
  (s7 sigma c left right stride scratch prodAddr).setVar next nextAddr

@[simp] theorem installed_count (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars count = c := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_baseA (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars baseA = left := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_baseB (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars baseB = right := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_strideA (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars strideA = stride := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_strideB (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars strideB = 0 := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_acc (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars acc = scratch := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_prod (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars prod = prodAddr := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]

@[simp] theorem installed_next (sigma : Env)
    (c left right stride scratch prodAddr nextAddr : Nat) :
    (installed sigma c left right stride scratch prodAddr nextAddr).vars next = nextAddr := by
  simp [installed,s7,s6,s5,s4,s3,s2,s1,Env.setVar,
    count,baseA,baseB,strideA,strideB,acc,prod,next]
/-- Concrete expression evaluations for the eight assignments in `installDot`.
This is an arithmetic ABI, not an execution premise. -/
structure Installable (B : Nat) (sigma : Env)
    (c left right stride scratch prodAddr nextAddr output : Nat) : Prop where
  count_eval : exA.evalB B sigma = some c
  left_eval : traceBase.evalB B (s1 sigma c) = some left
  right_eval : (Expr.var oneBase).evalB B
    (s2 sigma c left) = some right
  strideA_eval : traceStride.evalB B (s3 sigma c left right) = some stride
  strideB_eval : (Expr.lit 0).evalB B (s4 sigma c left right stride) = some 0
  acc_eval : (Expr.var scratchBase).evalB B
    (s5 sigma c left right stride) = some scratch
  prod_eval : (Expr.add (.var scratchBase) (.var canonical.e)).evalB B
    (s6 sigma c left right stride scratch) = some prodAddr
  next_eval : (Expr.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e))).evalB B
    (s7 sigma c left right stride scratch prodAddr) = some nextAddr
  output_eval : outputEntry.evalB B
    (installed sigma c left right stride scratch prodAddr nextAddr) = some output

/-- Exact cost of the eight scalar assignments. -/
def installCost : Nat :=
  (1 + exA.size) +
  ((1 + traceBase.size) +
  ((1 + (Expr.var oneBase).size) +
  ((1 + traceStride.size) +
  (2 +
  ((1 + (Expr.var scratchBase).size) +
  ((1 + (Expr.add (.var scratchBase) (.var canonical.e)).size) +
   (1 + (Expr.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e))).size)))))))

/-- The literal installer reaches the exact state named by `installed`. -/
theorem installDot_run {B c left right stride scratch prodAddr nextAddr output : Nat}
    {sigma : Env}
    (h : Installable B sigma c left right stride scratch prodAddr nextAddr output) :
    Run B installDot sigma
      (installed sigma c left right stride scratch prodAddr nextAddr) installCost := by
  have h1 : Run B (.assign count exA) sigma (s1 sigma c) (1+exA.size) :=
    Run.assign h.count_eval
  have h2 : Run B (.assign baseA traceBase)
      (s1 sigma c) (s2 sigma c left)
      (1+traceBase.size) :=
    Run.assign h.left_eval
  have h3 : Run B (.assign baseB (Expr.var oneBase))
      (s2 sigma c left) (s3 sigma c left right)
      (1+(Expr.var oneBase).size) :=
    Run.assign h.right_eval
  have h4 : Run B (.assign strideA traceStride)
      (s3 sigma c left right) (s4 sigma c left right stride)
      (1+traceStride.size) := Run.assign h.strideA_eval
  have h5 : Run B (.assign strideB (.lit 0))
      (s4 sigma c left right stride) (s5 sigma c left right stride)
      2 := Run.assign h.strideB_eval
  have h6 : Run B (.assign acc (.var scratchBase))
      (s5 sigma c left right stride) (s6 sigma c left right stride scratch)
      (1+(Expr.var scratchBase).size) := Run.assign h.acc_eval
  have h7 : Run B (.assign prod (.add (.var scratchBase) (.var canonical.e)))
      (s6 sigma c left right stride scratch)
      (s7 sigma c left right stride scratch prodAddr)
      (1+(Expr.add (.var scratchBase) (.var canonical.e)).size) :=
    Run.assign h.prod_eval
  have h8 : Run B (.assign next (.add (.var scratchBase)
      (.mul (.lit 2) (.var canonical.e))))
      (s7 sigma c left right stride scratch prodAddr)
      (installed sigma c left right stride scratch prodAddr nextAddr)
      (1+(Expr.add (.var scratchBase)
        (.mul (.lit 2) (.var canonical.e))).size) :=
    Run.assign h.next_eval
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))).mono
    (by rfl)

/-! ## One exact family entry -/

/-- Allocation and separation contract for one installed direct dot and its
contiguous family write. -/
structure EntryInput (B : Nat) (sigma : Env)
    (c left right stride scratch prodAddr nextAddr output : Nat) : Prop where
  installable : Installable B sigma c left right stride scratch prodAddr nextAddr output
  dot : Problem18IMPMatrixDot20261001.Input F B
    (installed sigma c left right stride scratch prodAddr nextAddr)
  output_fit : Fits F (installed sigma c left right stride scratch prodAddr nextAddr) output
  output_work : ∀ x ∈ [acc,prod,next],
    Disjoint F output
      ((installed sigma c left right stride scratch prodAddr nextAddr).vars x)
  output_modulus : Disjoint F output
    ((installed sigma c left right stride scratch prodAddr nextAddr).vars canonical.modBase)

/-- Cost of one installed dot and the terminal field copy. -/
def entryCost (c : Nat) : Nat :=
  installCost +
    ((38+10000*(F.e+1)^2+2000*(F.e+1))*c+1000*(F.e+1)+12) +
    (3 + (Expr.var acc).size + (Expr.var acc).size + outputEntry.size +
      (Primitive.point .copy).cost F 0)

/-- One direct entry computes the installed strided dot, copies it to its
contiguous family cell, and preserves every memory word outside the output and
three work slices. -/
theorem entryProgram_run {B c left right stride scratch prodAddr nextAddr output : Nat}
    {sigma : Env}
    (h : EntryInput F B sigma c left right stride scratch prodAddr nextAddr output) :
    ∃ tau, Run B entryProgram sigma tau (entryCost F c) ∧
      ValidMemory F B tau ∧
      decode F (slice F tau canonical output) =
        ∑ i ∈ Finset.range c,
          Problem18IMPMatrixDot20261001.term F
            (installed sigma c left right stride scratch prodAddr nextAddr) i ∧
      (∀ j < (sigma.arrs canonical.mem).length,
        (j < output ∨ output + F.e ≤ j) →
        (∀ x ∈ [acc,prod,next],
          j < (installed sigma c left right stride scratch prodAddr nextAddr).vars x ∨
          (installed sigma c left right stride scratch prodAddr nextAddr).vars x + F.e ≤ j) →
        (tau.arrs canonical.mem).getD j 0 =
          (sigma.arrs canonical.mem).getD j 0) := by
  let pi := installed sigma c left right stride scratch prodAddr nextAddr
  obtain ⟨xi, hdot, hxi, hframe, hmemory, hvalue⟩ :=
    Problem18IMPMatrixDot20261001.routine_run F h.dot
  have hacc : xi.vars acc = pi.vars acc :=
    hframe.1 acc (by decide) (by decide)
  have houtReg : xi.vars familyBase = pi.vars familyBase :=
    hframe.1 familyBase (by decide) (by decide)
  have hcursor : xi.vars cursor = pi.vars cursor :=
    hframe.1 cursor (by decide) (by decide)
  have hdegree : xi.vars canonical.e = pi.vars canonical.e :=
    hframe.1 canonical.e (by decide) (by decide)
  have hmod : xi.vars canonical.modBase = pi.vars canonical.modBase :=
    hframe.1 canonical.modBase (by decide) (by decide)
  have hexp : xi.vars canonical.exp = pi.vars canonical.exp :=
    hframe.1 canonical.exp (by decide) (by decide)
  have houtput0 : outputEntry.evalB B xi = some output := by
    simpa [outputEntry,exT,Expr.evalB,houtReg,hcursor,hdegree] using
      h.installable.output_eval
  have haccB : xi.vars acc < B := by
    have hf := h.dot.buffers acc (by simp)
    have hw := h.dot.valid.memory_word
    rw [hacc]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (hf.trans_lt hw)
  have hea : (Expr.var acc).evalB B xi = some (pi.vars acc) := by
    simpa only [hacc] using
      (evalB_var haccB : (Expr.var acc).evalB B xi = some (xi.vars acc))
  have heb : (Expr.var acc).evalB B
      (xi.setVar canonical.aBase (pi.vars acc)) = some (pi.vars acc) := by
    simpa [Expr.evalB,acc,canonical] using hea
  have heo : outputEntry.evalB B
      ((xi.setVar canonical.aBase (pi.vars acc)).setVar canonical.bBase (pi.vars acc)) =
        some output := by
    simpa [outputEntry,exT,Expr.evalB,familyBase,cursor,canonical] using houtput0
  have haccFits : Fits F xi (pi.vars acc) := by
    unfold Fits
    rw [hframe.2.2.1]
    simpa only using h.dot.buffers acc (by simp)
  have houtFits : Fits F xi output := by
    unfold Fits
    rw [hframe.2.2.1]
    exact h.output_fit
  have hpow : xi.vars canonical.exp < B := by
    rw [hexp]
    exact h.dot.exponent
  obtain ⟨tau,hcopy,htau,hcopyValue,hcopyMem,-⟩ :=
    dynamic_call_run F (.point .copy) (.var acc) (.var acc) outputEntry hxi
      hea heb heo haccFits haccFits houtFits
      (h.output_work acc (by simp))
      (h.output_work acc (by simp))
      (by rw [hmod]; exact h.output_modulus) hpow
  refine ⟨tau,?_,htau,?_,?_⟩
  · have hall := (installDot_run h.installable).seq (hdot.seq hcopy)
    have hcount : pi.vars count = c := by simp [pi]
    rw [hcount] at hall
    apply hall.mono
    simp [entryCost,Primitive.cost] <;> omega
  · have hv : decode F (slice F tau canonical output) =
        decode F (slice F xi canonical (pi.vars acc)) := by
      simpa only [Primitive.value,fieldValue] using hcopyValue
    rw [hv,hvalue]
    rfl
  · intro j hj hout hwork
    have hjxi : j < (xi.arrs canonical.mem).length := by
      rw [hframe.2.2.1]
      exact hj
    apply (hcopyMem j hjxi hout).trans
    apply hmemory j hj
    intro x hx
    exact hwork x hx

/-! ## Full runtime trace loop -/

def flatIndex {b c : Nat} (t : Fin c) (r s : Fin b) : Nat :=
  (t.val*b+s.val)*b+r.val

def traceAt (sigma : Env) (a b x : Nat) : Nat :=
  sigma.vars poweredGramBase + F.e *
    ((x/(b*b))*(2*((a*b)*(a*b))) + ((x/b)%b)*(a*b) + x%b)

def oneAt (sigma : Env) : Nat := sigma.vars oneBase
def strideAt (a b : Nat) : Nat := b*(a*b+1)
def scratchAt (sigma : Env) : Nat := sigma.vars scratchBase
def outputAt (sigma : Env) (x : Nat) : Nat :=
  sigma.vars familyBase + F.e*x

def protectedRegs : List String :=
  [dimA,dimB,dimC,poweredGramBase,familyBase,oneBase,scratchBase,limit,
   canonical.e,canonical.modBase,canonical.exp]

def clobbers : List String :=
  callRegisters ++ [count,baseA,baseB,strideA,strideB,acc,prod,next,index,cursor]

def Frame (sigma tau : Env) : Prop :=
  (∀ x, x ∈ protectedRegs → tau.vars x = sigma.vars x) ∧
  (∀ x, x ≠ canonical.mem → x ≠ canonical.scratch → tau.arrs x = sigma.arrs x) ∧
  (∀ x, (tau.arrs x).length = (sigma.arrs x).length) ∧
  tau.inp = sigma.inp ∧ tau.out = sigma.out

def Outside (sigma : Env) (familyLength j : Nat) : Prop :=
  (j < sigma.vars familyBase ∨
    sigma.vars familyBase + F.e*familyLength ≤ j) ∧
  (j < sigma.vars scratchBase ∨ sigma.vars scratchBase + 3*F.e ≤ j)

def MemoryFrame (sigma tau : Env) (familyLength : Nat) : Prop :=
  ∀ j < (sigma.arrs canonical.mem).length, Outside F sigma familyLength j →
    (tau.arrs canonical.mem).getD j 0 =
      (sigma.arrs canonical.mem).getD j 0

structure LoopInput (B a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (sigma : Env) : Prop where
  valid : ValidMemory F B sigma
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  dims : sigma.vars dimA = a ∧ sigma.vars dimB = b ∧ sigma.vars dimC = c
  cursor_zero : sigma.vars cursor = 0
  limit_eq : sigma.vars limit = c*b*b
  limit_word : c*b*b < B
  family_fit : sigma.vars familyBase + F.e*(c*b*b) ≤
    (sigma.arrs canonical.mem).length
  family_before_work : sigma.vars familyBase + F.e*(c*b*b) ≤ sigma.vars scratchBase
  entry : ∀ (rho : Env), ValidMemory F B rho → Frame sigma rho →
    rho.vars cursor < c*b*b →
    EntryInput F B rho a
      (traceAt F sigma a b (rho.vars cursor))
      (oneAt sigma) (strideAt a b) (scratchAt sigma)
      (scratchAt sigma+F.e) (scratchAt sigma+2*F.e)
      (outputAt F sigma (rho.vars cursor))
  left_value : ∀ (rho : Env), Frame sigma rho →
    MemoryFrame F sigma rho (c*b*b) →
    ∀ (t : Fin c) (r s : Fin b),
      flatIndex t r s = rho.vars cursor → ∀ i (hi : i<a),
      decode F (slice F rho canonical
        (traceAt F sigma a b (rho.vars cursor) + F.e*(i*strideAt a b))) =
        ((rawAdjoint u q A*A)^(t.val+1)) (⟨i,hi⟩,s) (⟨i,hi⟩,r)
  right_value : ∀ (rho : Env), Frame sigma rho →
    MemoryFrame F sigma rho (c*b*b) →
    decode F (slice F rho canonical (oneAt sigma)) = 1
private theorem body_writes_m0880 :
    scalarWrites Problem18P36LargeFirstController20261003.body ⊆
      clobbers.toFinset := by decide

private theorem body_arrays_m0880 :
    arrayWrites Problem18P36LargeFirstController20261003.body ⊆
      {canonical.mem,canonical.scratch} := by decide

private theorem protectedRegs_not_clobbered_m0880 :
    ∀ x ∈ protectedRegs, x ∉ clobbers := by decide

theorem body_frame {B cost : Nat} {sigma tau : Env}
    (h : Run B Problem18P36LargeFirstController20261003.body sigma tau cost) :
    Frame sigma tau := by
  have hf := run_frame h
  refine ⟨?_,?_,hf.2.2.1,
    hf.2.2.2.1 (by repeat constructor),
    hf.2.2.2.2 (by repeat constructor)⟩
  · intro x hx
    apply hf.1 x
    intro hw
    exact protectedRegs_not_clobbered_m0880 x hx
      (List.mem_toFinset.mp (body_writes_m0880 hw))
  · intro x hm hs
    apply hf.2.1 x
    intro hw
    have hh := body_arrays_m0880 hw
    simpa only [Finset.mem_insert,Finset.mem_singleton,hm,hs,or_self] using hh

theorem frame_refl (sigma : Env) : Frame sigma sigma :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,rfl,rfl⟩

theorem frame_trans {sigma tau xi : Env}
    (h : Frame sigma tau) (g : Frame tau xi) : Frame sigma xi :=
  ⟨fun x hx => (g.1 x hx).trans (h.1 x hx),
   fun x hm hs => (g.2.1 x hm hs).trans (h.2.1 x hm hs),
   fun x => (g.2.2.1 x).trans (h.2.2.1 x),
   g.2.2.2.1.trans h.2.2.2.1,
   g.2.2.2.2.trans h.2.2.2.2⟩

theorem frame_register {sigma tau : Env} (h : Frame sigma tau)
    (x : String) (hx : x ∈ protectedRegs) : tau.vars x = sigma.vars x := h.1 x hx

theorem memoryFrame_trans {sigma rho tau : Env} {N : Nat}
    (hf : Frame sigma rho) (h1 : MemoryFrame F sigma rho N)
    (h2 : MemoryFrame F rho tau N) : MemoryFrame F sigma tau N := by
  intro j hj hout
  apply (h2 j (by rw [hf.2.2.1]; exact hj) ?_).trans (h1 j hj hout)
  unfold Outside at hout ⊢
  rw [frame_register hf familyBase (by simp [protectedRegs]),
      frame_register hf scratchBase (by simp [protectedRegs])]
  exact hout

theorem installed_sum_eq_rawFirst {a b c : Nat} {u : Bool} {q : Nat}
    (A : RectTensor a b c K) (rho : Env) (left right stride scratch : Nat)
    (t : Fin c) (r s : Fin b)
    (hterm : ∀ i (hi : i<a),
      Problem18IMPMatrixDot20261001.term F
        (installed rho a left right stride scratch
          (scratch+F.e) (scratch+2*F.e)) i =
        ((rawAdjoint u q A*A)^(t.val+1))
          (⟨i, by nlinarith [s.isLt]⟩,s)
          (⟨i, by nlinarith [r.isLt]⟩,r)) :
    (∑ i ∈ Finset.range a,
      Problem18IMPMatrixDot20261001.term F
        (installed rho a left right stride scratch
          (scratch+F.e) (scratch+2*F.e)) i) = rawFirst u q A t r s := by
  rw [rawFirst_eq_trace_sum]
  let g : Nat → K := fun i => if hi : i<a then
    ((rawAdjoint u q A*A)^(t.val+1)) (⟨i,hi⟩,s) (⟨i,hi⟩,r) else 0
  calc
    (∑ i ∈ Finset.range a,
      Problem18IMPMatrixDot20261001.term F
        (installed rho a left right stride scratch
          (scratch+F.e) (scratch+2*F.e)) i) =
        ∑ i ∈ Finset.range a, g i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hia := Finset.mem_range.mp hi
          simp only [g,dif_pos hia]
          exact hterm i hia
    _ = ∑ i : Fin a, g i := (Fin.sum_univ_eq_sum_range g a).symm
    _ = ∑ i : Fin a,
        ((rawAdjoint u q A*A)^(t.val+1)) (i,s) (i,r) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [g,dif_pos i.isLt]

structure Invariant {a b c : Nat}
    (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (B : Nat) (sigma tau : Env) : Prop where
  valid : ValidMemory F B tau
  frame : Frame sigma tau
  memory : MemoryFrame F sigma tau (c*b*b)
  progress : tau.vars cursor ≤ c*b*b
  values : ∀ (t : Fin c) (r s : Fin b),
    flatIndex t r s < tau.vars cursor →
    decode F (slice F tau canonical (outputAt F sigma (flatIndex t r s))) =
      rawFirst u q A t r s
def bodyCost (a : Nat) : Nat := entryCost F a + 4

theorem body_run {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma rho : Env}
    (h : LoopInput F B a b c u q A sigma)
    (hrho : Invariant F u q A B sigma rho)
    (hlt : rho.vars cursor < c*b*b) :
    ∃ tau, Run B Problem18P36LargeFirstController20261003.body rho tau
        (bodyCost F a) ∧
      Invariant F u q A B sigma tau ∧
      tau.vars cursor = rho.vars cursor + 1 := by
  let x := rho.vars cursor
  let left := traceAt F sigma a b x
  let right := oneAt sigma
  let stride := strideAt a b
  let scratch := scratchAt sigma
  let out := outputAt F sigma x
  have hentry := h.entry rho hrho.valid hrho.frame hlt
  obtain ⟨xi,hxi,hvalid,hvalue,hmem⟩ := entryProgram_run F hentry
  have hcursorXi : xi.vars cursor = rho.vars cursor := by
    have hf := run_frame hxi
    apply hf.1 cursor
    decide
  have hcursorB : rho.vars cursor + 1 < B :=
    (Nat.succ_le_of_lt hlt).trans_lt h.limit_word
  have hinc : (Expr.add (.var cursor) (.lit 1)).evalB B xi =
      some (rho.vars cursor+1) := by
    have he := evalB_bin (op:=Bop.add)
      (evalB_var (by rw [hcursorXi]; omega) :
        (Expr.var cursor).evalB B xi = some (xi.vars cursor))
      (evalB_lit (by omega) : (Expr.lit 1).evalB B xi = some 1)
      (by rw [hcursorXi]; exact hcursorB)
    simpa only [hcursorXi,Bop.apply] using he
  let tau := xi.setVar cursor (rho.vars cursor+1)
  have htau : ValidMemory F B tau :=
    validMemory_setVar F hvalid cursor _ (by decide) (by decide) (by decide)
  have hassign : Run B (.assign cursor (.add (.var cursor) (.lit 1)))
      xi tau (1+(Expr.add (.var cursor) (.lit 1)).size) := Run.assign hinc
  have hrun : Run B Problem18P36LargeFirstController20261003.body rho tau
      (bodyCost F a) := by
    apply (hxi.seq hassign).mono
    simp [Problem18P36LargeFirstController20261003.body,bodyCost,Expr.size]
  have hframeRho : Frame rho tau := body_frame hrun
  have hframeTau : Frame sigma tau := frame_trans hrho.frame hframeRho
  have hmemoryStep : MemoryFrame F rho tau (c*b*b) := by
    intro z hz hout
    have hsreg : rho.vars scratchBase = sigma.vars scratchBase :=
      frame_register hrho.frame scratchBase (by simp [protectedRegs])
    have he := hmem z hz
    apply he
    · rcases hout.1 with hbefore|hafter
      · left
        unfold outputAt
        have hb := frame_register hrho.frame familyBase (by simp [protectedRegs])
        rw [←hb]
        exact lt_of_lt_of_le hbefore (Nat.le_add_right _ _)
      · right
        unfold outputAt
        have hb := frame_register hrho.frame familyBase (by simp [protectedRegs])
        rw [←hb]
        have hnext : x+1 ≤ c*b*b := Nat.succ_le_of_lt hlt
        nlinarith
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · rw [installed_acc]
        rcases hout.2 with hw|hw
        · left; simpa [scratchAt,hsreg] using hw
        · right; simp [scratchAt,hsreg]; nlinarith [F.degree_pos]
      · rw [installed_prod]
        rcases hout.2 with hw|hw
        · left; simpa [scratchAt,hsreg] using
            (lt_of_lt_of_le hw (Nat.le_add_right _ _))
        · right; simp [scratchAt,hsreg]; nlinarith [F.degree_pos]
      · rw [installed_next]
        rcases hout.2 with hw|hw
        · left; simpa [scratchAt,hsreg] using
            (lt_of_lt_of_le hw (Nat.le_add_right _ _))
        · right; simp [scratchAt,hsreg]; nlinarith [F.degree_pos]
  have hmemoryTau : MemoryFrame F sigma tau (c*b*b) :=
    memoryFrame_trans F hrho.frame hrho.memory hmemoryStep
  refine ⟨tau,hrun,⟨htau,hframeTau,hmemoryTau,?_,?_⟩,by simp [tau]⟩
  · change rho.vars cursor+1 ≤ c*b*b
    omega
  · intro t r s hflat
    by_cases hold : flatIndex t r s < rho.vars cursor
    · have hv := hrho.values t r s hold
      have houtside : flatIndex t r s < x ∨ x+1 ≤ flatIndex t r s := by
        left
        simpa [x] using hold
      have hlen : outputAt F sigma (flatIndex t r s) + F.e ≤
          (rho.arrs canonical.mem).length := by
        rw [hrho.frame.2.2.1]
        unfold outputAt
        have hidx : flatIndex t r s + 1 ≤ c*b*b :=
          Nat.succ_le_of_lt (hold.trans_le hrho.progress)
        calc
          sigma.vars familyBase + F.e*flatIndex t r s + F.e =
              sigma.vars familyBase + F.e*(flatIndex t r s+1) := by ring
          _ ≤ sigma.vars familyBase + F.e*(c*b*b) := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_left F.e hidx) _
          _ ≤ (sigma.arrs canonical.mem).length := h.family_fit
      rw [show slice F tau canonical (outputAt F sigma (flatIndex t r s)) =
          slice F rho canonical (outputAt F sigma (flatIndex t r s)) by
        funext z
        change (xi.arrs canonical.mem).getD
            (outputAt F sigma (flatIndex t r s) + z.val) 0 =
          (rho.arrs canonical.mem).getD
            (outputAt F sigma (flatIndex t r s) + z.val) 0
        apply hmem
        · have hz := z.isLt
          omega
        · rcases houtside with hs|hs
          · left
            unfold outputAt
            nlinarith [F.degree_pos,z.isLt]
          · right
            unfold outputAt
            nlinarith [F.degree_pos,z.isLt]
        · intro w hw
          have hfw := h.family_before_work
          have hidx : flatIndex t r s < c*b*b := hold.trans_le hrho.progress
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl|rfl|rfl
          · rw [installed_acc]
            left
            unfold outputAt scratchAt
            nlinarith [F.degree_pos,z.isLt]
          · rw [installed_prod]
            left
            unfold outputAt scratchAt
            nlinarith [F.degree_pos,z.isLt]
          · rw [installed_next]
            left
            unfold outputAt scratchAt
            nlinarith [F.degree_pos,z.isLt]]
      exact hv
    · have heq : flatIndex t r s = rho.vars cursor := by
        change flatIndex t r s < rho.vars cursor+1 at hflat
        omega
      have hterm : ∀ i (hi : i<a),
          Problem18IMPMatrixDot20261001.term F
            (installed rho a
              (traceAt F sigma a b (rho.vars cursor)) (oneAt sigma)
              (strideAt a b) (scratchAt sigma)
              (scratchAt sigma+F.e) (scratchAt sigma+2*F.e)) i =
            ((rawAdjoint u q A*A)^(t.val+1))
              (⟨i,hi⟩,s) (⟨i,hi⟩,r) := by
        intro i hi
        unfold Problem18IMPMatrixDot20261001.term
        unfold Problem18IMPMatrixDot20261001.address
        simp only [installed_baseA,installed_baseB,installed_strideA,
          installed_strideB,Nat.mul_zero,Nat.add_zero]
        change
          decode F (slice F rho canonical
            (traceAt F sigma a b (rho.vars cursor) + F.e*(i*strideAt a b))) *
          decode F (slice F rho canonical (oneAt sigma)) = _
        rw [h.left_value rho hrho.frame hrho.memory t r s heq i hi,
          h.right_value rho hrho.frame hrho.memory]
        simp
      have hs := installed_sum_eq_rawFirst F A rho
        (traceAt F sigma a b (rho.vars cursor)) (oneAt sigma)
        (strideAt a b) (scratchAt sigma) t r s hterm
      rw [←hs,heq]
      change decode F (slice F xi canonical
        (outputAt F sigma (rho.vars cursor))) = _
      exact hvalue

/-- Exact terminating run of the fixed trace loop. -/
theorem loop_run {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (h : LoopInput F B a b c u q A sigma) :
    ∃ tau,
      Run B (.while (.lt (.var cursor) (.var limit))
        Problem18P36LargeFirstController20261003.body)
        sigma tau ((bodyCost F a+4)*(c*b*b)+4) ∧
      Invariant F u q A B sigma tau ∧ tau.vars cursor = c*b*b := by
  let I := Invariant F u q A B sigma
  let V := fun rho : Env => c*b*b-rho.vars cursor
  have hdef : ∀ rho, I rho →
      ∃ v, (Cond.lt (.var cursor) (.var limit)).evalB B rho = some v := by
    intro rho hrho
    have hl := frame_register hrho.frame limit (by simp [protectedRegs])
    exact evalB_condLt_vars
      (hrho.progress.trans_lt h.limit_word)
      (by rw [hl,h.limit_eq]; exact h.limit_word)
  have hstep : ∀ rho, I rho →
      (Cond.lt (.var cursor) (.var limit)).evalB B rho = some true →
      ∃ tau, Run B Problem18P36LargeFirstController20261003.body rho tau
          (bodyCost F a) ∧ I tau ∧ V tau < V rho := by
    intro rho hrho htrue
    have hl := frame_register hrho.frame limit (by simp [protectedRegs])
    have htest := evalB_condLt
      (evalB_var (hrho.progress.trans_lt h.limit_word) :
        (Expr.var cursor).evalB B rho = some (rho.vars cursor))
      (evalB_var (by rw [hl,h.limit_eq]; exact h.limit_word) :
        (Expr.var limit).evalB B rho = some (rho.vars limit))
    rw [htrue,hl,h.limit_eq] at htest
    have hlt : rho.vars cursor < c*b*b := by simpa using htest.symm
    obtain ⟨tau,hr,htau,hcursor⟩ := body_run F h hrho hlt
    refine ⟨tau,hr,htau,?_⟩
    dsimp [V]
    rw [hcursor]
    omega
  have hstart : I sigma :=
    ⟨h.valid,frame_refl sigma,fun _ _ _ => rfl,
      by rw [h.cursor_zero]; omega,
      by intro t r s hh; rw [h.cursor_zero] at hh; omega⟩
  obtain ⟨tau,hr,htau,hfalse⟩ := Run.while_count I V _ hdef hstep hstart
  have hl := frame_register htau.frame limit (by simp [protectedRegs])
  have htest := evalB_condLt
    (evalB_var (htau.progress.trans_lt h.limit_word) :
      (Expr.var cursor).evalB B tau = some (tau.vars cursor))
    (evalB_var (by rw [hl,h.limit_eq]; exact h.limit_word) :
      (Expr.var limit).evalB B tau = some (tau.vars limit))
  rw [hfalse,hl,h.limit_eq] at htest
  have hdone : tau.vars cursor = c*b*b := by
    have hn : ¬tau.vars cursor < c*b*b := by simpa using htest.symm
    exact Nat.le_antisymm htau.progress (Nat.le_of_not_gt hn)
  refine ⟨tau,?_,htau,hdone⟩
  convert hr using 1 <;>
    simp only [V,h.cursor_zero,Nat.sub_zero,Cond.size,Expr.size] <;> ring

/-- The trace family is materialized in the exact transposed flat order used by
`traceBase`: entry `(t,r,s)` occupies offset `(t*b+s)*b+r`. -/
theorem loop_family_loaded {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (h : LoopInput F B a b c u q A sigma) :
    ∃ tau,
      Run B (.while (.lt (.var cursor) (.var limit))
        Problem18P36LargeFirstController20261003.body)
        sigma tau ((bodyCost F a+4)*(c*b*b)+4) ∧
      ValidMemory F B tau ∧
      (∀ (t : Fin c) (r s : Fin b),
        decode F (slice F tau canonical
          (sigma.vars familyBase + F.e*flatIndex t r s)) =
          rawFirst u q A t r s) ∧
      Frame sigma tau ∧ MemoryFrame F sigma tau (c*b*b) := by
  obtain ⟨tau,hr,htau,hdone⟩ := loop_run F h
  refine ⟨tau,hr,htau.valid,?_,htau.frame,htau.memory⟩
  intro t r s
  have hflat : flatIndex t r s < c*b*b := by
    unfold flatIndex
    have ht:=t.isLt
    have hr:=r.isLt
    have hs:=s.isLt
    have h1 : t.val*b+s.val < c*b := by nlinarith
    have h2 : (t.val*b+s.val)*b+r.val < c*b*b := by nlinarith
    exact h2
  simpa [outputAt] using htau.values t r s (by rw [hdone]; exact hflat)

/-! ## Scalar initialization and complete trace controller -/

def start1 (sigma : Env) : Env := sigma.setVar cursor 0
def loopStart (sigma : Env) (N : Nat) : Env := (start1 sigma).setVar limit N

def limitExpr : Expr := .mul exC (.mul exB exB)

structure ProgramInput (B a b c : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (sigma : Env) : Prop where
  limit_eval : limitExpr.evalB B (start1 sigma) = some (c*b*b)
  loop : LoopInput F B a b c u q A (loopStart sigma (c*b*b))

def programCost (a b c : Nat) : Nat :=
  2 + (1+limitExpr.size) + ((bodyCost F a+4)*(c*b*b)+4)

/-- Complete concrete trace-controller execution and raw-first semantics. -/
theorem program_run {B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {sigma : Env}
    (h : ProgramInput F B a b c u q A sigma) :
    ∃ tau,
      Run B Problem18P36LargeFirstController20261003.program
        sigma tau (programCost F a b c) ∧
      ValidMemory F B tau ∧
      (∀ (t : Fin c) (r s : Fin b),
        decode F (slice F tau canonical
          ((loopStart sigma (c*b*b)).vars familyBase +
            F.e*flatIndex t r s)) = rawFirst u q A t r s) ∧
      Frame (loopStart sigma (c*b*b)) tau ∧
      MemoryFrame F (loopStart sigma (c*b*b)) tau (c*b*b) := by
  have hzero : (Expr.lit 0).evalB B sigma = some 0 :=
    evalB_lit (by
      have hw := h.loop.limit_word
      have hc := h.loop.c_pos
      have hb := h.loop.b_pos
      omega)
  have h1 : Run B (.assign cursor (.lit 0)) sigma (start1 sigma) 2 :=
    Run.assign hzero
  have h2 : Run B (.assign limit limitExpr) (start1 sigma)
      (loopStart sigma (c*b*b)) (1+limitExpr.size) := Run.assign h.limit_eval
  obtain ⟨tau,hloop,hvalid,hfamily,hframe,hmemory⟩ :=
    loop_family_loaded F h.loop
  refine ⟨tau,?_,hvalid,hfamily,hframe,hmemory⟩
  have hall := h1.seq (h2.seq hloop)
  apply hall.mono
  simp [Problem18P36LargeFirstController20261003.program,limitExpr,programCost]
  omega

/-- Concrete composition interface: the first phase is the certified runtime
power controller, while `trace` contains only arithmetic/allocation and loaded
value facts needed to instantiate the already-certified trace controller.  It
contains no execution witness or callback. -/
structure FullProgramInput (B a b c n gram base work : Nat)
    (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (G : Matrix (Fin n) (Fin n) K) (sigma : Env) : Prop where
  runtime : RuntimeLayout F B a b c n gram base work sigma
  gram_value : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G
  trace : ∀ (rho : Env),
    RuntimeLayout F B a b c n gram base work rho →
    PowerInvariant F B n base gram c G rho →
    ProgramInput F B a b c u q A rho

/-! ## Explicit-cost version (added 2026-10-04 by LARGE; statements above unchanged) -/

/-- Exact cost of the literal `fullProgram`. -/
def fullProgramCost (a b c n : Nat) : Nat :=
  Problem18P36LargeFirstExecution20261004.powerProgramCost F n c +
    programCost F a b c

/-! ## Framed composition interface (added 2026-10-04 by LARGE)

`FullProgramInput.trace` quantifies over every state satisfying the power-loop
invariant, which forgets the memory outside the power blocks (e.g. the field
one used by the trace).  `FullProgramInputF` additionally hands the trace
obligation the exact frame of the literal power program: its register frame
and the preservation of every native word outside the power region and the
product work cells. -/

/-- Words outside the power blocks and the three product work cells. -/
def PowerOutside (n c base work j : Nat) : Prop :=
  (j < base ∨ base + c*(2*blockWords F n) ≤ j) ∧
  (j < work ∨ work + 3*F.e ≤ j)

structure FullProgramInputF (B a b c n gram base work : Nat)
    (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (G : Matrix (Fin n) (Fin n) K) (sigma : Env) : Prop where
  runtime : RuntimeLayout F B a b c n gram base work sigma
  gram_value : Problem18IMPMatrixMemory20261001.matrix F sigma gram n n = G
  trace : ∀ (rho : Env),
    RuntimeLayout F B a b c n gram base work rho →
    PowerInvariant F B n base gram c G rho →
    (∀ x, x ∉ scalarWrites Problem18P36LargeFirstController20261003.powerProgram →
      rho.vars x = sigma.vars x) →
    (∀ arr, arr ∉ arrayWrites Problem18P36LargeFirstController20261003.powerProgram →
      rho.arrs arr = sigma.arrs arr) →
    (∀ arr, (rho.arrs arr).length = (sigma.arrs arr).length) →
    (∀ j < (sigma.arrs canonical.mem).length, PowerOutside F n c base work j →
      (rho.arrs canonical.mem).getD j 0 = (sigma.arrs canonical.mem).getD j 0) →
    ProgramInput F B a b c u q A rho

/-- `fullProgram_run_cost` for the framed interface `FullProgramInputF`. -/
theorem fullProgram_run_costF {B a b c n gram base work : Nat}
    {u : Bool} {q : Nat} {A : RectTensor a b c K}
    {G : Matrix (Fin n) (Fin n) K} {sigma : Env}
    (h : FullProgramInputF F B a b c n gram base work u q A G sigma) :
    ∃ tau,
      Run B Problem18P36LargeFirstController20261003.fullProgram sigma tau
        (fullProgramCost F a b c n) ∧
      ValidMemory F B tau ∧
      (∀ (t : Fin c) (r s : Fin b),
        decode F (slice F tau canonical
          (tau.vars familyBase + F.e*flatIndex t r s)) = rawFirst u q A t r s) := by
  obtain ⟨rho,hpower,hR,hI,hNF⟩ :=
    Problem18P36LargeFirstExecution20261004.powerProgram_run_frame F h.runtime h.gram_value
  have hfr := run_frame hpower
  have htr := h.trace rho hR hI hfr.1 hfr.2.1 hfr.2.2.1
    (fun j hj hp => hNF j hj hp.1 hp.2)
  obtain ⟨tau,htrace,hvalid,hfamily,hframe,hmemory⟩ := program_run F htr
  refine ⟨tau,?_,hvalid,?_⟩
  · simpa [Problem18P36LargeFirstController20261003.fullProgram,fullProgramCost] using
      hpower.seq htrace
  · intro t r s
    have hreg := hframe.1 familyBase (by simp [protectedRegs])
    rw [hreg]
    exact hfamily t r s

def layout : Lax13Proofs.Compile.Layout :=
  Mathproof.Problem18P34Machine20261002Layout.layout
    Problem18P36LargeFirstController20261003.fullProgram

end Mathproof.Problem18P36LargeFirstFullExecution20261004
end

-- Module 887/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGramSetup20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixGramSetup20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixSetup20261003
namespace Tr
abbrev rowCount:=Problem18IMPMatrixTranspose20261001.rowCount
abbrev colCount:=Problem18IMPMatrixTranspose20261001.colCount
abbrev total:=Problem18IMPMatrixTranspose20261001.total
end Tr

def src : String := "P34.gram.source"
def adj : String := "P34.gram.adjoint"
def dst : String := "P34.gram.destination"
def work : String := "P34.gram.work"
def height : String := "P34.gram.height"
def width : String := "P34.gram.width"
def ws : String := Problem18ConcreteSolverNames20261002.names.q.WS

def transBindings : List (String×String) :=
  [(canonical.aBase,src),(canonical.outBase,adj),(Tr.rowCount,height),(Tr.colCount,width)]

def cellExpr : Expr := .bin .mul (.var canonical.e) (.bin .mul (.var height) (.var width))
def transSetup : Com := .seq (copies transBindings) (.assign Tr.total cellExpr)
def transState (e c m : Nat) (σ : Env) : Env :=
  (copied transBindings σ).setVar Tr.total (e*(c*m))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem trans_run {B S c m : Nat} (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hc : σ.vars height=c) (hm : σ.vars width=m)
    (hsrc : σ.vars src<B) (hadj : σ.vars adj<B)
    (hcB : c<B) (hmB : m<B) (hsize : F.e*(c*m)<B) :
    Run B transSetup σ (transState F.e c m σ) 15 ∧
    ValidMemory F B (transState F.e c m σ) ∧
    Slots F canonical ws S B (transState F.e c m σ) := by
  have hb:∀p∈transBindings,σ.vars p.2<B:=by
    intro p hp
    simp only [transBindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact hsrc
    · exact hadj
    · simpa [hc] using hcB
    · simpa [hm] using hmB
  have hdisj:∀p∈transBindings,∀q∈transBindings,p.1≠q.2:=by
    simp [transBindings,canonical,src,adj,height,width,Tr.rowCount,Tr.colCount,
      Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount]
  have hr:=copies_run transBindings σ hb hdisj
  let η:=copied transBindings σ
  have hη:ValidMemory F B η:=copied_valid F transBindings σ hv (by
    simp [transBindings,canonical,Tr.rowCount,Tr.colCount,
      Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount])
  have hsη:Slots F canonical ws S B η:=copied_slots F transBindings σ hs (by
    simp [transBindings,canonical,ws,Problem18ConcreteSolverNames20261002.names,
      Tr.rowCount,Tr.colCount,Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount])
  have hch:η.vars height=c:=by simpa [η,copied,transBindings,canonical,src,adj,height,width,
    Tr.rowCount,Tr.colCount,Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount] using hc
  have hmw:η.vars width=m:=by simpa [η,copied,transBindings,canonical,src,adj,height,width,
    Tr.rowCount,Tr.colCount,Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount] using hm
  have heB:=e_lt F canonical hsη.base
  have he:(Expr.var canonical.e).evalB B η=some F.e:=by rw [evalB_var_iff,hη.degree];exact ⟨rfl,heB⟩
  have ec:(Expr.var height).evalB B η=some c:=by rw [evalB_var_iff,hch];exact ⟨rfl,hcB⟩
  have em:(Expr.var width).evalB B η=some m:=by rw [evalB_var_iff,hmw];exact ⟨rfl,hmB⟩
  have hcm:c*m<B:=by have hpos:=F.degree_pos;nlinarith
  have ex:cellExpr.evalB B η=some (F.e*(c*m)):=evalB_bin he (evalB_bin ec em hcm) hsize
  refine ⟨(hr.seq (Run.assign (x:=Tr.total) ex)).mono (by simp [transBindings,cellExpr,Expr.size]),?_,?_⟩
  · exact Problem18IMPMatrixDot20261001.validMemory_setVar F hη Tr.total _ (by decide) (by decide) (by decide)
  · exact slots_set F hsη Tr.total _ (by decide) (by decide) (by decide) (by decide) (by decide)

namespace Pr
abbrev rows:=Problem18IMPMatrixProductLoop20261001.rows
abbrev inner:=Problem18IMPMatrixDot20261001.count
abbrev cols:=Problem18IMPMatrixProductLoop20261001.columns
abbrev work:=Problem18IMPMatrixProductLoop20261001.workBase
end Pr

def productBindings : List (String×String) :=
  [(canonical.aBase,adj),(canonical.bBase,src),(canonical.outBase,dst),(Pr.work,work),
    (Pr.rows,width),(Pr.inner,height),(Pr.cols,width)]
def productSetup : Com := copies productBindings
def productState (σ : Env) : Env := copied productBindings σ

theorem product_run {B S c m : Nat} (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hc : σ.vars height=c) (hm : σ.vars width=m)
    (hsrc : σ.vars src < B) (hadj : σ.vars adj < B)
    (hdst : σ.vars dst < B) (hwork : σ.vars work < B)
    (hcB : c < B) (hmB : m < B) :
    Run B productSetup σ (productState σ) 15 ∧
    ValidMemory F B (productState σ) ∧ Slots F canonical ws S B (productState σ) := by
  have hb:∀p∈productBindings,σ.vars p.2 < B:=by
    intro p hp
    simp only [productBindings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hadj
    · exact hsrc
    · exact hdst
    · exact hwork
    · simpa [hm] using hmB
    · simpa [hc] using hcB
    · simpa [hm] using hmB
  have hd:∀p∈productBindings,∀q∈productBindings,p.1≠q.2:=by
    simp [productBindings,canonical,src,adj,dst,work,height,width,Pr.work,Pr.rows,Pr.inner,Pr.cols,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count]
  refine ⟨by simpa [productSetup,productState,productBindings] using copies_run productBindings σ hb hd,?_,?_⟩
  · exact copied_valid F productBindings σ hv (by
      simp [productBindings,canonical,Pr.work,Pr.rows,Pr.inner,Pr.cols,
        Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
        Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count])
  · exact copied_slots F productBindings σ hs (by
      simp [productBindings,canonical,ws,Problem18ConcreteSolverNames20261002.names,
        Pr.work,Pr.rows,Pr.inner,Pr.cols,Problem18IMPMatrixProductLoop20261001.rows,
        Problem18IMPMatrixProductLoop20261001.columns,
        Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count])

end Mathproof.Problem18P34AssemblyMatrixGramSetup20261003
end

-- Module 889/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGram20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18P34AssemblyMatrixGram20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18P34AssemblyMatrixSetup20261003
open Problem18IMPMatrixMemory20261001 Problem18IMPFieldPresentation20261001

macro "gsimp" : tactic => `(tactic| simp [transState,transBindings,productState,productBindings,copied,
  canonical,src,adj,dst,work,height,width,ws,Problem18ConcreteSolverNames20261002.names,
  Tr.rowCount,Tr.colCount,Tr.total,Pr.rows,Pr.inner,Pr.cols,Pr.work,
  Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount,
  Problem18IMPMatrixTranspose20261001.total,Problem18IMPMatrixTranspose20261001.index,
  Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
  Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count])

def program : Com := .seq transSetup (.seq Problem18IMPMatrixTranspose20261001.routine
  (.seq productSetup Problem18IMPMatrixProductLoop20261001.routine))
def cost (e c m : Nat) := 30+1010*(e*(c*m)+1)+Problem18IMPMatrixProductLoop20261001.cost e m c m

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

structure Input (B S c m : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  slots : Slots F canonical ws S B σ
  height_eq : σ.vars height=c
  width_eq : σ.vars width=m
  height_pos : 0 < c
  width_pos : 0 < m
  height_word : c < B
  width_word : m < B
  cells_word : F.e*(c*m) < B
  square_word : m*m < B
  modulus_before : σ.vars canonical.modBase+F.e ≤ σ.vars adj
  adj_before : σ.vars adj+F.e*(c*m) ≤ σ.vars src
  source_before : σ.vars src+F.e*(c*m) ≤ σ.vars dst
  output_before : σ.vars dst+F.e*(m*m) ≤ σ.vars work
  work_fit : σ.vars work+3*F.e ≤ (σ.arrs canonical.mem).length

theorem run {B S c m : Nat} (σ : Env) (h : Input F B S c m σ) :
    ∃τ, Run B program σ τ (cost F.e c m) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      matrix F τ (σ.vars dst) m m=(matrix F σ (σ.vars src) c m).transpose *
        matrix F σ (σ.vars src) c m ∧
      matrix F τ (σ.vars adj) m c=(matrix F σ (σ.vars src) c m).transpose ∧
      (∀j < (σ.arrs canonical.mem).length,
        (j < σ.vars adj ∨ σ.vars adj+F.e*(c*m) ≤ j) →
        (j < σ.vars dst ∨ σ.vars dst+F.e*(m*m) ≤ j) →
        (j < σ.vars work ∨ σ.vars work+3*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hmem:=h.valid.memory_word
  have hadj:=h.adj_before
  have hsrc:=h.source_before
  have hdst:=h.output_before
  have hwork:=h.work_fit
  have he:=F.degree_pos
  have srcB:σ.vars src < B:=by omega
  have adjB:σ.vars adj < B:=by omega
  have dstB:σ.vars dst < B:=by omega
  have workB:σ.vars work < B:=by omega
  obtain ⟨hr₁,hv₁,hs₁⟩:=trans_run F σ h.valid h.slots h.height_eq h.width_eq
    srcB adjB h.height_word h.width_word h.cells_word
  let η:=transState F.e c m σ
  have ηa:η.vars canonical.aBase=σ.vars src:=by dsimp only [η];gsimp
  have ηo:η.vars canonical.outBase=σ.vars adj:=by dsimp only [η];gsimp
  have ηmod:η.vars canonical.modBase=σ.vars canonical.modBase:=by dsimp only [η];gsimp
  have ηarr:η.arrs=σ.arrs:=by rfl
  have ηrows:η.vars Problem18IMPMatrixTranspose20261001.rowCount=c:=by
    change (transState F.e c m σ).vars _=c
    simpa [transState,transBindings,copied,canonical,Tr.total,Tr.rowCount,Tr.colCount,
      Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount,
      Problem18IMPMatrixTranspose20261001.total,height,width] using h.height_eq
  have ηcols:η.vars Problem18IMPMatrixTranspose20261001.colCount=m:=by
    change (transState F.e c m σ).vars _=m
    simpa [transState,transBindings,copied,canonical,Tr.total,Tr.rowCount,Tr.colCount,
      Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount,
      Problem18IMPMatrixTranspose20261001.total,height,width] using h.width_eq
  obtain ⟨ξ,hr₂,hv₂,hs₂,htr,hframe₂,hregs₂,hlen₂,hi₂,ho₂⟩:=
    Problem18P34AssemblyMatrixTranspose20261003.run F η hv₁ hs₁ (by decide)
      ηrows ηcols (by dsimp only [η];gsimp) h.height_word h.width_word h.cells_word
      (by rw [ηa,ηarr];omega) (by rw [ηo,ηarr];omega)
      (by rw [ηa,ηo];exact Or.inr hadj)
      (by rw [ηo,ηmod];exact Or.inr h.modulus_before)
  have ξreg (x : String) (hx : x≠Problem18IMPMatrixTranspose20261001.index)
      (hη : η.vars x=σ.vars x) : ξ.vars x=σ.vars x := (hregs₂ x hx).trans hη
  have ξsrc:ξ.vars src=σ.vars src:=ξreg src (by decide) (by dsimp only [η];gsimp)
  have ξadj:ξ.vars adj=σ.vars adj:=ξreg adj (by decide) (by dsimp only [η];gsimp)
  have ξdst:ξ.vars dst=σ.vars dst:=ξreg dst (by decide) (by dsimp only [η];gsimp)
  have ξwork:ξ.vars work=σ.vars work:=ξreg work (by decide) (by dsimp only [η];gsimp)
  have ξheight:ξ.vars height=c:=(ξreg height (by decide) (by dsimp only [η];gsimp)).trans h.height_eq
  have ξwidth:ξ.vars width=m:=(ξreg width (by decide) (by dsimp only [η];gsimp)).trans h.width_eq
  have ξmod:ξ.vars canonical.modBase=σ.vars canonical.modBase:=ξreg _ (by decide) ηmod
  have ξarrlen:(ξ.arrs canonical.mem).length=(σ.arrs canonical.mem).length:=hlen₂ _
  have ξsource:matrix F ξ (σ.vars src) c m=matrix F σ (σ.vars src) c m:=by
    apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr F σ ξ
    intro j hj
    apply hframe₂ (σ.vars src+j)
    · rw [ηarr];omega
    · rw [ηo];right;omega
  have ξtranspose:matrix F ξ (σ.vars adj) m c=(matrix F σ (σ.vars src) c m).transpose:=by
    have hh : matrix F η (σ.vars src) c m=matrix F σ (σ.vars src) c m := rfl
    rw [ηo,ηa,hh] at htr
    exact htr
  obtain ⟨hr₃,hv₃,hs₃⟩:=product_run F ξ hv₂ hs₂ ξheight ξwidth
    (by rw [ξsrc];exact srcB) (by rw [ξadj];exact adjB)
    (by rw [ξdst];exact dstB) (by rw [ξwork];exact workB) h.height_word h.width_word
  let ζ:=productState ξ
  have ζa:ζ.vars canonical.aBase=σ.vars adj:=by simpa [ζ,productState,productBindings,copied,canonical,
    Pr.rows,Pr.cols,Pr.inner,Pr.work,Problem18IMPMatrixProductLoop20261001.rows,
    Problem18IMPMatrixProductLoop20261001.columns,Problem18IMPMatrixProductLoop20261001.workBase,
    Problem18IMPMatrixDot20261001.count,src,adj,dst,work,height,width] using ξadj
  have ζb:ζ.vars canonical.bBase=σ.vars src:=by simpa [ζ,productState,productBindings,copied,canonical,
    Pr.rows,Pr.cols,Pr.inner,Pr.work,Problem18IMPMatrixProductLoop20261001.rows,
    Problem18IMPMatrixProductLoop20261001.columns,Problem18IMPMatrixProductLoop20261001.workBase,
    Problem18IMPMatrixDot20261001.count,src,adj,dst,work,height,width] using ξsrc
  have ζo:ζ.vars canonical.outBase=σ.vars dst:=by simpa [ζ,productState,productBindings,copied,canonical,
    Pr.rows,Pr.cols,Pr.inner,Pr.work,Problem18IMPMatrixProductLoop20261001.rows,
    Problem18IMPMatrixProductLoop20261001.columns,Problem18IMPMatrixProductLoop20261001.workBase,
    Problem18IMPMatrixDot20261001.count,src,adj,dst,work,height,width] using ξdst
  have ζw:ζ.vars Problem18IMPMatrixProductLoop20261001.workBase=σ.vars work:=by
    simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,
      src,adj,dst,work,height,width] using ξwork
  have ζarr:ζ.arrs=ξ.arrs:=rfl
  have hp:Problem18IMPRectangularProductLayout20261002.Packed F B m c m ζ:={
    valid:=hv₃
    rows_eq:=by simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,width,height] using ξwidth
    inner_eq:=by simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,width,height] using ξheight
    cols_eq:=by simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,width,height] using ξwidth
    rows_pos:=h.width_pos,inner_pos:=h.height_pos,cols_pos:=h.width_pos
    rows_word:=h.width_word,inner_word:=h.height_word,cols_word:=h.width_word,output_word:=h.square_word
    exponent:=hs₃.base.exp_word
    modulus_before:=by have zz:ζ.vars canonical.modBase=ξ.vars canonical.modBase:=by dsimp only [ζ];gsimp
                       rw [zz,ξmod,ζa];exact h.modulus_before
    left_before:=by rw [ζa,ζb,Nat.mul_comm m c];exact h.adj_before
    right_before:=by rw [ζb,ζo];exact h.source_before
    output_before:=by rw [ζo,ζw];exact h.output_before
    work_fit:=by rw [ζw,ζarr,ξarrlen];exact h.work_fit }
  obtain ⟨τ,hr₄,hv₄,hs₄,hprod,hframe₄,hregs₄,hlen₄,hi₄,ho₄⟩:=
    Problem18P34AssemblyMatrixProduct20261003.run F ζ hp hs₃ (by decide)
  refine ⟨τ,?_,hv₄,hs₄,?_,?_,?_,?_,?_,?_⟩
  · exact (hr₁.seq (hr₂.seq (hr₃.seq hr₄))).mono (by simp [cost];omega)
  · rw [ζo,ζa,ζb] at hprod
    change matrix F τ (σ.vars dst) m m=matrix F ξ (σ.vars adj) m c * matrix F ξ (σ.vars src) c m at hprod
    rw [ξtranspose,ξsource] at hprod
    exact hprod
  · rw [←ξtranspose]
    apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr F ξ τ
    intro j hj
    apply hframe₄ (σ.vars adj+j)
    · rw [ζarr,ξarrlen];rw [Nat.mul_comm m c] at hj;omega
    · rw [ζo];left;rw [Nat.mul_comm m c] at hj;omega
    · rw [ζw];left;rw [Nat.mul_comm m c] at hj;omega
  · intro j hj ha ho hw
    calc
      _=(ζ.arrs canonical.mem).getD j 0:=hframe₄ j (by rw [ζarr,ξarrlen];exact hj)
        (by simpa [ζo] using ho) (by simpa [ζw] using hw)
      _=(η.arrs canonical.mem).getD j 0:=hframe₂ j (by rw [ηarr];exact hj) (by simpa [ηo] using ha)
      _=_:=rfl
  · intro arr
    exact (hlen₄ arr).trans (hlen₂ arr)
  · exact hi₄.trans hi₂
  · exact ho₄.trans ho₂

end Mathproof.Problem18P34AssemblyMatrixGram20261003
end

-- Module 891/1686: Mathproof.Meta.Problem18P34AssemblyMatrixMultiply20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18P34AssemblyMatrixMultiply20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18P34AssemblyMatrixSetup20261003
open Problem18IMPMatrixMemory20261001 Problem18IMPFieldPresentation20261001

macro "gsimp_m0890" : tactic => `(tactic| simp [transState,transBindings,productState,productBindings,copied,
  canonical,src,adj,dst,work,height,width,ws,Problem18ConcreteSolverNames20261002.names,
  Tr.rowCount,Tr.colCount,Tr.total,Pr.rows,Pr.inner,Pr.cols,Pr.work,
  Problem18IMPMatrixTranspose20261001.rowCount,Problem18IMPMatrixTranspose20261001.colCount,
  Problem18IMPMatrixTranspose20261001.total,Problem18IMPMatrixTranspose20261001.index,
  Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
  Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count])

def program : Com := .seq productSetup Problem18IMPMatrixProductLoop20261001.routine
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
structure Input (B S c m : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  slots : Slots F canonical ws S B σ
  height_eq : σ.vars height=c
  width_eq : σ.vars width=m
  height_pos : 0 < c
  width_pos : 0 < m
  height_word : c < B
  width_word : m < B
  square_word : m*m < B
  modulus_before : σ.vars canonical.modBase+F.e ≤ σ.vars adj
  adj_before : σ.vars adj+F.e*(m*c) ≤ σ.vars src
  source_before : σ.vars src+F.e*(c*m) ≤ σ.vars dst
  output_before : σ.vars dst+F.e*(m*m) ≤ σ.vars work
  work_fit : σ.vars work+3*F.e ≤ (σ.arrs canonical.mem).length

theorem run {B S c m : Nat} (σ : Env) (h : Input F B S c m σ) :
    ∃τ,Run B program σ τ (15+Problem18IMPMatrixProductLoop20261001.cost F.e m c m) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      matrix F τ (σ.vars dst) m m=matrix F σ (σ.vars adj) m c * matrix F σ (σ.vars src) c m ∧
      (∀j < (σ.arrs canonical.mem).length,
        (j < σ.vars dst ∨ σ.vars dst+F.e*(m*m) ≤ j) →
        (j < σ.vars work ∨ σ.vars work+3*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hmem:=h.valid.memory_word
  have hadj:=h.adj_before
  have hsrc:=h.source_before
  have hdst:=h.output_before
  have hwork:=h.work_fit
  have he:=F.degree_pos
  have srcB:σ.vars src < B:=by omega
  have adjB:σ.vars adj < B:=by omega
  have dstB:σ.vars dst < B:=by omega
  have workB:σ.vars work < B:=by omega
  obtain ⟨hr₃,hv₃,hs₃⟩:=product_run F σ h.valid h.slots h.height_eq h.width_eq
    srcB adjB dstB workB h.height_word h.width_word
  let ζ:=productState σ
  have ζa:ζ.vars canonical.aBase=σ.vars adj:=by simpa [ζ,productState,productBindings,copied,canonical,
    Pr.rows,Pr.cols,Pr.inner,Pr.work,Problem18IMPMatrixProductLoop20261001.rows,
    Problem18IMPMatrixProductLoop20261001.columns,Problem18IMPMatrixProductLoop20261001.workBase,
    Problem18IMPMatrixDot20261001.count,src,adj,dst,work,height,width] using (rfl : σ.vars adj=σ.vars adj)
  have ζb:ζ.vars canonical.bBase=σ.vars src:=by simpa [ζ,productState,productBindings,copied,canonical,
    Pr.rows,Pr.cols,Pr.inner,Pr.work,Problem18IMPMatrixProductLoop20261001.rows,
    Problem18IMPMatrixProductLoop20261001.columns,Problem18IMPMatrixProductLoop20261001.workBase,
    Problem18IMPMatrixDot20261001.count,src,adj,dst,work,height,width] using (rfl : σ.vars src=σ.vars src)
  have ζo:ζ.vars canonical.outBase=σ.vars dst:=by simpa [ζ,productState,productBindings,copied,canonical,
    Pr.rows,Pr.cols,Pr.inner,Pr.work,Problem18IMPMatrixProductLoop20261001.rows,
    Problem18IMPMatrixProductLoop20261001.columns,Problem18IMPMatrixProductLoop20261001.workBase,
    Problem18IMPMatrixDot20261001.count,src,adj,dst,work,height,width] using (rfl : σ.vars dst=σ.vars dst)
  have ζw:ζ.vars Problem18IMPMatrixProductLoop20261001.workBase=σ.vars work:=by
    simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,
      src,adj,dst,work,height,width] using (rfl : σ.vars work=σ.vars work)
  have ζarr:ζ.arrs=σ.arrs:=rfl
  have hp:Problem18IMPRectangularProductLayout20261002.Packed F B m c m ζ:={
    valid:=hv₃
    rows_eq:=by simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,width,height] using h.width_eq
    inner_eq:=by simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,width,height] using h.height_eq
    cols_eq:=by simpa [ζ,productState,productBindings,copied,canonical,Pr.rows,Pr.cols,Pr.inner,Pr.work,
      Problem18IMPMatrixProductLoop20261001.rows,Problem18IMPMatrixProductLoop20261001.columns,
      Problem18IMPMatrixProductLoop20261001.workBase,Problem18IMPMatrixDot20261001.count,width,height] using h.width_eq
    rows_pos:=h.width_pos,inner_pos:=h.height_pos,cols_pos:=h.width_pos
    rows_word:=h.width_word,inner_word:=h.height_word,cols_word:=h.width_word,output_word:=h.square_word
    exponent:=hs₃.base.exp_word
    modulus_before:=by have zz:ζ.vars canonical.modBase=σ.vars canonical.modBase:=by dsimp only [ζ];gsimp_m0890
                       rw [zz,ζa];exact h.modulus_before
    left_before:=by rw [ζa,ζb];exact h.adj_before
    right_before:=by rw [ζb,ζo];exact h.source_before
    output_before:=by rw [ζo,ζw];exact h.output_before
    work_fit:=by rw [ζw,ζarr];exact h.work_fit }
  obtain ⟨τ,hr₄,hv₄,hs₄,hprod,hframe₄,hregs₄,hlen₄,hi₄,ho₄⟩:=
    Problem18P34AssemblyMatrixProduct20261003.run F ζ hp hs₃ (by decide)
  refine ⟨τ,hr₃.seq hr₄,hv₄,hs₄,?_,?_,hlen₄,hi₄,ho₄⟩
  · rw [ζo,ζa,ζb] at hprod
    exact hprod
  · intro j hj ho hw
    exact hframe₄ j hj (by simpa [ζo] using ho) (by simpa [ζw] using hw)

end Mathproof.Problem18P34AssemblyMatrixMultiply20261003
end

-- Module 892/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitaryGram20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixUnitaryGram20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18IMPMatrixMemory20261001

def program : Com := .seq Problem18IMPMatrixPowerMap20261001.routine
  Problem18P34AssemblyMatrixMultiply20261003.program
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The actual runtime q-power loop followed by the prepared matrix-product
loop computes the Hermitian Gram matrix from a saved plain transpose. -/
theorem run {B S c m : Nat} (σ : Env)
    (h : Problem18P34AssemblyMatrixMultiply20261003.Input F B S c m σ)
    (hp : Problem18IMPMatrixPowerMap20261001.Input F B σ)
    (hcount : σ.vars Problem18IMPMatrixPowerMap20261001.count=m*c)
    (hout : σ.vars Problem18IMPMatrixPowerMap20261001.outputBase=σ.vars adj)
    (htrans : matrix F σ (σ.vars Problem18IMPMatrixPowerMap20261001.inputBase) m c=
      (matrix F σ (σ.vars src) c m).transpose) :
    ∃τ,Run B program σ τ
      (((Problem18IMPMatrixPowerMap20261001.stepCost F.e (σ.vars canonical.exp)+4)*(m*c)+6)+
        (15+Problem18IMPMatrixProductLoop20261001.cost F.e m c m)) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      matrix F τ (σ.vars dst) m m=
        ((matrix F σ (σ.vars src) c m).transpose.map (fun x=>x^σ.vars canonical.exp))*
          matrix F σ (σ.vars src) c m ∧
      (∀j < (σ.arrs canonical.mem).length,
        (j < σ.vars adj ∨ σ.vars adj+F.e*(m*c) ≤ j) →
        (j < σ.vars dst ∨ σ.vars dst+F.e*(m*m) ≤ j) →
        (j < σ.vars work ∨ σ.vars work+3*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨η,hr0,hv0,hs0,hmat,hmem,hframe⟩:=Problem18P34AssemblyMatrixPower20261003.run
    F σ hp h.slots (by decide) (by decide) hcount
  have keep (x : String) (hx : x≠Problem18IMPMatrixPowerMap20261001.index)
      (hc : x∉Problem18IMPFieldCircuit20261001.callRegisters) : η.vars x=σ.vars x:=hframe.1 x hx hc
  have ha:η.vars adj=σ.vars adj:=keep _ (by decide) (by decide)
  have hb:η.vars src=σ.vars src:=keep _ (by decide) (by decide)
  have ho:η.vars dst=σ.vars dst:=keep _ (by decide) (by decide)
  have hw:η.vars work=σ.vars work:=keep _ (by decide) (by decide)
  have hm:η.vars canonical.modBase=σ.vars canonical.modBase:=keep _ (by decide) (by decide)
  have hh:Problem18P34AssemblyMatrixMultiply20261003.Input F B S c m η:={
    valid:=hv0,slots:=hs0
    height_eq:=(keep _ (by decide) (by decide)).trans h.height_eq
    width_eq:=(keep _ (by decide) (by decide)).trans h.width_eq
    height_pos:=h.height_pos,width_pos:=h.width_pos
    height_word:=h.height_word,width_word:=h.width_word,square_word:=h.square_word
    modulus_before:=by rw [hm,ha];exact h.modulus_before
    adj_before:=by rw [ha,hb];exact h.adj_before
    source_before:=by rw [hb,ho];exact h.source_before
    output_before:=by rw [ho,hw];exact h.output_before
    work_fit:=by rw [hw,hframe.2.1];exact h.work_fit }
  have hsource:matrix F η (σ.vars src) c m=matrix F σ (σ.vars src) c m:=by
    apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr F σ η
    intro j hj
    have hfit:=h.source_before
    have houtfit:=h.output_before
    have hwork:=h.work_fit
    apply hmem (σ.vars src+j) (by omega)
    rw [hout]
    right
    have hh:=h.adj_before
    omega
  obtain ⟨τ,hr1,hv1,hs1,hproduct,hmem1,hlen1,hi1,ho1⟩:=Problem18P34AssemblyMatrixMultiply20261003.run F η hh
  refine ⟨τ,hr0.seq hr1,hv1,hs1,?_,?_,fun arr=>(hlen1 arr).trans (hframe.2.1 arr),
    hi1.trans hframe.2.2.1,ho1.trans hframe.2.2.2⟩
  · rw [ho,ha,hb] at hproduct
    rw [hout,htrans] at hmat
    rw [hmat,hsource] at hproduct
    exact hproduct
  · intro j hj hadj hdst hwork
    rw [hmem1 j (by rw [hframe.2.1];exact hj) (by simpa [ho] using hdst) (by simpa [hw] using hwork)]
    exact hmem j hj (by simpa [hout] using hadj)

end Mathproof.Problem18P34AssemblyMatrixUnitaryGram20261003
end

-- Module 896/1686: Mathproof.Meta.Problem18IMPRoutedPayloadLoader20261002
section
/-! Exact handoff from the routed word stream to the tensor gather buffer. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPRoutedPayloadLoader20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldAddition20261001
open Problem18IMPTensorGather20261002
open Problem18EncodedSourceDispatchMachine20261001
open Problem18IMPSourceDispatch20261001

def loadIndex : String := "P18.gather.loadIndex"
def loadValue : String := "P18.gather.loadValue"
def loadNames : Names :=
  ⟨memory,base,loadIndex,total,loadValue⟩

theorem loadNames_valid : loadNames.Valid := by
  simp [loadNames,Names.Valid,base,total,loadIndex,loadValue]

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The literal IMP input loop loads the entire routed tensor payload into
the source buffer used by the six-way gather. -/
theorem payload_load_run {B a b c sourceBase : Nat} (σ : Env)
    (A : RectTensor a b c K) (rest : List Nat)
    (hin : σ.inp=tensorCoordinates F A++rest)
    (hbase : σ.vars base=sourceBase)
    (hlimit : σ.vars total=a*b*c*F.e)
    (hn : a*b*c*F.e<B)
    (hfit : sourceBase+a*b*c*F.e≤(σ.arrs memory).length)
    (hword : (σ.arrs memory).length<B)
    (hvalues : ∀v∈tensorCoordinates F A,v<B) :
    let τ:=readState loadNames σ (tensorCoordinates F A) rest (a*b*c*F.e)
    Run B (readBlock loadNames) σ τ (20*(a*b*c*F.e+1)) ∧
      (∀x<a*b*c*F.e,
        (τ.arrs memory).getD (sourceBase+x) 0=(tensorCoordinates F A).getD x 0) ∧
      τ.inp=rest ∧
      (∀arr,arr≠memory→τ.arrs arr=σ.arrs arr) ∧
      τ.out=σ.out := by
  have hlen : (tensorCoordinates F A).length=a*b*c*F.e :=
    Problem18TensorGatherRefinement20261002.tensorCoordinates_length F A
  have hr:=readBlock_run loadNames loadNames_valid σ (tensorCoordinates F A) rest hin
    (by rw [hlen]; exact hn) (by simpa [loadNames] using hlimit.trans hlen.symm)
    (by simpa [loadNames,hbase,hlen] using hfit) hword hvalues
  dsimp only
  refine ⟨by simpa [hlen] using hr,?_,?_,?_,rfl⟩
  · intro x hx
    simpa [readState,pointState,loadNames,Names.point,hbase,hlen] using
      (writeValues_inside (σ.arrs memory) sourceBase (a*b*c*F.e) x
        (fun k=>(tensorCoordinates F A).getD k 0) hfit hx)
  · simp [readState,hlen]
  · intro arr harr
    simp [readState,pointState,loadNames,Names.point,harr]

end Mathproof.Problem18IMPRoutedPayloadLoader20261002
end

-- Module 1013/1686: Mathproof.Meta.Problem18IMPBoundaryNativeRecognizer20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18IMPBoundaryNativeRecognizer20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeFieldMacros20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudePolyExprCom20261001
open Problem18IMPBoundarySizeExpressions20261002 Problem18IMPBoundaryCyclicLayout20261002
open Problem18IMPBoundarySweepState20261002 Problem18IMPBoundarySweepStep20261002
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002
open Problem18IMPPolynomialDerivative20261002

def resultReg := "P18.boundary.recognizer.result"

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def zeroProgram : Com :=
  constLoadE canonical q ci (.lit 0) (.lit 0)

noncomputable def equalityProgram (n : Nat) : Com :=
  call canonical (addr canonical WS (.lit (factor n+capacity n-1)))
    (addr canonical WS (.lit 0)) (addr canonical WS (.lit 1)) (fieldMacros F).eq

def finishProgram (n : Nat) : Com :=
  .ite (.eq (.var q.w) (.lit 1))
    (.ite (.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.lit n))
      (.ite (.eq (.var canonical.flag) (.lit 0))
        (.assign resultReg (.lit 1)) (.assign resultReg (.lit 0)))
      (.assign resultReg (.lit 0)))
    (.assign resultReg (.lit 0))

noncomputable def program (n : Nat) : Com :=
  .seq (Problem18IMPBoundaryFinalSquarefree20261002.program F n)
    (.seq zeroProgram (.seq (equalityProgram F n) (finishProgram n)))

noncomputable def cost (n : Nat) :=
  Problem18IMPBoundaryFinalSquarefree20261002.cost F n+
    constCostE (.lit 0) (.lit 0) F.e+(18+(fieldMacros F).costEq)+20

theorem finish_run {B n : Nat} {σ : Env}
    (hS : Slots F canonical WS (slots n) B σ)
    (hw : σ.vars q.w=0 ∨ σ.vars q.w=1)
    (hdB : σ.vars Problem18IMPBoundaryDependence20261001.answerReg<B)
    (hf : σ.vars canonical.flag=0 ∨ σ.vars canonical.flag=1) :
    ∃τ,Run B (finishProgram n) σ τ 20 ∧ Slots F canonical WS (slots n) B τ ∧
      (τ.vars resultReg=1 ↔ σ.vars q.w=1 ∧
        σ.vars Problem18IMPBoundaryDependence20261001.answerReg=n ∧
        σ.vars canonical.flag=0) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hB:=hS.slots_word
  have h1B : 1<B := by
    obtain ⟨_,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have ew : (Expr.var q.w).evalB B σ=some (σ.vars q.w) :=
    evalB_var (by rcases hw with h|h <;> omega)
  have ed : (Expr.var Problem18IMPBoundaryDependence20261001.answerReg).evalB B σ=
      some (σ.vars Problem18IMPBoundaryDependence20261001.answerReg) := evalB_var hdB
  have ef : (Expr.var canonical.flag).evalB B σ=some (σ.vars canonical.flag) :=
    evalB_var (by rcases hf with h|h <;> omega)
  have e1 : (Expr.lit 1).evalB B σ=some 1 := evalB_lit h1B
  have e0 : (Expr.lit 0).evalB B σ=some 0 := evalB_lit (by omega)
  have en : (Expr.lit n).evalB B σ=some n := evalB_lit (by
    have hc: n<capacity n := (allocation n).1
    obtain ⟨_,h6,h4,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega)
  by_cases hsq : σ.vars q.w=1
  · have csq : (Cond.eq (.var q.w) (.lit 1)).evalB B σ=some true := by
      simpa [hsq] using evalB_condEq ew e1
    by_cases hdeg : σ.vars Problem18IMPBoundaryDependence20261001.answerReg=n
    · have cd : (Cond.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.lit n)).evalB B σ=some true := by
        simpa [hdeg] using evalB_condEq ed en
      by_cases hz : σ.vars canonical.flag=0
      · have cz : (Cond.eq (.var canonical.flag) (.lit 0)).evalB B σ=some true := by
          simpa [hz] using evalB_condEq ef e0
        let τ:=σ.setVar resultReg 1
        have hr:=Run.ite_true
          (d:=.assign resultReg (.lit 0)) csq
          (Run.ite_true (d:=.assign resultReg (.lit 0)) cd
            (Run.ite_true (d:=.assign resultReg (.lit 0)) cz
              (Run.assign (x:=resultReg) e1)))
        refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
          Slots.setVar F canonical hS (by decide) (by decide) 1,?_,rfl,rfl⟩
        constructor
        · intro; exact ⟨hsq,hdeg,hz⟩
        · intro; simp [τ,resultReg]
      · have cz : (Cond.eq (.var canonical.flag) (.lit 0)).evalB B σ=some false := by
          simpa [hz] using evalB_condEq ef e0
        let τ:=σ.setVar resultReg 0
        have hr:=Run.ite_true
          (d:=.assign resultReg (.lit 0)) csq
          (Run.ite_true (d:=.assign resultReg (.lit 0)) cd
            (Run.ite_false (c:=.assign resultReg (.lit 1)) cz
              (Run.assign (x:=resultReg) e0)))
        refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
          Slots.setVar F canonical hS (by decide) (by decide) 0,?_,rfl,rfl⟩
        constructor
        · intro ht; simpa [τ,resultReg] using ht
        · rintro ⟨_,_,hh⟩; exact (hz hh).elim
    · have cd : (Cond.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.lit n)).evalB B σ=some false := by
        simpa [hdeg] using evalB_condEq ed en
      let τ:=σ.setVar resultReg 0
      have hr:=Run.ite_true
        (d:=.assign resultReg (.lit 0)) csq
        (Run.ite_false
          (c:=.ite (.eq (.var canonical.flag) (.lit 0))
            (.assign resultReg (.lit 1)) (.assign resultReg (.lit 0))) cd
          (Run.assign (x:=resultReg) e0))
      refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
        Slots.setVar F canonical hS (by decide) (by decide) 0,?_,rfl,rfl⟩
      constructor
      · intro ht; simpa [τ,resultReg] using ht
      · rintro ⟨_,hh,_⟩; exact (hdeg hh).elim
  · have csq : (Cond.eq (.var q.w) (.lit 1)).evalB B σ=some false := by
      simpa [hsq] using evalB_condEq ew e1
    let τ:=σ.setVar resultReg 0
    have hr:=Run.ite_false
      (c:=.ite (.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.lit n))
        (.ite (.eq (.var canonical.flag) (.lit 0))
          (.assign resultReg (.lit 1)) (.assign resultReg (.lit 0)))
        (.assign resultReg (.lit 0))) csq (Run.assign (x:=resultReg) e0)
    refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
      Slots.setVar F canonical hS (by decide) (by decide) 0,?_,rfl,rfl⟩
    constructor
    · intro ht; simpa [τ,resultReg] using ht
    · rintro ⟨hh,_,_⟩; exact (hsq hh).elim

theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S n σ) (hb : WordBounds B n F.e) :
    ∃τ,Run B (program F n) σ τ (cost F n) ∧
      Slots F canonical WS (slots n) B τ ∧
      (τ.vars resultReg=1 ↔
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S=true) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let P := Problem18VectorAnnihilator20261001.vectorAnnihilator S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1
  obtain ⟨ξ,hsq,hξ,hsquare,hbit,hdegree,hcoef,hsi,hso⟩:=
    Problem18IMPBoundaryFinalSquarefree20261002.program_run F h hb
  have hB:=hξ.slots_word
  have hslotsPos : 1<slots n := by
    obtain ⟨_,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  obtain ⟨ρ,hzero,hρ,hz,hzmem,hzvars,hzarr,hzi,hzo⟩:=
    constE_run (F:=F) (r:=canonical) q ci (by decide) (by decide) [] (by simp)
      (.lit 0) (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn]) hξ
      (evalB_lit (by omega)) (by omega) (.lit 0) []
      (by intro x hx; simp at hx) (by trivial)
      (evalB_lit (by omega)) F.prime.pos
  have hcoeffρ : val F canonical WS ρ
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)=P.coeff 0 := by
    have hm := hzmem
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)
      (by
        obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
        omega)
      (by
        obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
        omega)
    change val F canonical WS ρ
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1) =
      val F canonical WS ξ
        (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1) at hm
    rw [hm]
    have hc:=capacity_pos n
    have hidx : Problem18IMPBoundaryCyclicLayout20261002.factor n+(capacity n-1)=
        Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1 := by omega
    rw [←hidx]
    simpa only [P,Nat.sub_self] using hcoef (capacity n-1) (by omega)
  obtain ⟨η,heq,hflagEq,hEq⟩:=slot_eq F canonical (fieldMacros F).eq_spec hρ
    (.lit (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)) (.lit 0) (.lit 1)
    (evalB_lit (by
      obtain ⟨_,_,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega)) (evalB_lit (by omega)) (evalB_lit (by omega))
    trivial trivial trivial (by
      obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
      have hc:=capacity_pos n
      omega) (by omega) (by omega) (by
      obtain ⟨_,h6,_,_,_,hfirst,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega) (by omega)
  have hflag : η.vars canonical.flag=0 ∨ η.vars canonical.flag=1 := by
    rw [hflagEq]
    split_ifs <;> simp
  have hbitη : η.vars q.w=0 ∨ η.vars q.w=1 := by
    rw [hEq.vars q.w (by decide) (by decide) (by decide) (by decide),
      hzvars q.w (by decide)]
    exact hbit
  have hdegreeη : η.vars Problem18IMPBoundaryDependence20261001.answerReg=
      (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val := by
    rw [hEq.vars _ (by decide) (by decide) (by decide) (by decide),
      hzvars _ (by decide)]
    exact hdegree
  have hdegreeB : η.vars Problem18IMPBoundaryDependence20261001.answerReg<B := by
    rw [hdegreeη]
    have hh:=(Problem18VectorAnnihilator20261001.firstDegree S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).isLt
    have hnc : n+1 < slots n := by
      obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega
    exact lt_trans hh (lt_trans hnc hB)
  obtain ⟨τ,hfin,hτ,haccept,hti,hto⟩:=finish_run F hEq.slots hbitη hdegreeB hflag
  have hzflag : η.vars canonical.flag=0 ↔ P.coeff 0≠0 := by
    have hcoeffq : val F canonical q.WS ρ
        (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)=P.coeff 0 := by
      simpa only [Problem18IMPPolynomialMultiplyAscending20261002.q] using hcoeffρ
    rw [hflagEq,hz,hcoeffq]
    by_cases hc:P.coeff 0=0 <;> simp [hc]
  have hsem : (η.vars q.w=1 ∧
      η.vars Problem18IMPBoundaryDependence20261001.answerReg=n ∧
      η.vars canonical.flag=0) ↔
      Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S=true := by
    rw [hEq.vars q.w (by decide) (by decide) (by decide) (by decide),
      hzvars q.w (by decide),hsquare,
      hdegreeη,hzflag,
      Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_correct]
    constructor
    · rintro ⟨hs,hd,hc⟩
      have hp:=Problem18CyclicBoundaryRecognizer20261002.annihilator_eq_charpoly_of_firstDegree
        S.toLin' (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 hd
      refine ⟨?_,by simpa [P,hp] using hs⟩
      rw [Matrix.det_eq_sign_charpoly_coeff]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))
        (by simpa [P,hp] using hc)
    · rintro ⟨hdet,hs⟩
      have hcyc:=Problem18DeterministicCyclicSweep20261001.cyclicVector_correct S.toLin'
        (by simpa only [Matrix.charpoly_toLin'] using hs)
      have hd:=Problem18CyclicBoundaryRecognizer20261002.firstDegree_eq_of_cyclic S.toLin'
        (Problem18DeterministicCyclicSweep20261001.cyclicVector S.toLin') hcyc
      change (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val=n at hd
      have hp:=Problem18CyclicBoundaryRecognizer20261002.annihilator_eq_charpoly_of_firstDegree
        S.toLin' (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 hd
      refine ⟨by simpa [P,hp] using hs,hd,?_⟩
      intro hc0
      apply hdet
      rw [Matrix.det_eq_sign_charpoly_coeff]
      have : S.charpoly.coeff 0=0 := by simpa [P,hp] using hc0
      rw [this,mul_zero]
  have hrun0:=hsq.seq (hzero.seq (heq.seq hfin))
  have hrun : Run B (program F n) σ τ (cost F n) := by
    change Run B ((Problem18IMPBoundaryFinalSquarefree20261002.program F n).seq
      (zeroProgram.seq ((equalityProgram F n).seq (finishProgram n)))) σ τ (cost F n)
    apply hrun0.mono
    unfold cost
    simp only [Expr.size]
    omega
  refine ⟨τ,hrun,hτ,haccept.trans hsem,hti.trans (hEq.inp.trans (hzi.trans hsi)),
    hto.trans (hEq.out.trans (hzo.trans hso))⟩

end Mathproof.Problem18IMPBoundaryNativeRecognizer20261002
end

-- Module 1014/1686: Mathproof.Meta.Problem18IMPBoundaryDispatchAdapter20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18IMPBoundaryDispatchAdapter20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002 Problem18ClaudeIMPSlots20261001
open Problem18DimensionOneBoundary20260930
open Problem18TensorSorting20261001 Problem18TypedSourceCheck20261001
open Problem18BoundaryRawChecks20261001 Problem18EncodedSourceCheck20261001
open Problem18EncodedSourceDispatchMachine20261001

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K)

/-- The complete deterministic boundary recognizer: initialize and execute the
cyclic sweep, compute the final annihilator, test squarefreeness and its
constant coefficient, and return the frozen boundary Boolean. -/
noncomputable def program (n : Nat) : Com :=
  .seq (Problem18IMPBoundarySweepController20261002.program n)
    (Problem18IMPBoundaryNativeRecognizer20261002.program F n)

noncomputable def cost (n : Nat) : Nat :=
  Problem18IMPBoundarySweepController20261002.cost F n+
    Problem18IMPBoundaryNativeRecognizer20261002.cost F n

/-- End-to-end native boundary recognition from the persistent matrix layout.
No precomputed cyclic vector, characteristic polynomial, determinant, gcd or
squarefree flag is supplied by the caller. -/
theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : Core F B S σ) (hb : WordBounds B n F.e) :
    ∃τ,Run B (program F n) σ τ (cost F n) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (slots n) B τ ∧
      (τ.vars Problem18IMPBoundaryNativeRecognizer20261002.resultReg=1 ↔
        S.det≠0 ∧ Squarefree S.charpoly) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  letI : BEq K := instBEqOfDecidableEq
  obtain ⟨ξ,hsweep,hξ,-,-,hsi,hso⟩:=
    Problem18IMPBoundarySweepController20261002.program_run F h hb
  obtain ⟨τ,hcheck,hτ,hresult,hti,hto⟩:=
    Problem18IMPBoundaryNativeRecognizer20261002.program_run F hξ hb
  refine ⟨τ,?_,hτ,?_,hti.trans hsi,hto.trans hso⟩
  · simpa only [program,cost] using hsweep.seq hcheck
  · exact hresult.trans
      (Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_correct S)

/-- The exact Gram matrix tested by the first singleton-axis branch. -/
def boundaryGram {b c : Nat} (unitary : Bool) (q : Nat)
    (A : RectTensor 1 b c K) : Matrix (Fin b) (Fin b) K :=
  if unitary then
    ((matrixOf A).map (fun x => (Problem18BinaryPower20260930.binaryPower x q).1)).transpose * matrixOf A
  else (matrixOf A).transpose * matrixOf A

/-- On an already sorted singleton-axis source, the complete native program
returns exactly the typed source predicate used by the root. -/
theorem program_run_sorted_source {W B b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor 1 b c K} {σ : Env}
    (hcore : Core F W (boundaryGram u q A) σ)
    (hw : WordBounds W b F.e) (hB : B≤b) (hbc : b≤ c) :
    ∃τ,Run W (program F b) σ τ (cost F b) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (slots b) W τ ∧
      (τ.vars Problem18IMPBoundaryNativeRecognizer20261002.resultReg=1 ↔
        sortedCheck B u q A=true) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hresult,hi,ho⟩:=program_run F hcore hw
  refine ⟨τ,hr,hτ,?_,hi,ho⟩
  rw [hresult]
  have hs : sortedCheck B u q A=
      Problem18BoundaryRawChecks20261001.firstCheck u q A := by
    simp [sortedCheck,show ¬b<B by omega]
  rw [hs]
  unfold Problem18BoundaryRawChecks20261001.firstCheck
    Problem18BoundaryRawChecks20261001.orientedCheck
    Problem18BoundaryRawChecks20261001.rawCheck boundaryGram
  rw [if_pos hbc,Problem18BoundaryBooleanChecks20260930.regularCheck_correct]

/-- In the stable `abc` orientation the typed source predicate itself is the
same branch result, so no permutation adapter remains. -/
theorem program_run_source {W B b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor 1 b c K} {σ : Env}
    (hcore : Core F W (boundaryGram u q A) σ)
    (hw : WordBounds W b F.e) (hb : 0<b) (hB : B≤b) (hbc : b≤ c) :
    ∃τ,Run W (program F b) σ τ (cost F b) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (slots b) W τ ∧
      (τ.vars Problem18IMPBoundaryNativeRecognizer20261002.resultReg=1 ↔
        sourceCheck B u q A=true) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hresult,hi,ho⟩:=
    program_run_sorted_source F hcore hw hB hbc
  refine ⟨τ,hr,hτ,?_,hi,ho⟩
  have hoabc : sortOrder 1 b c=.abc := by simp [sortOrder,show 1≤b by omega,hbc]
  have heq : sourceCheck B u q A=sortedCheck B u q A := by
    unfold sourceCheck
    rw [hoabc]
    rfl
  rw [heq]
  exact hresult

end Mathproof.Problem18IMPBoundaryDispatchAdapter20261002
end

-- Module 1015/1686: Mathproof.Meta.Problem18IMPBoundaryOrientationAdapter20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18IMPBoundaryOrientationAdapter20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002
open Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18TypedSourceCheck20261001
open Problem18IMPBoundaryDispatchAdapter20261002

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K)

/-- Reindex the sorted tensor along the proof that its first dimension is the
singleton boundary dimension.  This is only a type cast; the six concrete
coefficient permutations are performed by the tensor-gather program. -/
def sortedBoundaryTensor {a b c : Nat} (o : Order) (A : RectTensor a b c K)
    (h : (shape o a b c).1=1) :
    RectTensor 1 (shape o a b c).2.1 (shape o a b c).2.2 K := by
  rw [←h]
  exact tensorEquiv o A

/-- Casting the sorted first axis to `Fin 1` does not change the frozen sorted predicate. -/
theorem sortedCheck_sortedBoundaryTensor {a b c : Nat} (B : Nat) (u : Bool) (q : Nat)
    (A : RectTensor a b c K)
    (h : (shape (sortOrder a b c) a b c).1=1) :
    sortedCheck B u q (tensorEquiv (sortOrder a b c) A)=
      sortedCheck B u q (sortedBoundaryTensor (sortOrder a b c) A h) := by
  revert h
  cases ho : sortOrder a b c <;> intro h <;>
    simp only [shape] at h ⊢ <;> cases h <;> rfl

/-- The native boundary program is independent of which original axis was the
singleton axis.  Once the fixed six-way gather has installed the sorted Gram,
its result is exactly the root source predicate for every orientation. -/
theorem program_run_source_all_orientations {W B a b c : Nat} {u : Bool} {q : Nat}
    {A : RectTensor a b c K} {σ : Env}
    (hfirst : (shape (sortOrder a b c) a b c).1=1)
    (hcore : Core F W
      (boundaryGram u q (sortedBoundaryTensor (sortOrder a b c) A hfirst)) σ)
    (hw : WordBounds W (shape (sortOrder a b c) a b c).2.1 F.e)
    (hB : B≤(shape (sortOrder a b c) a b c).2.1) :
    ∃τ,Run W (program F (shape (sortOrder a b c) a b c).2.1) σ τ
        (Problem18IMPBoundaryDispatchAdapter20261002.cost F
          (shape (sortOrder a b c) a b c).2.1) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (slots (shape (sortOrder a b c) a b c).2.1) W τ ∧
      (τ.vars Problem18IMPBoundaryNativeRecognizer20261002.resultReg=1 ↔
        sourceCheck B u q A=true) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hs:=sorted_shape a b c
  have hbc : (shape (sortOrder a b c) a b c).2.1≤
      (shape (sortOrder a b c) a b c).2.2 := hs.2
  obtain ⟨τ,hr,hτ,hresult,hi,ho⟩:=
    program_run_sorted_source F hcore hw hB hbc
  refine ⟨τ,hr,hτ,?_,hi,ho⟩
  have heq : sourceCheck B u q A=
      sortedCheck B u q (sortedBoundaryTensor (sortOrder a b c) A hfirst) := by
    unfold sourceCheck
    exact sortedCheck_sortedBoundaryTensor B u q A hfirst
  rw [heq]
  exact hresult

end Mathproof.Problem18IMPBoundaryOrientationAdapter20261002
end

-- Module 1016/1686: Mathproof.Meta.Problem18IMPTensorGatherStoreRefinement20261002
section
/-! All-orientation singleton-boundary matrix installation. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18IMPTensorGatherStoreRefinement20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18IMPTensorGatherStore20261002
open Problem18IMPTensorGatherStoreMatrix20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18DimensionOneBoundary20260930

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

/-- The gathered canonical buffer decodes to the matrix of the sorted
singleton-axis tensor for every original axis order. -/
theorem boundary_matrix_after_gather {B a b c : Nat} (σ : Env)
    (sourceBase targetBase : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (A : RectTensor a b c K)
    (hfirst : (shape (sortOrder a b c) a b c).1=1)
    (hl : (parameters sourceBase (sortOrder a b c) a b c F.e).loaded σ)
    (hp : (parameters sourceBase (sortOrder a b c) a b c F.e).bounded B)
    (hn : a*b*c*F.e<B) (hN : σ.vars total=a*b*c*F.e)
    (htarget : σ.vars dest=targetBase)
    (hdest : targetBase+a*b*c*F.e≤(σ.arrs canonical.mem).length)
    (hfit : sourceBase+a*b*c*F.e≤(σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length<B)
    (hdestWord : (σ.arrs canonical.mem).length<B)
    (hv : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<B)
    (hmem : ∀x<a*b*c*F.e,
      (σ.arrs memory).getD (sourceBase+x) 0=(tensorCoordinates F A).getD x 0) :
    ∃τ,Run B Problem18IMPTensorGatherStore20261002.routine σ τ
        (210*(a*b*c*F.e+1)) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ targetBase
        (shape (sortOrder a b c) a b c).2.2
        (shape (sortOrder a b c) a b c).2.1=
      matrixOf (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A hfirst) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hcells,-,-,hi,ho⟩:=
    tensor_gather_store_run F σ sourceBase targetBase (sortOrder a b c)
      ha hb hc A hl hp hn hN htarget hdest hfit hsourceWord hdestWord hv hmem
  refine ⟨τ,hr,?_,hi,ho⟩
  apply matrix_eq_matrixOf F
  intro x hx
  rw [hcells x]
  · revert hfirst
    cases ho' : sortOrder a b c <;> intro hfirst <;>
      simp only [shape] at hfirst ⊢ <;> cases hfirst <;> rfl
  · rw [←shape_product (sortOrder a b c) a b c]
    rw [hfirst]
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hx

end Mathproof.Problem18IMPTensorGatherStoreRefinement20261002
end

-- Module 1017/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGather20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixGather20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldAddition20261001
open Problem18IMPTensorGather20261002 Problem18IMPTensorGatherStore20261002
open Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem state_valid {B n : Nat} {σ : Env} (p : Parameters)
    (h : ValidMemory F B σ)
    (hout : σ.vars dest+n ≤ (σ.arrs canonical.mem).length)
    (hmod : σ.vars dest+n ≤ σ.vars canonical.modBase ∨
      σ.vars canonical.modBase+F.e ≤ σ.vars dest)
    (hval : ∀j < n,value p σ j < F.p) : ValidMemory F B (Problem18IMPTensorGatherStore20261002.state p σ n) := by
  let τ:=Problem18IMPTensorGatherStore20261002.state p σ n
  have hlen:(τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length:=by
    simp [τ,Problem18IMPTensorGatherStore20261002.state,pointState,names,writeValues_length]
  have hreg (x : String) (hx : x≠index) : τ.vars x=σ.vars x:=by
    simp [τ,Problem18IMPTensorGatherStore20261002.state,pointState,names,hx]
  refine {
    degree := (hreg canonical.e (by decide)).trans h.degree
    prime := (hreg canonical.p (by decide)).trans h.prime
    arithmetic_word := h.arithmetic_word
    inverse_word := h.inverse_word
    memory_word := by rw [hlen];exact h.memory_word
    scratch_word := by simpa [τ,Problem18IMPTensorGatherStore20261002.state,pointState,names,canonical] using h.scratch_word
    scratch_fit := by simpa [τ,Problem18IMPTensorGatherStore20261002.state,pointState,names,canonical] using h.scratch_fit
    modulus_fit := by rw [hreg canonical.modBase (by decide),hlen];exact h.modulus_fit
    modulus_value := ?_
    coefficients := ?_ }
  · intro i
    unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
    change (τ.arrs canonical.mem).getD (τ.vars canonical.modBase+i.val) 0=_
    rw [hreg canonical.modBase (by decide)]
    change (writeValues (σ.arrs canonical.mem) (σ.vars dest) (value p σ) n).getD
      (σ.vars canonical.modBase+i.val) 0=(F.modulus i).val
    rw [writeValues_outside]
    · exact h.modulus_value i
    · have hi:=i.isLt;have hf:=h.modulus_fit;omega
    · have hi:=i.isLt
      rcases hmod with hh|hh
      · right;omega
      · left;omega
  · intro j hj
    rw [hlen] at hj
    change (writeValues (σ.arrs canonical.mem) (σ.vars dest) (value p σ) n).getD j 0 < F.p
    by_cases hsep:j < σ.vars dest ∨ σ.vars dest+n ≤ j
    · rw [writeValues_outside _ _ _ _ _ hj hsep]
      exact h.coefficients j hj
    · push Not at hsep
      obtain ⟨k,hk,rfl⟩:∃k < n,j=σ.vars dest+k:=by exact ⟨j-σ.vars dest,by omega,by omega⟩
      rw [writeValues_inside _ _ _ _ _ hout hk]
      exact hval k hk

theorem run {B S n : Nat} {WS : String} (p : Parameters) (σ : Env)
    (hl : p.loaded σ) (hp : p.bounded B) (hn : n < B) (hN : σ.vars total=n)
    (hv : ValidMemory F B σ) (hs : Slots F canonical WS S B σ) (hwsi : WS≠index)
    (hdest : σ.vars dest+n ≤ (σ.arrs canonical.mem).length)
    (hsource : ∀x < n,p.at x < (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length < B)
    (hvalues : ∀x < (σ.arrs memory).length,(σ.arrs memory).getD x 0 < F.p)
    (hmod : σ.vars dest+n ≤ σ.vars canonical.modBase ∨
      σ.vars canonical.modBase+F.e ≤ σ.vars dest) :
    ∃τ,Run B Problem18IMPTensorGatherStore20261002.routine σ τ (210*(n+1)) ∧ ValidMemory F B τ ∧ Slots F canonical WS S B τ ∧
      (∀j < n,(τ.arrs canonical.mem).getD (σ.vars dest+j) 0=value p σ j) ∧
      (∀j < (σ.arrs canonical.mem).length,(j < σ.vars dest ∨ σ.vars dest+n ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x≠index → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → τ.arrs a=σ.arrs a) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hpB:F.p < B:=by have hh:=hv.arithmetic_word;nlinarith
  obtain ⟨hr,hcells,hsrc,hother,hi,ho⟩:=routine_run p σ hl hp hn hN hdest hsource
    hsourceWord hv.memory_word (fun x hx=>(hvalues x hx).trans hpB)
  let τ:=Problem18IMPTensorGatherStore20261002.state p σ n
  have hτ:ValidMemory F B τ:=state_valid F p hv hdest hmod (fun j hj=>hvalues _ (hsource j hj))
  have hregs (x : String) (hx : x≠index):τ.vars x=σ.vars x:=by simp [τ,Problem18IMPTensorGatherStore20261002.state,pointState,names,hx]
  have hlen (arr : String):(τ.arrs arr).length=(σ.arrs arr).length:=(run_frame hr).2.2.1 arr
  have hb:Base F canonical B τ:=by
    refine ⟨hs.base.names,hτ.degree,hτ.prime,hτ.arithmetic_word,hτ.inverse_word,hτ.memory_word,
      hτ.scratch_word,?_,?_,hτ.modulus_value,?_,hs.base.priv⟩
    · rw [hlen];exact hs.base.scratch_fit
    · rw [hregs canonical.modBase (by decide),hlen];exact hs.base.modulus_fit
    · rw [hregs canonical.exp (by decide)];exact hs.base.exp_word
  have hslots:Slots F canonical WS S B τ:=by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hτ hb hs.ws_reg
    · rw [hregs WS hwsi,hlen];exact hs.fit
    · rw [hregs WS hwsi,hregs canonical.modBase (by decide)];exact hs.modulus_apart
    · exact hs.slots_word
  refine ⟨τ,hr,hτ,hslots,hcells,?_,hregs,hother,hi,ho⟩
  intro j hj hsep
  change (writeValues (σ.arrs canonical.mem) (σ.vars dest) (value p σ) n).getD j 0=_
  exact writeValues_outside _ _ _ _ _ hj hsep

end Mathproof.Problem18P34AssemblyMatrixGather20261003
end

