/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0813

@[expose] public section
set_option linter.all false

-- Module 707/1686: Mathproof.Meta.Problem18CoordinateArithmetic20261002
section
/-! Field-independent executable coefficient arithmetic. All intermediate
Horner and binary-power buffers are materialized vectors. Malformed numeric
parameters still produce total computations; semantic theorems require exactly
the root's existing FieldPresentation, not a field reconstructed by an oracle. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18CoordinateArithmetic20261002
open Problem18AllFormatRoot20260930 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldAddition20261001 Problem18IMPFieldMultiplication20261001

abbrev Coeff (e : Nat) := Vector Nat e
def get {e : Nat} (v : Coeff e) (j : Nat) : Nat := v.toList.getD j 0
def zero (e : Nat) : Coeff e := Vector.ofFn fun _=>0
def one (p e : Nat) : Coeff e := Vector.ofFn fun i=>if i.val=0 then 1%p else 0
def point {e : Nat} (op : PointOp) (p : Nat) (v w : Coeff e) : Coeff e :=
  Vector.ofFn fun i=>pointValue op p (get v i.val) (get w i.val)

def productStages (p e : Nat) (modulus lhs rhs : Coeff e) : Nat → Coeff e
  | 0 => zero e
  | t+1 =>
    let acc:=productStages p e modulus lhs rhs t
    Vector.ofFn fun i=>hornerStep p e (get modulus) (get acc) (get rhs)
      (get lhs (e-1-t)) i.val

def mul (p e : Nat) (modulus lhs rhs : Coeff e) : Coeff e :=
  productStages p e modulus lhs rhs e

def powBits (p e : Nat) (modulus x : Coeff e) : List Bool → Coeff e
  | [] => one p e
  | b::bs =>
    let r:=powBits p e modulus x bs
    let s:=mul p e modulus r r
    if b then mul p e modulus s x else s

def power (p e : Nat) (modulus x : Coeff e) (n : Nat) : Coeff e :=
  powBits p e modulus x n.bits
def inverse (p e : Nat) (modulus x : Coeff e) : Coeff e :=
  power p e modulus x (2*p^e-3)
def isZero {e : Nat} (x : Coeff e) : Bool := x.toList.all (fun n=>n==0)

theorem get_ofFn {e : Nat} (f : Fin e→Nat) (i : Fin e) :
    get (Vector.ofFn f) i.val=f i := by
  simp [get,List.getD_eq_getElem?_getD,i.isLt]

theorem get_zero {e : Nat} (j : Nat) : get (zero e) j=0 := by
  by_cases hj : j<e
  · exact get_ofFn _ ⟨j,hj⟩
  · exact List.getD_eq_default _ _ (by simpa [zero] using Nat.le_of_not_gt hj)

/-- The materialized buffer agrees with the independently proved arithmetic
recurrence at every in-range cell. -/
theorem productStages_get (p e : Nat) (modulus lhs rhs : Coeff e) (t : Nat) (i : Fin e) :
    get (productStages p e modulus lhs rhs t) i.val=
      hornerCoeffs p e (get modulus) (get lhs) (get rhs) t i.val := by
  induction t generalizing i with
  | zero => exact get_zero i.val
  | succ t ih =>
    rw [productStages,get_ofFn,hornerCoeffs]
    unfold hornerStep shiftValue
    have he : 0<e := Nat.zero_lt_of_lt i.isLt
    have hlast := ih ⟨e-1,by omega⟩
    rw [hlast]
    split_ifs with hi
    · rfl
    · rw [ih ⟨i.val-1,by omega⟩]

variable {K : Type} [Field K] (F : FieldPresentation K)

def decodeVector (v : Coeff F.e) : K := decode F (fun i=>get v i.val)
def canonicalVector (v : Coeff F.e) : Prop := ∀i : Fin F.e,get v i.val<F.p
def modulusVector : Coeff F.e := Vector.ofFn fun i=>(F.modulus i).val
def coordinates (x : K) : Coeff F.e := Vector.ofFn fun i=>(F.coordinate x i).val

theorem decode_coordinates (x : K) : decodeVector F (coordinates F x)=x := by
  simp only [decodeVector,coordinates,get_ofFn]
  exact Problem18IMPFieldPresentation20261001.decode_coordinates F x

theorem zero_canonical : canonicalVector F (zero F.e) := by
  intro i; rw [get_zero]; exact F.prime.pos

theorem decode_zero : decodeVector F (zero F.e)=0 := by
  simp [decodeVector,decode,get_zero]

theorem decode_one : decodeVector F (one F.p F.e)=1 := by
  have h0 : (0:Nat)<F.e := F.degree_pos
  simp only [decodeVector,decode,one,get_ofFn]
  rw [Finset.sum_eq_single (⟨0,h0⟩ : Fin F.e)]
  · simp [Nat.mod_eq_of_lt F.prime.one_lt]
  · intro i _ hi
    have hi' : i.val≠0 := fun he=>hi (Fin.ext he)
    simp [hi']
  · simp

theorem decode_point (op : PointOp) (v w : Coeff F.e)
    (hv : canonicalVector F v) (hw : canonicalVector F w) :
    decodeVector F (point op F.p v w)=fieldValue op (decodeVector F v) (decodeVector F w) := by
  simp only [decodeVector,point,get_ofFn]
  exact decode_pointValue F op hv hw

theorem point_canonical (op : PointOp) (v w : Coeff F.e)
    (hv : canonicalVector F v) : canonicalVector F (point op F.p v w) := by
  intro i
  simp only [point,get_ofFn]
  exact pointValue_lt op F.prime.pos (hv i)

theorem decode_mul (v w : Coeff F.e) :
    decodeVector F (mul F.p F.e (modulusVector F) v w)=decodeVector F v*decodeVector F w := by
  letI : CharP K F.p := F.characteristic
  have hm : F.generator^F.e+weighted F.generator F.e (fun j=>(get (modulusVector F) j : K))=0 := by
    rw [weighted_decode]
    simpa [decode,modulusVector,get_ofFn] using F.modulus_spec
  have h := hornerCoeffs_mul F.p F.e F.generator (get (modulusVector F)) (get v) (get w)
    F.prime.pos F.degree_pos hm
  simpa only [weighted_decode,decodeVector,mul,productStages_get] using h

theorem mul_canonical (v w : Coeff F.e) :
    canonicalVector F (mul F.p F.e (modulusVector F) v w) := by
  intro i
  rw [mul,productStages_get]
  exact hornerCoeffs_canonical _ _ _ F.prime.pos _ _

theorem one_canonical : canonicalVector F (one F.p F.e) := by
  intro i
  simp only [one,get_ofFn]
  split_ifs
  · exact Nat.mod_lt _ F.prime.pos
  · exact F.prime.pos

theorem decode_powBits (x : Coeff F.e) (bs : List Bool) :
    decodeVector F (powBits F.p F.e (modulusVector F) x bs)=
      (decodeVector F x)^Problem18BinaryPower20260930.bitsValue bs := by
  induction bs with
  | nil => simpa [powBits,Problem18BinaryPower20260930.bitsValue] using decode_one F
  | cons b bs ih =>
    cases b <;> simp [powBits,decode_mul,ih,Problem18BinaryPower20260930.bitsValue,
      Nat.bit_val,Nat.mul_comm 2,pow_add,pow_mul,pow_two]

theorem decode_power (x : Coeff F.e) (n : Nat) :
    decodeVector F (power F.p F.e (modulusVector F) x n)=(decodeVector F x)^n := by
  rw [power,decode_powBits,Problem18BinaryPower20260930.bitsValue_bits]

theorem decode_inverse [Fintype K] (x : Coeff F.e) :
    decodeVector F (inverse F.p F.e (modulusVector F) x)=(decodeVector F x)⁻¹ := by
  rw [inverse,decode_power,←Problem18PresentationSize20260930.presentation_card F]
  exact Problem18IMPFieldPower20261001.finiteField_inverse_power _

theorem isZero_correct (x : Coeff F.e) (hx : canonicalVector F x) :
    isZero x=true ↔ decodeVector F x=0 := by
  have hi := decode_injective F hx (zero_canonical F)
  rw [show decode F (fun i=>get (zero F.e) i.val)=0 from decode_zero F] at hi
  rw [show decodeVector F x=decode F (fun i=>get x i.val) from rfl,hi]
  simp only [isZero,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h; funext i
    rw [get_zero]
    apply h
    rw [get,List.getD_eq_getElem _ 0 (by simpa using i.isLt)]
    exact List.getElem_mem _
  · intro h n hn
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hn
    have he := congrFun h ⟨j,by simpa using hj⟩
    rw [get_zero] at he
    change get x j=0 at he
    rw [get,List.getD_eq_getElem _ 0 hj] at he
    exact he

end Mathproof.Problem18CoordinateArithmetic20261002
end

-- Module 721/1686: Mathproof.Meta.Problem18CoordinateElimination20261002
section
/-! Gaussian span testing and compression directly on coefficient vectors.
These executable definitions contain no field instance or field enumeration.
They refine the existing certified elimination on every root presentation. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18CoordinateElimination20261002
open Problem18CoordinateArithmetic20261002 Problem18AllFormatRoot20260930
open Problem18IMPFieldPresentation20261001
abbrev Row (e n : Nat) := Vector (Coeff e) n

def findPivot {e n : Nat} (v : Row e n) : List (Fin n) → Option (Fin n)
  | [] => none
  | i::is => if isZero v[i.val] then findPivot v is else some i

def eliminate {e n : Nat} (p : Nat) (modulus : Coeff e) (i : Fin n)
    (v x : Row e n) : Row e n :=
  let a:=mul p e modulus x[i.val] (inverse p e modulus v[i.val])
  Vector.ofFn fun j=>point .sub p x[j.val] (mul p e modulus a v[j.val])

def reduce {e n : Nat} (p : Nat) (modulus : Coeff e) :
    List (Row e n) → Row e n → Row e n
  | [],x => x
  | v::vs,x =>
    match findPivot v (List.finRange n) with
    | none => reduce p modulus vs x
    | some i => let E:=eliminate p modulus i v
                reduce p modulus (vs.map E) (E x)
termination_by vs=>vs.length

def spanCheck {e n : Nat} (p : Nat) (modulus : Coeff e)
    (vs : List (Row e n)) (x : Row e n) : Bool :=
  let r:=reduce p modulus vs x
  (List.finRange n).all fun i=>isZero r[i.val]

def selectRows {e n : Nat} (p : Nat) (modulus : Coeff e)
    (chosen : List (Row e n)) : List (Row e n) → List (Row e n)
  | [] => chosen
  | v::vs => selectRows p modulus (if spanCheck p modulus chosen v then chosen else v::chosen) vs
def compress {e n : Nat} (p : Nat) (modulus : Coeff e) (vs : List (Row e n)) : List (Row e n) :=
  selectRows p modulus [] vs

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def decodeRow {n : Nat} (v : Row F.e n) : Vector K n := v.map (decodeVector F)
def CanonicalRow {n : Nat} (v : Row F.e n) : Prop :=
  ∀i : Fin n, canonicalVector F v[i.val]
def CanonicalRows {n : Nat} (vs : List (Row F.e n)) : Prop := ∀v∈vs,CanonicalRow F v

theorem read_decodeRow {n : Nat} (v : Row F.e n) (i : Fin n) :
    Problem18ArrayElimination20260929.read (decodeRow F v) i=decodeVector F v[i.val] := by
  simp [Problem18ArrayElimination20260929.read,decodeRow]

theorem findPivot_decode {n : Nat} (v : Row F.e n) (hv : CanonicalRow F v) (cs : List (Fin n)) :
    findPivot v cs=(Problem18ArrayElimination20260929.findPivot id (decodeRow F v) cs).1 := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    simp only [findPivot,Problem18ArrayElimination20260929.findPivot,id_eq,read_decodeRow]
    have hz := isZero_correct F v[i.val] (hv i)
    by_cases h : isZero v[i.val]=true
    · simp [h,hz.mp h,ih]
    · have hn : decodeVector F v[i.val]≠0 := fun hh=>h (hz.mpr hh)
      simp [h,hn]

theorem eliminate_decode {n : Nat} (i : Fin n) (v x : Row F.e n)
    (hv : CanonicalRow F v) (hx : CanonicalRow F x) :
    decodeRow F (eliminate F.p (modulusVector F) i v x)=
      Problem18ArrayElimination20260929.eliminateArray id i (decodeRow F v) (decodeRow F x) := by
  apply Vector.ext
  intro j hj
  simp only [decodeRow,Vector.getElem_map,eliminate,Vector.getElem_ofFn,
    Problem18ArrayElimination20260929.eliminateArray,
    Problem18ArrayElimination20260929.read,id_eq]
  rw [decode_point F .sub _ _ (hx ⟨j,hj⟩) (mul_canonical F _ _)]
  simp only [Problem18IMPFieldPresentation20261001.fieldValue,decode_mul,decode_inverse,div_eq_mul_inv,
    Vector.getElem_map]

theorem eliminate_canonical {n : Nat} (i : Fin n) (v x : Row F.e n)
    (hx : CanonicalRow F x) : CanonicalRow F (eliminate F.p (modulusVector F) i v x) := by
  intro j
  simp only [eliminate,Vector.getElem_ofFn]
  exact point_canonical F .sub _ _ (hx j)

theorem reduce_canonical {n : Nat} (vs : List (Row F.e n)) (x : Row F.e n)
    (hx : CanonicalRow F x) : CanonicalRow F (reduce F.p (modulusVector F) vs x) := by
  cases vs with
  | nil => simpa only [reduce] using hx
  | cons v vs =>
    simp only [reduce]
    split
    · exact reduce_canonical vs x hx
    · exact reduce_canonical _ _ (eliminate_canonical F _ _ _ hx)
termination_by vs.length

theorem reduce_decode {n : Nat} (vs : List (Row F.e n)) (x : Row F.e n)
    (hv : CanonicalRows F vs) (hx : CanonicalRow F x) :
    decodeRow F (reduce F.p (modulusVector F) vs x)=
      (Problem18ArrayElimination20260929.reduceArray (List.finRange n) id
        (vs.map (decodeRow F)) (decodeRow F x)).1 := by
  cases vs with
  | nil => simp [reduce,Problem18ArrayElimination20260929.reduceArray]
  | cons v vs =>
    have hv0 : CanonicalRow F v := hv v (by simp)
    have hvs : CanonicalRows F vs := fun w hw=>hv w (List.mem_cons_of_mem _ hw)
    have hp := findPivot_decode F v hv0 (List.finRange n)
    cases h : findPivot v (List.finRange n) with
    | none =>
      have hp' := hp.symm.trans h
      simp only [reduce,h,List.map_cons,Problem18ArrayElimination20260929.reduceArray,hp']
      exact reduce_decode vs x hvs hx
    | some i =>
      have hp' := hp.symm.trans h
      simp only [reduce,h,List.map_cons,Problem18ArrayElimination20260929.reduceArray,hp']
      have hE : CanonicalRows F (vs.map (eliminate F.p (modulusVector F) i v)) := by
        intro w hw
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
        exact eliminate_canonical F i v y (hvs y hy)
      rw [reduce_decode _ _ hE (eliminate_canonical F i v x hx),eliminate_decode F i v x hv0 hx]
      have hmap :
          (vs.map (eliminate F.p (modulusVector F) i v)).map (decodeRow F)=
          (vs.map (decodeRow F)).map
            (Problem18ArrayElimination20260929.eliminateArray id i (decodeRow F v)) := by
        rw [List.map_map,List.map_map]
        apply List.map_congr_left
        intro y hy
        exact eliminate_decode F i v y hv0 (hvs y hy)
      rw [hmap]
termination_by vs.length

theorem spanCheck_decode {n : Nat} (vs : List (Row F.e n)) (x : Row F.e n)
    (hv : CanonicalRows F vs) (hx : CanonicalRow F x) :
    spanCheck F.p (modulusVector F) vs x=
      (Problem18ArrayElimination20260929.spanCheck (vs.map (decodeRow F)) (decodeRow F x)).1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [spanCheck,List.all_eq_true,List.mem_finRange,forall_true_left,
    Problem18ArrayElimination20260929.spanCheck,decide_eq_true_eq,funext_iff,Pi.zero_apply]
  have hc := reduce_canonical F vs x hx
  simp_rw [isZero_correct F _ (hc _)]
  rw [←reduce_decode F vs x hv hx]
  simp only [read_decodeRow]

theorem selectRows_canonical {n : Nat} (chosen candidates : List (Row F.e n))
    (hc : CanonicalRows F chosen) (hv : CanonicalRows F candidates) :
    CanonicalRows F (selectRows F.p (modulusVector F) chosen candidates) := by
  induction candidates generalizing chosen with
  | nil => exact hc
  | cons v vs ih =>
    simp only [selectRows]
    apply ih
    · split_ifs
      · exact hc
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact hv _ (by simp)
        · exact hc w hw
    · exact fun w hw=>hv w (List.mem_cons_of_mem _ hw)

theorem selectRows_decode {n : Nat} (chosen candidates : List (Row F.e n))
    (hc : CanonicalRows F chosen) (hv : CanonicalRows F candidates) :
    (selectRows F.p (modulusVector F) chosen candidates).map (decodeRow F)=
      (Problem18PolynomialCompression20261001.selectRows (chosen.map (decodeRow F))
        (candidates.map (decodeRow F))).1 := by
  induction candidates generalizing chosen with
  | nil => rfl
  | cons v vs ih =>
    have hv0 := hv v (by simp)
    have hvs : CanonicalRows F vs := fun w hw=>hv w (List.mem_cons_of_mem _ hw)
    simp only [selectRows,List.map_cons,Problem18PolynomialCompression20261001.selectRows]
    rw [←spanCheck_decode F chosen v hc hv0]
    split_ifs
    · exact ih chosen hc hvs
    · exact ih (v::chosen) (by intro w hw; rcases List.mem_cons.mp hw with rfl|hw; exact hv0; exact hc w hw) hvs

theorem compress_decode {n : Nat} (vs : List (Row F.e n)) (hv : CanonicalRows F vs) :
    (compress F.p (modulusVector F) vs).map (decodeRow F)=
      (Problem18PolynomialCompression20261001.compress (vs.map (decodeRow F))).1 :=
  selectRows_decode F [] vs (by simp [CanonicalRows]) hv

theorem compress_length {n : Nat} (vs : List (Row F.e n)) (hv : CanonicalRows F vs) :
    (compress F.p (modulusVector F) vs).length≤n := by
  rw [←List.length_map (f:=decodeRow F),compress_decode F vs hv]
  exact Problem18PolynomialCompression20261001.compress_length _

end Mathproof.Problem18CoordinateElimination20261002
end

-- Module 727/1686: Mathproof.Meta.Problem18EliminationCost20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18EliminationCost20260929
open Problem18ArrayElimination20260929 Problem18EliminationWords20260929
open Problem18ComputableWordCore20260929
variable {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}

/-- A field-operation budget for one membership test, including every stored
matrix-word evaluation. L bounds retained words and W bounds word lengths. -/
def testBudget (n L W : ℕ) : ℕ :=
  L * (n * n) + (2 * (n * n) + 1) * L ^ 2 + n * n +
    (L + 1) * W * (2 * n ^ 3)

end Problem18EliminationCost20260929
end

-- Module 728/1686: Mathproof.Meta.Problem18EliminationGeneration20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Narrow proof transplants from FiniteFieldOrthogonalUnitaryTI.lean,
SHA-256 f82e7184a06949d1d219d2d72a43dabf27b17ce42da645d57aee936b6cc4c4ea,
original lines 5416-5742. Reuses the transcribed core definitions.
-/
namespace Problem18EliminationGeneration20260929
open Problem18ComputableWordCore20260929 Problem18EliminationWords20260929
open Problem18EliminationCost20260929
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K]
section WordClosure
variable {A t : Type*} [Ring A] [Algebra K A]

/-- A subspace containing one and closed under left multiplication by the
generators contains the entire generated algebra. -/
theorem generated_algebra_le_of_left_closed
    (S : t → A) (V : Submodule K A) (h1 : (1 : A) ∈ V)
    (hclosed : ∀ a x, x ∈ V → S a * x ∈ V) :
    (Algebra.adjoin K (Set.range S)).toSubmodule ≤ V := by
  intro x hx
  have h : ∀ y, y ∈ V → x * y ∈ V := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact hclosed a
    | algebraMap r =>
      intro y hy
      simpa only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using V.smul_mem r hy
    | add x y hx hy ihx ihy =>
      intro z hz
      simpa only [add_mul] using V.add_mem (ihx z hz) (ihy z hz)
    | mul x y hx hy ihx ihy =>
      intro z hz
      simpa only [mul_assoc] using ihx (y*z) (ihy z hz)
  simpa only [mul_one] using h 1 h1

/-- Explicit rounds of adjoining all generator-times-current-space products. -/
noncomputable def algebraWordSpace (S : t → A) : ℕ → Submodule K A
  | 0 => Submodule.span K {1}
  | k+1 => algebraWordSpace S k ⊔
      ⨆ a, (algebraWordSpace S k).map (LinearMap.mulLeft K (S a))

theorem algebraWordSpace_step (S : t → A) (k : ℕ) :
    algebraWordSpace (K := K) S k ≤ algebraWordSpace (K := K) S (k+1) := le_sup_left

theorem algebraWordSpace_mono (S : t → A) : Monotone (algebraWordSpace (K := K) S) :=
  monotone_nat_of_le_succ (algebraWordSpace_step (K := K) S)

theorem one_mem_algebraWordSpace (S : t → A) (k : ℕ) : (1 : A) ∈ algebraWordSpace (K := K) S k :=
  algebraWordSpace_mono (K := K) S (Nat.zero_le k) (Submodule.subset_span (by simp))

theorem generator_mul_mem_wordSpace (S : t → A) (k : ℕ) (a : t) (x : A)
    (hx : x ∈ algebraWordSpace (K := K) S k) : S a * x ∈ algebraWordSpace (K := K) S (k+1) := by
  apply (le_sup_right : (⨆ a, (algebraWordSpace (K := K) S k).map (LinearMap.mulLeft K (S a))) ≤ _)
  apply (le_iSup (fun a => (algebraWordSpace (K := K) S k).map (LinearMap.mulLeft K (S a))) a)
  exact ⟨x,hx,rfl⟩

theorem algebraWordSpace_le_adjoin (S : t → A) (k : ℕ) :
    algebraWordSpace (K := K) S k ≤ (Algebra.adjoin K (Set.range S)).toSubmodule := by
  induction k with
  | zero =>
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (Algebra.adjoin K (Set.range S)).one_mem
  | succ k ih =>
    apply sup_le ih
    apply iSup_le
    intro a y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact (Algebra.adjoin K (Set.range S)).mul_mem (Algebra.subset_adjoin ⟨a,rfl⟩) (ih hx)

/-- Stabilization is sufficient for equality with the generated algebra. -/
theorem algebraWordSpace_stable (S : t → A) (k : ℕ)
    (h : algebraWordSpace (K := K) S (k+1) = algebraWordSpace (K := K) S k) :
    algebraWordSpace (K := K) S k = (Algebra.adjoin K (Set.range S)).toSubmodule := by
  apply le_antisymm (algebraWordSpace_le_adjoin S k)
  apply generated_algebra_le_of_left_closed S _ (one_mem_algebraWordSpace (K := K) S k)
  intro a x hx
  rw [← h]
  exact generator_mul_mem_wordSpace (K := K) S k a x hx

variable [FiniteDimensional K A]

/-- A strict-growth bound for the explicit search spaces. -/
theorem algebraWordSpace_finrank_growth (S : t → A)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤) (k : ℕ)
    (hk : algebraWordSpace (K := K) S k ≠ ⊤) : k ≤ Module.finrank K (algebraWordSpace (K := K) S k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hprev : algebraWordSpace (K := K) S k ≠ ⊤ := by
      intro he
      apply hk
      exact top_unique (he ▸ algebraWordSpace_step (K := K) S k)
    have hstrict : algebraWordSpace (K := K) S k < algebraWordSpace (K := K) S (k+1) := by
      apply lt_of_le_of_ne (algebraWordSpace_step (K := K) S k)
      intro he
      have hs := algebraWordSpace_stable S k he.symm
      rw [hgen] at hs
      exact hprev hs
    have hr := Submodule.finrank_lt_finrank_of_lt hstrict
    have hi := ih hprev
    omega

/-- Every generating family fills a finite-dimensional algebra after at most
one more than its dimension rounds, without any unproved termination premise. -/
theorem algebraWordSpace_full (S : t → A) (hgen : Algebra.adjoin K (Set.range S) = ⊤) :
    algebraWordSpace (K := K) S (Module.finrank K A + 1) = ⊤ := by
  by_contra h
  have hg := algebraWordSpace_finrank_growth S hgen _ h
  have hb := Submodule.finrank_le (algebraWordSpace (K := K) S (Module.finrank K A + 1))
  omega
end WordClosure

variable {i t : Type*} [Fintype i] [DecidableEq i]

theorem selectedWordSpan_cons (S : t → Matrix i i K) (w : List t) (ws : List (List t)) :
    selectedWordSpan S (w :: ws) = Submodule.span K {matrixWord S w} ⊔ selectedWordSpan S ws := by
  have he : matrixWord S '' {v | v ∈ w :: ws} = insert (matrixWord S w) (matrixWord S '' {v | v ∈ ws}) := by
    ext x
    simp [eq_comm]
  unfold selectedWordSpan
  rw [he, Submodule.span_insert]

theorem selectedWordSpan_step (S : t → Matrix i i K) (w : List t) (ws : List (List t)) :
    selectedWordSpan S (if matrixWord S w ∈ selectedWordSpan S ws then ws else w :: ws) =
      Submodule.span K {matrixWord S w} ⊔ selectedWordSpan S ws := by
  classical
  split_ifs with h
  · exact (sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)).symm
  · exact selectedWordSpan_cons S w ws

theorem selectWords_span (S : t → Matrix i i K) (chosen candidates : List (List t)) :
    selectedWordSpan S (selectWords S chosen candidates) =
      selectedWordSpan S chosen ⊔ selectedWordSpan S candidates := by
  classical
  induction candidates generalizing chosen with
  | nil => simp [selectWords, selectedWordSpan]
  | cons w tail ih =>
    change selectedWordSpan S (selectWords S
      (if matrixWord S w ∈ selectedWordSpan S chosen then chosen else w :: chosen) tail) = _
    rw [ih, selectedWordSpan_step, selectedWordSpan_cons]
    ac_rfl

theorem matrixWordSpace_full (S : t → Matrix i i K)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤) :
    algebraWordSpace (K := K) S ((Fintype.card i)^2 + 1) = ⊤ := by
  simpa only [Module.finrank_matrix, Module.finrank_self, mul_one, pow_two] using
    algebraWordSpace_full S hgen

theorem generatorWordCandidates_span (S : Fin m → Matrix i i K) (ws : List (List (Fin m))) :
    selectedWordSpan S (generatorWordCandidates ws) =
      ⨆ a, (selectedWordSpan S ws).map (LinearMap.mulLeft K (S a)) := by
  have he : matrixWord S '' {w | w ∈ generatorWordCandidates ws} =
      ⋃ a : Fin m, (LinearMap.mulLeft K (S a)) '' (matrixWord S '' {w | w ∈ ws}) := by
    ext X
    simp only [generatorWordCandidates, Set.mem_image, Set.mem_ofPred_eq, List.mem_flatMap,
      List.mem_ofFn, Set.mem_iUnion, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨w, ⟨v,hv,a,rfl⟩,rfl⟩
      exact ⟨a,matrixWord S v,⟨v,hv,rfl⟩,rfl⟩
    · rintro ⟨a,Y,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨a::v,⟨v,hv,a,rfl⟩,rfl⟩
  unfold selectedWordSpan
  rw [he, Submodule.span_iUnion]
  congr 1
  funext a
  exact (Submodule.map_span _ _).symm

theorem wordBasisSearch_span (S : Fin m → Matrix i i K) (k : ℕ) :
    selectedWordSpan S (wordBasisSearch S k) = algebraWordSpace (K := K) S k := by
  induction k with
  | zero =>
    rw [wordBasisSearch, selectWords_span]
    simp [selectedWordSpan, matrixWord, algebraWordSpace]
  | succ k ih =>
    rw [wordBasisSearch, selectWords_span, generatorWordCandidates_span, ih, algebraWordSpace]

theorem wordBasisSearch_full (S : Fin m → Matrix i i K)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤) :
    selectedWordSpan S (wordBasisSearch S ((Fintype.card i)^2+1)) = ⊤ := by
  rw [wordBasisSearch_span, matrixWordSpace_full S hgen]

end Problem18EliminationGeneration20260929
end

-- Module 729/1686: Mathproof.Meta.Problem18CountedAlgebra20261001
section
namespace Mathproof.Problem18CountedAlgebra20261001
open Matrix Problem18EliminationWords20260929 Problem18EliminationCost20260929

open Problem18ExecutableAlgebra20261001 Problem18MatrixSpanCheck20261001
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

open FiniteFieldOrthogonalUnitaryTI in
/-- Strict growth until the actual generated algebra is reached, even for nongenerating inputs. -/
theorem wordSpace_growth (S : Fin m→Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : algebraWordSpace (K:=K) S k≠(Algebra.adjoin K (Set.range S)).toSubmodule) :
    k≤Module.finrank K (algebraWordSpace (K:=K) S k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hp : algebraWordSpace (K:=K) S k≠(Algebra.adjoin K (Set.range S)).toSubmodule := by
      intro he
      apply hk
      apply le_antisymm (algebraWordSpace_le_adjoin S (k+1))
      rw [←he]
      exact algebraWordSpace_step S k
    have hlt : algebraWordSpace (K:=K) S k<algebraWordSpace (K:=K) S (k+1) := by
      apply lt_of_le_of_ne (algebraWordSpace_step S k)
      intro he
      exact hp (algebraWordSpace_stable S k he.symm)
    have hr:=Submodule.finrank_lt_finrank_of_lt hlt
    have hi:=ih hp
    omega

open FiniteFieldOrthogonalUnitaryTI in
/-- Full exact basis-closure output, with no hypothesis that S generates all matrices. -/
theorem wordSearch_exact_span (S : Fin m→Matrix (Fin n) (Fin n) K) :
    selectedWordSpan S (wordSearch S (n^2+1))=(Algebra.adjoin K (Set.range S)).toSubmodule := by
  rw [wordSearch_eq,wordBasisSearch_span]
  by_contra h
  have hg:=wordSpace_growth S (n^2+1) h
  have hb:=Submodule.finrank_le (algebraWordSpace (K:=K) S (n^2+1))
  simp only [Module.finrank_matrix,Module.finrank_self,Fintype.card_fin,mul_one] at hb
  nlinarith

end Mathproof.Problem18CountedAlgebra20261001
end

-- Module 773/1686: Mathproof.Meta.Problem18IMPAlgebraGenerationReference20261001
section
namespace Mathproof.Problem18IMPAlgebraGenerationReference20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18Elimination20260929 Problem18ArrayElimination20260929
open Problem18EliminationWords20260929 Problem18PolynomialCompression20261001
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

def tableSpan (vs : List (Vector K (n*n))) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K {M | M∈vs.map unpack}

def products (S : Fin m→Matrix (Fin n) (Fin n) K) (vs : List (Vector K (n*n))) :=
  vs.flatMap fun v=>List.ofFn fun i=>pack (S i*unpack v)

def basisTable (S : Fin m→Matrix (Fin n) (Fin n) K) : ℕ→List (Vector K (n*n))
  | 0 => (compress [pack 1]).1
  | k+1 => let vs:=basisTable S k; (compress (vs++products S vs)).1

theorem tableSpan_map (vs : List (Vector K (n*n))) :
    tableSpan vs=(rowSpan (K:=K) (vs.map read)).map encoding.symm.toLinearMap := by
  rw [tableSpan,rowSpan,Submodule.map_span]
  congr 1
  ext M
  simp only [Set.mem_setOf_eq,List.mem_map,Set.mem_image,unpack]
  constructor
  · rintro ⟨v,hv,hM⟩; exact ⟨read v,⟨v,hv,rfl⟩,hM⟩
  · rintro ⟨x,⟨v,hv,rfl⟩,hM⟩; exact ⟨v,hv,hM⟩

theorem tableSpan_compress (vs : List (Vector K (n*n))) :
    tableSpan (compress vs).1=tableSpan vs := by
  rw [tableSpan_map,tableSpan_map,compress_span]

theorem tableSpan_append (vs ws : List (Vector K (n*n))) :
    tableSpan (vs++ws)=tableSpan vs⊔tableSpan ws := by
  unfold tableSpan
  rw [List.map_append]
  have he : {M | M∈vs.map unpack++ws.map unpack}={M | M∈vs.map unpack}∪{M | M∈ws.map unpack} := by ext M; simp
  rw [he,Submodule.span_union]

theorem products_span (S : Fin m→Matrix (Fin n) (Fin n) K) (vs : List (Vector K (n*n))) :
    tableSpan (products S vs)=⨆i,(tableSpan vs).map (LinearMap.mulLeft K (S i)) := by
  have he : {M | M∈(products S vs).map unpack}=
      ⋃i : Fin m,(LinearMap.mulLeft K (S i)) '' {M | M∈vs.map unpack} := by
    ext M
    simp only [products,Set.mem_setOf_eq,List.mem_map,List.mem_flatMap,List.mem_ofFn,
      Set.mem_iUnion,Set.mem_image,LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨v,⟨w,hw,i,rfl⟩,rfl⟩
      exact ⟨i,unpack w,⟨w,hw,rfl⟩,(unpack_pack _).symm⟩
    · rintro ⟨i,M,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨pack (S i*unpack w),⟨w,hw,i,rfl⟩,unpack_pack _⟩
  unfold tableSpan
  rw [he,Submodule.span_iUnion]
  congr 1
  funext i
  exact (Submodule.map_span _ _).symm

theorem basisTable_span (S : Fin m→Matrix (Fin n) (Fin n) K) (k : ℕ) :
    tableSpan (basisTable S k)=algebraWordSpace (K:=K) S k := by
  induction k with
  | zero =>
    rw [basisTable,tableSpan_compress]
    simp [tableSpan,algebraWordSpace,unpack_pack]
  | succ k ih => rw [basisTable,tableSpan_compress,tableSpan_append,products_span,ih,algebraWordSpace]

theorem basisTable_length (S : Fin m→Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (basisTable S k).length≤ n*n := by
  cases k <;> exact compress_length _

theorem products_length (S : Fin m→Matrix (Fin n) (Fin n) K) (vs : List (Vector K (n*n))) :
    (products S vs).length=vs.length*m := by simp [products,List.length_flatMap]

theorem basisTable_exact (S : Fin m→Matrix (Fin n) (Fin n) K) :
    tableSpan (basisTable S (n^2+1))=(Algebra.adjoin K (Set.range S)).toSubmodule := by
  rw [basisTable_span]
  rw [←Problem18CountedAlgebra20261001.wordSearch_exact_span S,
    Problem18ExecutableAlgebra20261001.wordSearch_eq,wordBasisSearch_span]

theorem tableSpan_finrank (vs : List (Vector K (n*n))) :
    Module.finrank K (tableSpan vs)=Module.finrank K (rowSpan (K:=K) (vs.map read)) := by
  rw [tableSpan_map]
  exact LinearEquiv.finrank_map_eq encoding.symm _

theorem basisTable_finrank (S : Fin m→Matrix (Fin n) (Fin n) K) (k : ℕ) :
    Module.finrank K (tableSpan (basisTable S k))=(basisTable S k).length := by
  rw [tableSpan_finrank]
  cases k with
  | zero => rw [basisTable,compress_span,←compress_finrank]
  | succ k => rw [basisTable,compress_span,←compress_finrank]

def rankCheck (S : Fin m→Matrix (Fin n) (Fin n) K) : Bool :=
  decide ((basisTable S (n^2+1)).length=n*n)

theorem rankCheck_correct (S : Fin m→Matrix (Fin n) (Fin n) K) :
    rankCheck S=true ↔ Algebra.adjoin K (Set.range S)=⊤ := by
  rw [rankCheck,decide_eq_true_eq,←basisTable_finrank,basisTable_exact]
  constructor
  · intro h
    have he : (Algebra.adjoin K (Set.range S)).toSubmodule=⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa only [Module.finrank_matrix,Module.finrank_self,Fintype.card_fin,mul_one] using h
    exact SetLike.ext (fun x=>show x∈Algebra.adjoin K (Set.range S) ↔ x∈(⊤:Subalgebra K (Matrix (Fin n) (Fin n) K)) from
      Iff.of_eq (congrArg (fun U:Submodule K (Matrix (Fin n) (Fin n) K)=>x∈U) he))
  · intro h
    rw [h]
    change Module.finrank K (⊤ : Submodule K (Matrix (Fin n) (Fin n) K))=n*n
    simp [Module.finrank_matrix]

theorem rankCheck_eq (S : Fin m→Matrix (Fin n) (Fin n) K) :
    rankCheck S=Problem18ExecutableAlgebra20261001.generationCheck S := by
  apply Bool.eq_iff_iff.mpr
  rw [rankCheck_correct,Problem18ExecutableAlgebra20261001.generationCheck_correct]

end Mathproof.Problem18IMPAlgebraGenerationReference20261001
end

-- Module 774/1686: Mathproof.Meta.Problem18CoordinateAlgebra20261002
section
/-! One field-independent algebra-generation test on materialized coefficient
matrices. Compression is capped on malformed presentations as well as fields;
the cap is proved inactive for every valid root field presentation. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18CoordinateAlgebra20261002
open Problem18CoordinateArithmetic20261002 Problem18CoordinateElimination20261002
open Problem18AllFormatRoot20260930

abbrev Mat (e r c : Nat) := Row e (r*c)
def mget {e r c : Nat} (A : Mat e r c) (i : Fin r) (j : Fin c) : Coeff e :=
  A[(finProdFinEquiv (i,j)).val]
def sum (p e : Nat) : List (Coeff e) → Coeff e
  | [] => zero e
  | v::vs => point .add p v (sum p e vs)
def matrixMul {e r s t : Nat} (p : Nat) (modulus : Coeff e)
    (A : Mat e r s) (B : Mat e s t) : Mat e r t :=
  Vector.ofFn fun ij=>sum p e (List.ofFn fun k : Fin s=>
    mul p e modulus (mget A (finProdFinEquiv.symm ij).1 k) (mget B k (finProdFinEquiv.symm ij).2))
def identity (p e n : Nat) : Mat e n n :=
  Vector.ofFn fun ij=>if (finProdFinEquiv.symm ij).1=(finProdFinEquiv.symm ij).2 then one p e else zero e

def boundedCompress {e n : Nat} (p : Nat) (modulus : Coeff e)
    (vs : List (Row e n)) : List (Row e n) := (compress p modulus vs).take n
def products {e n m : Nat} (p : Nat) (modulus : Coeff e)
    (S : Fin m → Mat e n n) (vs : List (Mat e n n)) : List (Mat e n n) :=
  vs.flatMap fun v=>List.ofFn fun i=>matrixMul p modulus (S i) v
def basisTable {e n m : Nat} (p : Nat) (modulus : Coeff e)
    (S : Fin m → Mat e n n) : Nat → List (Mat e n n)
  | 0 => boundedCompress p modulus [identity p e n]
  | k+1 => let vs:=basisTable p modulus S k
           boundedCompress p modulus (vs++products p modulus S vs)
def rankCheck {e n m : Nat} (p : Nat) (modulus : Coeff e) (S : Fin m → Mat e n n) : Bool :=
  decide ((basisTable p modulus S (n^2+1)).length=n*n)

/-- This storage bound is unconditional, including composite moduli and bad
extension relations. It is not inferred from field correctness. -/
theorem basisTable_length {e n m : Nat} (p : Nat) (modulus : Coeff e)
    (S : Fin m → Mat e n n) (k : Nat) : (basisTable p modulus S k).length≤n*n := by
  cases k <;> simp only [basisTable,boundedCompress,List.length_take] <;> omega

theorem products_length {e n m : Nat} (p : Nat) (modulus : Coeff e)
    (S : Fin m → Mat e n n) (vs : List (Mat e n n)) :
    (products p modulus S vs).length=vs.length*m := by
  simp [products,List.length_flatMap]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def decodeMatrix {r c : Nat} (A : Mat F.e r c) : Matrix (Fin r) (Fin c) K :=
  fun i j=>decodeVector F (mget A i j)

theorem sum_canonical (vs : List (Coeff F.e)) (hv : ∀v∈vs,canonicalVector F v) :
    canonicalVector F (sum F.p F.e vs) := by
  cases vs with
  | nil => exact zero_canonical F
  | cons v vs => exact point_canonical F .add _ _ (hv v (by simp))

theorem sum_decode (vs : List (Coeff F.e)) (hv : ∀v∈vs,canonicalVector F v) :
    decodeVector F (sum F.p F.e vs)=(vs.map (decodeVector F)).sum := by
  induction vs with
  | nil => exact decode_zero F
  | cons v vs ih =>
    have hvs : ∀w∈vs,canonicalVector F w := fun w hw=>hv w (List.mem_cons_of_mem _ hw)
    rw [sum,decode_point F .add _ _ (hv v (by simp)) (sum_canonical F vs hvs)]
    simp only [Problem18IMPFieldPresentation20261001.fieldValue,List.map_cons,List.sum_cons,ih hvs]

theorem matrixMul_canonical {r s t : Nat} (A : Mat F.e r s) (B : Mat F.e s t) :
    CanonicalRow F (matrixMul F.p (modulusVector F) A B) := by
  intro ij
  simp only [matrixMul,Vector.getElem_ofFn]
  apply sum_canonical F
  intro v hv
  obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hv
  exact mul_canonical F _ _

theorem matrixMul_decode {r s t : Nat} (A : Mat F.e r s) (B : Mat F.e s t) :
    decodeMatrix F (matrixMul F.p (modulusVector F) A B)=decodeMatrix F A*decodeMatrix F B := by
  ext i j
  simp only [decodeMatrix,mget,matrixMul,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
  rw [sum_decode F _ (by intro v hv; obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hv; exact mul_canonical F _ _)]
  simp [List.map_ofFn,List.sum_ofFn,decode_mul,Matrix.mul_apply,decodeMatrix,mget]

theorem identity_canonical (n : Nat) : CanonicalRow F (identity F.p F.e n) := by
  intro i
  simp only [identity,Vector.getElem_ofFn]
  split_ifs
  · exact one_canonical F
  · exact zero_canonical F

theorem identity_decode (n : Nat) : decodeMatrix F (identity F.p F.e n)=1 := by
  ext i j
  simp only [decodeMatrix,mget,identity,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,Matrix.one_apply]
  split_ifs
  · exact decode_one F
  · exact decode_zero F

theorem unpack_decodeRow {n : Nat} (A : Mat F.e n n) :
    Problem18EliminationWords20260929.unpack (decodeRow F A)=decodeMatrix F A := by
  ext i j
  simp [Problem18EliminationWords20260929.unpack,Problem18EliminationWords20260929.encoding,
    Problem18EliminationRecord20260929.matrixEncoding,Problem18ArrayElimination20260929.read,
    decodeRow,decodeMatrix,mget]

theorem pack_decodeMatrix {n : Nat} (A : Mat F.e n n) :
    Problem18EliminationWords20260929.pack (decodeMatrix F A)=decodeRow F A := by
  apply Vector.ext
  intro i hi
  simp [Problem18EliminationWords20260929.pack,Problem18EliminationWords20260929.encoding,
    Problem18EliminationRecord20260929.matrixEncoding,decodeMatrix,decodeRow,mget,Nat.mod_add_div]

theorem boundedCompress_decode {n : Nat} (vs : List (Row F.e n)) (hv : CanonicalRows F vs) :
    (boundedCompress F.p (modulusVector F) vs).map (decodeRow F)=
      (Problem18PolynomialCompression20261001.compress (vs.map (decodeRow F))).1 := by
  rw [boundedCompress,List.take_of_length_le (compress_length F vs hv),compress_decode F vs hv]

theorem boundedCompress_canonical {n : Nat} (vs : List (Row F.e n)) (hv : CanonicalRows F vs) :
    CanonicalRows F (boundedCompress F.p (modulusVector F) vs) := by
  intro v hv'
  exact selectRows_canonical F [] vs (by simp [CanonicalRows]) hv v (List.mem_of_mem_take hv')

theorem products_canonical {n m : Nat} (S : Fin m → Mat F.e n n) (vs : List (Mat F.e n n)) :
    CanonicalRows F (products F.p (modulusVector F) S vs) := by
  intro v hv
  obtain ⟨w,_,hv⟩:=List.mem_flatMap.mp hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  exact matrixMul_canonical F _ _

theorem products_decode {n m : Nat} (S : Fin m → Mat F.e n n) (vs : List (Mat F.e n n)) :
    (products F.p (modulusVector F) S vs).map (decodeRow F)=
      Problem18IMPAlgebraGenerationReference20261001.products (fun i=>decodeMatrix F (S i))
        (vs.map (decodeRow F)) := by
  simp only [products,Problem18IMPAlgebraGenerationReference20261001.products,List.map_flatMap,
    List.flatMap_map,Function.comp_def]
  apply congrArg (List.flatMap · vs)
  funext v
  rw [List.map_ofFn]
  congr 1
  funext i
  rw [unpack_decodeRow,←matrixMul_decode,pack_decodeMatrix]
  rfl

theorem basisTable_canonical {n m : Nat} (S : Fin m → Mat F.e n n) (k : Nat) :
    CanonicalRows F (basisTable F.p (modulusVector F) S k) := by
  induction k with
  | zero => exact boundedCompress_canonical F _ (by intro v hv; obtain rfl:=List.mem_singleton.mp hv; exact identity_canonical F n)
  | succ k ih =>
    apply boundedCompress_canonical F
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact ih v hv
    · exact products_canonical F S _ v hv

theorem basisTable_decode {n m : Nat} (S : Fin m → Mat F.e n n) (k : Nat) :
    (basisTable F.p (modulusVector F) S k).map (decodeRow F)=
      Problem18IMPAlgebraGenerationReference20261001.basisTable (fun i=>decodeMatrix F (S i)) k := by
  induction k with
  | zero =>
    rw [basisTable,boundedCompress_decode F _ (by intro v hv; obtain rfl:=List.mem_singleton.mp hv; exact identity_canonical F n)]
    simp only [List.map_cons,List.map_nil,Problem18IMPAlgebraGenerationReference20261001.basisTable]
    rw [←pack_decodeMatrix,identity_decode]
  | succ k ih =>
    rw [basisTable,boundedCompress_decode F _ (by
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact basisTable_canonical F S k v hv
      · exact products_canonical F S _ v hv)]
    rw [List.map_append,products_decode,ih]
    rfl

/-- Exact executable algebra recognition over the supplied numeric field
description, with no assumed scalar operations and no scalar search. -/
theorem rankCheck_correct {n m : Nat} (S : Fin m → Mat F.e n n) :
    rankCheck F.p (modulusVector F) S=true ↔
      Algebra.adjoin K (Set.range (fun i=>decodeMatrix F (S i)))=⊤ := by
  have h:=congrArg List.length (basisTable_decode F S (n^2+1))
  simp only [List.length_map] at h
  rw [rankCheck,h]
  exact Problem18IMPAlgebraGenerationReference20261001.rankCheck_correct _

end Mathproof.Problem18CoordinateAlgebra20261002
end

-- Module 775/1686: Mathproof.Meta.Problem18EncodedTensorSort20261001
section
/-! Concrete coefficient reindexing in the literal root serialization. No field
arithmetic, field reconstruction, supplied recognizer or oracle is used. -/
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18EncodedTensorSort20261001
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
  Problem18RootParser20261001 Problem18TypedSourceCheck20261001
open Problem18OrthogonalAssembly (RectTensor)

theorem getD_blocks {α : Type*} (z : α) {n m : Nat} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = m) (i : Fin n) (j : Fin m) :
    ((List.finRange n).flatMap f).getD (i.val*m+j.val) z = (f i).getD j.val z := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      exact List.getD_append _ _ z j.val (by rw [hlen]; exact j.isLt)
    · have hm : (f 0).length ≤ i.succ.val*m+j.val := by
        rw [hlen, Fin.val_succ, Nat.add_mul]
        omega
      rw [List.getD_append_right _ _ z _ hm, hlen]
      have he : i.succ.val*m+j.val-m = i.val*m+j.val := by
        simp only [Fin.val_succ, Nat.add_mul, one_mul]
        omega
      rw [he]
      exact ih (fun t => f t.succ) (fun t => hlen t.succ) i

def offset (a b e k i j t : Nat) : Nat := ((k*a+i)*b+j)*e+t

theorem offset_lt {a b c e : Nat} (k : Fin c) (i : Fin a) (j : Fin b) (t : Fin e) :
    offset a b e k.val i.val j.val t.val < c*(a*(b*e)) := by
  have hi : k.val*a+i.val < c*a := by
    calc k.val*a+i.val < (k.val+1)*a := by simp only [Nat.add_mul, one_mul]; omega
      _ ≤ c*a := Nat.mul_le_mul_right a k.isLt
  have hj : (k.val*a+i.val)*b+j.val < (c*a)*b := by
    calc _ < (k.val*a+i.val+1)*b := by simp only [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right b hi
  have ht : ((k.val*a+i.val)*b+j.val)*e+t.val < ((c*a)*b)*e := by
    calc _ < ((k.val*a+i.val)*b+j.val+1)*e := by simp only [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right e hj
  simpa only [offset, Nat.mul_assoc] using ht

theorem tensorCoordinates_getD {K : Type} [Field K] (F : FieldPresentation K)
    {a b c : Nat} (A : RectTensor a b c K)
    (k : Fin c) (i : Fin a) (j : Fin b) (t : Fin F.e) :
    (tensorCoordinates F A).getD (offset a b F.e k.val i.val j.val t.val) 0 =
      (F.coordinate (A k (i,j)) t).val := by
  have hj : j.val*F.e+t.val < b*F.e := by
    calc _ < (j.val+1)*F.e := by simp only [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right F.e j.isLt
  have hi : i.val*(b*F.e)+(j.val*F.e+t.val) < a*(b*F.e) := by
    calc _ < (i.val+1)*(b*F.e) := by simp only [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right (b*F.e) i.isLt
  have he : offset a b F.e k.val i.val j.val t.val =
      k.val*(a*(b*F.e))+(i.val*(b*F.e)+(j.val*F.e+t.val)) := by unfold offset; ring
  unfold tensorCoordinates
  rw [he, getD_blocks 0 _ (fun _ => by simp [List.length_flatMap]) k ⟨_,hi⟩]
  rw [getD_blocks 0 _ (fun _ => by simp [List.length_flatMap]) i ⟨_,hj⟩]
  rw [getD_blocks 0 _ (fun _ => by simp) j t]
  simp [List.getD_eq_getElem?_getD, t.isLt]

/-- An output tensor index is sent to its original index; the coordinate digit
within one field element never moves relative to that element. -/
def originalIndex {a b c : Nat} (o : Order) :
    Fin (shape o a b c).2.2 → Fin (shape o a b c).1 →
      Fin (shape o a b c).2.1 → Fin c × Fin a × Fin b :=
  match o with
  | .abc => fun k i j => (k,i,j)
  | .acb => fun k i j => (j,i,k)
  | .bac => fun k i j => (k,j,i)
  | .bca => fun k i j => (j,k,i)
  | .cab => fun k i j => (i,j,k)
  | .cba => fun k i j => (i,k,j)

theorem tensorEquiv_apply {K : Type} [Field K] {a b c : Nat}
    (o : Order) (A : RectTensor a b c K)
    (k : Fin (shape o a b c).2.2) (i : Fin (shape o a b c).1)
    (j : Fin (shape o a b c).2.1) :
    tensorEquiv o A k (i,j) =
      A (originalIndex o k i j).1 ((originalIndex o k i j).2.1,(originalIndex o k i j).2.2) := by
  cases o <;> rfl

/-- Literal coefficient-list algorithm, total even for truncated lists and
zero dimensions. Parser guards are applied before any dimension-sized loop. -/
def reorder (o : Order) (a b c e : Nat) (xs : List Nat) : List Nat :=
  let s := shape o a b c
  (List.finRange s.2.2).flatMap fun k =>
    (List.finRange s.1).flatMap fun i =>
      (List.finRange s.2.1).flatMap fun j =>
        (List.finRange e).map fun t =>
          let p := originalIndex o k i j
          xs.getD (offset a b e p.1.val p.2.1.val p.2.2.val t.val) 0

/-- Parse before sorting: rejected encodings and query-tagged inputs allocate
no tensor-sized buffer. The returned payload has sorted dimensions. -/
def sortedSource (bits : List Bool) : Option ParsedInput :=
  (parseBits bits).bind fun d =>
    if d.tag = 0 then
      let o := sortOrder d.a d.b d.c
      let s := shape o d.a d.b d.c
      some ⟨d.tag, d.unitary, d.q, d.p, d.e, s.1, s.2.1, s.2.2,
        d.modulus ++ reorder o d.a d.b d.c d.e d.coordinates⟩
    else none

/-- Semantic interpretation of a literal coefficient buffer; no reconstruction
of a field instance from input data is assumed. -/
def decodeTensor {K : Type} [Field K] (F : FieldPresentation K)
    (a b c : Nat) (xs : List Nat) : RectTensor a b c K :=
  fun k ij => ∑ t : Fin F.e,
    (xs.getD (offset a b F.e k.val ij.1.val ij.2.val t.val) 0 : K) * F.generator^t.val

end Mathproof.Problem18EncodedTensorSort20261001
end

-- Module 776/1686: Mathproof.Meta.Problem18CoordinateCovariants20261002
section
/-! A concrete, field-independent large-branch Boolean on serialized tensor
coefficients. All scalar operations are the materialized coordinate routines;
no field reconstruction, assumed arithmetic oracle or exhaustive search occurs.
The refinement here is semantic. Polynomial machine compilation is separate. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18CoordinateCovariants20261002
open scoped BigOperators
open Problem18CoordinateArithmetic20261002 Problem18CoordinateElimination20261002
open Problem18CoordinateAlgebra20261002 Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)

def build {e r c : Nat} (f : Fin r → Fin c → Coeff e) : Mat e r c :=
  Vector.ofFn fun ij=>f (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2

theorem mget_build {e r c : Nat} (f : Fin r → Fin c → Coeff e) (i : Fin r) (j : Fin c) :
    mget (build f) i j=f i j := by
  simp only [mget,build,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

def total {e n : Nat} (p : Nat) (f : Fin n → Coeff e) : Coeff e :=
  sum p e (List.ofFn f)

def tensor (e a b c : Nat) (xs : List Nat) : Fin c → Fin a × Fin b → Coeff e :=
  fun k ij=>Vector.ofFn fun t=>xs.getD
    (Problem18EncodedTensorSort20261001.offset a b e k.val ij.1.val ij.2.val t.val) 0

def scalarAdj {e : Nat} (p : Nat) (modulus : Coeff e) (u : Bool) (q : Nat)
    (x : Coeff e) : Coeff e := if u then power p e modulus x q else x

def matrixPower {e n : Nat} (p : Nat) (modulus : Coeff e) (A : Mat e n n) : Nat → Mat e n n
  | 0 => identity p e n
  | k+1 => matrixMul p modulus (matrixPower p modulus A k) A

def gram {e a b c : Nat} (p : Nat) (modulus : Coeff e) (u : Bool) (q : Nat)
    (A : Fin c → Fin a × Fin b → Coeff e) : Mat e c c :=
  build fun r s=>total p fun i : Fin a=>total p fun j : Fin b=>
    mul p e modulus (A r (i,j)) (scalarAdj p modulus u q (A s (i,j)))

def first {e a b c : Nat} (p : Nat) (modulus : Coeff e) (u : Bool) (q : Nat)
    (A : Fin c → Fin a × Fin b → Coeff e) (t : Fin c) : Mat e b b :=
  let P:=matrixPower p modulus (gram p modulus u q A) t.val
  build fun j k=>total p fun i : Fin a=>total p fun s : Fin c=>
    mul p e modulus
      (total p fun r : Fin c=>mul p e modulus (scalarAdj p modulus u q (A r (i,k))) (mget P r s))
      (A s (i,j))

def second {e a b c : Nat} (p : Nat) (modulus : Coeff e) (u : Bool) (q : Nat)
    (A : Fin c → Fin a × Fin b → Coeff e) (kl : Fin b × Fin b) : Mat e a a :=
  build fun i j=>total p fun k : Fin c=>
    mul p e modulus (A k (i,kl.1)) (scalarAdj p modulus u q (A k (j,kl.2)))

def largeCheck (p e a b c : Nat) (modulus : Coeff e) (u : Bool) (q : Nat)
    (xs : List Nat) : Bool :=
  let A:=tensor e a b c xs
  rankCheck p modulus (first p modulus u q A) &&
  rankCheck p modulus (fun t : Fin (b*b)=>second p modulus u q A (finProdFinEquiv.symm t))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def decodeTensor {a b c : Nat} (A : Fin c → Fin a × Fin b → Coeff F.e) : RectTensor a b c K :=
  fun k ij=>decodeVector F (A k ij)

theorem total_canonical {n : Nat} (f : Fin n → Coeff F.e)
    (h : ∀i,canonicalVector F (f i)) : canonicalVector F (total F.p f) := by
  apply sum_canonical F
  intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  exact h i

theorem total_decode {n : Nat} (f : Fin n → Coeff F.e)
    (h : ∀i,canonicalVector F (f i)) :
    decodeVector F (total F.p f)=∑i,decodeVector F (f i) := by
  rw [total,sum_decode F _ (by intro v hv; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv; exact h i)]
  simp [List.map_ofFn,List.sum_ofFn]

theorem scalarAdj_decode (u : Bool) (q : Nat) (x : Coeff F.e) :
    decodeVector F (scalarAdj F.p (modulusVector F) u q x)=
      if u then (decodeVector F x)^q else decodeVector F x := by
  cases u <;> simp [scalarAdj,decode_power]

theorem matrixPower_decode {n : Nat} (A : Mat F.e n n) (k : Nat) :
    decodeMatrix F (matrixPower F.p (modulusVector F) A k)=(decodeMatrix F A)^k := by
  induction k with
  | zero => exact identity_decode F n
  | succ k ih => rw [matrixPower,matrixMul_decode,ih,pow_succ]

theorem gram_decode {a b c : Nat} (u : Bool) (q : Nat)
    (A : Fin c → Fin a × Fin b → Coeff F.e) :
    decodeMatrix F (gram F.p (modulusVector F) u q A)=
      decodeTensor F A * Problem18LargeRootPredicate20261001.rawAdjoint u q (decodeTensor F A) := by
  ext r s
  simp only [decodeMatrix,gram,mget_build]
  rw [total_decode F _ (fun _=>total_canonical F _ (fun _=>mul_canonical F _ _))]
  simp_rw [total_decode F _ (fun _=>mul_canonical F _ _),decode_mul,scalarAdj_decode]
  cases u <;> simp [Problem18LargeRootPredicate20261001.rawAdjoint,Matrix.mul_apply,
    Fintype.sum_prod_type,decodeTensor]

theorem first_decode {a b c : Nat} (u : Bool) (q : Nat)
    (A : Fin c → Fin a × Fin b → Coeff F.e) (t : Fin c) :
    decodeMatrix F (first F.p (modulusVector F) u q A t)=
      Problem18LargeRootPredicate20261001.rawFirst u q (decodeTensor F A) t := by
  ext j k
  simp only [decodeMatrix,first,mget_build]
  rw [total_decode F _ (fun _=>total_canonical F _ (fun _=>mul_canonical F _ _))]
  simp_rw [total_decode F _ (fun _=>mul_canonical F _ _),decode_mul]
  simp_rw [total_decode F _ (fun _=>mul_canonical F _ _),decode_mul,scalarAdj_decode]
  have hp:=matrixPower_decode F (gram F.p (modulusVector F) u q A) t.val
  rw [gram_decode F u q A] at hp
  simp only [Problem18LargeRootPredicate20261001.rawFirst,
    FiniteFieldOrthogonalUnitaryTI.partialTraceRight,Matrix.transpose_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hentry:=congrFun (congrFun hp r) s
  change decodeVector F (mget _ r s)=_ at hentry
  rw [hentry]
  cases u <;> rfl

theorem second_decode {a b c : Nat} (u : Bool) (q : Nat)
    (A : Fin c → Fin a × Fin b → Coeff F.e) (kl : Fin b × Fin b) :
    decodeMatrix F (second F.p (modulusVector F) u q A kl)=
      Problem18LargeRootPredicate20261001.rawSecond u q (decodeTensor F A) kl := by
  ext i j
  simp only [decodeMatrix,second,mget_build]
  rw [total_decode F _ (fun _=>mul_canonical F _ _)]
  simp_rw [decode_mul,scalarAdj_decode]
  cases u <;> simp [Problem18LargeRootPredicate20261001.rawSecond,
    Problem18LargeRootPredicate20261001.rawAdjoint,
    Problem18LargeSourcePredicate20261001.middleSlice,Matrix.mul_apply,decodeTensor]

theorem tensor_decode {a b c : Nat} (A : RectTensor a b c K) :
    decodeTensor F (tensor F.e a b c (tensorCoordinates F A))=A := by
  ext k ij
  have he : tensor F.e a b c (tensorCoordinates F A) k ij=coordinates F (A k ij) := by
    apply Vector.ext
    intro t ht
    simp only [tensor,coordinates,Vector.getElem_ofFn]
    exact Problem18EncodedTensorSort20261001.tensorCoordinates_getD F A k ij.1 ij.2 ⟨t,ht⟩
  change decodeVector F (tensor F.e a b c (tensorCoordinates F A) k ij)=_
  rw [he,decode_coordinates]

/-- Exact agreement of the actual numeric Boolean with the large root
predicate, for every presentation and every tensor. This is not an assumed
recognizer interface. -/
theorem largeCheck_refines {a b c : Nat} (u : Bool) (q : Nat) (A : RectTensor a b c K) :
    largeCheck F.p F.e a b c (modulusVector F) u q (tensorCoordinates F A)=
      Problem18LargeRootPredicate20261001.rawCheck u q A := by
  apply Bool.eq_iff_iff.mpr
  simp only [largeCheck,Bool.and_eq_true,rankCheck_correct,
    Problem18LargeRootPredicate20261001.rawCheck,
    Problem18ExecutableAlgebra20261001.generationCheck_correct]
  simp_rw [first_decode,second_decode,tensor_decode]

end Mathproof.Problem18CoordinateCovariants20261002
end

-- Module 780/1686: Mathproof.Meta.Problem18IMPAlgebraProductLayout20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18IMPAlgebraProductLayout20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductExecution20261001
open Problem18IMPMatrixProductInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Ordered modulus, two square matrices, output square matrix, and three work
field elements. Gaps are allowed; all bounds are literal numeric facts. -/
structure Packed (B n : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  rows_eq : σ.vars rows=n
  inner_eq : σ.vars count=n
  cols_eq : σ.vars columns=n
  n_word : n<B
  square_word : n*n<B
  exponent : σ.vars canonical.exp<B
  modulus_before : σ.vars canonical.modBase+F.e≤σ.vars canonical.aBase
  matrix_before : σ.vars canonical.aBase+F.e*(n*n)≤σ.vars canonical.bBase
  vector_before : σ.vars canonical.bBase+F.e*(n*n)≤σ.vars canonical.outBase
  output_before : σ.vars canonical.outBase+F.e*(n*n)≤σ.vars workBase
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
  have hnn:=h.square_word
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
  have vec_bounds (i j : Nat) (hi : i<n) (hj : j<n) :
      σ.vars canonical.bBase+F.e*(i*n+j)+F.e≤σ.vars canonical.outBase :=
    (scaled_entry_bound _ _ _ _ _ hi hj).trans hb
  have out_bounds (i : Nat) (hi : i<n*n) :
      σ.vars canonical.outBase+F.e*i+F.e≤σ.vars workBase := by
    have hh:=Nat.mul_le_mul_left F.e (show i+1≤n*n by omega)
    nlinarith
  simp only [canonical,workBase,rows,count,columns] at hmem hm ha hb ho hw hdeg hrows hinner hcols hex work_bounds mat_bounds vec_bounds out_bounds
  refine ⟨valid_initialized F h,?_,?_,?_,?_,?_⟩
  · simp [initialized,outputIndex]
  · simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using hnn
  · intro t ht
    have ht' : t<n*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := by nlinarith
    have hdiv : t/n<n := (Nat.div_lt_iff_lt_mul hnpos).mpr ht'
    have hmod : t%n<n := Nat.mod_lt _ hnpos
    have hmt : σ.vars "P18.aBase"+F.e*((t/n)*n)<B := by
      have ht0:=mat_bounds (t/n) 0 hdiv hnpos
      nlinarith
    have hbt : σ.vars "P18.bBase"+F.e*(t%n)<B := by
      have hh:=vec_bounds 0 (t%n) hnpos hmod
      nlinarith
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
        have hmi:=mat_bounds (t/n) i hdiv hi'
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i (t%n) hi' hmod
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=mat_bounds (t/n) i hdiv hi'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i (t%n) hi' hmod
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · have hot:=out_bounds t ht'; (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · intro x hx
      have hot:=out_bounds t ht'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t<n*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := by nlinarith
    have hdiv : t/n<n := (Nat.div_lt_iff_lt_mul hnpos).mpr ht'
    have hmod : t%n<n := Nat.mod_lt _ hnpos
    have hk' : k<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds (t/n) k hdiv hk'
    have hvi:=vec_bounds k (t%n) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t<n*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := by nlinarith
    have hdiv : t/n<n := (Nat.div_lt_iff_lt_mul hnpos).mpr ht'
    have hmod : t%n<n := Nat.mod_lt _ hnpos
    have hk' : k<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds (t/n) k hdiv hk'
    have hvi:=vec_bounds k (t%n) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl
    all_goals constructor
    all_goals first
    | (intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega)))
    | (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))

/-- Actual square matrix multiplication from explicit ordered numeric regions,
with exact preservation of every earlier coefficient cell. -/
theorem packed_mul_run {B n : Nat} {σ : Env} (h : Packed F B n σ) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (cost F.e n n n) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) n n=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) n n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n n ∧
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
  have hcols : σ.vars columns<B := by rw [h.cols_eq]; exact h.n_word
  have htotal : σ.vars rows*σ.vars columns<B := by simpa [h.rows_eq,h.cols_eq] using h.square_word
  have hi:=packed_loopInput F h
  obtain ⟨τ,hr,hτ,_,_,_,hv⟩:=Problem18IMPMatrixProduct20261001.routine_run F
    h.valid.degree hA hB hO hW hrows hcols htotal hi
  refine ⟨τ,?_,hτ,?_,?_,(run_frame hr).1⟩
  · simpa [h.rows_eq,h.inner_eq,h.cols_eq] using hr
  · rw [h.rows_eq,h.inner_eq,h.cols_eq] at hv
    exact hv
  · intro j hj hjout
    exact Problem18IMPMatrixProductFrame20261001.routine_memory_frame F
      h.valid.degree hA hB hO hW hrows hcols htotal hi hr j hj (Or.inl hjout)
      (Or.inl (by omega))

/-- The actual product also returns the Gaussian slot invariant. No raw-cell
frame for the Gaussian code is required; whole-memory validity is supplied by
the audited one-store reset before this call. -/
theorem packed_mul_slots_run [Fintype K] {B Sn n : Nat} {WS : String} {σ : Env}
    (h : Packed F B n σ) (hS : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B σ)
    (hWS : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (cost F.e n n n) ∧
      Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) n n=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) n n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n n ∧
      (∀s<Sn,σ.vars WS+(s+1)*F.e≤σ.vars canonical.outBase →
        Problem18ClaudeIMPSlots20261001.val F canonical WS τ s=
          Problem18ClaudeIMPSlots20261001.val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hv,hprod,hmem,hregs⟩:=packed_mul_run F h
  have hlen:=(run_frame hr).2.2.1
  have hws:=hregs WS hWS
  have hmod:=hregs canonical.modBase (by decide)
  have hex:=hregs canonical.exp (by decide)
  have hb : Problem18ClaudeIMPSlots20261001.Base F canonical B τ := by
    refine ⟨hS.base.names,hv.degree,hv.prime,hv.arithmetic_word,hv.inverse_word,hv.memory_word,
      hv.scratch_word,?_,?_,?_,?_,hS.base.priv⟩
    · rw [hlen]; exact hS.base.scratch_fit
    · rw [hmod,hlen]; exact hS.base.modulus_fit
    · exact hv.modulus_value
    · rw [hex]; exact hS.base.exp_word
  have hs : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ := by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hv hb hS.ws_reg
    · rw [hws,hlen]; exact hS.fit
    · rw [hmod,hws]; exact hS.modulus_apart
    · exact hS.slots_word
  refine ⟨τ,hr,hs,hprod,?_,hregs⟩
  intro s hs' hbefore
  unfold Problem18ClaudeIMPSlots20261001.val
  congr 1
  funext i
  change (τ.arrs canonical.mem).getD (τ.vars WS+s*F.e+i.val) 0=
    (σ.arrs canonical.mem).getD (σ.vars WS+s*F.e+i.val) 0
  rw [hws]
  apply hmem
  · have hi:=i.isLt
    have hf:=hS.fit
    have hh:=Nat.mul_le_mul_right F.e (show s+1≤Sn by omega)
    nlinarith
  · have hi:=i.isLt; nlinarith

end Mathproof.Problem18IMPAlgebraProductLayout20261001
end

-- Module 781/1686: Mathproof.Meta.Problem18IMPAlgebraSlotProduct20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPAlgebraSlotProduct20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixDot20261001 Problem18IMPAlgebraProductLayout20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def slotMatrix (WS : String) (σ : Env) (s n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j=>val F canonical WS σ (s+i.val*n+j.val)

def program : Com := .seq Problem18IMPSlotsMemory20261001.program
  Problem18IMPMatrixProductLoop20261001.routine

theorem matrix_eq_slots (WS : String) (σ : Env) (base s n : ℕ)
    (hbase : base=σ.vars WS+s*F.e) :
    Problem18IMPMatrixMemory20261001.matrix F σ base n n=slotMatrix F WS σ s n := by
  ext i j
  change decode F (slice F σ canonical (base+F.e*(i.val*n+j.val)))=
    decode F (slice F σ canonical (σ.vars WS+(s+i.val*n+j.val)*F.e))
  have he : base+F.e*(i.val*n+j.val)=σ.vars WS+(s+i.val*n+j.val)*F.e := by rw [hbase]; ring
  rw [he]

theorem slotMatrix_eq_of_values (WS : String) {Sn : ℕ} {σ τ : Env} (s n : ℕ)
    (hfit : s+n*n ≤ Sn) (hval : ∀i<Sn,val F canonical WS τ i=val F canonical WS σ i) :
    slotMatrix F WS τ s n=slotMatrix F WS σ s n := by
  ext i j
  apply hval
  have hh:=Problem18IMPMatrixMemory20261001.index_lt i j
  omega

/-- Actual reset and square multiplication on aligned finite-field slots,
returning the same slot ABI needed by the next Gaussian compression call. -/
theorem product_run {B Sn n a b o w : ℕ} {WS : String} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hr : σ.vars rows=n) (hc : σ.vars count=n) (hn : σ.vars columns=n)
    (ha : σ.vars canonical.aBase=σ.vars WS+a*F.e)
    (hb : σ.vars canonical.bBase=σ.vars WS+b*F.e)
    (ho : σ.vars canonical.outBase=σ.vars WS+o*F.e)
    (hw : σ.vars workBase=σ.vars WS+w*F.e)
    (hab : a+n*n ≤ b) (hbo : b+n*n ≤ o) (how : o+n*n ≤ w) (hfit : w+3 ≤ Sn)
    (hWS : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B program σ τ (3+cost F.e n n n) ∧ Slots F canonical WS Sn B τ ∧
      slotMatrix F WS τ o n=slotMatrix F WS σ a n*slotMatrix F WS σ b n ∧
      (∀s<Sn,s+1 ≤ o → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hreset,hvalid,hξ,hvalues,hvars,hin,hout⟩ :=
    Problem18IMPSlotsMemory20261001.reset_run F hS hmod hws hlen
  have he:=F.degree_pos
  have hnn : n*n < B := by have hh:=hS.slots_word; omega
  have hnB : n < B := by have hh : n ≤ n*n := Nat.le_mul_self n; omega
  have hlength:=(run_frame hreset).2.2.1 canonical.mem
  have hp : Packed F B n ξ := by
    refine ⟨hvalid,?_,?_,?_,hnB,hnn,?_,?_,?_,?_,?_,?_⟩
    · rw [hvars]; exact hr
    · rw [hvars]; exact hc
    · rw [hvars]; exact hn
    · rw [hvars]; exact hS.base.exp_word
    · rw [hvars,hvars,hmod,ha,hws]; omega
    · rw [hvars,hvars,ha,hb]
      nlinarith [Nat.mul_le_mul_right F.e hab]
    · rw [hvars,hvars,hb,ho]
      nlinarith [Nat.mul_le_mul_right F.e hbo]
    · rw [hvars,hvars,ho,hw]
      nlinarith [Nat.mul_le_mul_right F.e how]
    · rw [hvars,hw,hlength,hlen,hws]
      nlinarith [Nat.mul_le_mul_right F.e hfit]
  obtain ⟨τ,hmul,hτ,hproduct,hprefix,hregs⟩:=packed_mul_slots_run F hp hξ hWS
  have hwsτ : τ.vars WS=σ.vars WS := (hregs WS hWS).trans (hvars WS)
  have hfull : Run B program σ τ (3+cost F.e n n n) := hreset.seq hmul
  refine ⟨τ,hfull,hτ,?_,?_,?_,?_,?_⟩
  · rw [matrix_eq_slots F WS τ _ o n (by rw [hwsτ,hvars]; exact ho),
      matrix_eq_slots F WS ξ _ a n (by rw [hvars,hvars]; exact ha),
      matrix_eq_slots F WS ξ _ b n (by rw [hvars,hvars]; exact hb)] at hproduct
    rw [slotMatrix_eq_of_values F WS a n (by omega) hvalues,
      slotMatrix_eq_of_values F WS b n (by omega) hvalues] at hproduct
    exact hproduct
  · intro s hs hsout
    rw [hprefix s hs (by rw [hvars,hvars,ho]; nlinarith [Nat.mul_le_mul_right F.e hsout])]
    exact hvalues s hs
  · intro x hx
    exact (hregs x hx).trans (hvars x)
  · exact (run_frame hfull).2.2.2.1 (by repeat' constructor)
  · exact (run_frame hfull).2.2.2.2 (by repeat' constructor)

end
end Mathproof.Problem18IMPAlgebraSlotProduct20261002
end

-- Module 782/1686: Mathproof.Meta.Problem18IMPAlgebraProductCall20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPAlgebraProductCall20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixDot20261001 Problem18IMPAlgebraSlotProduct20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def WS : String := "P18.alg.WS"
def sizeReg : String := "P18.alg.size"
def leftReg : String := "P18.alg.left"
def rightReg : String := "P18.alg.right"
def outputReg : String := "P18.alg.product"
def scratchReg : String := "P18.alg.scratch"

def setup : Com := .seq (.assign rows (.var sizeReg))
  (.seq (.assign count (.var sizeReg))
    (.seq (.assign columns (.var sizeReg))
      (.seq (.assign canonical.aBase (addr canonical WS (.var leftReg)))
        (.seq (.assign canonical.bBase (addr canonical WS (.var rightReg)))
          (.seq (.assign canonical.outBase (addr canonical WS (.var outputReg)))
            (.seq (.assign workBase (addr canonical WS (.var scratchReg))) .skip))))))

def program : Com := .seq setup Problem18IMPAlgebraSlotProduct20261002.program

def configured (σ : Env) : Env :=
  ((((((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)).setVar columns
    (σ.vars sizeReg)).setVar canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e)).setVar
      canonical.bBase (σ.vars WS+σ.vars rightReg*σ.vars canonical.e)).setVar canonical.outBase
        (σ.vars WS+σ.vars outputReg*σ.vars canonical.e)).setVar workBase
          (σ.vars WS+σ.vars scratchReg*σ.vars canonical.e)

private theorem slots_setVar_m0781 {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) {x : String}
    (he : canonical.e≠x) (hp : canonical.p≠x) (hm : canonical.modBase≠x)
    (hx : canonical.exp≠x) (hw : WS≠x) (v : ℕ) :
    Slots F canonical WS Sn B (σ.setVar x v) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,hws,hfit,hmod,hcan,hsw⟩:=hS
  refine ⟨⟨h1,?_,?_,h4,h5,h6,h7,h8,?_,?_,?_,h12⟩,hws,?_,?_,?_,hsw⟩ <;>
    simp only [vars_setVar,arrs_setVar,if_neg he,if_neg hp,if_neg hm,if_neg hx,if_neg hw] <;>
    first | assumption | (intro i; exact h10 i) | (intro s hs; exact hcan s hs)

theorem configured_slots {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) : Slots F canonical WS Sn B (configured σ) := by
  unfold configured
  repeat' apply slots_setVar_m0781 F
  all_goals first | exact hS | decide

theorem configured_val (σ : Env) (s : ℕ) :
    val F canonical WS (configured σ) s=val F canonical WS σ s := by
  have hw : (configured σ).vars WS=σ.vars WS := by
    simp [configured,WS,canonical,rows,count,columns,workBase]
  change decode F (slice F (configured σ) canonical ((configured σ).vars WS+s*F.e))=
    decode F (slice F σ canonical (σ.vars WS+s*F.e))
  rw [hw]
  rfl

theorem configured_matrix (σ : Env) (s n : ℕ) :
    slotMatrix F WS (configured σ) s n=slotMatrix F WS σ s n := by
  ext i j
  exact configured_val F σ _

/-- Real address/dimension installation, independent of field values. -/
theorem setup_run {Sn B : ℕ} {σ : Env} (hS : Slots F canonical WS Sn B σ)
    (hn : σ.vars sizeReg<B) (ha : σ.vars leftReg<Sn) (hb : σ.vars rightReg<Sn)
    (ho : σ.vars outputReg<Sn) (hw : σ.vars scratchReg<Sn) :
    Run B setup σ (configured σ) 31 := by
  have ha' := evalB_addr F canonical hS (evalB_var (lt_trans ha hS.slots_word)) ha
  have hb' := evalB_addr F canonical hS (evalB_var (lt_trans hb hS.slots_word)) hb
  have ho' := evalB_addr F canonical hS (evalB_var (lt_trans ho hS.slots_word)) ho
  have hw' := evalB_addr F canonical hS (evalB_var (lt_trans hw hS.slots_word)) hw
  have he:=hS.base.degree
  change σ.vars "P18.e"=F.e at he
  have en := evalB_var hn
  have h1 := Run.assign (x:=rows) en
  have h2 : Run B (.assign count (.var sizeReg)) (σ.setVar rows (σ.vars sizeReg))
      ((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)) 2 :=
    Run.assign (by simpa [Expr.evalB,sizeReg,rows] using en)
  have h3 : Run B (.assign columns (.var sizeReg))
      ((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg))
      (((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)).setVar columns (σ.vars sizeReg)) 2 :=
    Run.assign (by simpa [Expr.evalB,sizeReg,rows,count] using en)
  have ea : (addr canonical WS (.var leftReg)).evalB B
      (((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)).setVar columns (σ.vars sizeReg))=
      some (σ.vars WS+σ.vars leftReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,leftReg,rows,count,columns,canonical,he] using ha'
  have h4:=Run.assign (x:=canonical.aBase) ea
  have eb : (addr canonical WS (.var rightReg)).evalB B
      ((((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)).setVar columns (σ.vars sizeReg)).setVar
        canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e))=
      some (σ.vars WS+σ.vars rightReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,rightReg,rows,count,columns,canonical,he] using hb'
  have h5:=Run.assign (x:=canonical.bBase) eb
  have eo : (addr canonical WS (.var outputReg)).evalB B
      (((((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)).setVar columns (σ.vars sizeReg)).setVar
        canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e)).setVar canonical.bBase
          (σ.vars WS+σ.vars rightReg*σ.vars canonical.e))=
      some (σ.vars WS+σ.vars outputReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,outputReg,rows,count,columns,canonical,he] using ho'
  have h6:=Run.assign (x:=canonical.outBase) eo
  have ew : (addr canonical WS (.var scratchReg)).evalB B
      ((((((σ.setVar rows (σ.vars sizeReg)).setVar count (σ.vars sizeReg)).setVar columns (σ.vars sizeReg)).setVar
        canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e)).setVar canonical.bBase
          (σ.vars WS+σ.vars rightReg*σ.vars canonical.e)).setVar canonical.outBase
            (σ.vars WS+σ.vars outputReg*σ.vars canonical.e))=
      some (σ.vars WS+σ.vars scratchReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,scratchReg,rows,count,columns,canonical,he] using hw'
  have h7:=Run.assign (x:=workBase) ew
  have hall:=h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq Run.skip))))))
  exact hall.mono (by simp [Expr.size,addr])

/-- Literal uniform square multiplication call with all argument registers
installed by the program. The output is a decoded matrix product and every
slot below it survives for the next compression or generator iteration. -/
theorem product_call_run {B Sn : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hab : σ.vars leftReg+σ.vars sizeReg*σ.vars sizeReg≤σ.vars rightReg)
    (hbo : σ.vars rightReg+σ.vars sizeReg*σ.vars sizeReg≤σ.vars outputReg)
    (how : σ.vars outputReg+σ.vars sizeReg*σ.vars sizeReg≤σ.vars scratchReg)
    (hfit : σ.vars scratchReg+3≤Sn) :
    ∃τ,Run B program σ τ (34+cost F.e (σ.vars sizeReg) (σ.vars sizeReg) (σ.vars sizeReg)) ∧
      Slots F canonical WS Sn B τ ∧
      slotMatrix F WS τ (σ.vars outputReg) (σ.vars sizeReg)=
        slotMatrix F WS σ (σ.vars leftReg) (σ.vars sizeReg)*
          slotMatrix F WS σ (σ.vars rightReg) (σ.vars sizeReg) ∧
      (∀s<Sn,s+1≤σ.vars outputReg → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hn : σ.vars sizeReg<B := by
    have hle := Nat.le_mul_self (σ.vars sizeReg)
    have hh:=hS.slots_word
    omega
  have hs:=configured_slots F hS
  have hc:=setup_run F hS hn (by omega) (by omega) (by omega) (by omega)
  have he:=hS.base.degree
  change σ.vars "P18.e"=F.e at he
  obtain ⟨τ,hr,hτ,hprod,hprefix,hregs,hin,hout⟩:=
    Problem18IMPAlgebraSlotProduct20261002.product_run F hs
      (by simpa [configured,canonical,rows,count,columns,workBase] using hmod)
      (by simpa [configured,WS,canonical,rows,count,columns,workBase] using hws) hlen
      (by simp [configured,canonical,rows,count,columns,workBase])
      (by simp [configured,canonical,rows,count,columns,workBase])
      (by simp [configured,canonical,rows,count,columns,workBase])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he]) hab hbo how hfit (by decide)
  have hall:=hc.seq hr
  refine ⟨τ,hall.mono (by omega),hτ,?_,?_,(run_frame hall).1,
    (run_frame hall).2.2.2.1 (by repeat' constructor),(run_frame hall).2.2.2.2 (by repeat' constructor)⟩
  · simpa only [configured_matrix F] using hprod
  · intro s hs ho
    exact (hprefix s hs ho).trans (configured_val F σ s)

end
end Mathproof.Problem18IMPAlgebraProductCall20261002
end

-- Module 783/1686: Mathproof.Meta.Problem18IMPAlgebraProductAppend20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraProductAppend20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
noncomputable section
def anchor_m0782 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def q : RNames := ⟨"P18.alg.WS","P18.alg.N","P18.alg.c","P18.alg.n",
  "P18.alg.u","P18.alg.w","P18.alg.j","P18.alg.i","P18.alg.pv","P18.alg.f"⟩
def destinationReg : String := "P18.alg.destination"
def program : Com := .seq Problem18IMPAlgebraProductCall20261002.program
  (copyLoop (fieldMacros anchor_m0782) q (.var destinationReg) (.var outputReg))
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
def cost (n : ℕ) : ℕ := 34+Problem18IMPMatrixProductLoop20261001.cost F.e n n n+
  copyCost (fieldMacros F) (.var destinationReg) (.var outputReg) (n*n)
theorem q_valid : q.Valid canonical := by constructor <;> decide

theorem slotMatrix_setVar (WS x : String) (hx : x≠WS) (σ : Env) (v s n : ℕ) :
    slotMatrix F WS (σ.setVar x v) s n=slotMatrix F WS σ s n := by
  ext i j
  exact val_setVar F canonical hx σ v _

/-- A literal product followed by its actual row copy into the candidate table.
Every earlier candidate, source generator and chosen-basis slot survives. -/
theorem product_append_run {B Sn : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars q.WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hN : σ.vars q.N=σ.vars sizeReg*σ.vars sizeReg)
    (hda : σ.vars destinationReg+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars leftReg)
    (hab : σ.vars leftReg+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars rightReg)
    (hbo : σ.vars rightReg+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars outputReg)
    (how : σ.vars outputReg+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars scratchReg)
    (hfit : σ.vars scratchReg+3 ≤ Sn) :
    ∃τ,Run B program σ τ (cost F (σ.vars sizeReg)) ∧ Slots F canonical q.WS Sn B τ ∧
      slotMatrix F q.WS τ (σ.vars destinationReg) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (σ.vars leftReg) (σ.vars sizeReg)*
          slotMatrix F q.WS σ (σ.vars rightReg) (σ.vars sizeReg) ∧
      (∀s< Sn,s+1 ≤ σ.vars outputReg →
        (s< σ.vars destinationReg ∨ σ.vars destinationReg+σ.vars sizeReg*σ.vars sizeReg ≤ s) →
          val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hproduct,hprefix,hregs,hin,hout⟩:=
    product_call_run F hS hmod hws hlen hab hbo how hfit
  have hd : ξ.vars destinationReg=σ.vars destinationReg := hregs destinationReg (by decide)
  have ho : ξ.vars outputReg=σ.vars outputReg := hregs outputReg (by decide)
  have hNξ : ξ.vars q.N=σ.vars sizeReg*σ.vars sizeReg := by
    rw [hregs q.N (by decide)]; exact hN
  have hSB:=hS.slots_word
  have ed : (Expr.var destinationReg).evalB B ξ=some (σ.vars destinationReg) := by
    rw [←hd]; exact evalB_var (by rw [hd]; omega)
  have eo : (Expr.var outputReg).evalB B ξ=some (σ.vars outputReg) := by
    rw [←ho]; exact evalB_var (by rw [ho]; omega)
  obtain ⟨τ,hcopy,hτ,hvalues,hframe,hregs',hj,harr,hin',hout'⟩:=
    copy_run (fieldMacros F) q q_valid [destinationReg,outputReg] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> constructor <;> decide)
      (.var destinationReg) (.var outputReg) (by simp [VarsIn]) (by simp [VarsIn]) hξ
      ed eo hNξ (by omega) (by omega) (Or.inl (by omega))
  have hall:=hr.seq hcopy
  refine ⟨τ,hall,hτ,?_,?_,(run_frame hall).1,hin'.trans hin,hout'.trans hout⟩
  · change slotMatrix F q.WS ξ (σ.vars outputReg) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (σ.vars leftReg) (σ.vars sizeReg)*
          slotMatrix F q.WS σ (σ.vars rightReg) (σ.vars sizeReg) at hproduct
    rw [←hproduct]
    ext i j
    change val F canonical q.WS τ (σ.vars destinationReg+i.val*σ.vars sizeReg+j.val)=
      val F canonical q.WS ξ (σ.vars outputReg+i.val*σ.vars sizeReg+j.val)
    simpa only [Nat.add_assoc] using hvalues (i.val*σ.vars sizeReg+j.val)
      (Problem18IMPMatrixMemory20261001.index_lt i j)
  · intro s hs ho' houtside
    rw [hframe s hs houtside]
    exact hprefix s hs ho'

end
end Mathproof.Problem18IMPAlgebraProductAppend20261002
end

-- Module 846/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPIdentitySeed20261002
section
/-!
# The identity seed

`seedCom r q sz t ci` writes `0` into slot `0` and then, for `t < N = q.N = n·n` (`n = sz`), the
identity entry `δ(t / n, t mod n)` into slot `inStart N 0 + t`, by one bounded loop with a
run-time test `t / n = t - (t / n)·n`.  No macro programs occur (only `constLoad`), so the code is
the same for every field presentation.  Lead module (Claude), 2026-10-02.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPIdentitySeed20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPNormalizedBanks20261001 (divmod_row)
open Mathproof.Problem18IMPConcreteEliminationBounds20261001 (macroBudget)

/-- Slot `inStart N 0 + t`. -/
def seedAddr (q : RNames) (t : String) : Expr := plus (inBase q (.lit 0)) (.var t)

/-- `t / n = t - (t / n)·n`, i.e. row index = column index. -/
def seedCond (sz t : String) : Cond :=
  .eq (.bin .div (.var t) (.var sz))
    (.bin .sub (.var t) (.bin .mul (.bin .div (.var t) (.var sz)) (.var sz)))

def seedBody (r : FieldNames) (q : RNames) (sz t ci : String) : Com :=
  .seq (.ite (seedCond sz t) (constLoad r q ci (seedAddr q t) 1)
      (constLoad r q ci (seedAddr q t) 0))
    (.assign t (plus (.var t) (.lit 1)))

/-- **The identity seed program.** -/
def seedCom (r : FieldNames) (q : RNames) (sz t ci : String) : Com :=
  .seq (constLoad r q ci (.lit 0) 0)
    (.seq (.assign t (.lit 0)) (.while (.lt (.var t) (.var q.N)) (seedBody r q sz t ci)))

def seedStep (q : RNames) (sz t : String) (e : ℕ) : ℕ :=
  1 + (seedCond sz t).size + constCost (seedAddr q t) e + 4

def seedCost (q : RNames) (sz t : String) (e N : ℕ) : ℕ :=
  constCost (.lit 0) e + (2 + ((4 + seedStep q sz t e) * N + 4))

theorem seedCond_size (sz t : String) : (seedCond sz t).size = 11 := rfl

theorem seedAddr_size (q : RNames) (t : String) : (seedAddr q t).size = 17 := rfl

/-- The seed value of position `u` (`n = 0` never occurs inside the loop). -/
def seedVal (K : Type) [Field K] (n u : ℕ) : K := if u / n = u - u / n * n then 1 else 0

theorem seedVal_entry (K : Type) [Field K] {n i j : ℕ} (hj : j < n) :
    seedVal K n (i * n + j) = if i = j then 1 else 0 := by
  obtain ⟨hd, -⟩ := divmod_row (N := n) (i := i) hj
  unfold seedVal
  rw [hd, show i * n + j - i * n = j by omega]

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- **The identity seed.** -/
theorem seed_run (q : RNames) (sz t ci : String)
    (htS : t ∉ regNames r) (htW : t ≠ q.WS) (htQ : t ∉ q.list)
    (hcS : ci ∉ regNames r) (hcW : ci ≠ q.WS) (hcQ : ci ∉ q.list) (htc : t ≠ ci)
    (hst : sz ≠ t) (hsc : sz ≠ ci)
    {n B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) (hN : σ.vars q.N = n * n)
    (hsz : σ.vars sz = n) (hfit : inStart (n * n) 1 ≤ Sn) :
    ∃ τ, Run B (seedCom r q sz t ci) σ τ (seedCost q sz t F.e (n * n)) ∧
      Slots F r q.WS Sn B τ ∧ val F r q.WS τ 0 = 0 ∧
      (∀ i j : Fin n, val F r q.WS τ (inStart (n * n) 0 + i.val * n + j.val) =
        if i = j then 1 else 0) ∧
      (∀ s < Sn, s ≠ 0 → (s < inStart (n * n) 0 ∨ inStart (n * n) 1 ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ≠ t → x ≠ ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hp := F.prime.two_le
  have hNt : q.N ≠ t := fun e => htQ (e ▸ q.N_mem)
  have hNc : q.N ≠ ci := fun e => hcQ (e ▸ q.N_mem)
  set N := n * n with hNdef
  set I0 := inStart N 0 with hI0
  have hI1 : inStart N 1 = I0 + N := by rw [hI0]; unfold inStart; ring
  have hI5 : 5 ≤ I0 := by rw [hI0]; unfold inStart rowStart; omega
  -- 1. slot 0 := 0
  obtain ⟨σ0, r0, hS0, hv0, hk0, hx0, ha0, hi0, ho0⟩ :=
    const_run q ci hcS hcW [] (by simp) (.lit 0) trivial hS (evalB_lit (by omega))
      (by omega) (v := 0) (by omega)
  have hz0 : val F r q.WS σ0 0 = 0 := by rw [hv0, Nat.cast_zero]
  -- the loop
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars t ≤ N ∧
    (∀ x, x ≠ t → x ≠ ci → τ.vars x = σ.vars x) ∧ val F r q.WS τ 0 = 0 ∧
    (∀ u < τ.vars t, val F r q.WS τ (I0 + u) = seedVal K n u) ∧
    (∀ s < Sn, s ≠ 0 → (s < I0 ∨ I0 + τ.vars t ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0' : I (σ0.setVar t 0) := by
    refine ⟨Slots.setVar F r hS0 htS htW 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxt hxc; simp only [vars_setVar, if_neg hxt]; exact hx0 x hxc
    · rw [val_setVar F r htW]; exact hz0
    · intro u hu; simp at hu
    · intro s hs hs0 _
      rw [val_setVar F r htW, hk0 s hs hs0]
    · intro a h; simp only [arrs_setVar]; exact ha0 a h
    · simp only [inp_setVar]; exact hi0
    · simp only [out_setVar]; exact ho0
  have hNτ : ∀ τ, I τ → τ.vars q.N = N := fun τ h => by
    rw [h.2.2.1 q.N hNt hNc]; exact hN
  have hszτ : ∀ τ, I τ → τ.vars sz = n := fun τ h => by
    rw [h.2.2.1 sz hst hsc]; exact hsz
  have hcond : ∀ τ, I τ →
      (Cond.lt (.var t) (.var q.N)).evalB B τ = some (decide (τ.vars t < N)) := fun τ h => by
    have e := evalB_condLt (B := B) (evalB_var (x := t) (σ := τ) (by have := h.2.1; omega))
      (evalB_var (x := q.N) (σ := τ) (by rw [hNτ τ h]; omega))
    rw [hNτ τ h] at e; exact e
  have hstep : ∀ τ, I τ → (Cond.lt (.var t) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (seedBody r q sz t ci) τ τ' (seedStep q sz t F.e) ∧ I τ' ∧
        N - τ'.vars t < N - τ.vars t := by
    intro τ hτ hc
    rw [hcond τ hτ] at hc
    simp only [Option.some.injEq, decide_eq_true_eq] at hc
    have hτN := hNτ τ hτ
    have hτs := hszτ τ hτ
    obtain ⟨hSτ, hle, hfix, hz, hvals, hkeep, harr, hinp, hout⟩ := hτ
    set u := τ.vars t with hu
    have ht : (Expr.var t).evalB B τ = some u := evalB_var (by omega)
    have hs : (Expr.var sz).evalB B τ = some n := by
      have hnn : n ≤ N := Nat.le_mul_self n
      rw [← hτs]; exact evalB_var (by rw [hτs]; omega)
    -- the address
    have eI0 : (inBase q (.lit 0)).evalB B τ = some I0 :=
      evalB_inBase q (evalB_lit (by omega)) hτN (by omega)
    have ead : (seedAddr q t).evalB B τ = some (I0 + u) := by
      unfold seedAddr plus; exact evalB_bin eI0 ht (by change I0 + u < B; omega)
    -- the test
    have hdl : u / n ≤ u := Nat.div_le_self u n
    have hml : u / n * n ≤ u := Nat.div_mul_le_self u n
    have e1 : (Expr.bin .div (.var t) (.var sz)).evalB B τ = some (u / n) :=
      evalB_bin ht hs (by change u / n < B; omega)
    have e2 : (Expr.bin .mul (.bin .div (.var t) (.var sz)) (.var sz)).evalB B τ =
        some (u / n * n) := evalB_bin e1 hs (by change u / n * n < B; omega)
    have e3 : (Expr.bin .sub (.var t) (.bin .mul (.bin .div (.var t) (.var sz)) (.var sz))).evalB
        B τ = some (u - u / n * n) := evalB_bin ht e2 (by change u - u / n * n < B; omega)
    have ec : (seedCond sz t).evalB B τ = some (u / n == u - u / n * n) := evalB_condEq e1 e3
    have hl : ∀ x ∈ [q.N, t], x ≠ ci := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hNc
      · exact htc
    have hvar : VarsIn [q.N, t] (seedAddr q t) := by
      simp [seedAddr, inBase, nn, plus, VarsIn]
    -- the ite
    obtain ⟨τ1, r1, hS1, hv1, hk1, hx1, ha1, hi1, ho1⟩ : ∃ τ1, Run B (.ite (seedCond sz t)
        (constLoad r q ci (seedAddr q t) 1) (constLoad r q ci (seedAddr q t) 0)) τ τ1
        (1 + (seedCond sz t).size + constCost (seedAddr q t) F.e) ∧ Slots F r q.WS Sn B τ1 ∧
        val F r q.WS τ1 (I0 + u) = seedVal K n u ∧
        (∀ s < Sn, s ≠ I0 + u → val F r q.WS τ1 s = val F r q.WS τ s) ∧
        (∀ x, x ≠ ci → τ1.vars x = τ.vars x) ∧ (∀ a, a ≠ r.mem → τ1.arrs a = τ.arrs a) ∧
        τ1.inp = τ.inp ∧ τ1.out = τ.out := by
      by_cases hb : u / n = u - u / n * n
      · obtain ⟨τ1, rr, hS1, hv, hk, hx, ha, hi, ho⟩ :=
          const_run q ci hcS hcW [q.N, t] hl (seedAddr q t) hvar hSτ ead (by omega) (v := 1)
            (by omega)
        refine ⟨τ1, Run.ite_true (by rw [ec, (beq_iff_eq).mpr hb]) rr, hS1, ?_, hk, hx, ha, hi, ho⟩
        rw [hv, seedVal, if_pos hb, Nat.cast_one]
      · obtain ⟨τ1, rr, hS1, hv, hk, hx, ha, hi, ho⟩ :=
          const_run q ci hcS hcW [q.N, t] hl (seedAddr q t) hvar hSτ ead (by omega) (v := 0)
            (by omega)
        refine ⟨τ1, Run.ite_false (by rw [ec, beq_false_of_ne hb]) rr, hS1, ?_, hk, hx, ha, hi, ho⟩
        rw [hv, seedVal, if_neg hb, Nat.cast_zero]
    have ht1 : τ1.vars t = u := hx1 t htc
    have r2 := Run.assign (x := t) (e := plus (.var t) (.lit 1)) (σ := τ1)
      (evalB_bin (show (Expr.var t).evalB B τ1 = some u from by
          rw [← ht1]; exact evalB_var (by rw [ht1]; omega)) (evalB_lit (by omega))
        (by change u + 1 < B; omega))
    refine ⟨τ1.setVar t (u + 1), r1.seq r2, ⟨Slots.setVar F r hS1 htS htW _,
      by simp only [vars_setVar, if_true]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by simp only [vars_setVar, if_true]; omega⟩
    · intro x hxt hxc
      simp only [vars_setVar, if_neg hxt]
      rw [hx1 x hxc]; exact hfix x hxt hxc
    · rw [val_setVar F r htW, hk1 0 (by omega) (by omega)]; exact hz
    · intro v hv
      simp only [vars_setVar, if_true] at hv
      rw [val_setVar F r htW]
      by_cases hvu : v = u
      · subst hvu; exact hv1
      · rw [hk1 _ (by omega) (by omega)]; exact hvals v (by omega)
    · intro s hs hs0 hso
      simp only [vars_setVar, if_true] at hso
      have hne : s ≠ I0 + u := by rcases hso with h | h <;> omega
      rw [val_setVar F r htW, hk1 s hs hne]
      exact hkeep s hs hs0 (by rcases hso with h | h
                               · exact Or.inl h
                               · exact Or.inr (by omega))
    · intro a h; simp only [arrs_setVar]; rw [ha1 a h]; exact harr a h
    · simp only [inp_setVar]; rw [hi1]; exact hinp
    · simp only [out_setVar]; rw [ho1]; exact hout
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => N - τ.vars t)
    (seedStep q sz t F.e) (fun τ h => ⟨_, hcond τ h⟩) hstep hI0'
  have hcf' := hcf
  rw [hcond τf hIf] at hcf'
  obtain ⟨hSf, hlef, hfixf, hzf, hvalsf, hkeepf, harrf, hinpf, houtf⟩ := hIf
  have htf : τf.vars t = N := by
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf'
    omega
  refine ⟨τf, ?_, hSf, hzf, ?_, ?_, hfixf, harrf, hinpf, houtf⟩
  · refine (r0.seq ((Run.assign (x := t) (evalB_lit (σ := σ0) (by omega : 0 < B))).seq
      hrf)).mono (le_of_eq ?_)
    simp only [vars_setVar, if_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var t) (Expr.var q.N)).size = 3 := rfl
    rw [e1, e2]; unfold seedCost; ring
  · intro i j
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at h1
    rw [Nat.add_assoc, hvalsf _ (by rw [htf]; have := j.isLt; omega), seedVal_entry K j.isLt]
    by_cases h : i = j
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun e => h (Fin.ext e))]
  · intro s hs hs0 hso
    exact hkeepf s hs hs0 (by rw [htf, ← hI1]; exact hso)

/-! ## The cost in the macro budget -/

variable [DecidableEq K]

/-! ## The size-register instance -/

def seedT : String := "P18.alg.seed.t"
def seedCi : String := "P18.alg.seed.ci"

/-- **The identity seed with the algebra size register and the canonical field registers.** -/
theorem seed_run_sizeReg (q : RNames) (htQ : seedT ∉ q.list) (hcQ : seedCi ∉ q.list)
    {n B Sn : ℕ} {σ : Env} (hS : Slots F canonical q.WS Sn B σ) (hN : σ.vars q.N = n * n)
    (hsz : σ.vars Problem18IMPAlgebraProductCall20261002.sizeReg = n)
    (hfit : inStart (n * n) 1 ≤ Sn) :
    ∃ τ, Run B (seedCom canonical q Problem18IMPAlgebraProductCall20261002.sizeReg seedT seedCi) σ
        τ (seedCost q Problem18IMPAlgebraProductCall20261002.sizeReg seedT F.e (n * n)) ∧
      Slots F canonical q.WS Sn B τ ∧ val F canonical q.WS τ 0 = 0 ∧
      (∀ i j : Fin n, val F canonical q.WS τ (inStart (n * n) 0 + i.val * n + j.val) =
        if i = j then 1 else 0) ∧
      (∀ s < Sn, s ≠ 0 → (s < inStart (n * n) 0 ∨ inStart (n * n) 1 ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ x, x ≠ seedT → x ≠ seedCi → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out :=
  seed_run q _ seedT seedCi (by decide) (fun e => htQ (e ▸ by simp [RNames.list])) htQ
    (by decide) (fun e => hcQ (e ▸ by simp [RNames.list])) hcQ (by decide) (by decide)
    (by decide) hS hN hsz hfit

end Mathproof.Problem18ClaudeIMPIdentitySeed20261002
end

-- Module 853/1686: Mathproof.Meta.Problem18IMPMatrixPowerMap20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPMatrixPowerMap20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001

-- A single fixed program, independent of the field and the matrix dimensions.
def inputBase : String := "P18.powerMap.input"
def outputBase : String := "P18.powerMap.output"
def count : String := "P18.powerMap.count"
def index : String := "P18.powerMap.index"
def addr (base : String) : Expr := .add (.var base) (.mul (.var canonical.e) (.var index))
def body : Com := .seq
  (call canonical (addr inputBase) (addr inputBase) (addr outputBase) Primitive.power.code)
  (.assign index (.add (.var index) (.lit 1)))
def routine : Com := .seq (.assign index (.lit 0))
  (.while (.lt (.var index) (.var count)) body)

def Frame (σ τ : Env) : Prop :=
  (∀x,x≠index→x∉callRegisters→τ.vars x=σ.vars x) ∧
  (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

theorem frame_refl (σ : Env) : Frame σ σ := ⟨fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩
theorem frame_trans {σ ρ τ : Env} (h : Frame σ ρ) (h' : Frame ρ τ) : Frame σ τ :=
  ⟨fun x hx hs=>(h'.1 x hx hs).trans (h.1 x hx hs),
    fun a=>(h'.2.1 a).trans (h.2.1 a),h'.2.2.1.trans h.2.2.1,h'.2.2.2.trans h.2.2.2⟩
theorem frame_set (σ : Env) (i : Nat) : Frame σ (σ.setVar index i) := by
  refine ⟨?_,fun _=>rfl,rfl,rfl⟩
  intro x hx _
  simp [Env.setVar,hx]

def stepCost (e q : Nat) : Nat := 100000*(e+1)^2*(q.size+1)+100

variable {K : Type} [Field K] (F : FieldPresentation K)

structure Input (B : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  bound : σ.vars count<B
  exponent : σ.vars canonical.exp<B
  source : σ.vars inputBase+F.e*σ.vars count≤(σ.arrs canonical.mem).length
  output : σ.vars outputBase+F.e*σ.vars count≤(σ.arrs canonical.mem).length
  separate : σ.vars outputBase+F.e*σ.vars count≤σ.vars inputBase ∨
    σ.vars inputBase+F.e*σ.vars count≤σ.vars outputBase
  modulus : σ.vars outputBase+F.e*σ.vars count≤σ.vars canonical.modBase ∨
    σ.vars canonical.modBase+F.e≤σ.vars outputBase

structure Invariant (B : Nat) (σ ρ : Env) : Prop where
  valid : ValidMemory F B ρ
  frame : Frame σ ρ
  memory : ∀j<(σ.arrs canonical.mem).length,
    j<σ.vars outputBase ∨ σ.vars outputBase+F.e*σ.vars count≤j→
      (ρ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0
  progress : ρ.vars index≤σ.vars count
  values : ∀i<ρ.vars index,
    decode F (slice F ρ canonical (σ.vars outputBase+F.e*i))=
      decode F (slice F σ canonical (σ.vars inputBase+F.e*i))^σ.vars canonical.exp

theorem addr_eval {B : Nat} {σ : Env} (h : ValidMemory F B σ) (base : String)
    (hi:σ.vars index<B) (hfit:Fits F σ (σ.vars base+F.e*σ.vars index)) :
    (addr base).evalB B σ=some (σ.vars base+F.e*σ.vars index) := by
  have ha:σ.vars base+F.e*σ.vars index<B:=
    ((Nat.le_add_right _ F.e).trans hfit).trans_lt h.memory_word
  have hb:σ.vars base<B:=by omega
  have hp:F.e*σ.vars index<B:=by omega
  have he:σ.vars canonical.e<B:=by rw [h.degree];exact h.degree_word
  have hh:=evalB_bin (op:=Bop.mul) (evalB_var he)
    (evalB_var hi : (Expr.var index).evalB B σ=some (σ.vars index))
    (by change σ.vars canonical.e*σ.vars index<B;rw [h.degree];exact hp)
  simpa only [addr,h.degree,Bop.apply] using evalB_bin (op:=Bop.add) (evalB_var hb) hh
    (by change σ.vars base+σ.vars canonical.e*σ.vars index<B;rw [h.degree];exact ha)

/-- One concrete power call, followed by the literal counter increment. -/
theorem iteration_run {B : Nat} {σ ρ : Env} (h : Input F B σ)
    (hr : Invariant F B σ ρ) (hi:ρ.vars index<σ.vars count) :
    ∃τ,Run B body ρ τ (stepCost F.e (σ.vars canonical.exp)) ∧
      Invariant F B σ τ ∧ τ.vars index=ρ.vars index+1 := by
  let i:=ρ.vars index
  have ea:ρ.vars inputBase=σ.vars inputBase:=hr.frame.1 _ (by decide) (by decide)
  have eo:ρ.vars outputBase=σ.vars outputBase:=hr.frame.1 _ (by decide) (by decide)
  have em:ρ.vars canonical.modBase=σ.vars canonical.modBase:=hr.frame.1 _ (by decide) (by decide)
  have eq:ρ.vars canonical.exp=σ.vars canonical.exp:=hr.frame.1 _ (by decide) (by decide)
  have mul:F.e*i+F.e≤F.e*σ.vars count:=by
    have hh:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
    simpa only [Nat.mul_succ] using hh
  have ha:Fits F ρ (ρ.vars inputBase+F.e*i):=by
    unfold Fits;rw [ea,hr.frame.2.1];have hh:=h.source;omega
  have ho:Fits F ρ (ρ.vars outputBase+F.e*i):=by
    unfold Fits;rw [eo,hr.frame.2.1];have hh:=h.output;omega
  have hd:Disjoint F (ρ.vars outputBase+F.e*i) (ρ.vars inputBase+F.e*i):=by
    rw [eo,ea];rcases h.separate with hh|hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hm:Disjoint F (ρ.vars outputBase+F.e*i) (ρ.vars canonical.modBase):=by
    rw [eo,em];rcases h.modulus with hh|hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hei:=addr_eval F hr.valid inputBase (hi.trans h.bound) ha
  have heo:=addr_eval F hr.valid outputBase (hi.trans h.bound) ho
  obtain ⟨ξ,hcall,hξ,hv,hcells,hframe⟩:=dynamic_call_run F .power
    (addr inputBase) (addr inputBase) (addr outputBase) hr.valid hei
    (by simpa [addr,Expr.evalB,Env.setVar,canonical,inputBase,outputBase,index,i] using hei)
    (by simpa [addr,Expr.evalB,Env.setVar,canonical,inputBase,outputBase,index,i] using heo)
    ha ha ho hd hd hm (by rw [eq];exact h.exponent)
  have hidx:ξ.vars index=ρ.vars index:=hframe.1 _ (by decide)
  let τ:=ξ.setVar index (ρ.vars index+1)
  have hbound:=h.bound
  have hincr:(Expr.add (.var index) (.lit 1)).evalB B ξ=some (ρ.vars index+1):=by
    have hiB:ξ.vars index<B:=by rw [hidx];exact hi.trans h.bound
    simpa only [hidx,Bop.apply] using evalB_bin (op:=Bop.add) (evalB_var hiB)
      (evalB_lit (show 1<B by omega)) (by change ξ.vars index+1<B;rw [hidx];omega)
  have hrun:Run B body ρ τ (stepCost F.e (σ.vars canonical.exp)):=by
    have hh:=hcall.seq (Run.assign (x:=index) hincr)
    exact hh.mono (by simp only [stepCost,addr,Expr.size,Primitive.cost,eq];omega)
  have hξframe:Frame ρ ξ:=⟨fun x _ hx=>hframe.1 x hx,hframe.2.2⟩
  have htframe:=frame_trans hr.frame (frame_trans hξframe (frame_set ξ (ρ.vars index+1)))
  have htvalid:=Problem18IMPMatrixDot20261001.validMemory_setVar F hξ index
    (ρ.vars index+1) (by decide) (by decide) (by decide)
  have hout:decode F (slice F τ canonical (σ.vars outputBase+F.e*i))=
      decode F (slice F σ canonical (σ.vars inputBase+F.e*i))^σ.vars canonical.exp:=by
    change decode F (slice F ξ canonical (σ.vars outputBase+F.e*i))=_
    rw [eo,ea,eq] at hv
    change decode F (slice F ξ canonical (σ.vars outputBase+F.e*i))=
      decode F (slice F ρ canonical (σ.vars inputBase+F.e*i))^σ.vars canonical.exp at hv
    rw [hv]
    congr 2
    funext j
    apply hr.memory
    · have hj:=j.isLt;have hh:=h.source;omega
    · have hj:=j.isLt;rcases h.separate with hh|hh
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
  refine ⟨τ,hrun,⟨htvalid,htframe,?_,?_,?_⟩,by simp [τ]⟩
  · intro j hj hsep
    change (ξ.arrs canonical.mem).getD j 0=_
    apply (hcells j (by rw [hr.frame.2.1];exact hj) ?_).trans (hr.memory j hj hsep)
    rw [eo]
    rcases hsep with hh|hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · change ρ.vars index+1≤σ.vars count;omega
  · intro j hj
    change j<ρ.vars index+1 at hj
    by_cases he:j=i
    · subst j;exact hout
    have hj' : j < i :=by dsimp [i] at *;omega
    have hs:slice F τ canonical (σ.vars outputBase+F.e*j)=
        slice F ρ canonical (σ.vars outputBase+F.e*j):=by
      funext k
      apply hcells
      · rw [hr.frame.2.1];have hk:=k.isLt;have hh:=h.output
        have hmj:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt (hj'.trans hi));
        simp only [Nat.mul_succ] at hmj;omega
      · rw [eo]
        have hk:=k.isLt
        have hmj:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hj')
        simp only [Nat.mul_succ] at hmj
        exact Or.inl (by omega)
    rw [hs]
    exact hr.values j hj'

/-- All entries are powered by the same runtime exponent, with an actual
polynomial loop trace and no assumed arithmetic or loop execution. -/
theorem routine_run {B : Nat} {σ : Env} (h : Input F B σ) :
    ∃τ,Run B routine σ τ ((stepCost F.e (σ.vars canonical.exp)+4)*σ.vars count+6) ∧
      Invariant F B σ τ ∧ τ.vars index=σ.vars count := by
  let ρ:=σ.setVar index 0
  let I:=Invariant F B σ
  let V:=fun τ:Env=>σ.vars count-τ.vars index
  have hdef:∀τ,I τ→∃v,(Cond.lt (.var index) (.var count)).evalB B τ=some v:=by
    intro τ ht
    have hc:=ht.frame.1 count (by decide) (by decide)
    exact evalB_condLt_vars (ht.progress.trans_lt h.bound) (by rw [hc];exact h.bound)
  have hstep:∀τ,I τ→(Cond.lt (.var index) (.var count)).evalB B τ=some true→
      ∃ξ,Run B body τ ξ (stepCost F.e (σ.vars canonical.exp)) ∧ I ξ ∧ V ξ<V τ:=by
    intro τ ht hh
    have hc:=ht.frame.1 count (by decide) (by decide)
    have hb:=evalB_condLt
      (evalB_var (ht.progress.trans_lt h.bound) : (Expr.var index).evalB B τ=some (τ.vars index))
      (evalB_var (by rw [hc];exact h.bound) : (Expr.var count).evalB B τ=some (τ.vars count))
    rw [hh,hc] at hb
    have hi:τ.vars index<σ.vars count:=by simpa using hb.symm
    obtain ⟨ξ,hr,hξ,hincr⟩:=iteration_run F h ht hi
    refine ⟨ξ,hr,hξ,?_⟩
    dsimp [V];rw [hincr];omega
  have hstart:I ρ:=⟨Problem18IMPMatrixDot20261001.validMemory_setVar F h.valid index 0
    (by decide) (by decide) (by decide),frame_set σ 0,fun _ _ _=>rfl,
    by simp [ρ],by intro j hj;simpa [ρ] using hj⟩
  obtain ⟨τ,hr,ht,hfalse⟩:=Run.while_count I V _ hdef hstep hstart
  have hc:=ht.frame.1 count (by decide) (by decide)
  have hb:=evalB_condLt
    (evalB_var (ht.progress.trans_lt h.bound) : (Expr.var index).evalB B τ=some (τ.vars index))
    (evalB_var (by rw [hc];exact h.bound) : (Expr.var count).evalB B τ=some (τ.vars count))
  rw [hfalse,hc] at hb
  have hn:¬τ.vars index<σ.vars count:=by simpa using hb.symm
  refine ⟨τ,?_,ht,by have hp:=ht.progress;omega⟩
  have hbound:=h.bound
  have hz:Run B (.assign index (.lit 0)) σ ρ 2:=Run.assign (evalB_lit (by omega : 0<B))
  exact (hz.seq hr).mono (by simp [V,ρ,Env.setVar,Cond.size,Expr.size,Nat.add_comm];omega)

end Mathproof.Problem18IMPMatrixPowerMap20261001
end

-- Module 854/1686: Mathproof.Meta.Problem18P36LargeCovariantController20261003
section
/-!
# P36 large branch: fixed runtime raw-second controller

The source tensor and its entrywise q-power occupy two row-major buffers.  A
single fixed strided-dot program computes the complete `rawSecond` family in
the generator-major order `l,m,i,j`.  All dimensions are runtime registers;
no tensor dimension occurs in the syntax of `program`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace Mathproof.Problem18P36LargeCovariantController20261003

open Matrix Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPMatrixDot20261001
open Problem18LargeRootPredicate20261001

def dimA : String := "P36.large.a"
def dimB : String := "P36.large.b"
def dimC : String := "P36.large.c"
def sourceBase : String := "P36.large.source"
def poweredBase : String := "P36.large.powered"
def familyBase : String := "P36.large.second.family"
def cursor : String := "P36.large.second.cursor"
def limit : String := "P36.large.second.limit"
def scratchBase : String := "P36.large.second.scratch"

def exA : Expr := .var dimA
def exB : Expr := .var dimB
def exC : Expr := .var dimC
def exT : Expr := .var cursor

/-- With output order `l,m,i,j`, each `a x a` generator is contiguous. -/
def remExpr (x y : Expr) : Expr := .sub x (.mul (.div x y) y)
def jExpr : Expr := remExpr exT exA
def iExpr : Expr := remExpr (.div exT exA) exA
def mExpr : Expr := remExpr (.div exT (.mul exA exA)) exB
def lExpr : Expr := .div exT (.mul exB (.mul exA exA))

def tensorEntry (base : String) (i l : Expr) : Expr :=
  .add (.var base) (.mul (.var canonical.e) (.add (.mul i exB) l))

def outputEntry : Expr :=
  .add (.var familyBase) (.mul (.var canonical.e) exT)

def strideExpr : Expr := .mul exA exB

/-- Install one direct contraction in the existing audited strided-dot ABI. -/
def installDot : Com :=
  .seq (.assign count exC) <|
  .seq (.assign baseA (tensorEntry sourceBase iExpr lExpr)) <|
  .seq (.assign baseB (tensorEntry poweredBase jExpr mExpr)) <|
  .seq (.assign strideA strideExpr) <|
  .seq (.assign strideB strideExpr) <|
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

/-- One fixed program for every runtime `(a,b,c)`. -/
def program : Com :=
  .seq (.assign cursor (.lit 0)) <|
  .seq (.assign limit (.mul (.mul exB exB) (.mul exA exA))) <|
    .while (.lt (.var cursor) (.var limit)) body

theorem program_fixed (a b c : Nat) : program = program := rfl

variable {K : Type} [Field K]

/-- The literal direct contraction computed by the strided dot. -/
theorem rawSecond_eq_strided_sum {a b c : Nat} (u : Bool) (q : Nat)
    (A : RectTensor a b c K) (l m : Fin b) (i j : Fin a) :
    rawSecond u q A (l,m) i j =
      ∑ k : Fin c, A k (i,l) *
        (if u then A k (j,m)^q else A k (j,m)) := by
  cases u <;>
    simp [rawSecond,rawAdjoint,
      Problem18LargeSourcePredicate20261001.middleSlice,Matrix.mul_apply]

open Problem18IMPMatrixPowerMap20261001

/-- Literal powered-buffer prefix. It installs source/output bases and the
runtime coefficient count, then invokes the certified fixed power-map loop. -/
def powerSetup : Com :=
  .seq (.assign Problem18IMPMatrixPowerMap20261001.inputBase (.var sourceBase)) <|
  .seq (.assign Problem18IMPMatrixPowerMap20261001.outputBase (.var poweredBase)) <|
    .assign Problem18IMPMatrixPowerMap20261001.count (.mul exC (.mul exA exB))

def preparePowered : Com :=
  .seq powerSetup Problem18IMPMatrixPowerMap20261001.routine

def powerS1 (sigma : Env) (src : Nat) : Env :=
  sigma.setVar Problem18IMPMatrixPowerMap20261001.inputBase src
def powerS2 (sigma : Env) (src dst : Nat) : Env :=
  (powerS1 sigma src).setVar Problem18IMPMatrixPowerMap20261001.outputBase dst
def powerInstalled (sigma : Env) (src dst n : Nat) : Env :=
  (powerS2 sigma src dst).setVar Problem18IMPMatrixPowerMap20261001.count n

/-- Exact execution of the fixed powered-buffer prefix. Its only premise beyond
literal expression evaluations is the allocated-buffer contract of the audited
power-map routine. -/
theorem preparePowered_run (F : FieldPresentation K)
    {B src dst n : Nat} {sigma : Env}
    (hsrc : (Expr.var sourceBase).evalB B sigma = some src)
    (hdst : (Expr.var poweredBase).evalB B
      (powerS1 sigma src) = some dst)
    (hn : (Expr.mul exC (.mul exA exB)).evalB B
      (powerS2 sigma src dst) = some n)
    (hinput : Problem18IMPMatrixPowerMap20261001.Input F B
      (powerInstalled sigma src dst n)) :
    ∃ tau, Run B preparePowered sigma tau
        (10 + (Problem18IMPMatrixPowerMap20261001.stepCost F.e
          ((powerInstalled sigma src dst n).vars canonical.exp) + 4) * n + 6) ∧
      Problem18IMPMatrixPowerMap20261001.Invariant F B
        (powerInstalled sigma src dst n) tau ∧
      tau.vars Problem18IMPMatrixPowerMap20261001.index = n := by
  let rho := powerInstalled sigma src dst n
  have hset :
      Run B
        (.seq (.assign Problem18IMPMatrixPowerMap20261001.inputBase
            (.var sourceBase))
          (.seq (.assign Problem18IMPMatrixPowerMap20261001.outputBase
              (.var poweredBase))
            (.assign Problem18IMPMatrixPowerMap20261001.count
              (.mul exC (.mul exA exB)))))
        sigma rho 10 := by
    exact ((Run.assign (x:=Problem18IMPMatrixPowerMap20261001.inputBase) hsrc).seq
      ((Run.assign (x:=Problem18IMPMatrixPowerMap20261001.outputBase) hdst).seq
      (Run.assign (x:=Problem18IMPMatrixPowerMap20261001.count) hn))).mono (by
        simp [exA,exB,exC,Expr.size])
  obtain ⟨tau,hr,ht,hi⟩ :=
    Problem18IMPMatrixPowerMap20261001.routine_run F hinput
  have hcount : rho.vars Problem18IMPMatrixPowerMap20261001.count = n := by
    simp [rho,powerInstalled,powerS1,powerS2]
  rw [hcount] at hr hi
  refine ⟨tau,?_,ht,hi⟩
  exact (hset.seq hr).mono (by omega)

/-! The direct-dot loop above is useful when generator-major storage is required.
For certification we can reuse an even larger existing block: rawSecond is one
matrix product after viewing the source as an (a*b)-by-c matrix and its powered
copy as a c-by-(a*b) matrix.  Thus the already certified product controller
supplies the complete outer while invariant and all dot calls wholesale. -/

def transposedBase : String := "P36.large.transposed"

def installProduct : Com :=
  .seq (.assign canonical.aBase (.var transposedBase)) <|
  .seq (.assign canonical.bBase (.var poweredBase)) <|
  .seq (.assign canonical.outBase (.var familyBase)) <|
  .seq (.assign Problem18IMPMatrixProductLoop20261001.rows
      (.mul exA exB)) <|
  .seq (.assign Problem18IMPMatrixProductLoop20261001.columns
      (.mul exA exB)) <|
  .seq (.assign Problem18IMPMatrixDot20261001.count exC) <|
    .assign Problem18IMPMatrixProductLoop20261001.workBase
      (.var scratchBase)

def productProgram : Com :=
  .seq installProduct Problem18IMPMatrixProductLoop20261001.routine

def productS1 (sigma : Env) (left : Nat) : Env :=
  sigma.setVar canonical.aBase left
def productS2 (sigma : Env) (left right : Nat) : Env :=
  (productS1 sigma left).setVar canonical.bBase right
def productS3 (sigma : Env) (left right out : Nat) : Env :=
  (productS2 sigma left right).setVar canonical.outBase out
def productS4 (sigma : Env) (left right out ab : Nat) : Env :=
  (productS3 sigma left right out).setVar
    Problem18IMPMatrixProductLoop20261001.rows ab
def productS5 (sigma : Env) (left right out ab : Nat) : Env :=
  (productS4 sigma left right out ab).setVar
    Problem18IMPMatrixProductLoop20261001.columns ab
def productS6 (sigma : Env) (left right out ab c : Nat) : Env :=
  (productS5 sigma left right out ab).setVar
    Problem18IMPMatrixDot20261001.count c
def productInstalled (sigma : Env) (left right out ab c scratch : Nat) : Env :=
  (productS6 sigma left right out ab c).setVar
    Problem18IMPMatrixProductLoop20261001.workBase scratch

/-- Exact installer trace for the product realization of rawSecond. -/
theorem installProduct_run {B left right out ab c scratch : Nat} {sigma : Env}
    (hleft : (Expr.var transposedBase).evalB B sigma = some left)
    (hright : (Expr.var poweredBase).evalB B (productS1 sigma left) = some right)
    (hout : (Expr.var familyBase).evalB B
      (productS2 sigma left right) = some out)
    (hab1 : (Expr.mul exA exB).evalB B
      (productS3 sigma left right out) = some ab)
    (hab2 : (Expr.mul exA exB).evalB B
      (productS4 sigma left right out ab) = some ab)
    (hc : exC.evalB B (productS5 sigma left right out ab) = some c)
    (hs : (Expr.var scratchBase).evalB B
      (productS6 sigma left right out ab c) = some scratch) :
    Run B installProduct sigma
      (productInstalled sigma left right out ab c scratch) 18 := by
  have h1 : Run B (.assign canonical.aBase (.var transposedBase))
      sigma (productS1 sigma left) 2 := Run.assign hleft
  have h2 : Run B (.assign canonical.bBase (.var poweredBase))
      (productS1 sigma left) (productS2 sigma left right) 2 :=
    Run.assign hright
  have h3 : Run B (.assign canonical.outBase (.var familyBase))
      (productS2 sigma left right) (productS3 sigma left right out) 2 :=
    Run.assign hout
  have h4 : Run B (.assign Problem18IMPMatrixProductLoop20261001.rows
      (.mul exA exB)) (productS3 sigma left right out)
      (productS4 sigma left right out ab) 4 := Run.assign hab1
  have h5 : Run B (.assign Problem18IMPMatrixProductLoop20261001.columns
      (.mul exA exB)) (productS4 sigma left right out ab)
      (productS5 sigma left right out ab) 4 := Run.assign hab2
  have h6 : Run B (.assign Problem18IMPMatrixDot20261001.count exC)
      (productS5 sigma left right out ab)
      (productS6 sigma left right out ab c) 2 := Run.assign hc
  have h7 : Run B (.assign Problem18IMPMatrixProductLoop20261001.workBase
      (.var scratchBase)) (productS6 sigma left right out ab c)
      (productInstalled sigma left right out ab c scratch) 2 := Run.assign hs
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))).mono (by
    simp [installProduct,Expr.size])

/-- At the mathematical level, the raw-second family is precisely the product
of the flattened source transpose and the flattened adjoint source. -/
def sourceTranspose {a b c : Nat} (A : RectTensor a b c K) :
    Matrix (Fin a × Fin b) (Fin c) K :=
  fun il k => A k il

end Mathproof.Problem18P36LargeCovariantController20261003
end

-- Module 864/1686: Mathproof.Meta.Problem18ConcreteSolverPoint20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18ConcreteSolverPoint20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPPivot20261001
open Problem18FiniteParameterDecision20261001
open Problem18ClaudeIMPCertBuild20261001 Problem18ClaudeIMPCert20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929
open Problem18EffectiveEliminationBackend20261001
open Problem18DenseMonomialEnumeration20260930 Problem18MacaulayAlgorithm20260930
open Problem18UniformMembershipCertificate20260930 Problem18FiniteLocusRecognition20260930
open Problem18PointExtraction20261001

noncomputable section
def anchor_m0863 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- One fixed program for every field: all field-dependent proof data are erased. -/
def coordinateProgram (q : RNames) (an : ANames) : Com :=
  certCom (fieldMacros anchor_m0863) q an

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem coordinateProgram_eq (q : RNames) (an : ANames) :
    coordinateProgram q an  =  certCom (fieldMacros F) q an :=  rfl

/-- These are the actual stored Macaulay/constant/query rows, not an assumed
certificate or execution. The row loader is a separate concrete program. -/
structure Loaded (q : RNames) (an : ANames) {M : Nat} (d : Nat)
    (sys : List (DenseInput M d K)) (t : Fin M) (B Sn sv xv ov : Nat) (σ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B σ
  zero : val F canonical q.WS σ 0  =  0
  cols : σ.vars an.c  =  (boundedExponents M (d+certificateDegree M d 1)).length
  rows : σ.vars an.m  =  (coordRows d sys).length
  source : σ.vars an.sB  =  sv
  query : σ.vars an.xB  =  xv
  output : σ.vars an.oB  =  ov
  work_before : rowStart ((boundedExponents M (d+certificateDegree M d 1)).length +
    (coordRows d sys).length) (coordRows d sys).length  ≤  sv
  source_before : sv + (coordRows d sys).length *
    (boundedExponents M (d+certificateDegree M d 1)).length  ≤  xv
  query_before : xv + (boundedExponents M (d+certificateDegree M d 1)).length  ≤  ov
  output_fits : ov + (coordRows d sys).length  ≤  Sn
  source_values : ∀ u (hu : u  <  (coordRows d sys).length)
      (k : Fin (boundedExponents M (d+certificateDegree M d 1)).length),
    val F canonical q.WS σ (sv+u*(boundedExponents M (d+certificateDegree M d 1)).length+k.val)  =
      read (coordRows d sys)[u] k
  query_values : ∀ k : Fin (boundedExponents M (d+certificateDegree M d 1)).length,
    val F canonical q.WS σ (xv+k.val)  =  read (powerRow (d+certificateDegree M d 1) t 1) k

end
end Mathproof.Problem18ConcreteSolverPoint20261001
end

-- Module 865/1686: Mathproof.Meta.Problem18ConcreteSolverCertificate20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverCertificate20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPConsts20261001
open Problem18ClaudeIMPMacaulay20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929
open Problem18EffectiveEliminationBackend20261001
open Problem18DenseMonomialEnumeration20260930 Problem18MacaulayAlgorithm20260930
open Problem18ConcreteSolverPoint20261001
open Problem18ClaudeIMPGather20261001
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

noncomputable section
def anchor_m0864 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- Static rows used for lower powers and the singleton constant row. -/
def extraRows {K : Type} [NatCast K] (L R : Nat) (v : Vector Nat (R*L)) : List (Vector K L) :=
  List.ofFn (fun i : Fin R => Vector.ofFn (fun j : Fin L =>
    (v[i.val*L+j.val]'(by have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.isLt); nlinarith [j.isLt]) : K)))

def extraStart (mn : MNames) (n d E : Nat) : Expr :=
  plus (.var mn.oB) (.bin .mul (.bin .mul (.var mn.R) (.lit (lenM n E))) (.lit (lenL n d E)))

/-- Builds every Macaulay row, writes the static extra rows and query, then
executes Gaussian certification. No loaded certificate or Gaussian oracle. -/
def program (q : RNames) (mn : MNames) (an : ANames) (n d E R : Nat)
    (v : Vector Nat (R*lenL n d E)) (query : Vector Nat (lenL n d E)) : Com :=
  .seq (macLoop (fieldMacros anchor_m0864) q mn n d E)
    (.seq (constsCom canonical q mn.t (extraStart mn n d E) v.toList 0)
      (.seq (constsCom canonical q mn.t (.var an.xB) query.toList 0)
        (coordinateProgram q an)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Recursive static gathers have exactly the same syntax in every field. -/
theorem gather_program_eq (q : RNames) (src dst : Expr) (tbl : List (Option Nat)) (i : Nat) :
    gatherCom (fieldMacros anchor_m0864) q src dst tbl i = gatherCom (fieldMacros F) q src dst tbl i := by
  induction tbl generalizing i with
  | nil => rfl
  | cons a as ih => simp only [gatherCom,ih]; rfl

theorem macaulay_gathers_eq (q : RNames) (mn : MNames) (n d E : Nat)
    (as : List (FinExponent n)) (j : Nat) :
    macGathers (fieldMacros anchor_m0864) q mn n d E as j = macGathers (fieldMacros F) q mn n d E as j := by
  induction as generalizing j with
  | nil => rfl
  | cons a as ih => simp only [macGathers,gather_program_eq F,ih]

theorem macaulay_program_eq (q : RNames) (mn : MNames) (n d E : Nat) :
    macLoop (fieldMacros anchor_m0864) q mn n d E = macLoop (fieldMacros F) q mn n d E := by
  simp only [macLoop,macBody,macaulay_gathers_eq F]

def cost (q : RNames) (mn : MNames) (an : ANames) (n d E R count : Nat) : Nat :=
  macCost (fieldMacros F) mn n d E count +
  constsCost (extraStart mn n d E) F.e (R*lenL n d E) +
  constsCost (.var an.xB) F.e (lenL n d E) +
  certCost (fieldMacros F) q an F.e (lenL n d E) (count*lenM n E+R)

private theorem append_get_right {α : Type} (as bs : List α) (r u : Nat)
    (hr : as.length = r) (hu : u < (as ++ bs).length) (hb : u-r < bs.length)
    (hur : r ≤ u) : (as ++ bs)[u]'hu = bs[u-r]'hb := by
  subst r
  exact List.getElem_append_right hur
/-- Complete concrete certificate pipeline from the original dense system. -/
theorem certificate_run_framed (q : RNames) (hq : q.Valid canonical) (mn : MNames)
    (hmn : mn.Valid canonical q) (an : ANames) (ha : an.Valid canonical q)
    (hat : ∀ x ∈ an.list, x ≠ mn.t)
    (n d E R : Nat) (vs : List (DenseInput n d K))
    (v : Vector Nat (R*lenL n d E)) (query : Vector Nat (lenL n d E))
    (hvsmall : ∀ j : Fin (R*lenL n d E), v[j.val] < F.p)
    (hqsmall : ∀ j : Fin (lenL n d E), query[j.val] < F.p)
    {B Sn iv sv xv ov : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hz : val F canonical q.WS σ 0 = 0)
    (hR : σ.vars mn.R = vs.length) (hinB : σ.vars mn.inB = iv) (hmout : σ.vars mn.oB = sv)
    (hac : σ.vars an.c = lenL n d E) (ham : σ.vars an.m = vs.length*lenM n E+R)
    (has : σ.vars an.sB = sv) (hax : σ.vars an.xB = xv) (hao : σ.vars an.oB = ov)
    (hwork : rowStart (lenL n d E+(vs.length*lenM n E+R)) (vs.length*lenM n E+R) ≤ sv)
    (hsource : sv+(vs.length*lenM n E+R)*lenL n d E ≤ xv)
    (hquery : xv+lenL n d E ≤ ov) (hout : ov+(vs.length*lenM n E+R) ≤ iv)
    (hfit : iv+vs.length*lenD n d ≤ Sn)
    (hRB : vs.length < B) (hmB : lenM n E < B) (hLdB : lenD n d < B)
    (hin : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical q.WS σ (iv+u*lenD n d+k) = read vs[u] ⟨k,hk⟩) :
    ∃ τ, Run B (program q mn an n d E R v query) σ τ (cost F q mn an n d E R vs.length) ∧
      Slots F canonical q.WS Sn B τ ∧
      (τ.vars an.z = 0 ↔
        (arrayCertificate (List.append (macaulayRows d E vs) (extraRows (K:=K) (lenL n d E) R v))
          (query.map Nat.cast)).member = true) ∧
      (∀ j : Fin (List.append (macaulayRows d E vs) (extraRows (K:=K) (lenL n d E) R v)).length,
        val F canonical q.WS τ (ov+j.val) =
          read (arrayCertificate (List.append (macaulayRows d E vs) (extraRows (K:=K) (lenL n d E) R v))
            (query.map Nat.cast)).coefficients j) ∧
      (∀ s < Sn, (s = 0 ∨ ov+(vs.length*lenM n E+R) ≤ s) → val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ y, y ∉ regNames canonical → y ∉ certMoving q an → y ≠ mn.t → τ.vars y = σ.vars y) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let L := lenL n d E
  let mc := lenM n E
  let r := vs.length*mc
  let rs : List (Vector K L) := List.append (macaulayRows d E vs) (extraRows (K:=K) L R v)
  have hmaclen : (macaulayRows d E vs).length = r := macaulayRows_length d E vs
  have hlen : rs.length = r+R := by
    have hh := @List.length_append (Vector K L) (macaulayRows d E vs) (extraRows (K:=K) L R v)
    change rs.length = (macaulayRows d E vs).length + (extraRows (K:=K) L R v).length at hh
    rw [hmaclen] at hh
    simpa only [extraRows,List.length_ofFn] using hh
  change rowStart (L+(r+R)) (r+R) ≤ sv at hwork
  change sv+(r+R)*L ≤ xv at hsource
  change xv+L ≤ ov at hquery
  change ov+(r+R) ≤ iv at hout
  have hSB := hS.slots_word
  have hL1 : 0 < L := by simp [L,lenL,boundedExponents_length]
  have hLB : lenL n d E < B := by change L < B; unfold rowStart at hwork; omega
  have htS := hmn.avoid mn.t (by simp [MNames.list])
  have htW : mn.t ≠ q.WS := hmn.ne_of (by intro h; simp [MNames.list,RNames.list,h])
  have hRt : mn.R ≠ mn.t := hmn.ne_of (by intro h; simp [MNames.list,RNames.list,h])
  have hot : mn.oB ≠ mn.t := hmn.ne_of (by intro h; simp [MNames.list,RNames.list,h])
  have hant (x : String) (hx : x ∈ an.list) : x ≠ mn.t := hat x hx
  have hans (x : String) (hx : x ∈ an.list) : x ∉ regNames canonical := ha.avoid x hx
  have hsr : sv+r*L ≤ xv := by nlinarith
  have hsrciv : sv+r*L ≤ iv := by omega
  obtain ⟨σ1,hr1,hs1,hrows1,hfr1,hreg1,harr1,hi1,ho1⟩ :=
    mac_run (fieldMacros F) q mn hmn n d E vs hS hz hR hinB hmout
      (by unfold rowStart at hwork; omega) (by exact hsrciv) hfit hRB hmB hLdB hLB hin
  have reg1 (x : String) (hx : x ∈ an.list) : σ1.vars x = σ.vars x :=
    hreg1 x (hans x hx) (hant x hx)
  have hxp : sv+r*L+R*L ≤ xv := by nlinarith
  have hL : L = lenL n d E := rfl
  have hmb : r < B := by have := Nat.le_mul_of_pos_right r hL1; omega
  have heval (τ : Env) (ho : τ.vars mn.oB = sv) (hr : τ.vars mn.R = vs.length) :
      (extraStart mn n d E).evalB B τ = some (sv+r*L) := by
    have evs : (Expr.var mn.oB).evalB B τ = some sv := by
      simpa only [ho] using evalB_var (B:=B) (σ:=τ) (x:=mn.oB) (by rw [ho]; omega)
    have evr : (Expr.var mn.R).evalB B τ = some vs.length := by
      simpa only [hr] using evalB_var (B:=B) (σ:=τ) (x:=mn.R) (by rw [hr]; exact hRB)
    exact evalB_bin evs (evalB_bin (evalB_bin evr (evalB_lit hmB) hmb)
      (evalB_lit hLB) (by change r*L < B; omega)) (by change sv+r*L < B; omega)
  have hex := heval σ1 ((hreg1 _ (hmn.avoid _ (by simp [MNames.list])) hot).trans hmout)
    ((hreg1 _ (hmn.avoid _ (by simp [MNames.list])) hRt).trans hR)
  have hxl : VarsIn [mn.oB,mn.R] (extraStart mn n d E) := by
    simp [extraStart,plus,VarsIn]
  obtain ⟨σ2,hr2,hs2,hvals2,hfr2,hreg2,harr2,hi2,ho2⟩ :=
    consts_run (F:=F) q mn.t htS htW [mn.oB,mn.R]
      (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl; exact hot; exact hRt)
      (extraStart mn n d E) hxl v.toList 0 σ1 hs1 hex
      (by simp only [Vector.length_toList]; change sv+r*L+0+R*L ≤ Sn; omega)
      (by intro a ha; obtain ⟨i,hi,h⟩ := List.getElem_of_mem ha; subst a
          simpa using hvsmall ⟨i,by simpa using hi⟩)
  have reg2 (x : String) (hx : x ∈ an.list) : σ2.vars x = σ.vars x :=
    (hreg2 x (hant x hx)).trans (reg1 x hx)
  have hx2 : (Expr.var an.xB).evalB B σ2 = some xv := by
    have h := (reg2 an.xB (by simp [ANames.list])).trans hax
    simpa only [h] using evalB_var (B:=B) (σ:=σ2) (x:=an.xB) (by rw [h]; omega)
  obtain ⟨σ3,hr3,hs3,hvals3,hfr3,hreg3,harr3,hi3,ho3⟩ :=
    consts_run (F:=F) q mn.t htS htW [an.xB]
      (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; subst x; exact hant _ (by simp [ANames.list]))
      (.var an.xB) (by simp [VarsIn]) query.toList 0 σ2 hs2 hx2
      (by simp only [Vector.length_toList]; omega)
      (by intro a ha; obtain ⟨i,hi,h⟩ := List.getElem_of_mem ha; subst a
          simpa using hqsmall ⟨i,by simpa using hi⟩)
  have reg3 (x : String) (hx : x ∈ an.list) : σ3.vars x = σ.vars x :=
    (hreg3 x (hant x hx)).trans (reg2 x hx)
  have hmacfr (s : Nat) (hs : s < Sn) (he : s < sv ∨ sv+r*L ≤ s) :
      val F canonical q.WS σ1 s = val F canonical q.WS σ s := by
    apply hfr1 s hs
    simpa only [rowAt,Nat.zero_mul,Nat.add_zero] using he
  have hz3 : val F canonical q.WS σ3 0 = 0 := by
    rw [hfr3 0 (by omega) (Or.inl (by unfold rowStart at hwork; omega))]
    rw [hfr2 0 (by omega) (Or.inl (by unfold rowStart at hwork; omega))]
    rw [hmacfr 0 (by omega) (Or.inl (by unfold rowStart at hwork; omega)),hz]
  have hinrs : ∀ u (hu : u < rs.length) (k : Fin L),
      val F canonical q.WS σ3 (sv+u*L+k.val) = read rs[u] k := by
    intro u hu k
    have hub : u < r+R := by simpa [hlen] using hu
    have hrow : sv+u*L+k.val < sv+(r+R)*L := by
      have := Nat.mul_le_mul_right L (show u+1 ≤ r+R by omega); nlinarith [k.isLt]
    rw [hfr3 _ (by omega) (Or.inl (by omega))]
    by_cases hum : u < r
    · rw [hfr2 _ (by omega) (Or.inl (by
          have := Nat.mul_le_mul_right L (show u+1 ≤ r by omega); nlinarith [k.isLt]))]
      have hmu : u < (macaulayRows d E vs).length := by rw [hmaclen]; exact hum
      have hget : rs[u] = (macaulayRows d E vs)[u]'hmu :=
        List.getElem_append_left (α:=Vector K L) (as:=macaulayRows d E vs)
          (bs:=extraRows (K:=K) L R v) (h':=hu) hmu
      rw [hget]
      exact hrows1 u hmu k
    · have huR : u-r < R := by omega
      have huk : (u-r)*L+k.val < R*L := by
        have := Nat.mul_le_mul_right L (show u-r+1 ≤ R by omega); nlinarith [k.isLt]
      have addr : sv+u*L+k.val = (sv+r*L)+0+((u-r)*L+k.val) := by
        have hx : u = r+(u-r) := by omega
        conv_lhs => rw [hx]
        ring
      rw [addr,hvals2 _ (by simpa using huk)]
      have hright : (macaulayRows d E vs).length ≤ u := by rw [hmaclen]; exact Nat.le_of_not_lt hum
      have huExtra : u-r < (extraRows (K:=K) L R v).length := by
        simpa only [extraRows,List.length_ofFn] using huR
      have hget : rs[u] = (extraRows (K:=K) L R v)[u-r]'huExtra :=
        append_get_right (α:=Vector K L) (macaulayRows d E vs) (extraRows (K:=K) L R v)
          r u hmaclen hu huExtra (Nat.le_of_not_lt hum)
      rw [hget]
      simp [extraRows,Problem18ArrayElimination20260929.read]
      rfl
  have hxquery : ∀ k : Fin L, val F canonical q.WS σ3 (xv+k.val) =
      read (query.map Nat.cast) k := by
    intro k
    have hh := hvals3 k.val (by simpa only [Vector.length_toList] using k.isLt)
    simpa [Problem18ArrayElimination20260929.read] using hh
  obtain ⟨τ,hr4,hs4,hflag,hflagb,hcoeff,hfr4,hreg4,harr4,hi4,ho4⟩ :=
    cert_run (fieldMacros F) q hq an ha hs3 hz3 rs (query.map Nat.cast)
      ((reg3 _ (by simp [ANames.list])).trans hac)
      (by rw [reg3 _ (by simp [ANames.list]),ham,hlen])
      ((reg3 _ (by simp [ANames.list])).trans has)
      ((reg3 _ (by simp [ANames.list])).trans hax)
      ((reg3 _ (by simp [ANames.list])).trans hao)
      (by simpa only [hlen] using hwork)
      (by simpa only [hlen] using hsource) hquery
      (by rw [hlen]; omega) hinrs hxquery
  refine ⟨τ,?_,hs4,hflag,hcoeff,?_,?_,hi4.trans (hi3.trans (hi2.trans hi1)),ho4.trans (ho3.trans (ho2.trans ho1))⟩
  · have hp : program q mn an n d E R v query =
        .seq (macLoop (fieldMacros F) q mn n d E)
          (.seq (constsCom canonical q mn.t (extraStart mn n d E) v.toList 0)
            (.seq (constsCom canonical q mn.t (.var an.xB) query.toList 0)
              (certCom (fieldMacros F) q an))) := by
      simp only [program,macaulay_program_eq F,coordinateProgram_eq F]
    rw [hp]
    have hh := hr1.seq (hr2.seq (hr3.seq hr4))
    simpa only [cost,Vector.length_toList,hlen,Nat.add_assoc] using hh
  · intro s hs hss
    change s = 0 ∨ ov + (r + R) ≤ s at hss
    rw [hfr4 s hs (by unfold rowStart at hwork; omega) (by rw [hlen]; omega)]
    rw [hfr3 s hs (by simp only [Vector.length_toList]; unfold rowStart at hwork; omega)]
    rw [hfr2 s hs (by simp only [Vector.length_toList]; change s < sv+r*L+0 ∨ sv+r*L+0+R*L ≤ s; unfold rowStart at hwork; omega)]
    exact hmacfr s hs (by unfold rowStart at hwork; omega)
  · intro y hy hym hyt
    exact (hreg4 y hy hym).trans ((hreg3 y hyt).trans ((hreg2 y hyt).trans (hreg1 y hy hyt)))

end
end Mathproof.Problem18ConcreteSolverCertificate20261001
end

-- Module 866/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPPowRows20261001
section
/-!
# Coordinate power rows

`powRowsCom r q ci base L n Bd i es j₀` writes, for the `t`-th exponent `e` of the static list
`es`, the row `powerRow Bd i e` into the slots `base + (j₀ + t) * L + a`, `a < L`, where
`L = (boundedExponents n Bd).length`.  With `es = List.range D` these are `lowPowerRows`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPPowRows20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPConsts20261001
open Mathproof.Problem18FiniteLocusRecognition20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

theorem constsCost_lit (base : Expr) (j e L : ℕ) :
    constsCost (plus base (.lit j)) e L = constsCost (plus base (.lit 0)) e L := rfl

end Mathproof.Problem18ClaudeIMPPowRows20261001
end

-- Module 867/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeStaticRowAdapters20261001
section
/-!
# Field-independent static rows and their semantics

Static 0/1 arrays of naturals, as written by `constsCom`, and the audited row definitions they
represent once cast into a field:

* `lowPowVec n Bd i D` (flattened, `D` rows) gives `lowPowerRows Bd i D`;
* `powQuery n Bd i k` gives `powerRow Bd i k`;
* `unitVec n Bd` (one row) gives `[targetRow 0 Bd (unitTarget n)]`.

`staticRows L R v` has the same body as `ConcreteSolverCertificate.extraRows`, so
`extraRows L R v = staticRows L R v` holds by `rfl`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeStaticRowAdapters20261001

open MvPolynomial
open Problem18ArrayElimination20260929
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18MacaulayCorrectness20260930
open Mathproof.Problem18FiniteLocusRecognition20260930
open Mathproof.Problem18EffectiveEliminationBackend20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18PointExtraction20261001
open Mathproof.Problem18ClaudeIMPPowRows20261001
open Mathproof.Problem18ClaudeIMPMacaulayMath20261001

/-- The rows of a flattened static array (same body as `extraRows`). -/
def staticRows {K : Type} [NatCast K] (L R : Nat) (v : Vector Nat (R*L)) : List (Vector K L) :=
  List.ofFn (fun i : Fin R => Vector.ofFn (fun j : Fin L =>
    (v[i.val*L+j.val]'(by have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.isLt); nlinarith [j.isLt]) : K)))

/-- Lower powers of `X_i`, flattened. -/
def lowPowVec (n Bd : ℕ) (i : Fin n) (D : ℕ) : Vector ℕ (D * (boundedExponents n Bd).length) :=
  Vector.ofFn fun a => if (boundedExponents n Bd)[a.val % (boundedExponents n Bd).length]? =
    some (functionToExponent (fun t => if t = i then a.val / (boundedExponents n Bd).length else 0)) then 1 else 0

/-- The query `X_i^k`. -/
def powQuery (n Bd : ℕ) (i : Fin n) (k : ℕ) : Vector ℕ (boundedExponents n Bd).length :=
  Vector.ofFn fun j => if (boundedExponents n Bd)[j.val] =
    functionToExponent (fun t => if t = i then k else 0) then 1 else 0

/-- The constant row `1`, as one flattened row. -/
def unitVec (n Bd : ℕ) : Vector ℕ (1 * (boundedExponents n Bd).length) :=
  Vector.ofFn fun a => if (boundedExponents n Bd)[a.val]? = some 0 then 1 else 0

theorem len_pos (n Bd : ℕ) : 0 < (boundedExponents n Bd).length := by
  rw [boundedExponents_length]; exact Nat.pow_pos (Nat.succ_pos _)

/-! ### 0/1 entries and smallness -/

theorem lowPowVec_le_one (n Bd : ℕ) (i : Fin n) (D : ℕ) (j : Fin (D * (boundedExponents n Bd).length)) :
    (lowPowVec n Bd i D)[j.val] ≤ 1 := by
  simp only [lowPowVec, Vector.getElem_ofFn]; split_ifs <;> omega

theorem powQuery_le_one (n Bd : ℕ) (i : Fin n) (k : ℕ) (j : Fin (boundedExponents n Bd).length) :
    (powQuery n Bd i k)[j.val] ≤ 1 := by
  simp only [powQuery, Vector.getElem_ofFn]; split_ifs <;> omega

theorem unitVec_le_one (n Bd : ℕ) (j : Fin (1 * (boundedExponents n Bd).length)) :
    (unitVec n Bd)[j.val] ≤ 1 := by
  simp only [unitVec, Vector.getElem_ofFn]; split_ifs <;> omega

theorem lowPowVec_small (n Bd : ℕ) (i : Fin n) (D p : ℕ) (hp : 2 ≤ p) :
    ∀ j : Fin (D * (boundedExponents n Bd).length), (lowPowVec n Bd i D)[j.val] < p :=
  fun j => by have := lowPowVec_le_one n Bd i D j; omega

theorem powQuery_small (n Bd : ℕ) (i : Fin n) (k p : ℕ) (hp : 2 ≤ p) :
    ∀ j : Fin (boundedExponents n Bd).length, (powQuery n Bd i k)[j.val] < p :=
  fun j => by have := powQuery_le_one n Bd i k j; omega

theorem unitVec_small (n Bd p : ℕ) (hp : 2 ≤ p) :
    ∀ j : Fin (1 * (boundedExponents n Bd).length), (unitVec n Bd)[j.val] < p :=
  fun j => by have := unitVec_le_one n Bd j; omega

/-! ### Links to the arrays written by `constsCom` -/

/-! ### Semantics -/

variable {K : Type} [Field K] [DecidableEq K]

/-- **Lower-power rows.** -/
theorem staticRows_lowPowVec (n Bd : ℕ) (i : Fin n) (D : ℕ) :
    staticRows (K := K) (boundedExponents n Bd).length D (lowPowVec n Bd i D) =
      lowPowerRows Bd i D := by
  have hL := len_pos n Bd
  apply List.ext_getElem
  · simp [staticRows, lowPowerRows]
  · intro k h1 h2
    simp only [staticRows, List.length_ofFn] at h1
    simp only [staticRows, List.getElem_ofFn, lowPowerRows, List.getElem_map, List.getElem_range]
    apply Vector.ext
    intro j hj
    have hd : (k * (boundedExponents n Bd).length + j) / (boundedExponents n Bd).length = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hm : (k * (boundedExponents n Bd).length + j) % (boundedExponents n Bd).length = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp only [Vector.getElem_ofFn, lowPowVec, powerRow, hd, hm, List.getElem?_eq_getElem hj,
      Option.some.injEq]
    split_ifs <;> simp

/-- **The power query.** -/
theorem powQuery_cast (n Bd : ℕ) (i : Fin n) (k : ℕ) :
    (powQuery n Bd i k).map (Nat.cast : ℕ → K) = powerRow (K := K) Bd i k := by
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_map, powQuery, powerRow, Vector.getElem_ofFn]
  split_ifs <;> simp

/-- The unit target is the constant row. -/
theorem unitRow_eq_constantRow (n Bd : ℕ) :
    targetRow 0 Bd (unitTarget (K := K) n) = constantRow n Bd := by
  apply Vector.ext
  intro j hj
  have h := congrFun (targetRow_correct 0 Bd (unitTarget (K := K) n) 1 (unitTarget_valid n)) ⟨j, hj⟩
  change (targetRow 0 Bd (unitTarget (K := K) n))[j] =
    (1 : MvPolynomial (Fin n) K).coeff ((boundedExponents n Bd)[j]) at h
  rw [h, coeff_one]
  simp only [constantRow, Vector.getElem_ofFn]
  by_cases h0 : (boundedExponents n Bd)[j] = 0
  · simp [h0]
  · simp [h0, Ne.symm h0]

/-- **The singleton constant row.** -/
theorem staticRows_unitVec (n Bd : ℕ) :
    staticRows (K := K) (boundedExponents n Bd).length 1 (unitVec n Bd) =
      [targetRow 0 Bd (unitTarget (K := K) n)] := by
  rw [unitRow_eq_constantRow]
  apply List.ext_getElem
  · simp [staticRows]
  · intro k h1 h2
    simp only [staticRows, List.length_ofFn] at h1
    have hk : k = 0 := by omega
    subst hk
    simp only [staticRows, List.getElem_ofFn, List.getElem_cons_zero]
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn, unitVec, constantRow, Nat.zero_mul, Nat.zero_add,
      List.getElem?_eq_getElem hj, Option.some.injEq]
    split_ifs <;> simp

/-! ### Consumer-shaped corollaries -/

end Mathproof.Problem18ClaudeStaticRowAdapters20261001
end

-- Module 868/1686: Mathproof.Meta.Problem18ConcreteSolverEliminant20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcreteSolverEliminant20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ArrayElimination20260929
open Problem18EffectiveEliminationBackend20261001 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18ClaudeStaticRowAdapters20261001
open Problem18ConcreteSolverCertificate20261001 Problem18ClaudeIMPPivot20261001
open Problem18FiniteLocusRecognition20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem extraRows_eq (L R : Nat) (v : Vector Nat (R*L)) :
    extraRows (K:=K) L R v = staticRows L R v := rfl

theorem extraRows_lowPow (n d E D : Nat) (i : Fin n) :
    extraRows (K:=K) (lenL n d E) D (lowPowVec n (d+E) i D) =
      lowPowerRows (d+E) i D := by
  exact staticRows_lowPowVec n (d+E) i D
def program (q : RNames) (mn : MNames) (an : ANames) (n d : Nat) (i : Fin n) : Com :=
  Problem18ConcreteSolverCertificate20261001.program q mn an n d (eliminantShift n d)
    (eliminantDegree n d) (lowPowVec n (d+eliminantShift n d) i (eliminantDegree n d))
    (powQuery n (d+eliminantShift n d) i (eliminantDegree n d))

/-- Actual eliminant certification from original dense equations, including
raw coefficients for the Frobenius routine and a protected suffix. -/
theorem eliminant_run (q : RNames) (hq : q.Valid canonical) (mn : MNames)
    (hmn : mn.Valid canonical q) (an : ANames) (ha : an.Valid canonical q)
    (hat : ∀ x ∈ an.list, x ≠ mn.t)
    (n d : Nat) (vs : List (DenseInput n d K)) (i : Fin n)
    {B Sn iv sv xv ov : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hz : val F canonical q.WS σ 0 = 0)
    (hR : σ.vars mn.R = vs.length) (hinB : σ.vars mn.inB = iv) (hmout : σ.vars mn.oB = sv)
    (hac : σ.vars an.c = lenL n d (eliminantShift n d)) (ham : σ.vars an.m = vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d))
    (has : σ.vars an.sB = sv) (hax : σ.vars an.xB = xv) (hao : σ.vars an.oB = ov)
    (hwork : rowStart (lenL n d (eliminantShift n d)+(vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d))) (vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d)) ≤ sv)
    (hsource : sv+(vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d))*lenL n d (eliminantShift n d) ≤ xv)
    (hquery : xv+lenL n d (eliminantShift n d) ≤ ov) (hout : ov+(vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d)) ≤ iv)
    (hfit : iv+vs.length*lenD n d ≤ Sn)
    (hRB : vs.length < B) (hmB : lenM n (eliminantShift n d) < B) (hLdB : lenD n d < B)
    (hin : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical q.WS σ (iv+u*lenD n d+k) = read vs[u] ⟨k,hk⟩) :
    ∃ τ, Run B (program q mn an n d i) σ τ
        (cost F q mn an n d (eliminantShift n d) (eliminantDegree n d) vs.length) ∧
      Slots F canonical q.WS Sn B τ ∧
      (τ.vars an.z = 0 ↔ (eliminantCertificate d vs i).member = true) ∧
      (∀ j : Fin (eliminantRows d vs i).length,
        val F canonical q.WS τ (ov+j.val) = read (eliminantCertificate d vs i).coefficients j) ∧
      (∀ s < Sn, (s = 0 ∨ ov+(vs.length*lenM n (eliminantShift n d)+eliminantDegree n d) ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ y, y ∉ regNames canonical → y ∉ certMoving q an → y ≠ mn.t → τ.vars y = σ.vars y) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hh := certificate_run_framed F q hq mn hmn an ha hat n d (eliminantShift n d)
    (eliminantDegree n d) vs (lowPowVec n (d+eliminantShift n d) i (eliminantDegree n d))
    (powQuery n (d+eliminantShift n d) i (eliminantDegree n d))
    (lowPowVec_small n (d+eliminantShift n d) i (eliminantDegree n d) F.p F.prime.two_le)
    (powQuery_small n (d+eliminantShift n d) i (eliminantDegree n d) F.p F.prime.two_le)
    hS hz hR hinB hmout hac ham has hax hao hwork hsource hquery hout hfit hRB hmB hLdB hin
  erw [extraRows_lowPow (K:=K) n d (eliminantShift n d) (eliminantDegree n d) i,
    powQuery_cast (K:=K) n (d+eliminantShift n d) i (eliminantDegree n d)] at hh
  exact hh

end
end Mathproof.Problem18ConcreteSolverEliminant20261002
end

-- Module 869/1686: Mathproof.Meta.Problem18ConcreteSolverFrobenius20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverFrobenius20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ArrayElimination20260929 Problem18EffectiveEliminationBackend20261001
open Problem18MacaulayAlgorithm20260930 Problem18FiniteParameterDecision20261001
open Problem18FiniteLocusRecognition20260930 Problem18DenseMonomialEnumeration20260930
open Problem18ClaudeIMPFrobenius20261001 Problem18ClaudeIMPFrobRow20261001
open Problem18ClaudeCodeCongruence20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ConcreteSolverCertificate20261001 Problem18ConcreteSolverEliminant20261002
noncomputable section

structure Region where
  cv : Nat
  xv : Nat
  av : Nat
  s0 : Nat
  x1 : Nat
  x2 : Nat
  out : Nat
  t1 : Nat
  t2 : Nat

def Region.Order (a : Region) (D src L iv : Nat) : Prop :=
  src+D ≤ a.cv ∧ 5 ≤ a.cv ∧ a.cv+D ≤ a.xv ∧ a.xv+D ≤ a.av ∧
  a.av+D ≤ a.s0 ∧ a.s0+D ≤ a.x1 ∧ a.x1+D ≤ a.x2 ∧ a.x2+D ≤ a.out ∧
  1 ≤ a.t1 ∧ a.t1 < a.t2 ∧ a.t2 < a.out ∧ a.out+L ≤ iv

def anchor_m0868 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def frobProgram (q : RNames) (fn : FNames) (qr : String)
    (a : Region) (n d src : Nat) (i : Fin n) : Com :=
  frobRowFullCom (fieldMacros anchor_m0868) q fn qr (.lit src) (.lit a.cv) (.lit a.xv)
    (.lit a.av) (.lit a.s0) (.lit a.x1) (.lit a.x2) (.lit a.out) (.lit a.t1) (.lit a.t2)
    (frobeniusDegree n d) (eliminantDegree n d) i

def program (q : RNames) (mn : MNames) (an : ANames) (fn : FNames) (qr : String)
    (a : Region) (n d count ov : Nat) (i : Fin n) : Com :=
  .seq (Problem18ConcreteSolverEliminant20261002.program q mn an n d i)
    (frobProgram q fn qr a n d (ov+count*lenM n (eliminantShift n d)) i)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def frobCost (q : RNames) (a : Region) (n d src Q : Nat) : Nat :=
  frobRowFullCost (fieldMacros F) (.lit src) (.lit a.cv) (.lit a.xv)
    (.lit a.av) (.lit a.s0) (.lit a.x1) (.lit a.x2) (.lit a.out) (.lit a.t1) (.lit a.t2)
    n (frobeniusDegree n d) (eliminantDegree n d) Q.size

theorem frobProgram_eq (q : RNames) (fn : FNames) (qr : String)
    (a : Region) (n d src : Nat) (i : Fin n) :
    frobProgram q fn qr a n d src i =
      frobRowFullCom (fieldMacros F) q fn qr (.lit src) (.lit a.cv) (.lit a.xv)
        (.lit a.av) (.lit a.s0) (.lit a.x1) (.lit a.x2) (.lit a.out) (.lit a.t1) (.lit a.t2)
        (frobeniusDegree n d) (eliminantDegree n d) i :=
  frobRowFullCom_uniform anchor_m0868 F q fn qr _ _ _ _ _ _ _ _ _ _ _ _ i

/-- One actual coordinate step: construct the eliminant certificate, perform
the real Frobenius powering, and write its equation. No certificate or Run premise. -/
theorem step_run (q : RNames) (hq : q.Valid canonical) (mn : MNames)
    (hmn : mn.Valid canonical q) (an : ANames) (ha : an.Valid canonical q)
    (hat : ∀ x ∈ an.list, x ≠ mn.t)
    (n d : Nat) (vs : List (DenseInput n d K)) (i : Fin n)
    {B Sn iv sv xv ov : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hz : val F canonical q.WS σ 0 = 0)
    (hR : σ.vars mn.R = vs.length) (hinB : σ.vars mn.inB = iv) (hmout : σ.vars mn.oB = sv)
    (hac : σ.vars an.c = lenL n d (eliminantShift n d)) (ham : σ.vars an.m = vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d))
    (has : σ.vars an.sB = sv) (hax : σ.vars an.xB = xv) (hao : σ.vars an.oB = ov)
    (hwork : rowStart (lenL n d (eliminantShift n d)+(vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d))) (vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d)) ≤ sv)
    (hsource : sv+(vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d))*lenL n d (eliminantShift n d) ≤ xv)
    (hquery : xv+lenL n d (eliminantShift n d) ≤ ov) (hout : ov+(vs.length*lenM n (eliminantShift n d)+(eliminantDegree n d)) ≤ iv)
    (hfit : iv+vs.length*lenD n d ≤ Sn)
    (hRB : vs.length < B) (hmB : lenM n (eliminantShift n d) < B) (hLdB : lenD n d < B)
    (hin : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical q.WS σ (iv+u*lenD n d+k) = read vs[u] ⟨k,hk⟩)
    (fn : FNames) (hfn : fn.Valid canonical q) (qr : String)
    (hqr : qr ∉ regNames canonical ∧ qr ≠ q.j ∧ qr ≠ q.N ∧ qr ∉ fn.list)
    (hqrC : qr ∉ certMoving q an) (hqrt : qr ≠ mn.t)
    (hzfresh : an.z ∉ regNames canonical ∧ an.z ≠ q.j ∧ an.z ≠ q.N ∧ an.z ∉ fn.list)
    (a : Region) (Q : Nat) (hQ : σ.vars qr = Q) (hQB : Q < B)
    (horder : a.Order (eliminantDegree n d)
      (ov+vs.length*lenM n (eliminantShift n d))
      (boundedExponents n (frobeniusDegree n d)).length iv) :
    ∃ τ, Run B (program q mn an fn qr a n d vs.length ov i) σ τ
        (cost F q mn an n d (eliminantShift n d) (eliminantDegree n d) vs.length+
          frobCost F q a n d (ov+vs.length*lenM n (eliminantShift n d)) Q) ∧
      Slots F canonical q.WS Sn B τ ∧
      (τ.vars an.z = 0 ↔ (eliminantCertificate d vs i).member = true) ∧
      (∀ j : Fin (boundedExponents n (frobeniusDegree n d)).length,
        val F canonical q.WS τ (a.out+j.val) = read (coordinateStep Q d vs i).2.1 j) ∧
      (∀ s < Sn, (s=0 ∨ a.out+(boundedExponents n (frobeniusDegree n d)).length ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ y, y ∉ regNames canonical → y ∉ certMoving q an → y ≠ mn.t →
        y ≠ q.j → y ≠ q.N → y ∉ fn.list → τ.vars y = σ.vars y) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨σ1,hr1,hS1,hflag1,hcoef1,hframe1,hreg1,hi1,ho1⟩ :=
    eliminant_run F q hq mn hmn an ha hat n d vs i hS hz hR hinB hmout
      hac ham has hax hao hwork hsource hquery hout hfit hRB hmB hLdB hin
  rcases horder with ⟨hsc,h5,hcx,hxa,hasf,hsx,hxx,hxo,ht1,htt,hto,hofit⟩
  have hD : 1 ≤ eliminantDegree n d := eliminantDegree_pos n d
  have hL : 0 < (boundedExponents n (frobeniusDegree n d)).length :=
    Problem18ClaudeStaticRowAdapters20261001.len_pos n (frobeniusDegree n d)
  have hSB := hS.slots_word
  have hoSn : a.out < Sn := by omega
  have he : ∀ t, t ≤ a.out → Expr.evalB B (.lit t) σ1 = some t :=
    fun t ht => evalB_lit (by omega)
  have hzero1 : val F canonical q.WS σ1 0=0 :=
    (hframe1 0 (by omega) (Or.inl rfl)).trans hz
  have hQ1 : σ1.vars qr=Q := (hreg1 qr hqr.1 hqrC hqrt).trans hQ
  have hlen : (eliminantRows d vs i).length =
      vs.length*lenM n (eliminantShift n d)+eliminantDegree n d := by
    simp only [eliminantRows,List.length_append,macaulayRows_length,
      lowPowerRows,List.length_map,List.length_range,lenM]
  have htail : ∀ j < eliminantDegree n d,
      val F canonical q.WS σ1 (ov+vs.length*lenM n (eliminantShift n d)+j) =
        vget (eliminantCertificate d vs i).coefficients
          (vs.length*lenM n (eliminantShift n d)+j) := by
    intro j hj
    have hj' : vs.length*lenM n (eliminantShift n d)+j < (eliminantRows d vs i).length := by
      rw [hlen]; omega
    simpa only [vget,dif_pos hj',Problem18ArrayElimination20260929.read,Nat.add_assoc] using
      hcoef1 ⟨vs.length*lenM n (eliminantShift n d)+j,hj'⟩
  obtain ⟨τ,hr2,hS2,hrow,hframe2,hzero2,hreg2,harr2,hi2,ho2⟩ :=
    frobRowFull_run (fieldMacros F) q hq fn hfn qr hqr []
      (by simp)
      (.lit (ov+vs.length*lenM n (eliminantShift n d))) (.lit a.cv) (.lit a.xv)
      (.lit a.av) (.lit a.s0) (.lit a.x1) (.lit a.x2) (.lit a.out) (.lit a.t1) (.lit a.t2)
      (by simp [VarsIn]) (by simp [VarsIn]) (by simp [VarsIn]) (by simp [VarsIn])
      (by simp [VarsIn]) (by simp [VarsIn]) (by simp [VarsIn]) (by simp [VarsIn])
      (by simp [VarsIn]) (by simp [VarsIn])
      (frobeniusDegree n d) (eliminantDegree n d)
      (vs.length*lenM n (eliminantShift n d)) i (eliminantCertificate d vs i).coefficients hS1
      (he _ (by omega)) (he _ (by omega)) (he _ (by omega)) (he _ (by omega))
      (he _ (by omega)) (he _ (by omega)) (he _ (by omega)) (he _ le_rfl)
      (he _ (by omega)) (he _ (by omega)) hzero1 hD htail hQ1 hQB
      hsc h5 hcx hxa hasf hsx hxx hxo ht1 htt hto (by omega)
  refine ⟨τ,?_,hS2,?_,?_,?_,?_,hi2.trans hi1,ho2.trans ho1⟩
  · simpa only [program,frobProgram_eq F,frobCost] using hr1.seq hr2
  · rw [hreg2 an.z hzfresh.1 hzfresh.2.1 hzfresh.2.2.1 hzfresh.2.2.2]
    exact hflag1
  · intro j
    rw [coordinateStep_row]
    simpa only [eliminantCoefficients,macaulayRows_length,lenM] using hrow j.val j.isLt
  · intro s hs hf
    rcases hf with rfl | hf
    · exact hzero2.trans hz.symm
    · rw [hframe2 s hs (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (Or.inr hf)]
      exact hframe1 s hs (Or.inr (by omega))
  · intro y hy hc ht hj hN hf
    exact (hreg2 y hy hj hN hf).trans (hreg1 y hy hc ht)

end
end Mathproof.Problem18ConcreteSolverFrobenius20261002
end

-- Module 969/1686: Mathproof.Meta.Problem18IMPCoordinates20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPCoordinates20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPReduce20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPConcreteElimination20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929
open Problem18EliminationCoordinates20260929
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The actual native augmented reduction returns the negative coordinate
suffix of the exact functional solver, at every rank. -/
theorem coordinates_run (q : RNames) (hq : q.Valid canonical)
    {B Sn n m : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (v : Fin m→Fin n→K) (x : Fin n→K)
    (hN:σ.vars q.N=n+m) (hn:σ.vars q.n=n) (hc:σ.vars q.c=m)
    (hfit:rowStart (n+m) m≤Sn) (hz:val F canonical q.WS σ 0=0) (hmB:m<B)
    (hrows:restRows (val F canonical q.WS σ) (n+m) m 0=(rows v).map read)
    (hx:rowVec (val F canonical q.WS σ) 5 (n+m)=read (query (m:=m) x)) :
    ∃τ,Run B (reduceProgram q) σ τ (reduceCost (fieldMacros F) q (n+m) n m) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀j:Fin m,val F canonical q.WS τ (5+(n+j.val)) = -read (coordinates v x) j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hv,_,_,_,hi,ho⟩:=reduce_run_concrete F q hq hS hN hn hc
    (Nat.le_add_right n m) hfit hz hmB
  refine ⟨τ,hr,hs,?_,hi,ho⟩
  intro j
  have hp:observe (Fin.castLE (Nat.le_add_right n m))=(observe (Fin.castAdd m) :
      (Fin (n+m)→K)→ₗ[K](Fin n→K)):=by ext y i;rfl
  rw [hrows,hx,hp] at hv
  have hh:=congrFun hv (Fin.natAdd n j)
  simpa only [coordinates,read_ofFn,reduceArray_read,neg_neg,rowVec,Fin.coe_natAdd] using hh

/-- For a successful normalized homogeneous trial, the stored suffix itself
is a nonzero kernel vector. No field-scalar enumeration or negation loop is needed. -/
theorem kernel_trial_run (q : RNames) (hq : q.Valid canonical)
    {B Sn n m : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (A : Matrix (Fin n) (Fin m) K) (j : Fin m)
    (hN:σ.vars q.N=(n+1)+m) (hn:σ.vars q.n=n+1) (hc:σ.vars q.c=m)
    (hfit:rowStart ((n+1)+m) m≤Sn) (hz:val F canonical q.WS σ 0=0) (hmB:m<B)
    (hrows:restRows (val F canonical q.WS σ) ((n+1)+m) m 0=
      (rows (Problem18EliminationKernelWitness20261001.columns A j)).map read)
    (hx:rowVec (val F canonical q.WS σ) 5 ((n+1)+m)=
      read (query (m:=m) Problem18EliminationKernelWitness20261001.target))
    (ht:Problem18EliminationKernelWitness20261001.test A j=true) :
    ∃τ,Run B (reduceProgram q) σ τ (reduceCost (fieldMacros F) q ((n+1)+m) (n+1) m) ∧
      Slots F canonical q.WS Sn B τ ∧
      let z:Fin m→K:=fun i=>val F canonical q.WS τ (5+((n+1)+i.val))
      z≠0 ∧ A.mulVec z=0 ∧ z j = -1 := by
  obtain ⟨τ,hr,hs,hv,_,_⟩:=coordinates_run F q hq hS
    (Problem18EliminationKernelWitness20261001.columns A j)
    Problem18EliminationKernelWitness20261001.target hN hn hc hfit hz hmB hrows hx
  refine ⟨τ,hr,hs,?_⟩
  dsimp only
  have hzv:(fun i:Fin m=>val F canonical q.WS τ (5+((n+1)+i.val)))=
      -Problem18EliminationKernelWitness20261001.candidate A j:=funext hv
  rw [hzv]
  have hh:=Problem18EliminationKernelWitness20261001.candidate_correct A j ht
  refine ⟨?_,?_,?_⟩
  · intro he
    have hj:=congrFun he j
    exact (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))
      (by simpa only [Pi.neg_apply,hh.2,Pi.zero_apply] using hj)
  · rw [Matrix.mulVec_neg,hh.1,neg_zero]
  · exact (hv j).trans (congrArg Neg.neg hh.2)

theorem coordinates_framed_polynomial (q : RNames) (hq : q.Valid canonical)
    {B Sn n m : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (v : Fin m→Fin n→K) (x : Fin n→K)
    (hN:σ.vars q.N=n+m) (hn:σ.vars q.n=n) (hc:σ.vars q.c=m)
    (hfit:rowStart (n+m) m≤Sn) (hz:val F canonical q.WS σ 0=0) (hmB:m<B)
    (hrows:restRows (val F canonical q.WS σ) (n+m) m 0=(rows v).map read)
    (hx:rowVec (val F canonical q.WS σ) 5 (n+m)=read (query (m:=m) x)) :
    ∃τ,Run B (reduceProgram q) σ τ (1200*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+m+1)*(m+1)^2) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀j:Fin m,val F canonical q.WS τ (5+(n+j.val)) = -read (coordinates v x) j) ∧
      (∀ s < Sn, (s = 0 ∨ rowStart (n+m) m ≤ s) → val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ y, y ∉ regNames canonical → y ∉ q.moving → τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hv,hmem,hvars,harr,hi,ho⟩:=reduce_run_concrete F q hq hS hN hn hc
    (Nat.le_add_right n m) hfit hz hmB
  refine ⟨τ,hr.mono (Problem18IMPConcreteEliminationBounds20261001.reduce_cost F q (n+m) n m (Nat.le_add_right n m)),hs,?_,hmem,hvars,harr,hi,ho⟩
  intro j
  have hp:observe (Fin.castLE (Nat.le_add_right n m))=(observe (Fin.castAdd m) :
      (Fin (n+m)→K)→ₗ[K](Fin n→K)):=by ext y i;rfl
  rw [hrows,hx,hp] at hv
  have hh:=congrFun hv (Fin.natAdd n j)
  simpa only [coordinates,read_ofFn,reduceArray_read,neg_neg,rowVec,Fin.coe_natAdd] using hh

end Mathproof.Problem18IMPCoordinates20261001
end

-- Module 970/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeToeplitzCoordinates20261002
section
/-! # Toeplitz bank, then the elimination coordinates

`toeplitz_coordinates`: loading the Toeplitz bank (`toeplitz_bank`) and running the concrete
reduction program (`coordinates_framed_polynomial`) leaves `-coordinates (toepGen qv)
(toepTarget p)` in slots `5 + 2N + j`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeToeplitzCoordinates20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPToeplitzBank20261002
open Mathproof.Problem18IMPConcreteElimination20261001
open Mathproof.Problem18IMPCoordinates20261001
open Problem18EliminationCoordinates20260929

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- **The coordinates of the Toeplitz target against the Toeplitz generators.** -/
theorem toeplitz_coordinates (q : RNames) (hq : q.Valid canonical) (hw : tw.Valid canonical q)
    {B Sn : ℕ} {σ : Env} (hS : Slots F canonical q.WS Sn B σ) {N ps qs : ℕ}
    (hN : σ.vars tw.Nr = N) (hps : σ.vars tw.pS = ps) (hqs : σ.vars tw.qS = qs)
    (hpL : rowStart (2 * N + N) N ≤ ps) (hpfit : ps + N ≤ Sn)
    (hqL : rowStart (2 * N + N) N ≤ qs) (hqfit : qs + N ≤ Sn)
    (p qv : Fin N → K)
    (hp : ∀ i : Fin N, val F canonical q.WS σ (ps + (N - 1 - i.val)) = p i)
    (hqv : ∀ i : Fin N, val F canonical q.WS σ (qs + (N - 1 - i.val)) = qv i) :
    ∃ τ, Run B (.seq (toeplitzCom (fieldMacros F) q tw) (reduceProgram q)) σ τ
        (toeplitzCost (fieldMacros F) tw N +
          1200 * Problem18IMPConcreteEliminationBounds20261001.macroBudget F * (2 * N + N + 1) *
            (N + 1) ^ 2) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ j : Fin N, val F canonical q.WS τ (5 + (2 * N + j.val)) =
        -Problem18ArrayElimination20260929.read (coordinates (toepGen qv) (toepTarget p)) j) ∧
      (∀ s < Sn, rowStart (2 * N + N) N ≤ s →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ y, y ∉ regNames canonical → y ∉ q.moving → y ≠ q.N → y ≠ q.n → y ≠ q.c →
        y ∉ tw.work → τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  obtain ⟨τ1, r1, hS1, hz1, hrows, hx, hn1, hN1, hc1, -, -, -, hk1, hv1, ha1, hi1, ho1⟩ :=
    toeplitz_bank (fieldMacros F) q hq tw hw hS hN hps hqs hpL hpfit hqL hqfit p qv hp hqv
  have hfit : rowStart (2 * N + N) N ≤ Sn := le_trans hpL (by omega)
  obtain ⟨τ, r2, hS2, hcoord, hk2, hv2, ha2, hi2, ho2⟩ :=
    coordinates_framed_polynomial F q hq hS1 (toepGen qv) (toepTarget p) hN1 hn1 hc1 hfit hz1
      (by have : N ≤ rowStart (2 * N + N) N := by unfold rowStart; omega
          have := hS1.slots_word; omega)
      hrows hx
  refine ⟨τ, r1.seq r2, hS2, hcoord, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsL
    rw [hk2 s hs (Or.inr hsL), hk1 s hs hsL]
  · intro y hy hym hyN hyn hyc hyw
    have hyj : y ≠ q.j := fun e => hym (e ▸ by simp [RNames.moving])
    rw [hv2 y hy hym, hv1 y hy hyj hyN hyn hyc hyw]
  · intro a h1 h2; rw [ha2 a h1 h2, ha1 a h1 h2]
  · rw [hi2, hi1]
  · rw [ho2, ho1]

end Mathproof.Problem18ClaudeToeplitzCoordinates20261002
end

-- Module 971/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCodeCongruenceChosen20261002
section
/-! # Presentation-independent code and polynomial costs: chosen prefix and bank trial

`chosenCom` has the same code for any two macro packages with the same programs, hence for
every concrete package.  Its cost, and that of the concrete bank trial `concreteCom`, are
bounded by `macroBudget F` times a polynomial in the sizes. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCodeCongruenceChosen20261002
open Lax13Proofs.Imp
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPBankLoad20261001
open Mathproof.Problem18ClaudeIMPChosenPrefix20261002

open Mathproof.Problem18ClaudeIMPCostBounds20261001
open Mathproof.Problem18ClaudeCodeCongruence20261001
open Mathproof.Problem18ClaudeCodeCongruenceLoaders20261002
open Mathproof.Problem18IMPConcreteEliminationBounds20261001 (macroBudget concrete_costBound reduce_cost)

variable {K₁ K₂ : Type} [Field K₁] [Fintype K₁] [DecidableEq K₁] [Field K₂] [Fintype K₂]
  [DecidableEq K₂] {F₁ : FieldPresentation K₁} {F₂ : FieldPresentation K₂} {r : FieldNames}

section Congr
variable {M₁ : FieldMacros F₁ r} {M₂ : FieldMacros F₂ r} (hc : CodeEq M₁ M₂)
include hc

theorem chosenBody_congr (q : RNames) (cc t src dst : String) :
    chosenBody M₁ q cc t src dst = chosenBody M₂ q cc t src dst := by
  simp only [chosenBody, copyLoop_congr hc]

/-- **The chosen prefix has presentation-independent code.** -/
theorem chosenCom_congr (q : RNames) (cc t src dst : String) :
    chosenCom M₁ q cc t src dst = chosenCom M₂ q cc t src dst := by
  simp only [chosenCom, chosenBody_congr hc]

end Congr

theorem chosenCom_uniform (F₁ : FieldPresentation K₁) (F₂ : FieldPresentation K₂) (q : RNames)
    (cc t src dst : String) :
    chosenCom (fieldMacros F₁) q cc t src dst = chosenCom (fieldMacros F₂) q cc t src dst :=
  chosenCom_congr (fieldMacros_codeEq F₁ F₂) q cc t src dst

section Costs
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- **The chosen prefix is bilinear in the row length and the row count.** -/
theorem chosenCost_le (q : RNames) (cc t src dst : String) (N c : ℕ) :
    chosenCost (fieldMacros F) q cc t src dst N c ≤ 250 * macroBudget F * (N + 1) * (c + 1) := by
  have hW := one_le_budget F
  have hcp := copyCost_le (concrete_costBound F) (.var dst) (.var src) (by simp [Expr.size])
    (by simp [Expr.size]) N
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  rw [hWd] at hW hcp; rw [hWd]
  have hX : 1 ≤ W * (N + 1) := by
    have := Nat.mul_le_mul hW (show 1 ≤ N + 1 by omega); simpa using this
  have hs : 4 + chosenStep (fieldMacros F) q cc t src dst N ≤ 244 * (W * (N + 1)) := by
    unfold chosenStep
    simp only [stBase, inBase, srcIdx, nn, plus, Expr.size]
    have r1 : 200 * W * (N + 1) = 200 * (W * (N + 1)) := by ring
    omega
  unfold chosenCost
  obtain ⟨S, hSd⟩ : ∃ S, chosenStep (fieldMacros F) q cc t src dst N = S := ⟨_, rfl⟩
  rw [hSd] at hs; rw [hSd]
  have h2 := Nat.mul_le_mul_right c hs
  have r2 : 250 * W * (N + 1) * (c + 1) = 250 * ((W * (N + 1)) * c) + 250 * (W * (N + 1)) := by
    ring
  have r3 : 244 * (W * (N + 1)) * c = 244 * ((W * (N + 1)) * c) := by ring
  rw [r2]
  rw [r3] at h2
  omega

end Costs

end Mathproof.Problem18ClaudeCodeCongruenceChosen20261002
end

-- Module 972/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCodeCongruenceToeplitz20261002
section
/-! # Presentation-independent code and polynomial costs: reversed copy and Toeplitz banks

`rcopyLoop` and the Toeplitz bank loader `toeplitzCom` have the same code for any two macro
packages with the same programs, hence for every concrete package; their costs are bounded by
`macroBudget F` times a polynomial in `N`. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCodeCongruenceToeplitz20261002
open Lax13Proofs.Imp
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPBankLoad20261001
open Mathproof.Problem18ClaudeIMPRevCopy20261002
open Mathproof.Problem18ClaudeIMPToeplitzBank20261002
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

/-- **The reversed copy is linear in the row length.** -/
theorem rcopyCost_le (D S : Expr) (hD : D.size ≤ 40) (hS : S.size ≤ 40) (N : ℕ) :
    rcopyCost (fieldMacros F) D S N ≤ 200 * macroBudget F * (N + 1) := by
  have hcp := costPoint_le F
  have hW := one_le_budget F
  unfold rcopyCost rcopyStep
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨cp, hcpd⟩ : ∃ cp, (fieldMacros F).costPoint = cp := ⟨_, rfl⟩
  rw [hWd, hcpd] at hcp; rw [hWd] at hW
  rw [hcpd, hWd]
  have h1 : (4 + (33 + D.size + 2 * S.size + cp)) * N ≤ (158 * W) * N :=
    Nat.mul_le_mul_right _ (by omega)
  have r1 : 200 * W * (N + 1) = 200 * (W * N) + 200 * W := by ring
  have r2 : (158 * W) * N = 158 * (W * N) := by ring
  rw [r1]
  omega

/-- **The Toeplitz bank loader is quadratic in `N`.** -/
theorem toeplitzCost_le (N : ℕ) :
    toeplitzCost (fieldMacros F) tw N ≤ 700 * macroBudget F * (N + 1) ^ 2 := by
  have hW := one_le_budget F
  have he := e_succ_le F
  have hr1 := rcopyCost_le F (.lit 5) (.var tw.pS) (by simp [Expr.size]) (by simp [Expr.size]) N
  have hr2 := rcopyCost_le F (rowDst tw) (.var tw.qS) (by simp [rowDst, plus, Expr.size])
    (by simp [Expr.size]) N
  have hst0 : 4 + rowStepT (fieldMacros F) tw N ≤ 40 + 21 * F.e + rcopyCost (fieldMacros F) (rowDst tw) (.var tw.qS) N := by
    unfold rowStepT constCostE
    simp only [Problem18ClaudeIMPToeplitzBank20261002.oneE, plus, Expr.size]
    omega
  unfold toeplitzCost rowsCost fillCost fillStep
  obtain ⟨W, hWd⟩ : ∃ W, macroBudget F = W := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e, F.e = e := ⟨_, rfl⟩
  rw [hWd] at hW hr1 hr2; rw [hWd, hed] at he; rw [hed] at hst0
  rw [hWd, hed]
  obtain ⟨C1, hC1⟩ : ∃ C1, rcopyCost (fieldMacros F) (.lit 5) (.var tw.pS) N = C1 := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, rcopyCost (fieldMacros F) (rowDst tw) (.var tw.qS) N = C2 := ⟨_, rfl⟩
  rw [hC1] at hr1; rw [hC2] at hr2 hst0; rw [hC1]
  set P := N + 1 with hP
  have hP1 : 1 ≤ P := by omega
  have hPP : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hWP : W * P ≤ W * (P * P) := Nat.mul_le_mul_left _ hPP
  have hW1 : W ≤ W * P := Nat.le_mul_of_pos_right _ hP1
  have hLv : rowStart (2 * N + N) N ≤ 9 * (P * P) := by
    unfold rowStart
    have : N * (2 * N + N) ≤ 3 * (P * P) := by
      have := Nat.mul_le_mul (show N ≤ P by omega) (show N ≤ P by omega)
      have e3 : N * (2 * N + N) = 3 * (N * N) := by ring
      omega
    omega
  have T1 : (4 + (19 * e + 19)) * rowStart (2 * N + N) N ≤ (23 * W) * (9 * (P * P)) :=
    Nat.mul_le_mul (by omega) hLv
  have r0 : 200 * W * P = 200 * (W * P) := by ring
  rw [r0] at hr1 hr2
  obtain ⟨St, hSt⟩ : ∃ St, rowStepT (fieldMacros F) tw N = St := ⟨_, rfl⟩
  rw [hSt] at hst0; rw [hSt]
  have hs : 4 + St ≤ 254 * (W * P) := by omega
  have T2 := Nat.mul_le_mul hs (show N ≤ P by omega)
  have r1 : (23 * W) * (9 * (P * P)) = 207 * (W * (P * P)) := by ring
  have r2 : 254 * (W * P) * P = 254 * (W * (P * P)) := by ring
  have r3 : 700 * W * P ^ 2 = 700 * (W * (P * P)) := by ring
  rw [r1] at T1; rw [r2] at T2
  rw [r3]
  have hX : 1 ≤ W * (P * P) := le_trans hW (le_trans hW1 hWP)
  omega

end Costs

end Mathproof.Problem18ClaudeCodeCongruenceToeplitz20261002
end

-- Module 973/1686: Mathproof.Meta.Problem18IMPPolynomialExactQuotient20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialExactQuotient20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPToeplitzBank20261002
open Problem18ClaudeToeplitzCoordinates20261002 Problem18IMPConcreteElimination20261001
open Problem18PolynomialExactQuotient20261002 Problem18IMPPolynomialReverseNegate20261002

noncomputable section
def anchorPresentation_m0972 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- One static Toeplitz/reduction program before every field parameter. -/
def coordinateProgram (q : RNames) : Com :=
  .seq (toeplitzCom (fieldMacros anchorPresentation_m0972) q tw) (reduceProgram q)
def sourceExpr : Expr := plus (.lit 5) (plus (.var tw.Nr) (.var tw.Nr))
def routine (q : RNames) : Com :=
  .seq (coordinateProgram q) (.seq (.assign q.N (.var tw.Nr))
    (native q (.var tw.pS) sourceExpr))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem coordinateProgram_eq (q : RNames) : coordinateProgram q=
    .seq (toeplitzCom (fieldMacros F) q tw) (reduceProgram q) := rfl

def budget (N : Nat) : Nat := toeplitzCost (fieldMacros F) tw N+
  1200*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(2*N+N+1)*(N+1)^2+2+
  reverseNegateCost (fieldMacros F) (.var tw.pS) sourceExpr N

theorem toepTarget_coeff {N : Nat} (P : K[X]) (hP : P.degree<N) :
    toepTarget (fun i : Fin N => P.coeff i)=target N P := by
  ext i
  simp only [toepTarget,target]
  split_ifs with hi
  · rfl
  · symm
    exact coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast (Nat.le_of_not_gt hi)))

theorem toepGen_coeff {N : Nat} (Q : K[X]) (hQ : Q.degree<N) :
    toepGen (fun i : Fin N => Q.coeff i)=generators N Q := by
  ext j i
  simp only [toepGen,generators,coeff_mul_X_pow']
  by_cases hji : j.val ≤ i.val
  · rw [if_pos hji]
    by_cases hn : i.val-j.val<N
    · rw [dif_pos ⟨hji,hn⟩]
    · rw [dif_neg (by tauto)]
      symm
      exact coeff_eq_zero_of_degree_lt (hQ.trans_le (by exact_mod_cast (Nat.le_of_not_gt hn)))
  · rw [if_neg hji,dif_neg (by tauto)]

/-- Actual partial exact division: explicit Q≠0 and Q∣P, including P=0.
The static loader/reduction/sign-correction program overwrites the dividend
slice with descending coefficients of P/Q and retains the divisor. -/
theorem routine_run (q : RNames) (hq : q.Valid canonical) (hw : tw.Valid canonical q)
    {B Sn N ps qs : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars tw.Nr=N) (hps : σ.vars tw.pS=ps) (hqs : σ.vars tw.qS=qs)
    (hpL : rowStart (2*N+N) N ≤ ps) (hpfit : ps+N ≤ Sn)
    (hqL : rowStart (2*N+N) N ≤ qs) (hqfit : qs+N ≤ Sn)
    (hsep : ps+N ≤ qs ∨ qs+N ≤ ps)
    (P Q : K[X]) (hQ : Q≠0) (hdiv : Q∣P) (hpdeg : P.degree<N) (hqdeg : Q.degree<N)
    (hp : ∀i : Fin N,val F canonical q.WS σ (ps+(N-1-i.val))=P.coeff i)
    (hqv : ∀i : Fin N,val F canonical q.WS σ (qs+(N-1-i.val))=Q.coeff i) :
    ∃τ,Run B (routine q) σ τ (budget F N) ∧ Slots F canonical q.WS Sn B τ ∧
      (∀i : Fin N,val F canonical q.WS τ (ps+(N-1-i.val))=(P/Q).coeff i) ∧
      (∀i : Fin N,val F canonical q.WS τ (qs+(N-1-i.val))=Q.coeff i) ∧
      (∀t<Sn,rowStart (2*N+N) N ≤ t → (t<ps ∨ ps+N ≤ t) →
        val F canonical q.WS τ t=val F canonical q.WS σ t) ∧
      (∀x,x∉regNames canonical → x∉q.list → x∉tw.work → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB := hS.slots_word
  have hNB : N<B := by unfold rowStart at hpL;omega
  obtain ⟨ξ,hr,hs,hcoeff,hmem,hvars,harr,hin,hout⟩ := toeplitz_coordinates F q hq hw hS
    hN hps hqs hpL hpfit hqL hqfit (fun i : Fin N => P.coeff i) (fun i : Fin N => Q.coeff i) hp hqv
  have hkeep (x : String) (hx : x∉regNames canonical) (hql : x∉q.list) (hwl : x∉tw.work) :
      ξ.vars x=σ.vars x := by
    apply hvars x hx _ _ _ _ hwl
    all_goals simp only [RNames.list,RNames.moving,List.mem_cons,List.not_mem_nil,or_false] at *;tauto
  have hNr : ξ.vars tw.Nr=N := (hkeep _ (hw.reg _ (by simp [TNames.list]))
    (hw.notq _ (by simp [TNames.list])) (by decide)).trans hN
  have hPs : ξ.vars tw.pS=ps := (hkeep _ (hw.reg _ (by simp [TNames.list]))
    (hw.notq _ (by simp [TNames.list])) (by decide)).trans hps
  have hNW : q.N≠q.WS := hq.ne_of (by intro he;simp [RNames.list,he])
  let ζ := ξ.setVar q.N N
  have hz : Slots F canonical q.WS Sn B ζ := Slots.setVar F canonical hs
    (hq.2 _ (by simp [RNames.list])) hNW N
  have hNζ : ζ.vars q.N=N := by simp [ζ]
  have hNrζ : ζ.vars tw.Nr=N := by simp only [ζ,vars_setVar,if_neg (hw.N (y:=tw.Nr) (by simp [TNames.list])),hNr]
  have hPsζ : ζ.vars tw.pS=ps := by simp only [ζ,vars_setVar,if_neg (hw.N (y:=tw.pS) (by simp [TNames.list])),hPs]
  have ha : Run B (.assign q.N (.var tw.Nr)) ξ ζ 2 := by
    apply Run.assign
    simpa only [hNr] using evalB_var (B:=B) (σ:=ξ) (x:=tw.Nr) (by rw [hNr];exact hNB)
  have ep : (Expr.var tw.pS).evalB B ζ=some ps := by
    simpa only [hPsζ] using evalB_var (B:=B) (σ:=ζ) (x:=tw.pS) (by rw [hPsζ];omega)
  have en : (Expr.var tw.Nr).evalB B ζ=some N := by
    simpa only [hNrζ] using evalB_var (B:=B) (σ:=ζ) (x:=tw.Nr) (by rw [hNrζ];exact hNB)
  have es : sourceExpr.evalB B ζ=some (5+2*N) := by
    have hbank : 5+2*N+N ≤ Sn := by unfold rowStart at hpL;omega
    simpa only [sourceExpr,plus,two_mul,Bop.apply] using evalB_bin (op:=Bop.add) (evalB_lit (by omega))
      (evalB_bin (op:=Bop.add) en en (by change N+N<B;omega)) (by change 5+(N+N)<B;omega)
  have hl : ∀x∈[tw.Nr,tw.pS],x∉regNames canonical ∧ x≠q.j := by
    intro x hx
    have hwx : x∈tw.list := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl <;> simp [TNames.list]
    exact ⟨hw.reg x hwx,hw.j hwx⟩
  obtain ⟨τ,hn,ht,hval,hframe,hreg,_,_,hit,hot⟩ := reverseNegate_run (fieldMacros F) q hq [tw.Nr,tw.pS] hl
    (.var tw.pS) sourceExpr (by simp [VarsIn]) (by simp [sourceExpr,plus,VarsIn]) hz ep es hNζ hpfit
    (by unfold rowStart at hpL;omega) (Or.inr (by unfold rowStart at hpL;omega))
  have hcoord (j : Fin N) : val F canonical q.WS ζ (5+(2*N+j.val))= -(P/Q).coeff j := by
    rw [val_setVar F canonical hNW]
    simpa only [toepGen_coeff Q hqdeg,toepTarget_coeff P hpdeg,
      coordinates_exact_quotient hQ hdiv hpdeg hqdeg] using hcoeff j
  refine ⟨τ,?_,ht,?_,?_,?_,?_,hit.trans hin,hot.trans hout⟩
  · simpa only [routine,budget,coordinateProgram_eq F,native_eq F,Nat.add_assoc] using hr.seq (ha.seq hn)
  · intro i
    rw [hval _ (by omega)]
    have he : N-1-(N-1-i.val)=i.val := by omega
    rw [he,show 5+2*N+i.val=5+(2*N+i.val) by omega,hcoord,neg_neg]
  · intro i
    rw [hframe _ (by omega) (by rcases hsep with h|h <;> omega),val_setVar F canonical hNW,
      hmem _ (by omega) (by omega)]
    exact hqv i
  · intro t ht hbank hside
    rw [hframe t ht hside,val_setVar F canonical hNW,hmem t ht hbank]
  · intro x hx hql hwl
    rw [hreg x hx (by intro he;subst x;exact hql (by simp [RNames.list]))]
    simp only [ζ,vars_setVar,if_neg (show x≠q.N by intro he;subst x;exact hql (by simp [RNames.list]))]
    exact hkeep x hx hql hwl

end
end Mathproof.Problem18IMPPolynomialExactQuotient20261002
end

-- Module 975/1686: Mathproof.Meta.Problem18IMPBoundaryHornerStep20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPBoundaryHornerStep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPBoundaryProductLayout20261001 Problem18IMPBoundaryHorner20261002

/-- One native Horner transition. Matrix argument registers have their literal
caller values; the second stage copies the new result back into the accumulator. -/
def program (q : RNames) (C D S A : Expr) : Com :=
  .seq Problem18IMPMatrixProductLoop20261001.routine (finish q C D S A)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem step_run (q : RNames) (hq : q.Valid canonical)
    (hqp : ∀x∈q.list,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine)
    (C D S A : Expr) (hC : VarsIn q.fixed C) (hD : VarsIn q.fixed D)
    (hS : VarsIn q.fixed S) (hA : VarsIn q.fixed A)
    {B Sn cv dv sv av n : Nat} {σ : Env}
    (hp : Packed F B n σ) (hslots : Slots F canonical q.WS Sn B σ)
    (hc : C.evalB B σ=some cv) (hd : D.evalB B σ=some dv)
    (hs : S.evalB B σ=some sv) (ha : A.evalB B σ=some av)
    (hn : σ.vars q.N=n) (hcv : cv<av) (hc5 : 5 ≤ cv)
    (hdf : dv+n ≤ Sn) (hsav : sv+n ≤ av) (had : av+n ≤ dv)
    (hd5 : 5 ≤ dv) (hs5 : 5 ≤ sv) (ha5 : 5 ≤ av)
    (ho : σ.vars canonical.outBase=σ.vars q.WS+dv*F.e)
    (hz : val F canonical q.WS σ 0=0) :
    ∃τ,Run B (program q C D S A) σ τ
        (Problem18IMPMatrixProductLoop20261001.cost F.e n n 1+finishCost F C D S A n) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i:Fin n,val F canonical q.WS τ (av+i.val)=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) n n).mulVec
          (fun j=>Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n 1 j 0) i+
        val F canonical q.WS σ cv*val F canonical q.WS σ (sv+i.val)) ∧
      (∀s<av,s≠2 → s≠3 → s≠4 → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∈q.fixed → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ1,hr1,hslots1,hvalue,hprefix,hregs⟩:=
    packed_mulVec_slots_run F hp hslots (hqp _ q.WS_mem)
  have hws:=hregs q.WS (hqp _ q.WS_mem)
  have hfixed : ∀x∈q.fixed,τ1.vars x=σ.vars x :=
    fun x hx=>hregs x (hqp x (q.fixed_sub x hx))
  have hpre : ∀s<dv,val F canonical q.WS τ1 s=val F canonical q.WS σ s := by
    intro s hsd
    apply hprefix s (by omega)
    rw [ho]
    have hh:=Nat.mul_le_mul_right F.e (show s+1 ≤ dv by omega)
    omega
  have hdst : ∀i:Fin n,val F canonical q.WS τ1 (dv+i.val)=
      Problem18IMPMatrixMemory20261001.matrix F τ1 (σ.vars canonical.outBase) n 1 i 0 := by
    intro i
    unfold val Problem18IMPMatrixMemory20261001.matrix
    rw [hws,ho]
    congr 1
    congr 1
    simp only [Problem18IMPMatrixMemory20261001.address,Fin.val_zero,Nat.mul_one,Nat.add_zero]
    ring
  have hc1 : C.evalB B τ1=some cv := by rw [evalB_congr_varsIn hfixed C hC];exact hc
  have hd1 : D.evalB B τ1=some dv := by rw [evalB_congr_varsIn hfixed D hD];exact hd
  have hs1 : S.evalB B τ1=some sv := by rw [evalB_congr_varsIn hfixed S hS];exact hs
  have ha1 : A.evalB B τ1=some av := by rw [evalB_congr_varsIn hfixed A hA];exact ha
  have hn1 : τ1.vars q.N=n := by rw [hregs _ (hqp _ q.N_mem)];exact hn
  obtain ⟨τ2,hr2,hslots2,hv2,hm2,hvars2,hi2,ho2⟩:=
    finish_run F q hq C D S A hC hD hS hA hslots1 hc1 hd1 hs1 ha1 hn1
      (by omega) hc5 hdf (by omega) (by omega) hd5 hs5 ha5 (Or.inr (by omega))
      (Or.inl had) ((hpre 0 (by omega)).trans hz)
  refine ⟨τ2,hr1.seq hr2,hslots2,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hv2 i.val i.isLt,hdst i,hvalue i,hpre cv (by omega),hpre (sv+i.val) (by have hh:=i.isLt;omega)]
  · intro s hsa h2 h3 h4
    rw [hm2 s (by omega) (Or.inl hsa) (Or.inl (by omega)) h2 h3 h4,hpre s (by omega)]
  · intro x hx
    exact (hvars2 x (hq.avoid x (q.fixed_sub x hx))
      (fun he=>hq.j_not_fixed (he ▸ hx))).trans (hfixed x hx)
  · exact hi2.trans ((run_frame hr1).2.2.2.1 (by repeat constructor))
  · exact ho2.trans ((run_frame hr1).2.2.2.2 (by repeat constructor))

end Mathproof.Problem18IMPBoundaryHornerStep20261002
end

-- Module 976/1686: Mathproof.Meta.Problem18IMPBoundaryHornerController20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryHornerController20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldCalls20261001 Problem18IMPFieldCircuit20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPBoundaryProductLayout20261001 Problem18IMPBoundaryHorner20261002
open Problem18IMPMatrixProductLoop20261001

/-- N=vector length, c=coefficient base, n=matrix base, u=temporary vector,
w=original vector, i=accumulator, pv=outer index, f=coefficient count. -/
def q : RNames := ⟨"P18.boundary.horner.WS","P18.boundary.horner.N",
 "P18.boundary.horner.c","P18.boundary.horner.matrix","P18.boundary.horner.temp",
 "P18.boundary.horner.vector","P18.boundary.horner.j","P18.boundary.horner.acc",
 "P18.boundary.horner.index","P18.boundary.horner.count"⟩
theorem names_valid : q.Valid canonical := by constructor <;> decide
theorem names_product : ∀x∈q.list,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine := by decide

def coeffExpr : Expr := plus (.var q.c) (.var q.pv)
def core : Com := Problem18IMPBoundaryHornerStep20261002.program q coeffExpr (.var q.u) (.var q.w) (.var q.i)
def callCore : Com := call canonical (addr canonical q.WS (.var q.n))
  (addr canonical q.WS (.var q.i)) (addr canonical q.WS (.var q.u)) core
def body : Com := .seq Problem18IMPSlotsMemory20261001.program
  (.seq callCore (.assign q.pv (plus (.var q.pv) (.lit 1))))
def routine : Com := .seq (.assign q.pv (.lit 0))
  (.while (.lt (.var q.pv) (.var q.f)) body)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

@[simp] theorem slice_setVar (σ : Env) (r : FieldNames) (x : String) (v base : Nat) :
    slice F (σ.setVar x v) r base=slice F σ r base := rfl

@[simp] theorem matrix_setVar (σ : Env) (x : String) (v base m n : Nat) :
    Problem18IMPMatrixMemory20261001.matrix F (σ.setVar x v) base m n=
      Problem18IMPMatrixMemory20261001.matrix F σ base m n := rfl

def byte (σ : Env) (s : Nat) := σ.vars q.WS+s*F.e

def prepared (σ : Env) := arguments canonical σ (byte F σ (σ.vars q.n))
  (byte F σ (σ.vars q.i)) (byte F σ (σ.vars q.u))

/-- Numeric allocation only: coefficients, original vector, square matrix,
accumulator, temporary, three field work slots. The allocated accumulator is
initialized by the caller. No execution or algebraic oracle is a field. -/
structure Input (Sn B : Nat) (σ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B σ
  modulus : σ.vars canonical.modBase=0
  workspace : σ.vars q.WS=F.e+1
  length : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e
  capacity : σ.vars q.f<B
  coeff5 : 5 ≤ σ.vars q.c
  coeff_before : σ.vars q.c+σ.vars q.f ≤ σ.vars q.w
  source_before : σ.vars q.w+σ.vars q.N ≤ σ.vars q.n
  matrix_before : σ.vars q.n+σ.vars q.N*σ.vars q.N ≤ σ.vars q.i
  acc_before : σ.vars q.i+σ.vars q.N ≤ σ.vars q.u
  work_fit : σ.vars q.u+σ.vars q.N+3 ≤ Sn
  rows_eq : σ.vars rows=σ.vars q.N
  inner_eq : σ.vars Problem18IMPMatrixDot20261001.count=σ.vars q.N
  cols_eq : σ.vars columns=1
  work_eq : σ.vars Problem18IMPMatrixProductLoop20261001.workBase=byte F σ (σ.vars q.u+σ.vars q.N)
  zero : val F canonical q.WS σ 0=0

theorem prepared_slots {Sn B : Nat} {σ : Env} (h : Input F Sn B σ) :
    Slots F canonical q.WS Sn B (prepared F σ) := by
  have hs:=h.slots
  refine ⟨?_,hs.ws_reg,?_,?_,?_,hs.slots_word⟩
  · refine ⟨hs.base.names,?_,?_,hs.base.arithmetic_word,hs.base.inverse_word,hs.base.memory_word,
      hs.base.scratch_word,hs.base.scratch_fit,?_,?_,?_,hs.base.priv⟩
    · simpa [prepared,arguments,canonical] using hs.base.degree
    · simpa [prepared,arguments,canonical] using hs.base.prime
    · simpa [prepared,arguments,canonical] using hs.base.modulus_fit
    · simpa [prepared,arguments,canonical] using hs.base.modulus_value
    · simpa [prepared,arguments,canonical] using hs.base.exp_word
  · simpa [prepared,arguments,canonical,q] using hs.fit
  · simpa [prepared,arguments,canonical,q] using hs.modulus_apart
  · intro s hs'
    simpa [prepared,arguments,canonical,q] using hs.canon s hs'

theorem prepared_packed {Sn B : Nat} {σ : Env} (h : Input F Sn B σ)
    (hv : ValidMemory F B σ) : Packed F B (σ.vars q.N) (prepared F σ) := by
  have he:=F.degree_pos
  have hn:=h.work_fit
  have hsource:=h.source_before
  have hmatrix:=h.matrix_before
  have hacc:=h.acc_before
  have hslot:=h.slots.slots_word
  have hfit:=h.slots.fit
  have hcoef:=h.coeff_before
  have h5:=h.coeff5
  have hrows:=h.rows_eq
  have hinner:=h.inner_eq
  have hcols:=h.cols_eq
  have hexp:=h.slots.base.exp_word
  have hmod:=h.modulus
  have hws:=h.workspace
  have hw:=h.work_eq
  have hm:=Nat.mul_le_mul_right F.e hmatrix
  have ha:=Nat.mul_le_mul_right F.e hacc
  have hf:=Nat.mul_le_mul_right F.e hn
  simp only [q,canonical,byte,rows,Problem18IMPMatrixDot20261001.count,columns,workBase]
    at hfit hmod hws hw hm ha hf
  refine ⟨validMemory_arguments hv _ _ _,?_,?_,?_,by omega,?_,?_,?_,?_,?_,?_⟩
  · simpa [prepared,arguments,canonical,q,rows] using hrows
  · simpa [prepared,arguments,canonical,q,Problem18IMPMatrixDot20261001.count] using hinner
  · simpa [prepared,arguments,canonical,q,columns] using hcols
  · simpa [prepared,arguments,canonical] using hexp
  · simp [prepared,arguments,canonical,q,byte]
    rw [hmod,hws]
    omega
  · simp [prepared,arguments,canonical,q,byte]
    nlinarith
  · simp [prepared,arguments,canonical,q,byte]
    nlinarith
  · simp [prepared,arguments,canonical,q,byte,workBase]
    nlinarith
  · simp [prepared,arguments,canonical,q,byte,workBase]
    nlinarith

def keep : List String := [q.WS,q.N,q.c,q.n,q.u,q.w,q.i,q.f,
  rows,Problem18IMPMatrixDot20261001.count,columns,workBase,canonical.modBase]

theorem keep_safe : ∀x∈keep,x∉scalarWrites body := by decide

theorem input_transport {Sn B : Nat} {σ τ : Env} (h : Input F Sn B σ)
    (hs : Slots F canonical q.WS Sn B τ)
    (hv : ∀x∈keep,τ.vars x=σ.vars x)
    (hl : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hz : val F canonical q.WS τ 0=0) : Input F Sn B τ := by
  have hw : ∀x∈[q.WS,q.N,q.c,q.n,q.u,q.w,q.i,q.f,rows,
      Problem18IMPMatrixDot20261001.count,columns,workBase,canonical.modBase],
      τ.vars x=σ.vars x := hv
  refine ⟨hs,?_,?_,hl.trans h.length,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hz⟩
  all_goals
    simp only [byte,hw q.WS (by simp),hw q.N (by simp),hw q.c (by simp),hw q.n (by simp),hw q.u (by simp),hw q.w (by simp),hw q.i (by simp),hw q.f (by simp),hw rows (by simp),hw Problem18IMPMatrixDot20261001.count (by simp),hw columns (by simp),hw workBase (by simp),hw canonical.modBase (by simp)]
    first | exact h.modulus | exact h.workspace | exact h.capacity | exact h.coeff5 |
      exact h.coeff_before | exact h.source_before | exact h.matrix_before | exact h.acc_before |
      exact h.work_fit | exact h.rows_eq | exact h.inner_eq | exact h.cols_eq |
      (simpa only [byte] using h.work_eq)

@[simp] theorem prepared_val (σ : Env) (s : Nat) :
    val F canonical q.WS (prepared F σ) s=val F canonical q.WS σ s := by
  simp [val,prepared,arguments,canonical,q]

/-- Invocation of the literal product/affine core, including installation of
its actual argument registers. This is independent of coefficient count. -/
theorem core_run {Sn B : Nat} {σ : Env} (h : Input F Sn B σ)
    (hv : ValidMemory F B σ) (hi : σ.vars q.pv<σ.vars q.f) :
    ∃τ,Run B callCore σ τ
        (18+cost F.e (σ.vars q.N) (σ.vars q.N) 1+
          finishCost F coeffExpr (.var q.u) (.var q.w) (.var q.i) (σ.vars q.N)) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i:Fin (σ.vars q.N),val F canonical q.WS τ (σ.vars q.i+i.val)=
        (Problem18IMPMatrixMemory20261001.matrix F σ (byte F σ (σ.vars q.n))
          (σ.vars q.N) (σ.vars q.N)).mulVec
          (fun j=>Problem18IMPMatrixMemory20261001.matrix F σ (byte F σ (σ.vars q.i))
            (σ.vars q.N) 1 j 0) i+
        val F canonical q.WS σ (σ.vars q.c+σ.vars q.pv)*
          val F canonical q.WS σ (σ.vars q.w+i.val)) ∧
      (∀s<σ.vars q.i,s≠2 → s≠3 → s≠4 → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hfit:=h.work_fit
  have hac:=h.acc_before
  have hma:=h.matrix_before
  have hsv:=h.source_before
  have hco:=h.coeff_before
  have h5:=h.coeff5
  have hword:=h.slots.slots_word
  have hb : σ.vars q.c+σ.vars q.pv<B := by omega
  have hc : coeffExpr.evalB B (prepared F σ)=some (σ.vars q.c+σ.vars q.pv) := by
    simp only [coeffExpr,plus,evalB_bin_iff,evalB_var_iff,Bop.apply]
    refine ⟨σ.vars q.c,σ.vars q.pv,⟨?_,?_⟩,⟨?_,?_⟩,rfl,hb⟩
    · simp [prepared,arguments,canonical,q]
    · simpa [prepared,arguments,canonical,q] using (show σ.vars q.c<B by omega)
    · simp [prepared,arguments,canonical,q]
    · simpa [prepared,arguments,canonical,q] using (show σ.vars q.pv<B by omega)
  have heval (x : String) (hx : x∈[q.u,q.w,q.i]) :
      (Expr.var x).evalB B (prepared F σ)=some (σ.vars x) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · simpa [prepared,arguments,canonical,q] using (evalB_var (B:=B) (σ:=σ) (x:=q.u) (by omega))
    · simpa [prepared,arguments,canonical,q] using (evalB_var (B:=B) (σ:=σ) (x:=q.w) (by omega))
    · simpa [prepared,arguments,canonical,q] using (evalB_var (B:=B) (σ:=σ) (x:=q.i) (by omega))
  obtain ⟨τ,hr,hs,hvalue,hprefix,hregs,hin,hout⟩:=Problem18IMPBoundaryHornerStep20261002.step_run
    F q names_valid names_product coeffExpr (.var q.u) (.var q.w) (.var q.i)
    (by simp [coeffExpr,plus,VarsIn,RNames.fixed]) (by simp [VarsIn,RNames.fixed])
    (by simp [VarsIn,RNames.fixed]) (by simp [VarsIn,RNames.fixed])
    (prepared_packed F h hv) (prepared_slots F h) hc
    (heval _ (by simp)) (heval _ (by simp)) (heval _ (by simp))
    (by simp [prepared,arguments,canonical,q]) (by omega) (by omega)
    (by omega) (by omega) hac (by omega) (by omega) (by omega)
    (by simp [prepared,arguments,canonical,q,byte]) (by simpa using h.zero)
  have ea : (addr canonical q.WS (.var q.n)).evalB B σ=some (byte F σ (σ.vars q.n)) :=
    evalB_addr F canonical h.slots (evalB_var (by omega)) (by omega)
  have eb : (addr canonical q.WS (.var q.i)).evalB B
      (σ.setVar canonical.aBase (byte F σ (σ.vars q.n)))=some (byte F σ (σ.vars q.i)) := by
    rw [evalB_setVar_noVar (addr canonical q.WS (.var q.i)) (by simp [NoVar,addr,canonical,q])]
    exact evalB_addr F canonical h.slots (evalB_var (by omega)) (by omega)
  have eo : (addr canonical q.WS (.var q.u)).evalB B
      ((σ.setVar canonical.aBase (byte F σ (σ.vars q.n))).setVar canonical.bBase
        (byte F σ (σ.vars q.i)))=some (byte F σ (σ.vars q.u)) := by
    rw [evalB_setVar_noVar (addr canonical q.WS (.var q.u)) (by simp [NoVar,addr,canonical,q]),
      evalB_setVar_noVar (addr canonical q.WS (.var q.u)) (by simp [NoVar,addr,canonical,q])]
    exact evalB_addr F canonical h.slots (evalB_var (by omega)) (by omega)
  have hcall:=call_run canonical _ _ _ core ea eb eo hr
  refine ⟨τ,hcall.mono (by simp [addr_size,Expr.size];omega),hs,?_,?_,hin,hout⟩
  · simpa [prepared,arguments,canonical,q,byte,Problem18IMPMatrixMemory20261001.matrix,
      Problem18IMPFieldPresentation20261001.slice,val] using hvalue
  · simpa only [prepared_val] using hprefix

theorem matrix_slot (σ : Env) (s m n : Nat) (i : Fin m) (j : Fin n) :
    Problem18IMPMatrixMemory20261001.matrix F σ (byte F σ s) m n i j=
      val F canonical q.WS σ (s+i.val*n+j.val) := by
  unfold Problem18IMPMatrixMemory20261001.matrix Problem18IMPMatrixMemory20261001.address byte val
  congr 1
  congr 1
  ring

noncomputable def matrix (σ : Env) (n : Nat) : Matrix (Fin n) (Fin n) K :=
  fun i j=>val F canonical q.WS σ (σ.vars q.n+i.val*n+j.val)
noncomputable def vector (σ : Env) (base n : Nat) : Fin n→K := fun i=>val F canonical q.WS σ (base+i.val)

def bodyCost (n : Nat) := cost F.e n n 1+finishCost F coeffExpr (.var q.u) (.var q.w) (.var q.i) n+50

/-- Every iteration performs its own modulus-gap reset, actual matrix call,
affine update and index increment. The input invariant is reconstructed from
the executed instructions, including whole-memory/slot transitions. -/
theorem body_run {Sn B : Nat} {σ : Env} (h : Input F Sn B σ)
    (hi : σ.vars q.pv<σ.vars q.f) :
    ∃τ,Run B body σ τ (bodyCost F (σ.vars q.N)) ∧ Input F Sn B τ ∧
      τ.vars q.pv=σ.vars q.pv+1 ∧
      (∀i:Fin (σ.vars q.N),val F canonical q.WS τ (σ.vars q.i+i.val)=
        (matrix F σ (σ.vars q.N)).mulVec (vector F σ (σ.vars q.i) (σ.vars q.N)) i+
          val F canonical q.WS σ (σ.vars q.c+σ.vars q.pv)*
            val F canonical q.WS σ (σ.vars q.w+i.val)) ∧
      (∀s<σ.vars q.i,s≠2 → s≠3 → s≠4 → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hfit:=h.work_fit
  have hac:=h.acc_before
  have hma:=h.matrix_before
  have hsv:=h.source_before
  have hco:=h.coeff_before
  have h5:=h.coeff5
  have hword:=h.slots.slots_word
  obtain ⟨ρ,hr0,hvalid,hs0,hvals0,hregs0,hin0,hout0⟩:=
    Problem18IMPSlotsMemory20261001.reset_run F h.slots h.modulus h.workspace h.length
  have hρ : Input F Sn B ρ:=input_transport F h hs0 (fun x _=>hregs0 x)
    ((run_frame hr0).2.2.1 _) ((hvals0 0 (by omega)).trans h.zero)
  obtain ⟨η,hr1,hs1,hvals1,hprefix1,hin1,hout1⟩:=core_run F hρ hvalid
    (by simpa only [hregs0] using hi)
  have hidx : η.vars q.pv=σ.vars q.pv :=
    ((run_frame hr1).1 q.pv (by decide)).trans (hregs0 q.pv)
  have hnext : σ.vars q.pv+1<B := by have hh:=h.capacity;omega
  have einc : (plus (.var q.pv) (.lit 1)).evalB B η=some (σ.vars q.pv+1) := by
    unfold plus
    exact evalB_bin (by rw [←hidx];exact evalB_var (by omega)) (evalB_lit (by omega))
      (by change σ.vars q.pv+1<B;exact hnext)
  have hr2:=Run.assign (x:=q.pv) einc
  have hrall : Run B body σ (η.setVar q.pv (σ.vars q.pv+1)) (bodyCost F (σ.vars q.N)) := by
    apply (hr0.seq (hr1.seq hr2)).mono
    simp only [hregs0,plus,Expr.size]
    unfold bodyCost
    omega
  have hslots : Slots F canonical q.WS Sn B (η.setVar q.pv (σ.vars q.pv+1)) :=
    Slots.setVar F canonical hs1 (by decide) (by decide) _
  have hprefix : ∀s<σ.vars q.i,s≠2 → s≠3 → s≠4 →
      val F canonical q.WS (η.setVar q.pv (σ.vars q.pv+1)) s=val F canonical q.WS σ s := by
    intro s hs h2 h3 h4
    rw [val_setVar F canonical (by decide)]
    exact (hprefix1 s (by simpa only [hregs0] using hs) h2 h3 h4).trans (hvals0 s (by omega))
  refine ⟨η.setVar q.pv (σ.vars q.pv+1),hrall,?_,by simp,?_,hprefix,
    hin1.trans hin0,hout1.trans hout0⟩
  · exact input_transport F h hslots (fun x hx=>(run_frame hrall).1 x (keep_safe x hx))
      ((run_frame hrall).2.2.1 _) ((hprefix 0 (by omega) (by decide) (by decide) (by decide)).trans h.zero)
  · have hm : Problem18IMPMatrixMemory20261001.matrix F ρ (byte F ρ (ρ.vars q.n))
        (σ.vars q.N) (σ.vars q.N)=matrix F σ (σ.vars q.N) := by
      ext i j
      rw [matrix_slot,hregs0]
      apply hvals0
      have hh:=row_entry_bound i.isLt j.isLt
      omega
    have hv : (fun j:Fin (σ.vars q.N)=>Problem18IMPMatrixMemory20261001.matrix F ρ
        (byte F ρ (ρ.vars q.i)) (σ.vars q.N) 1 j 0)=vector F σ (σ.vars q.i) (σ.vars q.N) := by
      funext j
      rw [matrix_slot,hregs0]
      simp only [Fin.val_zero,Nat.mul_one,Nat.add_zero,vector]
      exact hvals0 _ (by have hh:=j.isLt;omega)
    have hval' : ∀i:Fin (σ.vars q.N),val F canonical q.WS η (σ.vars q.i+i.val)=
        (Problem18IMPMatrixMemory20261001.matrix F ρ (byte F ρ (ρ.vars q.n))
          (σ.vars q.N) (σ.vars q.N)).mulVec
          (fun j=>Problem18IMPMatrixMemory20261001.matrix F ρ (byte F ρ (ρ.vars q.i))
            (σ.vars q.N) 1 j 0) i+
        val F canonical q.WS ρ (σ.vars q.c+σ.vars q.pv)*
          val F canonical q.WS ρ (σ.vars q.w+i.val) := by
      have hh:=hvals1
      have hdim:=hregs0 q.N
      simp only [hregs0 q.i,hregs0 q.n,hregs0 q.c,hregs0 q.pv,hregs0 q.w] at hh
      generalize hleft : ρ.vars q.N=nt at hh hdim
      generalize hright : σ.vars q.N=ns at hdim ⊢
      clear hleft hright
      subst nt
      simpa only [hregs0 q.i,hregs0 q.n] using hh
    intro i
    rw [val_setVar F canonical (by decide),hval' i,hm,hv,
      hvals0 _ (by omega),hvals0 _ (by have hh:=i.isLt;omega)]

noncomputable def hornerVector (σ : Env) (n : Nat) : Nat→(Fin n→K)
  | 0=>0
  | k+1=>fun i=>(matrix F σ n).mulVec (hornerVector σ n k) i+
      val F canonical q.WS σ (σ.vars q.c+k)*val F canonical q.WS σ (σ.vars q.w+i.val)

structure Invariant (Sn B : Nat) (σ τ : Env) : Prop where
  input : Input F Sn B τ
  controls : ∀x∈keep,τ.vars x=σ.vars x
  index_le : τ.vars q.pv ≤ σ.vars q.f
  memory : ∀s<σ.vars q.i,s≠2 → s≠3 → s≠4 →
    val F canonical q.WS τ s=val F canonical q.WS σ s
  value : ∀i:Fin (σ.vars q.N),val F canonical q.WS τ (σ.vars q.i+i.val)=
    hornerVector F σ (σ.vars q.N) (τ.vars q.pv) i
  input_tape : τ.inp=σ.inp
  output_tape : τ.out=σ.out

theorem iteration_run {Sn B : Nat} {σ τ : Env} (h : Input F Sn B σ)
    (hI : Invariant F Sn B σ τ) (hi : τ.vars q.pv<σ.vars q.f) :
    ∃ρ,Run B body τ ρ (bodyCost F (σ.vars q.N)) ∧ Invariant F Sn B σ ρ ∧
      ρ.vars q.pv=τ.vars q.pv+1 := by
  have hn:=hI.controls q.N (by simp [keep])
  have ha:=hI.controls q.i (by simp [keep])
  have hc:=hI.controls q.c (by simp [keep])
  have hz:=hI.controls q.w (by simp [keep])
  have hm:=hI.controls q.n (by simp [keep])
  obtain ⟨ρ,hr,hρ,hidx,hvalue,hprefix,hin,hout⟩:=body_run F hI.input
    (by rw [hI.controls q.f (by simp [keep])];exact hi)
  have hr' : Run B body τ ρ (bodyCost F (σ.vars q.N)) := by simpa only [hn] using hr
  have hregs : ∀x∈keep,ρ.vars x=σ.vars x := by
    intro x hx
    exact ((run_frame hr).1 x (keep_safe x hx)).trans (hI.controls x hx)
  have hfit:=h.work_fit
  have hac:=h.acc_before
  have hma:=h.matrix_before
  have hsv:=h.source_before
  have hco:=h.coeff_before
  have h5:=h.coeff5
  have hmatrix : matrix F τ (σ.vars q.N)=matrix F σ (σ.vars q.N) := by
    ext i j
    unfold matrix
    rw [hm]
    apply hI.memory
    · have hh:=row_entry_bound i.isLt j.isLt;omega
    all_goals omega
  have hacc : vector F τ (σ.vars q.i) (σ.vars q.N)=
      hornerVector F σ (σ.vars q.N) (τ.vars q.pv) := funext hI.value
  have hvalue' : ∀i:Fin (σ.vars q.N),val F canonical q.WS ρ (σ.vars q.i+i.val)=
      (matrix F τ (σ.vars q.N)).mulVec (vector F τ (σ.vars q.i) (σ.vars q.N)) i+
        val F canonical q.WS τ (σ.vars q.c+τ.vars q.pv)*
          val F canonical q.WS τ (σ.vars q.w+i.val) := by
    have hh:=hvalue
    have hdim:=hn
    simp only [ha,hc,hz] at hh
    generalize hleft : τ.vars q.N=nt at hh hdim
    generalize hright : σ.vars q.N=ns at hdim ⊢
    clear hleft hright
    subst nt
    exact hh
  refine ⟨ρ,hr',⟨hρ,hregs,?_,?_,?_,hin.trans hI.input_tape,hout.trans hI.output_tape⟩,hidx⟩
  · rw [hidx];omega
  · intro s hs h2 h3 h4
    exact (hprefix s (by rw [ha];exact hs) h2 h3 h4).trans (hI.memory s hs h2 h3 h4)
  · intro i
    rw [hvalue' i,hidx,hornerVector,hmatrix,hacc]
    rw [hI.memory (σ.vars q.c+τ.vars q.pv) (by omega) (by omega) (by omega) (by omega),
      hI.memory (σ.vars q.w+i.val) (by have hh:=i.isLt;omega) (by omega) (by omega) (by omega)]

/-- A literal uniform finite loop computes the complete descending Horner
vector. This includes empty polynomials/vectors and all matrix inputs. -/
theorem routine_run {Sn B : Nat} {σ : Env} (h : Input F Sn B σ)
    (hzero : ∀i:Fin (σ.vars q.N),val F canonical q.WS σ (σ.vars q.i+i.val)=0) :
    ∃τ,Run B routine σ τ ((bodyCost F (σ.vars q.N)+4)*σ.vars q.f+6) ∧
      Input F Sn B τ ∧ τ.vars q.pv=σ.vars q.f ∧
      (∀i:Fin (σ.vars q.N),val F canonical q.WS τ (σ.vars q.i+i.val)=
        hornerVector F σ (σ.vars q.N) (σ.vars q.f) i) ∧
      (∀s<σ.vars q.i,s≠2 → s≠3 → s≠4 → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ0:=σ.setVar q.pv 0
  have hkeep : ∀x∈keep,x≠q.pv := by decide
  have hregs : ∀x∈keep,σ0.vars x=σ.vars x := by
    intro x hx
    simp only [σ0,vars_setVar,if_neg (hkeep x hx)]
  have hslots : Slots F canonical q.WS Sn B σ0:=
    Slots.setVar F canonical h.slots (by decide) (by decide) 0
  have h0 : Invariant F Sn B σ σ0 := by
    refine ⟨input_transport F h hslots hregs rfl ?_,hregs,by simp [σ0],?_,?_,rfl,rfl⟩
    · simpa only [σ0,val_setVar F canonical (WS:=q.WS) (x:=q.pv) (by decide)] using h.zero
    · intro s _ _ _ _;exact val_setVar F canonical (by decide) σ 0 s
    · intro i
      simp only [σ0,vars_setVar,if_true,hornerVector,Pi.zero_apply,val_setVar F canonical (WS:=q.WS) (x:=q.pv) (by decide)]
      exact hzero i
  have hdef : ∀τ,Invariant F Sn B σ τ → ∃b,(Cond.lt (.var q.pv) (.var q.f)).evalB B τ=some b := by
    intro τ ht
    have hf:=ht.controls q.f (by simp [keep])
    have hi:=ht.index_le
    have hb:=h.capacity
    exact evalB_condLt_vars (by omega) (by omega)
  have hstep : ∀τ,Invariant F Sn B σ τ →
      (Cond.lt (.var q.pv) (.var q.f)).evalB B τ=some true →
      ∃ρ,Run B body τ ρ (bodyCost F (σ.vars q.N)) ∧ Invariant F Sn B σ ρ ∧
        σ.vars q.f-ρ.vars q.pv<σ.vars q.f-τ.vars q.pv := by
    intro τ ht hcond
    have hf:=ht.controls q.f (by simp [keep])
    have hi:=ht.index_le
    have hb:=h.capacity
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by omega))] at hcond
    simp only [Option.some.injEq,decide_eq_true_eq] at hcond
    obtain ⟨ρ,hr,hρ,hidx⟩:=iteration_run F h ht (by omega)
    exact ⟨ρ,hr,hρ,by rw [hidx];omega⟩
  obtain ⟨τ,hr,hτ,hstop⟩:=Run.while_count (Invariant F Sn B σ)
    (fun τ=>σ.vars q.f-τ.vars q.pv) (bodyCost F (σ.vars q.N)) hdef hstep h0
  have hf:=hτ.controls q.f (by simp [keep])
  have hi:=hτ.index_le
  have hb:=h.capacity
  have he : τ.vars q.pv=σ.vars q.f := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by omega))] at hstop
    simp only [Option.some.injEq,decide_eq_false_iff_not] at hstop
    omega
  refine ⟨τ,?_,hτ.input,he,?_,hτ.memory,hτ.input_tape,hτ.output_tape⟩
  · apply ((Run.assign (x:=q.pv) (evalB_lit (by omega : 0<B))).seq hr).mono
    simp [σ0,Cond.size,Expr.size]
    ring_nf
    omega
  · simpa only [he] using hτ.value

noncomputable def accumulatedPolynomial (σ : Env) : Nat→Polynomial K
  | 0=>0
  | k+1=>Polynomial.X*accumulatedPolynomial σ k+
      Polynomial.C (val F canonical q.WS σ (σ.vars q.c+k))

theorem accumulated_coeff (σ : Env) (k i : Nat) :
    (accumulatedPolynomial F σ k).coeff i=
      if i<k then val F canonical q.WS σ (σ.vars q.c+(k-1-i)) else 0 := by
  induction k generalizing i with
  | zero=>simp [accumulatedPolynomial]
  | succ k ih=>
    cases i with
    | zero=>simp [accumulatedPolynomial]
    | succ i=>
      simp only [accumulatedPolynomial,Polynomial.coeff_add,Polynomial.coeff_X_mul,
        Polynomial.coeff_C,show i+1≠0 by omega,if_false,add_zero,ih]
      by_cases hi:i<k
      · rw [if_pos hi,if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg hi,if_neg (by omega)]

theorem accumulated_eq (σ : Env) (p : Polynomial K) (D : Nat)
    (htail : ∀i,D ≤ i → p.coeff i=0)
    (hcoeff : ∀j<D,val F canonical q.WS σ (σ.vars q.c+j)=p.coeff (D-1-j)) :
    accumulatedPolynomial F σ D=p := by
  ext i
  rw [accumulated_coeff]
  by_cases hi:i<D
  · rw [if_pos hi,hcoeff (D-1-i) (by omega)]
    congr 1
    omega
  · rw [if_neg hi,htail i (by omega)]

theorem accumulated_action (σ : Env) (n k : Nat) :
    (Polynomial.aeval (matrix F σ n).toLin' (accumulatedPolynomial F σ k))
      (vector F σ (σ.vars q.w) n)=hornerVector F σ n k := by
  induction k with
  | zero=>simp [accumulatedPolynomial,hornerVector]
  | succ k ih=>
    simp only [accumulatedPolynomial,map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,
      LinearMap.add_apply,Module.End.mul_apply,Module.algebraMap_end_apply,ih]
    rfl

/-- Exact native polynomial action on arbitrary matrices and arbitrary bounded
polynomials, with one presentation-independent instruction stream. -/
theorem polynomial_action_run {Sn B : Nat} {σ : Env} (h : Input F Sn B σ)
    (hzero : ∀i:Fin (σ.vars q.N),val F canonical q.WS σ (σ.vars q.i+i.val)=0)
    (p : Polynomial K) (htail : ∀i,σ.vars q.f ≤ i → p.coeff i=0)
    (hcoeff : ∀j<σ.vars q.f,val F canonical q.WS σ (σ.vars q.c+j)=
      p.coeff (σ.vars q.f-1-j)) :
    ∃τ,Run B routine σ τ ((bodyCost F (σ.vars q.N)+4)*σ.vars q.f+6) ∧
      Input F Sn B τ ∧
      (∀i:Fin (σ.vars q.N),val F canonical q.WS τ (σ.vars q.i+i.val)=
        ((Polynomial.aeval (matrix F σ (σ.vars q.N)).toLin' p)
          (vector F σ (σ.vars q.w) (σ.vars q.N))) i) ∧
      (∀s<σ.vars q.i,s≠2 → s≠3 → s≠4 → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,_,hv,hm,hin,hout⟩:=routine_run F h hzero
  refine ⟨τ,hr,hτ,?_,hm,hin,hout⟩
  intro i
  rw [hv i,←accumulated_action,accumulated_eq F σ p _ htail hcoeff]

end Mathproof.Problem18IMPBoundaryHornerController20261002
end

-- Module 977/1686: Mathproof.Meta.Problem18IMPBoundaryVectorAdd20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryVectorAdd20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudePolyExprCom20261001
open Problem18IMPBoundaryHorner20261002

def program (q : RNames) (ci : String) (D S : Expr) : Com :=
  .seq (constLoadE canonical q ci (.lit 0) (.lit 0))
    (.seq (constLoadE canonical q ci (.lit 5) (.lit 1))
      (finish q (.lit 5) D S S))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
def cost (D S : Expr) (n : Nat) := constCostE (.lit 0) (.lit 0) F.e+
  constCostE (.lit 5) (.lit 1) F.e+finishCost F (.lit 5) D S S n

/-- Actual vector addition for the cyclic update. Both constants are constructed
by literal coefficient stores; neither a zero nor a unit cell is assumed. -/
theorem program_run (q : RNames) (hq : q.Valid canonical) (ci : String)
    (hcS : ci∉regNames canonical) (hcq : ci∉q.list) (D S : Expr)
    (hD : VarsIn q.fixed D) (hS : VarsIn q.fixed S)
    {B Sn dv sv n : Nat} {σ : Env} (hslots : Slots F canonical q.WS Sn B σ)
    (hd : D.evalB B σ=some dv) (hs : S.evalB B σ=some sv) (hn : σ.vars q.N=n)
    (hdf : dv+n ≤ Sn) (hsf : sv+n ≤ Sn) (hd6 : 6 ≤ dv) (hs6 : 6 ≤ sv)
    (hds : dv+n ≤ sv ∨ sv+n ≤ dv) :
    ∃τ,Run B (program q ci D S) σ τ (cost F D S n) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i<n,val F canonical q.WS τ (sv+i)=
        val F canonical q.WS σ (dv+i)+val F canonical q.WS σ (sv+i)) ∧
      (∀s<Sn,(s<sv ∨ sv+n ≤ s) → (s<dv ∨ dv+n ≤ s) →
        s≠0 → s≠2 → s≠3 → s≠4 → s≠5 →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x≠q.j → x≠ci → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hcW : ci≠q.WS := fun he=>hcq (he ▸ q.WS_mem)
  have hword:=hslots.slots_word
  have hp:=F.prime.two_le
  obtain ⟨ρ₀,hr₀,h₀,hzero,hmem₀,hreg₀,harr₀,hin₀,hout₀⟩:=
    constE_run (F:=F) (r:=canonical) q ci hcS hcW [] (by simp) (.lit 0) trivial hslots
      (evalB_lit (by omega)) (by omega) (.lit 0) [] (by simp) trivial
      (evalB_lit (by omega)) (by omega)
  obtain ⟨ρ₁,hr₁,h₁,hunit,hmem₁,hreg₁,harr₁,hin₁,hout₁⟩:=
    constE_run (F:=F) (r:=canonical) q ci hcS hcW [] (by simp) (.lit 5) trivial h₀
      (evalB_lit (by omega)) (by omega) (.lit 1) [] (by simp) trivial
      (evalB_lit (by omega)) (by omega)
  have hregs : ∀x∈q.fixed,ρ₁.vars x=σ.vars x := by
    intro x hx
    have hxc : x≠ci := by intro he;apply hcq;rw [←he];exact q.fixed_sub x hx
    exact (hreg₁ x hxc).trans (hreg₀ x hxc)
  have hd₁ : D.evalB B ρ₁=some dv := by rw [evalB_congr_varsIn hregs D hD];exact hd
  have hs₁ : S.evalB B ρ₁=some sv := by rw [evalB_congr_varsIn hregs S hS];exact hs
  have hn₁ : ρ₁.vars q.N=n := by rw [hregs q.N (by simp [RNames.fixed])];exact hn
  have hz : val F canonical q.WS ρ₁ 0=0 := by
    rw [hmem₁ 0 (by omega) (by decide)]
    simpa using hzero
  obtain ⟨τ,hr,hτ,hvalue,hframe,hvars,hin,hout⟩:=finish_run F q hq (.lit 5) D S S
    trivial hD hS hS h₁ (evalB_lit (by omega)) hd₁ hs₁ hs₁ hn₁ (by omega) (by omega)
    hdf hsf hsf (by omega) (by omega) (by omega) hds hds.symm hz
  refine ⟨τ,?_,hτ,?_,?_,?_,hin.trans (hin₁.trans hin₀),hout.trans (hout₁.trans hout₀)⟩
  · have hh:=hr₀.seq (hr₁.seq hr)
    simpa only [program,cost,Nat.add_assoc] using hh
  · intro i hi
    rw [hvalue i hi,hunit]
    simp only [Nat.cast_one,one_mul]
    rw [hmem₁ (dv+i) (by omega) (by omega),hmem₀ (dv+i) (by omega) (by omega),
      hmem₁ (sv+i) (by omega) (by omega),hmem₀ (sv+i) (by omega) (by omega)]
  · intro s hss hsa hsd h0 h2 h3 h4 h5
    rw [hframe s hss hsa hsd h2 h3 h4,hmem₁ s hss h5,hmem₀ s hss h0]
  · intro x hx hxj hxc
    exact (hvars x hx hxj).trans ((hreg₁ x hxc).trans (hreg₀ x hxc))

end Mathproof.Problem18IMPBoundaryVectorAdd20261002
end

-- Module 979/1686: Mathproof.Meta.Problem18IMPPolynomialProductLayout20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18IMPPolynomialProductLayout20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductExecution20261001
open Problem18IMPMatrixProductInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Ordered modulus, a 1×n row, an n×3n Toeplitz bank, output row, and three work
field elements. Gaps are allowed; all bounds are literal numeric facts. -/
structure Packed (B n : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  rows_eq : σ.vars rows=1
  inner_eq : σ.vars count=n
  cols_eq : σ.vars columns=3*n
  n_word : n<B
  square_word : 3*n<B
  exponent : σ.vars canonical.exp<B
  modulus_before : σ.vars canonical.modBase+F.e≤σ.vars canonical.aBase
  matrix_before : σ.vars canonical.aBase+F.e*n≤σ.vars canonical.bBase
  vector_before : σ.vars canonical.bBase+F.e*(n*(3*n))≤σ.vars canonical.outBase
  output_before : σ.vars canonical.outBase+F.e*(3*n)≤σ.vars workBase
  work_fit : σ.vars workBase+3*F.e≤(σ.arrs canonical.mem).length

theorem entry_bound {r c i j : Nat} (hi : i< r) (hj : j<c) : i*c+j+1≤ r*c := by
  have hh:=Nat.mul_le_mul_right c (show i+1≤ r by omega)
  nlinarith

theorem scaled_entry_bound (a e r c i j : Nat) (hi : i< r) (hj : j<c) :
    a+e*(i*c+j)+e≤a+e*(r*c) := by
  have h:=Nat.mul_le_mul_left e (entry_bound hi hj)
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
  have hnn:=h.square_word
  have hdeg:=h.valid.degree
  have hrows:=h.rows_eq
  have hinner:=h.inner_eq
  have hcols:=h.cols_eq
  have hex:=h.exponent
  have h1 : 1<B := by have hh:=h.valid.arithmetic_word; have hp:=F.prime.two_le; nlinarith
  have work_bounds (i : Nat) (hi : i≤2) :
      σ.vars workBase+i*F.e+F.e≤(σ.arrs canonical.mem).length := by nlinarith
  have mat_bounds (i j : Nat) (hi : i<1) (hj : j<n) :
      σ.vars canonical.aBase+F.e*(i*n+j)+F.e≤σ.vars canonical.bBase :=
    by
      have hh := scaled_entry_bound (σ.vars canonical.aBase) F.e 1 n i j hi hj
      simpa only [Nat.one_mul] using hh.trans (by simpa only [Nat.one_mul] using ha)
  have vec_bounds (i j : Nat) (hi : i<n) (hj : j<3*n) :
      σ.vars canonical.bBase+F.e*(i*(3*n)+j)+F.e≤σ.vars canonical.outBase :=
    (scaled_entry_bound _ _ _ _ _ _ hi hj).trans hb
  have out_bounds (i : Nat) (hi : i<3*n) :
      σ.vars canonical.outBase+F.e*i+F.e≤σ.vars workBase := by
    have hh:=Nat.mul_le_mul_left F.e (show i+1≤3*n by omega)
    nlinarith
  simp only [canonical,workBase,rows,count,columns] at hmem hm ha hb ho hw hdeg hrows hinner hcols hex work_bounds mat_bounds vec_bounds out_bounds
  refine ⟨valid_initialized F h,?_,?_,?_,?_,?_⟩
  · simp [initialized,outputIndex]
  · simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using hnn
  · intro t ht
    have ht' : t<3*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := by nlinarith
    have h3pos : 0<3*n := by omega
    have hdiv : t/(3*n)<1 := by simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul h3pos).mpr (show t<1*(3*n) by simpa using ht')
    have hmod : t%(3*n)<3*n := Nat.mod_lt _ h3pos
    have hmt : σ.vars "P18.aBase"+F.e*((t/(3*n))*n)<B := by
      have ht0:=mat_bounds (t/(3*n)) 0 hdiv hnpos
      simp only [Nat.add_zero] at ht0
      omega
    have hbt : σ.vars "P18.bBase"+F.e*(t%(3*n))<B := by
      have hh:=vec_bounds 0 (t%(3*n)) hnpos hmod
      nlinarith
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
        have hmi:=mat_bounds (t/(3*n)) i hdiv hi'
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i (t%(3*n)) hi' hmod
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=mat_bounds (t/(3*n)) i hdiv hi'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=vec_bounds i (t%(3*n)) hi' hmod
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · have hot:=out_bounds t ht'; (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · intro x hx
      have hot:=out_bounds t ht'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t<3*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := by nlinarith
    have h3pos : 0<3*n := by omega
    have hdiv : t/(3*n)<1 := by simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul h3pos).mpr (show t<1*(3*n) by simpa using ht')
    have hmod : t%(3*n)<3*n := Nat.mod_lt _ h3pos
    have hk' : k<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds (t/(3*n)) k hdiv hk'
    have hvi:=vec_bounds k (t%(3*n)) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t<3*n := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hnpos : 0<n := by nlinarith
    have h3pos : 0<3*n := by omega
    have hdiv : t/(3*n)<1 := by simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul h3pos).mpr (show t<1*(3*n) by simpa using ht')
    have hmod : t%(3*n)<3*n := Nat.mod_lt _ h3pos
    have hk' : k<n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=mat_bounds (t/(3*n)) k hdiv hk'
    have hvi:=vec_bounds k (t%(3*n)) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl
    all_goals constructor
    all_goals first
    | (intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega)))
    | (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))

/-- Actual row-by-Toeplitz matrix multiplication from explicit ordered numeric regions,
with exact preservation of every earlier coefficient cell. -/
theorem packed_mul_run {B n : Nat} {σ : Env} (h : Packed F B n σ) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (cost F.e 1 n (3*n)) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) 1 (3*n)=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) 1 n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n (3*n) ∧
      (∀j<(σ.arrs canonical.mem).length,j<σ.vars canonical.outBase →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) := by
  have he:=F.degree_pos
  have hm:=h.valid.memory_word
  have ha:=h.matrix_before
  have hb:=h.vector_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hA : σ.vars canonical.aBase<B := by omega
  have hB : σ.vars canonical.bBase<B := by omega
  have hO : σ.vars canonical.outBase<B := by nlinarith
  have hW : σ.vars workBase+2*F.e<B := by nlinarith
  have hrows : σ.vars rows<B := by rw [h.rows_eq]; have := h.valid.arithmetic_word; have := F.prime.two_le; nlinarith
  have hcols : σ.vars columns<B := by rw [h.cols_eq]; exact h.square_word
  have htotal : σ.vars rows*σ.vars columns<B := by simpa [h.rows_eq,h.cols_eq] using h.square_word
  have hi:=packed_loopInput F h
  obtain ⟨τ,hr,hτ,_,_,_,hv⟩:=Problem18IMPMatrixProduct20261001.routine_run F
    h.valid.degree hA hB hO hW hrows hcols htotal hi
  refine ⟨τ,?_,hτ,?_,?_,(run_frame hr).1⟩
  · simpa [h.rows_eq,h.inner_eq,h.cols_eq] using hr
  · rw [h.rows_eq,h.inner_eq,h.cols_eq] at hv
    exact hv
  · intro j hj hjout
    exact Problem18IMPMatrixProductFrame20261001.routine_memory_frame F
      h.valid.degree hA hB hO hW hrows hcols htotal hi hr j hj (Or.inl hjout)
      (Or.inl (by omega))

/-- The actual product also returns the Gaussian slot invariant. No raw-cell
frame for the Gaussian code is required; whole-memory validity is supplied by
the audited one-store reset before this call. -/
theorem packed_mul_slots_run [Fintype K] {B Sn n : Nat} {WS : String} {σ : Env}
    (h : Packed F B n σ) (hS : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B σ)
    (hWS : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (cost F.e 1 n (3*n)) ∧
      Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) 1 (3*n)=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) 1 n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n (3*n) ∧
      (∀s<Sn,σ.vars WS+(s+1)*F.e≤σ.vars canonical.outBase →
        Problem18ClaudeIMPSlots20261001.val F canonical WS τ s=
          Problem18ClaudeIMPSlots20261001.val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) := by
  obtain ⟨τ,hr,hv,hprod,hmem,hregs⟩:=packed_mul_run F h
  have hlen:=(run_frame hr).2.2.1
  have hws:=hregs WS hWS
  have hmod:=hregs canonical.modBase (by decide)
  have hex:=hregs canonical.exp (by decide)
  have hb : Problem18ClaudeIMPSlots20261001.Base F canonical B τ := by
    refine ⟨hS.base.names,hv.degree,hv.prime,hv.arithmetic_word,hv.inverse_word,hv.memory_word,
      hv.scratch_word,?_,?_,?_,?_,hS.base.priv⟩
    · rw [hlen]; exact hS.base.scratch_fit
    · rw [hmod,hlen]; exact hS.base.modulus_fit
    · exact hv.modulus_value
    · rw [hex]; exact hS.base.exp_word
  have hs : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ := by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hv hb hS.ws_reg
    · rw [hws,hlen]; exact hS.fit
    · rw [hmod,hws]; exact hS.modulus_apart
    · exact hS.slots_word
  refine ⟨τ,hr,hs,hprod,?_,hregs⟩
  intro s hs' hbefore
  unfold Problem18ClaudeIMPSlots20261001.val
  congr 1
  funext i
  change (τ.arrs canonical.mem).getD (τ.vars WS+s*F.e+i.val) 0=
    (σ.arrs canonical.mem).getD (σ.vars WS+s*F.e+i.val) 0
  rw [hws]
  apply hmem
  · have hi:=i.isLt
    have hf:=hS.fit
    have hh:=Nat.mul_le_mul_right F.e (show s+1≤Sn by omega)
    nlinarith
  · have hi:=i.isLt; nlinarith

end Mathproof.Problem18IMPPolynomialProductLayout20261002
end

-- Module 980/1686: Mathproof.Meta.Problem18IMPPolynomialSlotProduct20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialSlotProduct20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixDot20261001 Problem18IMPPolynomialProductLayout20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def slotMatrix (WS : String) (σ : Env) (s r c : ℕ) : Matrix (Fin r) (Fin c) K :=
  fun i j=>val F canonical WS σ (s+i.val*c+j.val)

def program : Com := .seq Problem18IMPSlotsMemory20261001.program
  Problem18IMPMatrixProductLoop20261001.routine

theorem matrix_eq_slots (WS : String) (σ : Env) (base s r c : ℕ)
    (hbase : base=σ.vars WS+s*F.e) :
    Problem18IMPMatrixMemory20261001.matrix F σ base r c=slotMatrix F WS σ s r c := by
  ext i j
  change decode F (slice F σ canonical (base+F.e*(i.val*c+j.val)))=
    decode F (slice F σ canonical (σ.vars WS+(s+i.val*c+j.val)*F.e))
  have he : base+F.e*(i.val*c+j.val)=σ.vars WS+(s+i.val*c+j.val)*F.e := by rw [hbase]; ring
  rw [he]

theorem slotMatrix_eq_of_values (WS : String) {Sn : ℕ} {σ τ : Env} (s r c : ℕ)
    (hfit : s+r*c ≤ Sn) (hval : ∀i<Sn,val F canonical WS τ i=val F canonical WS σ i) :
    slotMatrix F WS τ s r c=slotMatrix F WS σ s r c := by
  ext i j
  apply hval
  have hh:=Problem18IMPMatrixMemory20261001.index_lt i j
  omega

/-- Actual reset and row-by-Toeplitz multiplication on aligned finite-field slots,
returning the same slot ABI needed by the next Gaussian compression call. -/
theorem product_run {B Sn n a b o w : ℕ} {WS : String} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hr : σ.vars rows=1) (hc : σ.vars count=n) (hn : σ.vars columns=3*n)
    (ha : σ.vars canonical.aBase=σ.vars WS+a*F.e)
    (hb : σ.vars canonical.bBase=σ.vars WS+b*F.e)
    (ho : σ.vars canonical.outBase=σ.vars WS+o*F.e)
    (hw : σ.vars workBase=σ.vars WS+w*F.e)
    (hab : a+n ≤ b) (hbo : b+n*(3*n) ≤ o) (how : o+3*n ≤ w) (hfit : w+3 ≤ Sn)
    (hWS : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B program σ τ (3+cost F.e 1 n (3*n)) ∧ Slots F canonical WS Sn B τ ∧
      slotMatrix F WS τ o 1 (3*n)=slotMatrix F WS σ a 1 n*slotMatrix F WS σ b n (3*n) ∧
      (∀s<Sn,s+1 ≤ o → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hreset,hvalid,hξ,hvalues,hvars,hin,hout⟩ :=
    Problem18IMPSlotsMemory20261001.reset_run F hS hmod hws hlen
  have he:=F.degree_pos
  have hnn : 3*n < B := by have hh:=hS.slots_word; omega
  have hnB : n < B := by omega
  have hlength:=(run_frame hreset).2.2.1 canonical.mem
  have hp : Packed F B n ξ := by
    refine ⟨hvalid,?_,?_,?_,hnB,hnn,?_,?_,?_,?_,?_,?_⟩
    · rw [hvars]; exact hr
    · rw [hvars]; exact hc
    · rw [hvars]; exact hn
    · rw [hvars]; exact hS.base.exp_word
    · rw [hvars,hvars,hmod,ha,hws]; omega
    · rw [hvars,hvars,ha,hb]
      nlinarith [Nat.mul_le_mul_right F.e hab]
    · rw [hvars,hvars,hb,ho]
      nlinarith [Nat.mul_le_mul_right F.e hbo]
    · rw [hvars,hvars,ho,hw]
      nlinarith [Nat.mul_le_mul_right F.e how]
    · rw [hvars,hw,hlength,hlen,hws]
      nlinarith [Nat.mul_le_mul_right F.e hfit]
  obtain ⟨τ,hmul,hτ,hproduct,hprefix,hregs⟩:=packed_mul_slots_run F hp hξ hWS
  have hwsτ : τ.vars WS=σ.vars WS := (hregs WS hWS).trans (hvars WS)
  have hfull : Run B program σ τ (3+cost F.e 1 n (3*n)) := hreset.seq hmul
  refine ⟨τ,hfull,hτ,?_,?_,?_,?_,?_⟩
  · rw [matrix_eq_slots F WS τ _ o 1 (3*n) (by rw [hwsτ,hvars]; exact ho),
      matrix_eq_slots F WS ξ _ a 1 n (by rw [hvars,hvars]; exact ha),
      matrix_eq_slots F WS ξ _ b n (3*n) (by rw [hvars,hvars]; exact hb)] at hproduct
    rw [slotMatrix_eq_of_values F WS a 1 n (by omega) hvalues,
      slotMatrix_eq_of_values F WS b n (3*n) (by omega) hvalues] at hproduct
    exact hproduct
  · intro s hs hsout
    rw [hprefix s hs (by rw [hvars,hvars,ho]; nlinarith [Nat.mul_le_mul_right F.e hsout])]
    exact hvalues s hs
  · intro x hx
    exact (hregs x hx).trans (hvars x)
  · exact (run_frame hfull).2.2.2.1 (by repeat' constructor)
  · exact (run_frame hfull).2.2.2.2 (by repeat' constructor)

end
end Mathproof.Problem18IMPPolynomialSlotProduct20261002
end

-- Module 981/1686: Mathproof.Meta.Problem18PolynomialToeplitzProduct20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PolynomialToeplitzProduct20261002
open Polynomial Matrix
open Problem18PolynomialExactQuotient20261002
variable {K : Type} [Field K] [DecidableEq K]

/-- Literal augmented Toeplitz row model used by the existing loader. -/
noncomputable def augmentedRows (N : Nat) (Q : K[X]) : Matrix (Fin N) (Fin (3*N)) K :=
  fun j i => if hi : i.val<2*N then generators N Q j ⟨i.val,hi⟩
    else if i.val-2*N=j.val then 1 else 0

/-- One actual matrix product produces every coefficient of P*Q in its first
2N output entries. The remaining identity suffix is irrelevant to the product. -/
theorem row_product_coeff {N : Nat} (P Q : K[X]) (hP : P.degree<N) (i : Fin (2*N)) :
    ((Matrix.of (fun (_ : Fin 1) (j : Fin N) => P.coeff j)) * augmentedRows N Q)
      0 ⟨i.val,by omega⟩ = (P*Q).coeff i := by
  have hs := synthesis_product Q (fun j : Fin N => P.coeff j)
  rw [polyOf_coefficients P hP] at hs
  have hi := congrFun hs i
  simpa only [Matrix.mul_apply,Matrix.of_apply,augmentedRows,dif_pos i.isLt,target,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm Q P] using hi

end Mathproof.Problem18PolynomialToeplitzProduct20261002
end

-- Module 982/1686: Mathproof.Meta.Problem18IMPPolynomialProductBank20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialProductBank20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPToeplitzBank20261002
open Problem18IMPPolynomialSlotProduct20261002 Problem18PolynomialToeplitzProduct20261002
open Problem18IMPPolynomialExactQuotient20261002

noncomputable section
def anchorPresentation_m0981 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def program (q : RNames) : Com := toeplitzCom (fieldMacros anchorPresentation_m0981) q tw

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
theorem program_eq (q : RNames) : program q=toeplitzCom (fieldMacros F) q tw := rfl

/-- The real loader materializes the two matrices whose product is P*Q.
Neither the coefficient rows nor their execution are assumed supplied. -/
theorem bank_run (q : RNames) (hq : q.Valid canonical) (hw : tw.Valid canonical q)
    {B Sn N ps qs : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars tw.Nr=N) (hps : σ.vars tw.pS=ps) (hqs : σ.vars tw.qS=qs)
    (hpL : rowStart (2*N+N) N ≤ ps) (hpfit : ps+N ≤ Sn)
    (hqL : rowStart (2*N+N) N ≤ qs) (hqfit : qs+N ≤ Sn)
    (P Q : K[X]) (hP : P.degree<N) (hQ : Q.degree<N)
    (hp : ∀i : Fin N,val F canonical q.WS σ (ps+(N-1-i.val))=P.coeff i)
    (hqv : ∀i : Fin N,val F canonical q.WS σ (qs+(N-1-i.val))=Q.coeff i) :
    ∃τ,Run B (program q) σ τ (toeplitzCost (fieldMacros F) tw N) ∧
      Slots F canonical q.WS Sn B τ ∧
      slotMatrix F q.WS τ 5 1 N=(fun (_ : Fin 1) (j : Fin N) => P.coeff j) ∧
      slotMatrix F q.WS τ (5+3*N) N (3*N)=augmentedRows N Q ∧
      (∀t<Sn,rowStart (2*N+N) N ≤ t → val F canonical q.WS τ t=val F canonical q.WS σ t) ∧
      τ.vars tw.Nr=N ∧ τ.vars tw.pS=ps ∧ τ.vars tw.qS=qs ∧
      (∀x,x∉regNames canonical → x∉q.list → x∉tw.work → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,_,htarget,_,hgen,hid,hmem,_,_,_,hn,hps',hqs',hvars,_,hin,hout⟩ :=
    toeplitz_run (fieldMacros F) q hq tw hw hS hN hps hqs hpL hpfit hqL hqfit
      (fun i : Fin N => P.coeff i) (fun i : Fin N => Q.coeff i) hp hqv
  refine ⟨τ,?_,hs,?_,?_,hmem,hn,hps',hqs',?_,hin,hout⟩
  · simpa only [program_eq F] using hr
  · ext i j
    have hi : i.val=0 := by omega
    change val F canonical q.WS τ (5+i.val*N+j.val)=P.coeff j
    rw [hi,Nat.zero_mul,Nat.add_zero]
    simpa only [toepTarget,dif_pos j.isLt] using htarget ⟨j.val,by omega⟩
  · ext j i
    change val F canonical q.WS τ (5+3*N+j.val*(3*N)+i.val)=_
    unfold augmentedRows
    have he : 5+3*N+j.val*(3*N)=rowStart (2*N+N) j.val := by unfold rowStart;ring
    rw [he]
    by_cases hi : i.val<2*N
    · rw [dif_pos hi]
      simpa only [toepGen_coeff Q hQ] using hgen j ⟨i.val,hi⟩
    · rw [dif_neg hi]
      have hu : i.val-2*N<N := by omega
      have ha : rowStart (2*N+N) j.val+i.val=rowStart (2*N+N) j.val+2*N+(i.val-2*N) := by omega
      rw [ha,hid j ⟨i.val-2*N,hu⟩]
      simp only [Fin.ext_iff]
  · intro x hx hql hwl
    apply hvars x hx _ _ _ _ hwl
    all_goals simp only [RNames.list,List.mem_cons,List.not_mem_nil,or_false] at *;tauto

end
end Mathproof.Problem18IMPPolynomialProductBank20261002
end

-- Module 983/1686: Mathproof.Meta.Problem18IMPPolynomialProductCall20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPPolynomialProductCall20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixDot20261001 Problem18IMPPolynomialSlotProduct20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def WS : String := "P18.poly.WS"
def sizeReg : String := "P18.poly.size"
def leftReg : String := "P18.poly.left"
def rightReg : String := "P18.poly.right"
def outputReg : String := "P18.poly.product"
def scratchReg : String := "P18.poly.scratch"

def setup : Com := .seq (.assign rows (.lit 1))
  (.seq (.assign count (.var sizeReg))
    (.seq (.assign columns (.bin .mul (.lit 3) (.var sizeReg)))
      (.seq (.assign canonical.aBase (addr canonical WS (.var leftReg)))
        (.seq (.assign canonical.bBase (addr canonical WS (.var rightReg)))
          (.seq (.assign canonical.outBase (addr canonical WS (.var outputReg)))
            (.seq (.assign workBase (addr canonical WS (.var scratchReg))) .skip))))))

def program : Com := .seq setup Problem18IMPPolynomialSlotProduct20261002.program

def configured (σ : Env) : Env :=
  ((((((σ.setVar rows 1).setVar count (σ.vars sizeReg)).setVar columns
    (3*σ.vars sizeReg)).setVar canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e)).setVar
      canonical.bBase (σ.vars WS+σ.vars rightReg*σ.vars canonical.e)).setVar canonical.outBase
        (σ.vars WS+σ.vars outputReg*σ.vars canonical.e)).setVar workBase
          (σ.vars WS+σ.vars scratchReg*σ.vars canonical.e)

private theorem slots_setVar_m0982 {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) {x : String}
    (he : canonical.e≠x) (hp : canonical.p≠x) (hm : canonical.modBase≠x)
    (hx : canonical.exp≠x) (hw : WS≠x) (v : ℕ) :
    Slots F canonical WS Sn B (σ.setVar x v) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,hws,hfit,hmod,hcan,hsw⟩:=hS
  refine ⟨⟨h1,?_,?_,h4,h5,h6,h7,h8,?_,?_,?_,h12⟩,hws,?_,?_,?_,hsw⟩ <;>
    simp only [vars_setVar,arrs_setVar,if_neg he,if_neg hp,if_neg hm,if_neg hx,if_neg hw] <;>
    first | assumption | (intro i; exact h10 i) | (intro s hs; exact hcan s hs)

theorem configured_slots {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) : Slots F canonical WS Sn B (configured σ) := by
  unfold configured
  repeat' apply slots_setVar_m0982 F
  all_goals first | exact hS | decide

theorem configured_val (σ : Env) (s : ℕ) :
    val F canonical WS (configured σ) s=val F canonical WS σ s := by
  have hw : (configured σ).vars WS=σ.vars WS := by
    simp [configured,WS,canonical,rows,count,columns,workBase]
  change decode F (slice F (configured σ) canonical ((configured σ).vars WS+s*F.e))=
    decode F (slice F σ canonical (σ.vars WS+s*F.e))
  rw [hw]
  rfl

theorem configured_matrix (σ : Env) (s r c : ℕ) :
    slotMatrix F WS (configured σ) s r c=slotMatrix F WS σ s r c := by
  ext i j
  exact configured_val F σ _

/-- Real address/dimension installation, independent of field values. -/
theorem setup_run {Sn B : ℕ} {σ : Env} (hS : Slots F canonical WS Sn B σ)
    (hn3 : 3*σ.vars sizeReg<B) (ha : σ.vars leftReg<Sn) (hb : σ.vars rightReg<Sn)
    (ho : σ.vars outputReg<Sn) (hw : σ.vars scratchReg<Sn) :
    Run B setup σ (configured σ) 33 := by
  have hn : σ.vars sizeReg<B := by omega
  have hthree : 3<B := by have := hS.base.arithmetic_word;have := F.prime.two_le;nlinarith
  have ha' := evalB_addr F canonical hS (evalB_var (lt_trans ha hS.slots_word)) ha
  have hb' := evalB_addr F canonical hS (evalB_var (lt_trans hb hS.slots_word)) hb
  have ho' := evalB_addr F canonical hS (evalB_var (lt_trans ho hS.slots_word)) ho
  have hw' := evalB_addr F canonical hS (evalB_var (lt_trans hw hS.slots_word)) hw
  have he:=hS.base.degree
  change σ.vars "P18.e"=F.e at he
  have en := evalB_var hn
  have h1 := Run.assign (x:=rows) (evalB_lit (σ:=σ) (B:=B) (by omega : 1<B))
  have h2 : Run B (.assign count (.var sizeReg)) (σ.setVar rows 1)
      ((σ.setVar rows 1).setVar count (σ.vars sizeReg)) 2 :=
    Run.assign (by simpa [Expr.evalB,sizeReg,rows] using en)
  have h3 : Run B (.assign columns (.bin .mul (.lit 3) (.var sizeReg)))
      ((σ.setVar rows 1).setVar count (σ.vars sizeReg))
      (((σ.setVar rows 1).setVar count (σ.vars sizeReg)).setVar columns (3*σ.vars sizeReg)) 4 :=
    Run.assign (by
      have en3 := evalB_bin (op:=Bop.mul) (evalB_lit (σ:=σ) hthree) en (by change 3*σ.vars sizeReg<B;exact hn3)
      simpa [Expr.evalB,sizeReg,rows,count,Bop.apply] using en3)
  have ea : (addr canonical WS (.var leftReg)).evalB B
      (((σ.setVar rows 1).setVar count (σ.vars sizeReg)).setVar columns (3*σ.vars sizeReg))=
      some (σ.vars WS+σ.vars leftReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,leftReg,rows,count,columns,canonical,he] using ha'
  have h4:=Run.assign (x:=canonical.aBase) ea
  have eb : (addr canonical WS (.var rightReg)).evalB B
      ((((σ.setVar rows 1).setVar count (σ.vars sizeReg)).setVar columns (3*σ.vars sizeReg)).setVar
        canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e))=
      some (σ.vars WS+σ.vars rightReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,rightReg,rows,count,columns,canonical,he] using hb'
  have h5:=Run.assign (x:=canonical.bBase) eb
  have eo : (addr canonical WS (.var outputReg)).evalB B
      (((((σ.setVar rows 1).setVar count (σ.vars sizeReg)).setVar columns (3*σ.vars sizeReg)).setVar
        canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e)).setVar canonical.bBase
          (σ.vars WS+σ.vars rightReg*σ.vars canonical.e))=
      some (σ.vars WS+σ.vars outputReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,outputReg,rows,count,columns,canonical,he] using ho'
  have h6:=Run.assign (x:=canonical.outBase) eo
  have ew : (addr canonical WS (.var scratchReg)).evalB B
      ((((((σ.setVar rows 1).setVar count (σ.vars sizeReg)).setVar columns (3*σ.vars sizeReg)).setVar
        canonical.aBase (σ.vars WS+σ.vars leftReg*σ.vars canonical.e)).setVar canonical.bBase
          (σ.vars WS+σ.vars rightReg*σ.vars canonical.e)).setVar canonical.outBase
            (σ.vars WS+σ.vars outputReg*σ.vars canonical.e))=
      some (σ.vars WS+σ.vars scratchReg*σ.vars canonical.e) := by
    simpa [Expr.evalB,addr,WS,scratchReg,rows,count,columns,canonical,he] using hw'
  have h7:=Run.assign (x:=workBase) ew
  have hall:=h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq Run.skip))))))
  exact hall.mono (by simp [Expr.size,addr])

/-- Literal uniform1×N byN×3N multiplication call with all argument registers
installed by the program. The output is a decoded matrix product and every
slot below it survives for the next compression or generator iteration. -/
theorem product_call_run {B Sn : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hab : σ.vars leftReg+σ.vars sizeReg≤σ.vars rightReg)
    (hbo : σ.vars rightReg+σ.vars sizeReg*(3*σ.vars sizeReg)≤σ.vars outputReg)
    (how : σ.vars outputReg+3*σ.vars sizeReg≤σ.vars scratchReg)
    (hfit : σ.vars scratchReg+3≤Sn) :
    ∃τ,Run B program σ τ (36+cost F.e 1 (σ.vars sizeReg) (3*σ.vars sizeReg)) ∧
      Slots F canonical WS Sn B τ ∧
      slotMatrix F WS τ (σ.vars outputReg) 1 (3*σ.vars sizeReg)=
        slotMatrix F WS σ (σ.vars leftReg) 1 (σ.vars sizeReg)*
          slotMatrix F WS σ (σ.vars rightReg) (σ.vars sizeReg) (3*σ.vars sizeReg) ∧
      (∀s<Sn,s+1≤σ.vars outputReg → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hn : 3*σ.vars sizeReg<B := by
    have hh:=hS.slots_word
    omega
  have hs:=configured_slots F hS
  have hc:=setup_run F hS hn (by omega) (by omega) (by omega) (by omega)
  have he:=hS.base.degree
  change σ.vars "P18.e"=F.e at he
  obtain ⟨τ,hr,hτ,hprod,hprefix,hregs,hin,hout⟩:=
    Problem18IMPPolynomialSlotProduct20261002.product_run F hs
      (by simpa [configured,canonical,rows,count,columns,workBase] using hmod)
      (by simpa [configured,WS,canonical,rows,count,columns,workBase] using hws) hlen
      (by simp [configured,canonical,rows,count,columns,workBase])
      (by simp [configured,canonical,rows,count,columns,workBase])
      (by simp [configured,canonical,rows,count,columns,workBase])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he])
      (by simp [configured,WS,canonical,rows,count,columns,workBase,he]) hab hbo how hfit (by decide)
  have hall:=hc.seq hr
  refine ⟨τ,hall.mono (by omega),hτ,?_,?_,(run_frame hall).1,
    (run_frame hall).2.2.2.1 (by repeat' constructor),(run_frame hall).2.2.2.2 (by repeat' constructor)⟩
  · simpa only [configured_matrix F] using hprod
  · intro s hs ho
    exact (hprefix s hs ho).trans (configured_val F σ s)

end
end Mathproof.Problem18IMPPolynomialProductCall20261002
end

-- Module 984/1686: Mathproof.Meta.Problem18IMPPolynomialMultiplyAscending20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialMultiplyAscending20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPToeplitzBank20261002
open Problem18IMPPolynomialSlotProduct20261002 Problem18IMPPolynomialProductCall20261002
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18PolynomialToeplitzProduct20261002

noncomputable section

def q : RNames := ⟨WS,"P18.poly.bank.N","P18.poly.bank.c","P18.poly.bank.n",
  "P18.poly.bank.u","P18.poly.bank.w","P18.poly.bank.j","P18.poly.bank.i",
  "P18.poly.bank.pv","P18.poly.bank.f"⟩

def install : Com := .seq (.assign leftReg (.lit 5))
  (.assign rightReg (.bin .add (.lit 5) (.bin .mul (.lit 3) (.var sizeReg))))

def configured (σ : Env) : Env :=
  (σ.setVar leftReg 5).setVar rightReg (5+3*σ.vars sizeReg)

def program : Com := .seq (Problem18IMPPolynomialProductBank20261002.program q)
  (.seq install Problem18IMPPolynomialProductCall20261002.program)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def budget (N : Nat) : Nat := toeplitzCost (fieldMacros F) tw N+8+
  (36+Problem18IMPMatrixProductLoop20261001.cost F.e 1 N (3*N))

theorem names_valid : q.Valid canonical := by constructor <;> decide
theorem work_valid : tw.Valid canonical q := by constructor <;> decide

theorem configured_slots {Sn B : Nat} {σ : Env}
    (hs : Slots F canonical WS Sn B σ) : Slots F canonical WS Sn B (configured σ) := by
  exact Slots.setVar F canonical (Slots.setVar F canonical hs (by decide) (by decide) 5)
    (by decide) (by decide) _

theorem configured_val (σ : Env) (s : Nat) :
    val F canonical WS (configured σ) s=val F canonical WS σ s := rfl

theorem install_run {Sn B : Nat} {σ : Env} (hs : Slots F canonical WS Sn B σ)
    (hb : 5+3*σ.vars sizeReg< Sn) : Run B install σ (configured σ) 8 := by
  have hsB:=hs.slots_word
  have en:=evalB_var (B:=B) (σ:=σ) (x:=sizeReg) (by omega : σ.vars sizeReg< B)
  have ep:=evalB_bin (op:=Bop.mul) (evalB_lit (σ:=σ) (by omega : 3< B)) en
    (by change 3*σ.vars sizeReg< B;omega)
  have ea:=evalB_bin (op:=Bop.add) (evalB_lit (σ:=σ) (by omega : 5< B)) ep
    (by change 5+3*σ.vars sizeReg< B;omega)
  have h1:=Run.assign (x:=leftReg) (evalB_lit (σ:=σ) (by omega : 5< B))
  have h2 : Run B (.assign rightReg (.bin .add (.lit 5) (.bin .mul (.lit 3) (.var sizeReg))))
      (σ.setVar leftReg 5) (configured σ) 6 :=
    Run.assign (by simpa [Expr.evalB,configured,sizeReg,leftReg,Bop.apply] using ea)
  exact h1.seq h2

/-- A fixed program builds the real Toeplitz bank from descending P,Q and
returns every coefficient of their product. No matrix or execution is supplied. -/
theorem program_run {B Sn N ps qs os wk : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hN : σ.vars tw.Nr=N) (hsize : σ.vars sizeReg=N)
    (hps : σ.vars tw.pS=ps) (hqs : σ.vars tw.qS=qs)
    (hos : σ.vars outputReg=os) (hwk : σ.vars scratchReg=wk)
    (hpL : rowStart (2*N+N) N ≤ ps) (hqL : rowStart (2*N+N) N ≤ qs)
    (hpf : ps+N ≤ os) (hqf : qs+N ≤ os)
    (hbank : rowStart (2*N+N) N ≤ os)
    (hout : os+3*N ≤ wk) (hfit : wk+3 ≤ Sn)
    (P Q : K[X]) (hP : P.degree< N) (hQ : Q.degree< N)
    (hp : ∀i : Fin N,val F canonical WS σ (ps+(N-1-i.val))=P.coeff i)
    (hqv : ∀i : Fin N,val F canonical WS σ (qs+(N-1-i.val))=Q.coeff i) :
    ∃τ,Run B program σ τ (budget F N) ∧ Slots F canonical WS Sn B τ ∧
      (∀i : Fin (2*N),val F canonical WS τ (os+i.val)=(P*Q).coeff i) ∧
      (∀s< Sn,rowStart (2*N+N) N ≤ s → s < os →
        val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hb,hs,hrow,hmat,hframe,hn,hp',hq',hvars,hin,hout'⟩ :=
    Problem18IMPPolynomialProductBank20261002.bank_run F q names_valid work_valid
      hS hN hps hqs hpL (by omega) hqL (by omega) P Q hP hQ hp hqv
  have hv : ∀x∈[sizeReg,outputReg,scratchReg],ξ.vars x=σ.vars x := by
    intro x hx
    apply hvars x
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide
  have hsz : ξ.vars sizeReg=N := (hv _ (by simp)).trans hsize
  have hos' : ξ.vars outputReg=os := (hv _ (by simp)).trans hos
  have hwk' : ξ.vars scratchReg=wk := (hv _ (by simp)).trans hwk
  have hm : ξ.vars canonical.modBase=0 := by
    rw [(run_frame hb).1 canonical.modBase (by decide)];exact hmod
  have hws' : ξ.vars WS=F.e+1 := by
    rw [(run_frame hb).1 WS (by decide)];exact hws
  have hl : (ξ.arrs canonical.mem).length=F.e+1+Sn*F.e :=
    ((run_frame hb).2.2.1 _).trans hlen
  have hnfit : 5+3*N< Sn := by unfold rowStart at hbank;nlinarith
  have hi:=install_run F hs (by rw [hsz];exact hnfit)
  have csN : (configured ξ).vars sizeReg=N := by change ξ.vars sizeReg=N;exact hsz
  have csL : (configured ξ).vars leftReg=5 := rfl
  have csR : (configured ξ).vars rightReg=5+3*N := by
    change 5+3*ξ.vars sizeReg=5+3*N;rw [hsz]
  have csO : (configured ξ).vars outputReg=os := by change ξ.vars outputReg=os;exact hos'
  have csW : (configured ξ).vars scratchReg=wk := by change ξ.vars scratchReg=wk;exact hwk'
  obtain ⟨τ,hr,ht,hproduct,hprefix,_,_,_⟩ :=
    Problem18IMPPolynomialProductCall20261002.product_call_run F (configured_slots F hs)
      (by change ξ.vars canonical.modBase=0;exact hm)
      (by change ξ.vars WS=F.e+1;exact hws') hl
      (by rw [csL,csN,csR];omega)
      (by rw [csR,csN,csO];convert hbank using 1 <;> unfold rowStart <;> congr 1 <;> ring)
      (by rw [csO,csN,csW];exact hout)
      (by rw [csW];exact hfit)
  have hall:=hb.seq (hi.seq hr)
  refine ⟨τ,?_,ht,?_,?_,(run_frame hall).1,
    (run_frame hall).2.2.2.1 (by repeat' constructor),
    (run_frame hall).2.2.2.2 (by repeat' constructor)⟩
  · simpa only [csN,budget,program,Nat.add_assoc] using hall
  · have he : slotMatrix F WS τ os 1 (3*N)=
        (Matrix.of (fun (_ : Fin 1) (j : Fin N)=>P.coeff j))*augmentedRows N Q := by
      have hh : slotMatrix F WS τ os 1 (3*N)=
          slotMatrix F WS (configured ξ) 5 1 N *
          slotMatrix F WS (configured ξ) (5+3*N) N (3*N) := by
        rw [csN] at hproduct
        simpa only [csO,csL,csR] using hproduct
      have hrow' : slotMatrix F WS (configured ξ) 5 1 N=slotMatrix F WS ξ 5 1 N := by
        ext i j;exact configured_val F ξ _
      have hmat' : slotMatrix F WS (configured ξ) (5+3*N) N (3*N)=
          slotMatrix F WS ξ (5+3*N) N (3*N) := by
        ext i j;exact configured_val F ξ _
      change slotMatrix F WS ξ 5 1 N=_ at hrow
      change slotMatrix F WS ξ (5+3*N) N (3*N)=_ at hmat
      rw [hrow',hmat',hrow,hmat] at hh
      exact hh
    intro i
    have hh:=congrFun (congrFun he 0) ⟨i.val,by omega⟩
    simpa only [slotMatrix,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using hh.trans (row_product_coeff P Q hP i)
  · intro s hs' hb' ho'
    have hh:=hprefix s hs' (by rw [csO];omega)
    exact hh.trans ((configured_val F ξ s).trans (hframe s hs' hb'))

end
end Mathproof.Problem18IMPPolynomialMultiplyAscending20261002
end

