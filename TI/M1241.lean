/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1051
public import TI.M1170

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1295/1686: Mathproof.Meta.Problem18P34Assembly20261003Dispatch
section
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Assembly20261003Dispatch
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18TensorSorting20261001 Problem18AllFormatRoot20260930
open Problem18CFirstChildAssembly20261002

def leBranch (x y : String) (yes no : Com) : Com :=
  .ite (.lt (.var y) (.var x)) no yes

theorem le_run {B m n t : Nat} {σ τ : Env} (x y : String) (yes no : Com)
    (hx : σ.vars x=m) (hy : σ.vars y=n) (hm : m < B) (hn : n < B)
    (hr : Run B (if m≤n then yes else no) σ τ t) :
    Run B (leBranch x y yes no) σ τ (t+4) := by
  have he:(Cond.lt (.var y) (.var x)).evalB B σ=some (decide (n < m)) := by
    rw [evalB_condLt (evalB_var (hy ▸ hn)) (evalB_var (hx ▸ hm)),hy,hx]
  by_cases h:m≤n
  · have hnm:¬n < m:=by omega
    exact (Run.ite_false (c:=no) (by simpa [hnm] using he) (by simpa [h] using hr)).mono (by simp only [Cond.size,Expr.size];omega)
  · have hnm:n < m:=by omega
    exact (Run.ite_true (d:=yes) (by simpa [hnm] using he) (by simpa [h] using hr)).mono (by simp only [Cond.size,Expr.size];omega)

def route (f : Order → Com) : Com :=
  leBranch "a" "b"
    (leBranch "b" "c" (f .abc) (leBranch "a" "c" (f .acb) (f .cab)))
    (leBranch "a" "c" (f .bac) (leBranch "b" "c" (f .bca) (f .cba)))

theorem route_run {B a b c t : Nat} {σ τ : Env} (f : Order → Com)
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c)
    (haB : a < B) (hbB : b < B) (hcB : c < B)
    (hr : Run B (f (sortOrder a b c)) σ τ t) :
    Run B (route f) σ τ (t+12) := by
  have ab (v : Nat):=le_run (t:=v) (τ:=τ) "a" "b" (leBranch "b" "c" (f .abc) (leBranch "a" "c" (f .acb) (f .cab)))
    (leBranch "a" "c" (f .bac) (leBranch "b" "c" (f .bca) (f .cba))) ha hb haB hbB
  have bc (v : Nat):=le_run (t:=v) (τ:=τ) "b" "c" (f .abc) (leBranch "a" "c" (f .acb) (f .cab)) hb hc hbB hcB
  have ac (v : Nat):=le_run (t:=v) (τ:=τ) "a" "c" (f .acb) (f .cab) ha hc haB hcB
  have ac' (v : Nat):=le_run (t:=v) (τ:=τ) "a" "c" (f .bac) (leBranch "b" "c" (f .bca) (f .cba)) ha hc haB hcB
  have bc' (v : Nat):=le_run (t:=v) (τ:=τ) "b" "c" (f .bca) (f .cba) hb hc hbB hcB
  by_cases hab:a≤b
  · by_cases hbc:b≤ c
    · have r:=bc t (by simpa [sortOrder,hab,hbc] using hr)
      exact (ab (t+4) (by simpa [hab] using r)).mono (by omega)
    · have r:=ac t (by by_cases h:a≤ c <;> simpa [sortOrder,hab,hbc,h] using hr)
      have r':=bc (t+4) (by simpa [hbc] using r)
      exact (ab (t+8) (by simpa [hab] using r')).mono (by omega)
  · by_cases hac:a≤ c
    · have r:=ac' t (by simpa [sortOrder,hab,hac] using hr)
      exact (ab (t+4) (by simpa [hab] using r)).mono (by omega)
    · have r:=bc' t (by by_cases h:b≤ c <;> simpa [sortOrder,hab,hac,h] using hr)
      have r':=ac' (t+4) (by simpa [hac] using r)
      exact (ab (t+8) (by simpa [hab] using r')).mono (by omega)

def firstName : Order → String
  | .abc | .acb => "a"
  | .bac | .bca => "b"
  | .cab | .cba => "c"
def secondName : Order → String
  | .abc | .cba => "b"
  | .acb | .bca => "c"
  | .bac | .cab => "a"

theorem names {a b c : Nat} {σ : Env} (o : Order)
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c) :
    σ.vars (firstName o)=(shape o a b c).1 ∧
    σ.vars (secondName o)=(shape o a b c).2.1 := by
  cases o <;> simp_all [firstName,secondName,shape]

def profiles (cutoff : Nat) (f : Order → Nat → Nat → Com) (o : Order) : Com :=
  dispatch ((List.range cutoff).map fun a=>
    dispatch ((List.range cutoff).map (f o a)) 0 (.var (secondName o)))
    0 (.var (firstName o))

def program (cutoff : Nat) (f : Order → Nat → Nat → Com) : Com := route (profiles cutoff f)

theorem profiles_run {B a b t cutoff : Nat} {σ τ : Env}
    (f : Order → Nat → Nat → Com) (o : Order)
    (ha : σ.vars (firstName o)=a) (hb : σ.vars (secondName o)=b)
    (haC : a < cutoff) (hbC : b < cutoff) (hC : cutoff < B)
    (hr : Run B (f o a b) σ τ t) :
    Run B (profiles cutoff f o) σ τ (t+8*cutoff) := by
  have rb:=Problem18ConcreteStaticDispatch20261002.run B
    ((List.range cutoff).map (f o a)) 0 b (.var (secondName o)) (f o a b) σ τ t
    (by simpa [hb] using evalB_var (B:=B) (σ:=σ) (x:=secondName o) (hb ▸ hbC.trans hC))
    (by simpa using hC) (by simp [List.getElem?_range,hbC]) hr
  have ra:=Problem18ConcreteStaticDispatch20261002.run B
    ((List.range cutoff).map fun a=>dispatch ((List.range cutoff).map (f o a)) 0 (.var (secondName o)))
    0 a (.var (firstName o)) _ σ τ _
    (by simpa [ha] using evalB_var (B:=B) (σ:=σ) (x:=firstName o) (ha ▸ haC.trans hC))
    (by simpa using hC) (by simp [List.getElem?_range,haC]) rb
  exact ra.mono (by simp only [Expr.size,List.length_map,List.length_range];omega)

theorem run {B a b c t cutoff : Nat} {σ τ : Env}
    (f : Order → Nat → Nat → Com)
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c)
    (haB : a < B) (hbB : b < B) (hcB : c < B)
    (hmed : median a b c < cutoff) (hC : cutoff < B)
    (hr : Run B (f (sortOrder a b c) (shape (sortOrder a b c) a b c).1
      (shape (sortOrder a b c) a b c).2.1) σ τ t) :
    Run B (program cutoff f) σ τ (t+8*cutoff+12) := by
  have hs:=sorted_shape a b c
  have hmid:(shape (sortOrder a b c) a b c).2.1 < cutoff:=by rwa [sorted_middle_median]
  have hn:=names (sortOrder a b c) ha hb hc
  exact route_run (profiles cutoff f) ha hb hc haB hbB hcB
    (profiles_run f _ hn.1 hn.2 (hs.1.trans_lt hmid) hmid hC hr)

end Mathproof.Problem18P34Assembly20261003Dispatch
end

-- Module 1297/1686: Mathproof.Meta.Problem18P34Assembly20261003QueryBounds
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Mathproof.Problem18P34Assembly20261003QueryBounds
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18RAMUniformRootRuntime20261001 Problem18PresentationSize20260930
open Problem18P34Machine20261002Resources
open Lax51.BinaryWordEncoding Lax51Proofs.Encoding
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K)

theorem length : (queryWords F u q A T).length=8+F.e+2*(a*b*c*F.e) := by
  simp [queryWords,header,List.length_append,tensorCoordinates_length]
  ring

theorem bounds (hv : validSize K u q) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    let x:=bitSize (queryWords F u q A T)
    a ≤ x ∧ b ≤ x ∧ c ≤ x ∧ a*b*c ≤ x ∧ F.e ≤ x ∧
    q.size+1 ≤ x ∧ bits (K:=K) ≤ 2*x+1 ∧ 2*(a*b*c*F.e) ≤ x := by
  have hl:=length_le_bitSize (queryWords F u q A T)
  rw [length F u q A T] at hl
  have he:=F.degree_pos
  have ht:a*b*c ≤ a*b*c*F.e:=Nat.le_mul_of_pos_right _ he
  have ha':a ≤ a*b*c:=(Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hc)
  have hb':b ≤ a*b*c:=(Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hc)
  have hc':c ≤ a*b*c:=Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have hq:=bits_length_add_one_le_bitSize_of_mem
    (show q∈queryWords F u q A T by simp [queryWords,header])
  rw [Nat.size_eq_bits_len] at hq
  have hs:=validSize_size_le u q hv
  unfold bits
  omega

/-- Explicit polynomial word-width envelope for a polynomial slot capacity. -/
def wordPolynomial (W : Nat) (P : Polynomial Nat) : Polynomial Nat :=
  Polynomial.C W+P+17+(32*(P+1)+3)*(2*Polynomial.X+2)^2+4

def timePolynomial (C : Nat) (P : Polynomial Nat) : Polynomial Nat :=
  Polynomial.C C*(P+2012004)*(2*Polynomial.X+1)^5

theorem word_polynomial_bound (W S x t : Nat) (P : Polynomial Nat)
    (hS : S ≤ P.eval x) (ht : t ≤ 2*x+1) :
    exponent (32*(S+1)) (W+S+17) t  ≤  (wordPolynomial W P).eval x := by
  have ht1:t+1 ≤ 2*x+2:=by omega
  norm_num [wordPolynomial,exponent]
  gcongr

theorem time_polynomial_bound (C S x t : Nat) (P : Polynomial Nat)
    (hS : S ≤ P.eval x) (ht : t ≤ 2*x+1) :
    C*(S+2012004)*t^5  ≤  (timePolynomial C P).eval x := by
  norm_num [timePolynomial]
  gcongr

end Mathproof.Problem18P34Assembly20261003QueryBounds
end
end

-- Module 1301/1686: Mathproof.Meta.Problem18P34Input20261002Compression
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Eliminate the unbounded row count from all kernel-equation templates before
constructing them. The Gram matrix is retained from the original tensor; row
compression is used only for linear zero tests and rank. -/
set_option autoImplicit false
namespace Mathproof.Problem18P34Input20261002Compression
open scoped BigOperators
open Matrix Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
variable {K : Type*} [Field K] [DecidableEq K]

def rowFamily {c m : Nat} (A : Matrix (Fin c) (Fin m) K) : List (Vector K m) :=
  (List.finRange c).map fun i=>Vector.ofFn (A i)

def test {m k : Nat} (Z : Matrix (Fin m) (Fin k) K) (j : Fin k) : (Fin m→K)→ₗ[K]K where
  toFun v := (v ᵥ* Z) j
  map_add' v w := by simp [Matrix.vecMul,dotProduct,add_mul,Finset.sum_add_distrib]
  map_smul' s v := by simp [Matrix.vecMul,dotProduct,smul_eq_mul,mul_assoc,Finset.mul_sum]

@[simp] theorem test_apply {m k : Nat} (Z : Matrix (Fin m) (Fin k) K) (j : Fin k) (v : Fin m→K) :
    test Z j v=(v ᵥ* Z) j := rfl

/-- Every right-multiplication zero constraint is exactly preserved by the
computed row basis; at most `m` source rows enter all subsequent templates. -/
theorem compressed_constraints_iff {c m k : Nat} (A : Matrix (Fin c) (Fin m) K)
    (Z : Matrix (Fin m) (Fin k) K) :
    (∀v∈(compress (rowFamily A)).1,read v ᵥ* Z=0) ↔ A*Z=0 := by
  have h (j : Fin k) := compress_linear_zeros (rowFamily A) (test Z j)
  constructor
  · intro hz
    ext i j
    have hj := (h j).mp (fun v hv=>congrFun (hz v hv) j)
    have hi := hj (Vector.ofFn (A i)) (by simp [rowFamily])
    simpa [test,Matrix.mul_apply,Matrix.vecMul,dotProduct,read_ofFn] using hi
  · intro hz v hv
    ext j
    apply (h j).mpr ?_ v hv
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hh:=congrFun (congrFun hz i) j
    simpa [test,Matrix.mul_apply,Matrix.vecMul,dotProduct,read_ofFn] using hh

theorem compressed_length {c m : Nat} (A : Matrix (Fin c) (Fin m) K) :
    (compress (rowFamily A)).1.length≤ m := compress_length _

/-- The same computed row count gives the exact matrix rank. -/
theorem compressed_rank {c m : Nat} (A : Matrix (Fin c) (Fin m) K) :
    (compress (rowFamily A)).1.length=A.rank := by
  simpa [matrixRank,rowFamily] using matrixRank_correct A.transpose

end Mathproof.Problem18P34Input20261002Compression
end

-- Module 1302/1686: Mathproof.Meta.Problem18P34Frontend20261003Gram
section
/-! Fixed-size Gram expressions for the actual bounded-format frontend.
The long tensor dimension occurs only in the computed Gram data, never in
these expression trees. Original Gram data is retained through row compression. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Frontend20261003Gram
open scoped BigOperators
open Matrix Problem18BoundedEncoding20260930
open Problem18BoundedEncodingMatrixCorrectness20260930
open Problem18BoundedKernelGramBridge20260930
open Problem18BoundedComputedPreprocessing20261001
open Problem18BoundedSolverBridge20260930
open Problem18BoundedDenseReduction20261001
variable {K : Type} [Field K] [DecidableEq K] {a b c : Nat}

def gramExpr (S T : Matrix (Fin a × Fin b) (Fin a × Fin b) K)
    (ij kl : Fin a × Fin b) : PolyExpr (OuterVar a b) K :=
  PolyExpr.sub (PolyExpr.sumFin a fun u => PolyExpr.sumFin b fun v =>
    PolyExpr.sumFin a fun w => PolyExpr.sumFin b fun z =>
      .mul (.mul (tensorEntry ij (u,v)) (.const (S (u,v) (w,z))))
        (tensorEntry kl (w,z))) (.const (T ij kl))

theorem degree (S T : Matrix (Fin a × Fin b) (Fin a × Fin b) K)
    (ij kl : Fin a × Fin b) : (gramExpr S T ij kl).degree ≤ 4 := by
  simp only [gramExpr,degree_sub,PolyExpr.degree,max_le_iff]
  refine ⟨?_,Nat.zero_le _⟩
  apply degree_sumFin_le; intro u
  apply degree_sumFin_le; intro v
  apply degree_sumFin_le; intro w
  apply degree_sumFin_le; intro z
  simp [PolyExpr.degree,tensorEntry_degree]

theorem eval (x : OuterVar a b → K)
    (S T : Matrix (Fin a × Fin b) (Fin a × Fin b) K) (ij kl : Fin a × Fin b) :
    (gramExpr S T ij kl).eval x =
      ((kronecker (pMatrix x) (rMatrix x))*(S*
        (kronecker (pMatrix x) (rMatrix x)).transpose)) ij kl - T ij kl := by
  rcases ij with ⟨i,j⟩
  rcases kl with ⟨k,l⟩
  simp only [gramExpr,PolyExpr.sub,PolyExpr.neg,PolyExpr.eval,
    eval_sumFin_eq_finset_sum,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.kronecker_apply,pMatrix,rMatrix,tensorEntry,pEntry,rEntry,
    Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  simp only [Matrix.kronecker,Matrix.kroneckerMap,Matrix.of_apply,pMatrix,rMatrix,mul_assoc,neg_one_mul,sub_eq_add_neg]

theorem original (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b → K) (ij kl : Fin a × Fin b) :
    (gramExpr (F.transpose*F) (G.transpose*G) ij kl).eval x =
      (pulledBackEntry F G (1 : Matrix (Fin c) (Fin c) K) ij kl).eval x := by
  rw [eval,eval_pulledBackEntry_eq_matrix]
  simp [transformedMatrix,Matrix.transpose_mul,Matrix.mul_assoc]

/-- Same kernel and isometry constraints as the original system, but all
Gram-expression loops range over the two bounded tensor factors. -/
def equations (F G : Matrix (Fin c) (Fin a × Fin b) K) : List (PolyExpr (OuterVar a b) K) :=
  if ranksMatch F G then
    ((List.finRange a).flatMap fun i => (List.finRange a).map fun j =>
      preservesPEntry (b:=b) (1 : Matrix (Fin a) (Fin a) K) i j) ++
    ((List.finRange b).flatMap fun i => (List.finRange b).map fun j =>
      preservesREntry (a:=a) (1 : Matrix (Fin b) (Fin b) K) i j) ++
    ((List.finRange c).flatMap fun i => (List.finRange (a*b+1)).map fun j =>
      augmentedKernelEntry F (marker c) (augmentedKernel G) i j) ++
    ((List.finRange (a*b)).flatMap fun i => (List.finRange (a*b)).map fun j =>
      gramExpr (F.transpose*F) (G.transpose*G)
        (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
  else [.const 1]

theorem zeros (F G : Matrix (Fin c) (Fin a × Fin b) K) (x : OuterVar a b → K) :
    (∀p∈equations F G,p.eval x=0) ↔
      ∀p∈orthogonalEquations F G,p.eval x=0 := by
  unfold equations orthogonalEquations
  split_ifs with h
  · simp only [List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
      List.mem_finRange,forall_true_left,bilinearEquation]
    simp_rw [original]
  · rfl

theorem equivalence [Fintype K] (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    (∃x:OuterVar a b→K,∀p∈equations F G,p.eval x=0) ↔
      Problem18OrthogonalAssembly.RectOrthogonalEquivalent F G := by
  simp_rw [zeros]
  exact orthogonalEquations_iff F G

theorem equations_degree (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    ∀p∈equations F G,p.degree ≤ 4 := by
  intro p hp
  unfold equations at hp
  split_ifs at hp with h
  · simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hp
    rcases hp with (((⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)
    · exact (preservesPEntry_degree_le _ _ _).trans (by omega)
    · exact (preservesREntry_degree_le _ _ _).trans (by omega)
    · exact (augmentedKernelEntry_degree_le _ _ _ _ _).trans (by omega)
    · exact degree _ _ _ _
  · simp only [List.mem_singleton] at hp
    subst p
    simp [PolyExpr.degree]

end Mathproof.Problem18P34Frontend20261003Gram
end

-- Module 1303/1686: Mathproof.Meta.Problem18P34Frontend20261003Padding
section
/-! Precompress the long source flattening before compiling fixed templates.
All right-multiplication tests are preserved; original Grams remain separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Mathproof.Problem18P34Frontend20261003Padding
open Matrix Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
open Problem18P34Input20261002Compression
variable {K : Type} [Field K] [DecidableEq K] {c m k : Nat}

def padded (A : Matrix (Fin c) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  fun i=>read ((compress (rowFamily A)).1.getD i.val (Vector.ofFn fun _=>0))

theorem padded_constraints (A : Matrix (Fin c) (Fin m) K) (Z : Matrix (Fin m) (Fin k) K) :
    (∀i:Fin m,padded A i ᵥ* Z=0) ↔
      ∀v∈(compress (rowFamily A)).1,read v ᵥ* Z=0 := by
  constructor
  · intro h v hv
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hv
    have him : i < m :=hi.trans_le (compressed_length A)
    have hh:=h ⟨i,him⟩
    simpa [padded,List.getD,hi,he] using hh
  · intro h i
    by_cases hi : i.val<(compress (rowFamily A)).1.length
    · simpa [padded,List.getD,hi] using
        h ((compress (rowFamily A)).1[i.val]) (List.getElem_mem hi)
    · simp [padded,List.getD,hi]
      exact Matrix.zero_vecMul Z

theorem right_zero (A : Matrix (Fin c) (Fin m) K) (Z : Matrix (Fin m) (Fin k) K) :
    padded A*Z=0 ↔ A*Z=0 := by
  have h : padded A*Z=0 ↔ ∀i:Fin m,padded A i ᵥ*Z=0 := by
    constructor
    · intro h i
      funext j
      exact congrFun (congrFun h i) j
    · intro h
      ext i j
      exact congrFun (h i) j
  rw [h,padded_constraints,compressed_constraints_iff]

end Mathproof.Problem18P34Frontend20261003Padding
end

-- Module 1304/1686: Mathproof.Meta.Problem18P34Frontend20261003Templates
section
/-! Integer templates for the bounded tensor frontend. Their syntax depends only
on the small factor dimensions. Field and tensor data enter as slot parameters. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003Templates
open scoped BigOperators
open Matrix Problem18BoundedEncoding20260930
open Problem18BoundedEncodingMatrixCorrectness20260930
open Problem18BoundedKernelGramBridge20260930
open Problem18SpecializationSafeElimination20261001
open Problem18QuantifierElimination20261001
open Problem18QuantifiedFormulaElimination20261001
open Problem18BoundedDenseReduction20261001
noncomputable section
variable {K : Type} [Field K] {a b c : Nat}

theorem interpret_sum {σ R : Type} [CommRing R] (f : R →+* K) (z : σ → K)
    (ps : List (PolyExpr σ R)) :
    interpret f z (PolyExpr.sum ps)=(ps.map (interpret f z)).sum := by
  induction ps <;> simp_all [PolyExpr.sum,PolyExpr.zero,interpret]

theorem interpret_sumFin {σ R : Type} [CommRing R] (f : R →+* K) (z : σ → K)
    (m : Nat) (p : Fin m → PolyExpr σ R) :
    interpret f z (PolyExpr.sumFin m p)=∑i,interpret f z (p i) := by
  rw [PolyExpr.sumFin,interpret_sum,List.map_map,←List.sum_toFinset _ (List.nodup_finRange m)]
  simp

abbrev Pair (a b : Nat) := Fin a × Fin b
abbrev GramParam (a b : Nat) := (Pair a b × Pair a b) ⊕ (Pair a b × Pair a b)
abbrev RowParam (a b : Nat) := Pair a b ⊕ Pair a b ⊕ Unit

def tensorT {P : Type} (ij uv : Pair a b) : PolyExpr (P ⊕ OuterVar a b) Int :=
  .mul (.var (.inr (.inl (ij.1,uv.1)))) (.var (.inr (.inr (ij.2,uv.2))))

def gramT (ij kl : Pair a b) : PolyExpr (GramParam a b ⊕ OuterVar a b) Int :=
  PolyExpr.sub (PolyExpr.sumFin a fun u => PolyExpr.sumFin b fun v =>
    PolyExpr.sumFin a fun w => PolyExpr.sumFin b fun z =>
      .mul (.mul (tensorT ij (u,v)) (.var (.inl (.inl ((u,v),(w,z))))))
        (tensorT kl (w,z))) (.var (.inl (.inr (ij,kl))))

def gramData (S T : Matrix (Pair a b) (Pair a b) K) : GramParam a b → K :=
  Sum.elim (fun ij => S ij.1 ij.2) (fun ij => T ij.1 ij.2)

theorem gram_eval (S T : Matrix (Pair a b) (Pair a b) K)
    (x : OuterVar a b → K) (ij kl : Pair a b) :
    interpret (Int.castRingHom K) (Sum.elim (gramData S T) x) (gramT ij kl)=
      (Problem18P34Frontend20261003Gram.gramExpr S T ij kl).eval x := by
  simp only [gramT,Problem18P34Frontend20261003Gram.gramExpr,interpret_sub,
    interpret_sumFin,interpret,tensorT,Sum.elim_inr,Sum.elim_inl,gramData,
    PolyExpr.sub,PolyExpr.neg,PolyExpr.eval,eval_sumFin_eq_finset_sum,
    tensorEntry,pEntry,rEntry]
  simp [sub_eq_add_neg]

def rowT : PolyExpr (RowParam a b ⊕ OuterVar a b) Int :=
  .add (PolyExpr.sumFin a fun i => PolyExpr.sumFin b fun j =>
    PolyExpr.sumFin a fun u => PolyExpr.sumFin b fun v =>
      .mul (.mul (.var (.inl (.inl (u,v)))) (tensorT (i,j) (u,v)))
        (.var (.inl (.inr (.inl (i,j)))))) (.var (.inl (.inr (.inr ()))))

def rowData (f k : Pair a b → K) (t : K) : RowParam a b → K :=
  Sum.elim f (Sum.elim k (fun _=>t))

theorem row_eval (F : Matrix (Fin c) (Pair a b) K) (e : Fin c → K)
    {r : Nat} (ker : Fin r → AugmentedColumn a b → K)
    (s : Fin c) (t : Fin r) (x : OuterVar a b → K) :
    interpret (Int.castRingHom K)
      (Sum.elim (rowData (F s) (fun ij=>ker t (.inl ij)) (e s*ker t (.inr ()))) x) rowT=
        (augmentedKernelEntry F e ker s t).eval x := by
  simp only [rowT,rowData,interpret,interpret_sumFin,Sum.elim_inl,Sum.elim_inr,tensorT,
    augmentedKernelEntry,transformedEntry,PolyExpr.eval,eval_sumFin_eq_finset_sum,
    tensorEntry,pEntry,rEntry,Finset.sum_mul,mul_assoc]

def finiteTemplate {P V : Type} [Fintype P] [Fintype V]
    (p : PolyExpr (P ⊕ V) Int) : PolyExpr (Fin (Fintype.card P) ⊕ Fin (Fintype.card V)) Int :=
  reindex (Sum.map (Fintype.equivFin P) (Fintype.equivFin V)) p

theorem finite_eval {P V : Type} [Fintype P] [Fintype V]
    (p : PolyExpr (P ⊕ V) Int) (z : P→K) (x : V→K) :
    interpret (Int.castRingHom K)
      (Sum.elim (z ∘ (Fintype.equivFin P).symm) (x ∘ (Fintype.equivFin V).symm))
        (finiteTemplate p)=interpret (Int.castRingHom K) (Sum.elim z x) p := by
  rw [finiteTemplate,interpret_reindex]
  congr 1
  funext i
  cases i <;> simp

end
end Mathproof.Problem18P34Frontend20261003Templates
end

-- Module 1305/1686: Mathproof.Meta.Problem18P34Frontend20261003FiniteSystem
section
/-! Finite source-row parameters preserve the complete ordinary equation system.
This removes the runtime row count from the coefficient-generating syntax. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34Frontend20261003FiniteSystem
open scoped BigOperators
open Matrix Problem18BoundedEncoding20260930 Problem18BoundedEncodingMatrixCorrectness20260930
open Problem18BoundedKernelGramBridge20260930 Problem18BoundedAllRankRecovery20260930
open Problem18BoundedComputedPreprocessing20261001 Problem18BoundedSolverBridge20260930
open Problem18P34Frontend20261003Padding
variable {K : Type} [Field K] [DecidableEq K] {a b c k : Nat}

def matrix (F : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K) :=
  (augmentedConstantMatrix F e).submatrix id (augmentedIndex a b)

def source (F : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K) :
    Matrix (Fin (a*b+1)) (Fin a × Fin b) K :=
  fun i j=>padded (matrix F e) i ((augmentedIndex a b).symm (.inl j))

def mark (F : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K) : Fin (a*b+1) → K :=
  fun i=>padded (matrix F e) i ((augmentedIndex a b).symm (.inr ()))

theorem matrix_source (F : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K) :
    matrix (source F e) (mark F e)=padded (matrix F e) := by
  ext i j
  change augmentedScalar (source F e) (mark F e) i (augmentedIndex a b j)=_
  generalize hj:augmentedIndex a b j=z
  have hi : (augmentedIndex a b).symm z=j := by rw [←hj];simp
  cases z with
  | inl z=>simpa [augmentedScalar,source,hi]
  | inr z=>cases z;simpa [augmentedScalar,mark,hi]

def tests (x : OuterVar a b → K) (ker : Fin k → AugmentedColumn a b → K) :
    Matrix (Fin (a*b+1)) (Fin k) K :=
  fun j t=>(augmentedRightFactor x *ᵥ ker t) (augmentedIndex a b j)

theorem entry (F : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K)
    (x : OuterVar a b → K) (ker : Fin k → AugmentedColumn a b → K) (s : Fin c) (t : Fin k) :
    (matrix F e*tests x ker) s t=(augmentedKernelEntry F e ker s t).eval x := by
  rw [eval_augmentedKernelEntry_eq_mulVec,augmentedTransformed_eq_mul_factor,←Matrix.mulVec_mulVec]
  change ((augmentedConstantMatrix F e).submatrix id (augmentedIndex a b) *ᵥ
    ((augmentedRightFactor x *ᵥ ker t) ∘ augmentedIndex a b)) s=_
  simp only [Matrix.submatrix_mulVec_equiv,Function.comp_def,id_eq,Equiv.apply_symm_apply]

theorem kernel_zero (F : Matrix (Fin c) (Fin a × Fin b) K) (e : Fin c → K)
    (x : OuterVar a b → K) (ker : Fin k → AugmentedColumn a b → K) :
    (∀s t,(augmentedKernelEntry (source F e) (mark F e) ker s t).eval x=0) ↔
      ∀s t,(augmentedKernelEntry F e ker s t).eval x=0 := by
  have h₁ : (∀s t,(augmentedKernelEntry (source F e) (mark F e) ker s t).eval x=0) ↔
      matrix (source F e) (mark F e)*tests x ker=0 := by
    simp only [←entry]
    exact ⟨fun h=>by ext i j;exact h i j,fun h i j=>congrFun (congrFun h i) j⟩
  have h₂ : (∀s t,(augmentedKernelEntry F e ker s t).eval x=0) ↔matrix F e*tests x ker=0 := by
    simp only [←entry]
    exact ⟨fun h=>by ext i j;exact h i j,fun h i j=>congrFun (congrFun h i) j⟩
  rw [h₁,h₂,matrix_source,right_zero]

noncomputable def equations (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    List (PolyExpr (OuterVar a b) K) :=
  if ranksMatch F G then
    ((List.finRange a).flatMap fun i => (List.finRange a).map fun j =>
      preservesPEntry (b:=b) (1 : Matrix (Fin a) (Fin a) K) i j) ++
    ((List.finRange b).flatMap fun i => (List.finRange b).map fun j =>
      preservesREntry (a:=a) (1 : Matrix (Fin b) (Fin b) K) i j) ++
    ((List.finRange (a*b+1)).flatMap fun i => (List.finRange (a*b+1)).map fun j =>
      augmentedKernelEntry (source F (marker c)) (mark F (marker c)) (augmentedKernel G) i j) ++
    ((List.finRange (a*b)).flatMap fun i => (List.finRange (a*b)).map fun j =>
      Problem18P34Frontend20261003Gram.gramExpr (F.transpose*F) (G.transpose*G)
        (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
  else [.const 1]

theorem zeros (F G : Matrix (Fin c) (Fin a × Fin b) K) (x : OuterVar a b → K) :
    (∀p∈equations F G,p.eval x=0) ↔
      ∀p∈Problem18P34Frontend20261003Gram.equations F G,p.eval x=0 := by
  unfold equations Problem18P34Frontend20261003Gram.equations
  split_ifs with h
  · simp only [List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
      List.mem_finRange,forall_true_left]
    rw [kernel_zero]
  · rfl

theorem equivalence [Fintype K] (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    (∃x:OuterVar a b→K,∀p∈equations F G,p.eval x=0) ↔
      Problem18OrthogonalAssembly.RectOrthogonalEquivalent F G := by
  simp_rw [zeros]
  exact Problem18P34Frontend20261003Gram.equivalence F G

theorem equations_degree (F G : Matrix (Fin c) (Fin a × Fin b) K) :
    ∀p∈equations F G,p.degree ≤ 4 := by
  intro p hp
  unfold equations at hp
  split_ifs at hp with h
  · simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hp
    rcases hp with (((⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)|⟨i,j,rfl⟩)
    · exact (preservesPEntry_degree_le _ _ _).trans (by omega)
    · exact (preservesREntry_degree_le _ _ _).trans (by omega)
    · exact (augmentedKernelEntry_degree_le _ _ _ _ _).trans (by omega)
    · exact Problem18P34Frontend20261003Gram.degree _ _ _ _
  · simp only [List.mem_singleton] at hp
    subst p
    simp [PolyExpr.degree]

theorem equations_length (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : ranksMatch F G) :
    (equations F G).length=a*a+b*b+(a*b+1)*(a*b+1)+(a*b)*(a*b) := by
  simp [equations,h,List.length_flatMap,Nat.add_assoc]

end Mathproof.Problem18P34Frontend20261003FiniteSystem
end

-- Module 1306/1686: Mathproof.Meta.Problem18P34Frontend20261003OrdinaryTemplates
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34Frontend20261003OrdinaryTemplates
open Problem18BoundedEncodingMatrixCorrectness20260930
open Matrix Problem18BoundedEncoding20260930 Problem18BoundedKernelGramBridge20260930
open Problem18BoundedComputedPreprocessing20261001 Problem18BoundedSolverBridge20260930
open Problem18BoundedAllRankRecovery20260930 Problem18P34Frontend20261003Templates
open Problem18QuantifierElimination20261001 Problem18QuantifiedFormulaElimination20261001
open Problem18SpecializationSafeElimination20261001
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {a b c : Nat}

abbrev Params (a b : Nat) := Fin 4 × Fin (a*b+1) × Fin (a*b+1)
def col (ij : Fin a × Fin b) : Fin (a*b+1) := (augmentedIndex a b).symm (.inl ij)
def last (a b : Nat) : Fin (a*b+1) := (augmentedIndex a b).symm (.inr ())

def data (F G : Matrix (Fin c) (Fin a × Fin b) K) : Params a b → K := fun z=>
  match z.1.val with
  | 0=>Problem18P34Frontend20261003Padding.padded
      (Problem18P34Frontend20261003FiniteSystem.matrix F (marker c)) z.2.1 z.2.2
  | 1=>augmentedKernel G z.2.1 (augmentedIndex a b z.2.2)
  | 2=>let A:=augmentedConstantMatrix F (marker c)
       (A.transpose*A) (augmentedIndex a b z.2.1) (augmentedIndex a b z.2.2)
  | _=>let A:=augmentedConstantMatrix G (marker c)
       (A.transpose*A) (augmentedIndex a b z.2.1) (augmentedIndex a b z.2.2)

def gram (ij kl : Fin a × Fin b) : PolyExpr (Params a b ⊕ OuterVar a b) Int :=
  reindex (Sum.map (Sum.elim
    (fun uv=>(2,col uv.1,col uv.2)) (fun uv=>(3,col uv.1,col uv.2))) id) (gramT ij kl)

def row (s t : Fin (a*b+1)) : PolyExpr (Params a b ⊕ OuterVar a b) Int :=
  .add (PolyExpr.sumFin a fun i=>PolyExpr.sumFin b fun j=>
    PolyExpr.sumFin a fun u=>PolyExpr.sumFin b fun v=>
      .mul (.mul (.var (.inl (0,s,col (u,v)))) (tensorT (i,j) (u,v)))
        (.var (.inl (1,t,col (i,j)))))
    (.mul (.var (.inl (0,s,last a b))) (.var (.inl (1,t,last a b))))

def isoP (i j : Fin a) : PolyExpr (Params a b ⊕ OuterVar a b) Int :=
  reindex Sum.inr (preservesPEntry (b:=b) (1 : Matrix (Fin a) (Fin a) Int) i j)
def isoR (i j : Fin b) : PolyExpr (Params a b ⊕ OuterVar a b) Int :=
  reindex Sum.inr (preservesREntry (a:=a) (1 : Matrix (Fin b) (Fin b) Int) i j)

theorem gram_eval (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b→K) (ij kl : Fin a × Fin b) :
    interpret (Int.castRingHom K) (Sum.elim (data F G) x) (gram ij kl)=
      (Problem18P34Frontend20261003Gram.gramExpr (F.transpose*F) (G.transpose*G) ij kl).eval x := by
  rw [gram,interpret_reindex,←Problem18P34Frontend20261003Templates.gram_eval]
  congr 1
  funext z
  rcases z with z|z
  · rcases z with z|z <;>
      simp [data,col,gramData,Function.comp_def,Matrix.mul_apply,Matrix.transpose_apply,
        augmentedConstantMatrix,augmentedScalar]
  · rfl

theorem row_eval (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b→K) (s t : Fin (a*b+1)) :
    interpret (Int.castRingHom K) (Sum.elim (data F G) x) (row s t)=
      (augmentedKernelEntry
        (Problem18P34Frontend20261003FiniteSystem.source F (marker c))
        (Problem18P34Frontend20261003FiniteSystem.mark F (marker c))
        (augmentedKernel G) s t).eval x := by
  simp only [row,interpret,interpret_sumFin,Sum.elim_inl,Sum.elim_inr,tensorT,
    augmentedKernelEntry,transformedEntry,PolyExpr.eval,eval_sumFin_eq_finset_sum,
    tensorEntry,pEntry,rEntry,Finset.sum_mul,mul_assoc]
  simp [data,col,last,Problem18P34Frontend20261003FiniteSystem.source,
    Problem18P34Frontend20261003FiniteSystem.mark]

theorem isoP_eval (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b→K) (i j : Fin a) :
    interpret (Int.castRingHom K) (Sum.elim (data F G) x) (isoP i j)=
      (preservesPEntry (b:=b) (1 : Matrix (Fin a) (Fin a) K) i j).eval x := by
  rw [isoP,interpret_reindex]
  simp only [preservesPEntry,PolyExpr.sub,PolyExpr.neg,interpret,interpret_sumFin,
    PolyExpr.eval,eval_sumFin_eq_finset_sum,pEntry]
  simp [Matrix.one_apply,Function.comp_def]

theorem isoR_eval (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (x : OuterVar a b→K) (i j : Fin b) :
    interpret (Int.castRingHom K) (Sum.elim (data F G) x) (isoR i j)=
      (preservesREntry (a:=a) (1 : Matrix (Fin b) (Fin b) K) i j).eval x := by
  rw [isoR,interpret_reindex]
  simp only [preservesREntry,PolyExpr.sub,PolyExpr.neg,interpret,interpret_sumFin,
    PolyExpr.eval,eval_sumFin_eq_finset_sum,rEntry]
  simp [Matrix.one_apply,Function.comp_def]

def templates (a b : Nat) : List (PolyExpr (Params a b ⊕ OuterVar a b) Int) :=
    ((List.finRange a).flatMap fun i => (List.finRange a).map fun j => isoP i j) ++
    ((List.finRange b).flatMap fun i => (List.finRange b).map fun j => isoR i j) ++
    ((List.finRange (a*b+1)).flatMap fun i => (List.finRange (a*b+1)).map fun j => row i j) ++
    ((List.finRange (a*b)).flatMap fun i => (List.finRange (a*b)).map fun j =>
      gram (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))

theorem zeros (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : ranksMatch F G) (x : OuterVar a b→K) :
    (∀p∈templates a b,interpret (Int.castRingHom K) (Sum.elim (data F G) x) p=0) ↔
      ∀p∈Problem18P34Frontend20261003FiniteSystem.equations F G,p.eval x=0 := by
  simp only [templates,Problem18P34Frontend20261003FiniteSystem.equations,h,ite_true,
    List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
    List.mem_finRange,forall_true_left,isoP_eval,isoR_eval,row_eval,gram_eval]

def finite (a b : Nat) :
    List (PolyExpr (Fin (Fintype.card (Params a b)) ⊕ Fin (Fintype.card (OuterVar a b))) Int) :=
  (templates a b).map finiteTemplate

def values (F G : Matrix (Fin c) (Fin a × Fin b) K) : Fin (Fintype.card (Params a b))→K :=
  data F G ∘ (Fintype.equivFin (Params a b)).symm

theorem finite_zeros (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : ranksMatch F G) (x : OuterVar a b→K) :
    (∀p∈finite a b,interpret (Int.castRingHom K)
      (Sum.elim (values F G) (x ∘ (Fintype.equivFin (OuterVar a b)).symm)) p=0) ↔
      ∀p∈Problem18P34Frontend20261003FiniteSystem.equations F G,p.eval x=0 := by
  simp only [finite,List.forall_mem_map,values,finite_eval]
  exact zeros F G h x

theorem equivalence [Fintype K] (F G : Matrix (Fin c) (Fin a × Fin b) K)
    (h : ranksMatch F G) :
    (∃x:Fin (Fintype.card (OuterVar a b))→K,∀p∈finite a b,
      interpret (Int.castRingHom K) (Sum.elim (values F G) x) p=0) ↔
        Problem18OrthogonalAssembly.RectOrthogonalEquivalent F G := by
  rw [←Problem18P34Frontend20261003FiniteSystem.equivalence]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ Fintype.equivFin (OuterVar a b),?_⟩
    apply (finite_zeros F G h _).mp
    simpa [Function.comp_def] using hx
  · rintro ⟨x,hx⟩
    exact ⟨x ∘ (Fintype.equivFin (OuterVar a b)).symm,(finite_zeros F G h x).mpr hx⟩

end
end Mathproof.Problem18P34Frontend20261003OrdinaryTemplates
end

-- Module 1307/1686: Mathproof.Meta.Problem18P34Frontend20261003Coefficients
section
/-! Materialize all rows of a static tensor template directly into any disjoint
output slice. Parameters and scratch may be after the solver's raw-input region. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003Coefficients
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeCodeCongruence20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteClauseCost20261002 Problem18IMPConcreteEliminationBounds20261001
open Problem18ExpressionCoefficientBackend20261001 Problem18BoundedEncoding20260930
open Problem18ArrayElimination20260929 Problem18DenseMonomialEnumeration20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] {c n : Nat}

def ci : String := "P34.frontend.coefficients.constant"
def exprs (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (d : Nat) :=
  ps.flatMap (fun p=>rowExprs p d)

def program (F : FieldPresentation K) (ps : List (PolyExpr (Fin c ⊕ Fin n) Int))
    (d x o t : Nat) : Com :=
  polyVecCom (fieldMacros F) names.q ci (.lit x) (.lit t) (.lit o) (exprs ps d)

def coefficient (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (d x o t : Nat) : Nat :=
  vecCoefficient (.lit x) (.lit t) (.lit o) (exprs ps d)

theorem length_exprs (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (d : Nat) :
    (exprs ps d).length=ps.length*(boundedExponents n d).length := by
  simp [exprs,List.length_flatMap,rowExprs_length]

theorem flat_get {α β : Type} (xs : List α) (f : α → List β) (N : Nat)
    (h : ∀x∈xs,(f x).length=N) (u j : Nat) (hu : u<xs.length) (hj : j<N) :
    (xs.flatMap f)[u*N+j]'(by
      have hl : (xs.flatMap f).length=xs.length*N := by
        simp only [List.length_flatMap]
        rw [List.map_congr_left h]
        simp
      rw [hl]; nlinarith)=
      (f xs[u])[j]'(by rw [h _ (List.getElem_mem hu)];exact hj) := by
  induction xs generalizing u with
  | nil=>simp at hu
  | cons x xs ih=>
    have hx:=h x List.mem_cons_self
    cases u with
    | zero=>simpa [List.flatMap_cons,hx] using
        (List.getElem_append_left (as:=f x) (bs:=xs.flatMap f) (by omega : j<(f x).length))
    | succ u=>
      have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)) u (by simpa using hu)
      simpa [List.flatMap_cons,hx,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem uniform {J : Type} [Field J] [Fintype J]
    (F : FieldPresentation K) (G : FieldPresentation J)
    (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (d x o t : Nat) :
    program F ps d x o t=program G ps d x o t :=
  polyVecCom_congr (fieldMacros_codeEq F G) names.q ci _ _ _ _

/-- Every coefficient is obtained by executing the existing field-independent
expression compiler. It is not an assumed coefficient-generation oracle. -/
theorem run (F : FieldPresentation K) (ps : List (PolyExpr (Fin c ⊕ Fin n) Int))
    (d x o t D S B : Nat) (σ : Env)
    (hS : Slots F canonical names.q.WS S B σ)
    (hx : x+c  ≤  S) (ho : o+ps.length*(boundedExponents n d).length  ≤  S)
    (ht : t+D  ≤  S) (hxB : x<B) (hoB : o<B) (htB : t<B)
    (hxt : ∀i<c,∀j<D,x+i ≠ t+j)
    (hxo : ∀i<c,∀j<ps.length*(boundedExponents n d).length,x+i ≠ o+j)
    (hto : ∀i<D,∀j<ps.length*(boundedExponents n d).length,t+i ≠ o+j)
    (hb : ∀p∈ps,∀e∈rowExprs p d,polyDepth e ≤ D ∧ constBound e<B) :
    ∃τ,Run B (program F ps d x o t) σ τ (macroBudget F*coefficient ps d x o t) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀u (hu:u<ps.length) (j:Fin (boundedExponents n d).length),
        val F canonical names.q.WS τ (o+u*(boundedExponents n d).length+j.val)=
          read (evaluateTemplate (Int.castRingHom K)
            (fun i=>val F canonical names.q.WS σ (x+i.val)) ps[u] d).1 j) ∧
      (∀s<S,(s<o ∨ o+ps.length*(boundedExponents n d).length ≤ s) →
        (s<t ∨ t+D ≤ s) → val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      (∀v,v ∉ regNames canonical → v ≠ ci → τ.vars v=σ.vars v) ∧
      (∀arr,arr ≠ canonical.mem → arr ≠ canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hslots,hvals,hframe,hvars,harr,hi,hout⟩:=
    polyVec_run (fieldMacros F) names.q ci (by decide) (by decide)
      (.lit x) (.lit t) [] (by simp) trivial trivial hx ht hxt
      (exprs ps d) (.lit o) o σ trivial hS (evalB_lit hxB) (evalB_lit hoB)
      (evalB_lit htB) (by simpa [length_exprs] using ho)
      (by simpa [length_exprs] using hxo) (by simpa [length_exprs] using hto)
      (by intro e he; obtain ⟨p,hp,he⟩:=List.mem_flatMap.mp he;exact hb p hp e he)
  refine ⟨τ,hr.mono (vector_cost F _ _ _ _),hslots,?_,?_,hvars,harr,hi,hout⟩
  · intro u hu j
    have hi : u*(boundedExponents n d).length+j.val<(exprs ps d).length := by
      rw [length_exprs];have :=j.isLt;nlinarith
    rw [Nat.add_assoc,hvals _ hi,read_evaluateTemplate]
    congr 1
    exact flat_get ps (fun p=>rowExprs p d) (boundedExponents n d).length
      (fun p _=>rowExprs_length p d) u j.val hu j.isLt
  · simpa only [length_exprs] using hframe
end
end Mathproof.Problem18P34Frontend20261003Coefficients
end

-- Module 1319/1686: Mathproof.Meta.Problem18P34Subfield20261003Descent
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003Descent
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParameters20261001
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18P34Subfield20261003Semantics (SolverSize)
noncomputable section
class SolverBase (K : Type) [Field K] where
  carrier : Subfield K
instance (priority := 10) standardSolverBase (K : Type) [Field K] : SolverBase K := ⟨⊤⟩
def base (K : Type) [Field K] [SolverBase K] : Subfield K := SolverBase.carrier
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]
instance baseFintype : Fintype (base K) := Fintype.ofFinite (base K)

def Descends {n d : Nat} (rows : List (DenseInput n d K)) : Prop :=
  SolverSize.card K=Fintype.card (base K) ∧ ∃rs:List (DenseInput n d (base K)),rs.map (fun v=>v.map (base K).subtype)=rows

theorem child_descends {n d : Nat} {rows : List (DenseInput n d K)} (h : Descends rows) :
    Descends (Problem18P34Subfield20261003Semantics.child n d rows).1 := by
  obtain ⟨hq,rs,rfl⟩:=h
  refine ⟨hq, (Problem18CollisionChild20261001.child n d rs).1,?_⟩
  rw [Problem18P34Subfield20261003Semantics.child_map (base K).subtype hq,
    Problem18P34Subfield20261003Semantics.child_standard (K:=base K) rfl]

theorem passing (n d : Nat) (rows : List (DenseInput n d K)) (h : Descends rows) :
    ∃pc∈childCands n d,
      (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1=true := by
  obtain ⟨hq,rs,rfl⟩:=h
  obtain ⟨pc,hpc,hp⟩:=Problem18CollisionChild20261001.exists_passing (L:=AlgebraicClosure (base K)) n d (rowData n d rs)
  refine ⟨pc,hpc,?_⟩
  have he:flatData (rowData n d (rs.map (fun v=>v.map (base K).subtype)))=
      fun i=>(base K).subtype (flatData (rowData n d rs) i) := by
    rw [Problem18P34Subfield20261003Expressions.rowData_map]
    rfl
  unfold Problem18P34Subfield20261003Semantics.candRun
  rw [he,Problem18P34Subfield20261003Semantics.clauseRun_map (base K).subtype hq,
    Problem18P34Subfield20261003Semantics.clauseRun_standard (K:=base K) rfl]
  exact hp

theorem child_length (n d : Nat) (rows : List (DenseInput n d K)) :
    (Problem18P34Subfield20261003Semantics.child n d rows).1.length ≤ childBox n d := by
  classical
  simp only [Problem18P34Subfield20261003Semantics.child]
  split
  · next pc hfind =>
    simp only [Problem18P34Subfield20261003Semantics.childFrom,childRowsOf,List.length_ofFn]
    exact patterns_le _ (of_mem_childCands pc (List.mem_of_find?_eq_some hfind)).1
  · exact Nat.zero_le _
end
end Mathproof.Problem18P34Subfield20261003Descent
end

-- Module 1321/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteDecisionPointBridge
section
/-! Concrete finite-field decision followed by point-extractor ABI loading. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteDecisionPointBridge
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPPivot20261001 Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPGeometric20261001
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverCoordinates20261002
open Problem18ConcreteSolverSystem20261002
open Problem18ConcreteSolverDecision20261002
open Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteFiniteParameterSolver (geoNames geoNames_valid)
open Mathproof.Problem18ConcretePointStep20261002
open Mathproof.Problem18ConcretePointInputLoader20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- Decide the system with actual IMP code, retain its concrete Frobenius rows,
and copy those rows into the exact point-extractor layout. -/
def program (n d reserve R Q : Nat) : Com :=
  .seq (Problem18ConcreteSolverDecision20261002.program
      names geoNames n d R reserve)
    (Problem18ConcretePointInputLoader20261002.program n
      (frobeniusDegree n d) (R + n) (system n d R reserve))

def cost (n d reserve R Q : Nat) : Nat :=
  Problem18ConcreteSolverDecision20261002.cost
      F names geoNames n d R reserve Q +
    Problem18ConcretePointInputLoader20261002.cost F n
      (frobeniusDegree n d) (R + n) (system n d R reserve)

theorem run (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F names n d reserve Q B vs σ)
    (hreserve : rowStart
      (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
      ((vs.length + n) * lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length + n < B)
    (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B)
    (hpointSize : Problem18ConcretePointStep20261002.size n
      (frobeniusDegree n d) (vs.length + n) ≤ slots n d vs.length reserve)
    (hpointMult : lenM n
      (Problem18ConcretePointStep20261002.E n (frobeniusDegree n d)) < B)
    (hdisjoint :
      Problem18ConcretePointInputLoader20261002.destination n
          (frobeniusDegree n d) (vs.length + n) +
          Problem18ConcretePointInputLoader20261002.words n
            (frobeniusDegree n d) (vs.length + n) ≤
        system n d vs.length reserve ∨
      system n d vs.length reserve +
          Problem18ConcretePointInputLoader20261002.words n
            (frobeniusDegree n d) (vs.length + n) ≤
        Problem18ConcretePointInputLoader20261002.destination n
          (frobeniusDegree n d) (vs.length + n)) :
    ∃ τ, Run B (program n d reserve vs.length Q) σ τ
        (cost F n d reserve vs.length Q) ∧
      Problem18ConcretePointStep20261002.Input F n (frobeniusDegree n d) B
        (frobeniusSystem Q d vs) τ ∧
      (τ.vars geoNames.z = 1 ↔ (finiteRationalDecide Q d vs).1 = true) ∧
      τ.vars geoNames.z ≤ 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ, hr₁, hans, hansB, hSξ, hzξ, hrowsξ, hi₁, ho₁⟩ :=
    Mathproof.Problem18ConcreteSolverSystemFrame20261002.decision_run_system
      F names names_valid geoNames geoNames_valid n d reserve Q B vs σ h
      hreserve hRB hmB hLoB
  let fs := frobeniusSystem Q d vs
  have hlen : fs.length = vs.length + n := by
    simp [fs, frobeniusSystem, coordinateSteps]
  have hsource : system n d vs.length reserve +
      Problem18ConcretePointInputLoader20261002.words n
        (frobeniusDegree n d) fs.length ≤ slots n d vs.length reserve := by
    rw [hlen]
    unfold Problem18ConcretePointInputLoader20261002.words
    rw [show lenD n (frobeniusDegree n d) = rowLength n d by rfl]
    unfold slots original
    omega
  have hword : Problem18ConcretePointInputLoader20261002.words n
      (frobeniusDegree n d) fs.length < B := by
    have hs := hSξ.slots_word
    omega
  have hcount : fs.length < B := by rw [hlen]; exact hRB
  have hrow : lenD n (frobeniusDegree n d) < B := by
    simpa [lenD, rowLength] using hLoB
  obtain ⟨τ, hr₂, hInput, hvars, hi₂, ho₂⟩ :=
    Problem18ConcretePointInputLoader20261002.run F n (frobeniusDegree n d) B
      (slots n d vs.length reserve) (system n d vs.length reserve) fs ξ hSξ
      hzξ
      (by
        intro u hu k hk
        simpa [fs, lenD, rowLength] using hrowsξ u hu ⟨k, hk⟩)
      hword (by simpa only [hlen] using hpointSize) hsource
      (by simpa only [hlen] using hdisjoint) hcount hpointMult hrow
  have hz : τ.vars geoNames.z = ξ.vars geoNames.z :=
    hvars geoNames.z (by decide) (by decide) (by decide)
  refine ⟨τ, ?_, hInput, ?_, ?_, hi₂.trans hi₁, ho₂.trans ho₁⟩
  · simpa only [program, cost, hlen] using hr₁.seq hr₂
  · rw [hz]
    exact hans
  · rw [hz]
    exact hansB

end
end Mathproof.Problem18P34Subfield20261003NConcreteDecisionPointBridge
end

-- Module 1323/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClausePointBridge
section
/-! Actual coefficient evaluation followed by decision and point-extractor loading. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteClausePointBridge
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18ConcreteSolverLayout20261002 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteFiniteParameterSolver (geoNames geoNames_valid)
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18P34Subfield20261003NConcreteClauseDecision
open Problem18ConcretePointStep20261002

noncomputable section

def anchor_m1322 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- Evaluate one eliminated clause, decide it, and retain its concrete Frobenius
system in the exact point-extractor ABI. -/
def program {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D Q : Nat) : Com :=
  .seq (clauseLoadCom (fieldMacros anchor_m1322) names.q names.fn.ci (.lit 5) (.lit (5 + c0))
      (.lit (inputBase cl D)) (lenD (m + 1) (clauseDeg cl))
      (clauseDeg cl) (sysExprs cl) 0)
    (.seq (Problem18ConcreteSolverSetup20261002.program
        (m + 1) (clauseDeg cl) (sysExprs cl).length (reserve cl D))
      (Problem18P34Subfield20261003NConcreteDecisionPointBridge.program
        (m + 1) (clauseDeg cl) (reserve cl D) (sysExprs cl).length Q))

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]
variable (F : FieldPresentation K)

def cost {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D : Nat) : Nat :=
  clauseLoadCost (fieldMacros F) (.lit 5) (.lit (5 + c0)) (.lit (inputBase cl D))
      (lenD (m + 1) (clauseDeg cl)) (clauseDeg cl) (sysExprs cl) 0 +
    19 + Problem18P34Subfield20261003NConcreteDecisionPointBridge.cost F
      (m + 1) (clauseDeg cl) (reserve cl D) (sysExprs cl).length (SolverSize.card K)

/-- Kernel-checked end-to-end bridge from runtime coefficient data to the
point-system consumed by the collision-Problem18P34Subfield20261003Semantics.child extractor. -/
theorem run {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) (D B : Nat)
    (a : Fin c0 → K) (σ : Env)
    (hS : Slots F canonical names.q.WS (Problem18P34Subfield20261003NConcreteClauseDecision.size cl D) B σ)
    (hz : val F canonical names.q.WS σ 0 = 0)
    (hQ : σ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl),
      polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F canonical names.q.WS σ (5 + i.val) = a i)
    (hwords : (sysExprs cl).length + (m + 1) +
      lenM (m + 1) (eliminantShift (m + 1) (clauseDeg cl)) +
      lenD (m + 1) (clauseDeg cl) +
      lenM (m + 1) (geoE (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) +
      rowLength (m + 1) (clauseDeg cl) < B)
    (htape : σ.InpBounded B)
    (hpointSize : Problem18ConcretePointStep20261002.size (m + 1)
      (frobeniusDegree (m + 1) (clauseDeg cl))
      (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
        ((clauseRows cl a).map Prod.fst)).length ≤
        Problem18P34Subfield20261003NConcreteClauseDecision.size cl D)
    (hpointMult : lenM (m + 1)
      (Problem18ConcretePointStep20261002.E (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl))) < B)
    (hdisjoint :
      Problem18ConcretePointInputLoader20261002.destination (m + 1)
          (frobeniusDegree (m + 1) (clauseDeg cl))
          (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
            ((clauseRows cl a).map Prod.fst)).length +
          Problem18ConcretePointInputLoader20261002.words (m + 1)
            (frobeniusDegree (m + 1) (clauseDeg cl))
            (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
              ((clauseRows cl a).map Prod.fst)).length ≤
        system (m + 1) (clauseDeg cl) (sysExprs cl).length (reserve cl D) ∨
      system (m + 1) (clauseDeg cl) (sysExprs cl).length (reserve cl D) +
          Problem18ConcretePointInputLoader20261002.words (m + 1)
            (frobeniusDegree (m + 1) (clauseDeg cl))
            (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
              ((clauseRows cl a).map Prod.fst)).length ≤
        Problem18ConcretePointInputLoader20261002.destination (m + 1)
          (frobeniusDegree (m + 1) (clauseDeg cl))
          (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
            ((clauseRows cl a).map Prod.fst)).length) :
    ∃ τ, Run B (program cl D (SolverSize.card K)) σ τ (cost F cl D) ∧
      Problem18ConcretePointStep20261002.Input F (m + 1)
        (frobeniusDegree (m + 1) (clauseDeg cl)) B
        (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
          ((clauseRows cl a).map Prod.fst)) τ ∧
      (τ.vars geoNames.z = 1 ↔ (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) ∧
      τ.vars geoNames.z ≤ 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hprefix : 5 + c0 + D ≤ inputBase cl D := by
    unfold inputBase original system temp2 temp1 residueBase coefficients query
    have hres : 5 + c0 + D ≤ reserve cl D := le_max_right _ _
    have hrs : reserve cl D ≤ source (m + 1) (clauseDeg cl)
        (sysExprs cl).length (reserve cl D) := le_max_left _ _
    omega
  have hfit : inputBase cl D + (sysExprs cl).length *
      lenD (m + 1) (clauseDeg cl) <
        Problem18P34Subfield20261003NConcreteClauseDecision.size cl D := by
    simpa only [Problem18P34Subfield20261003NConcreteClauseDecision.size, slots, inputBase] using
      Nat.lt_succ_self (inputBase cl D +
        (sysExprs cl).length * lenD (m + 1) (clauseDeg cl))
  have hciS : names.fn.ci ∉ regNames canonical := by decide
  have hciW : names.fn.ci ≠ names.q.WS := by decide
  obtain ⟨σ0, hr0, hS0, hrows0, hframe0, hreg0, -, hi0, ho0⟩ :=
    clauseRows_run (fieldMacros F) names.q names.fn.ci hciS hciW
      (.lit 5) (.lit (5 + c0)) (.lit (inputBase cl D)) [] (by simp)
      trivial trivial trivial cl a (D := D) le_rfl hprefix hS
      (evalB_lit (by omega)) (evalB_lit (by omega))
      (evalB_lit (by omega)) (by exact Nat.le_of_lt hfit) hb ha
  let vs := (clauseRows cl a).map Prod.fst
  have hvs : vs.length = (sysExprs cl).length := by
    simp [vs, clauseRows]
  have hz0 : val F canonical names.q.WS σ0 0 = 0 :=
    (hframe0 0 (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans hz
  have hQ0 : σ0.vars names.qr = SolverSize.card K :=
    (hreg0 names.qr names_valid.qr.1 (by decide)).trans hQ
  obtain ⟨σ1, hr1, hL1, -, hi1, ho1⟩ :=
    Problem18ConcreteSolverSetup20261002.setup_run F (m + 1) (clauseDeg cl)
      (reserve cl D) (SolverSize.card K) B vs σ0
      (by simpa only [hvs, Problem18P34Subfield20261003NConcreteClauseDecision.size] using hS0) hz0
      (by
        intro u hu k hk
        simpa only [vs, List.getElem_map, hvs, inputBase, lenD] using
          hrows0 u (by simpa only [vs, List.length_map] using hu) ⟨k, hk⟩)
      hQ0 hQB (by rw [hvs]; omega) (by omega) (by omega)
      (by simpa only [Env.InpBounded, hi0] using htape)
  have hreserve : Problem18P34Subfield20261003NConcreteFiniteParameterSolver.reserve
      (m + 1) (clauseDeg cl) vs.length ≤ reserve cl D := by
    rw [hvs]
    exact le_max_left _ _
  obtain ⟨τ, hr2, hInput, hans, hansB, hi2, ho2⟩ :=
    Problem18P34Subfield20261003NConcreteDecisionPointBridge.run F
      (m + 1) (clauseDeg cl) (reserve cl D) (SolverSize.card K) B vs σ1 hL1
      hreserve (by rw [hvs]; omega) (by omega) (by omega)
      (by
        simpa [vs, hvs, Problem18P34Subfield20261003NConcreteClauseDecision.size,
          frobeniusSystem, coordinateSteps, clauseRows] using hpointSize) hpointMult
      (by
        simpa [vs, hvs, frobeniusSystem, coordinateSteps, clauseRows] using
          hdisjoint)
  refine ⟨τ, ?_, ?_, ?_, hansB, hi2.trans (hi1.trans hi0),
    ho2.trans (ho1.trans ho0)⟩
  · simp only [program, cost]
    rw [clauseLoadCom_uniform anchor_m1322 F]
    simpa only [hvs, lenD, Nat.add_assoc] using hr0.seq (hr1.seq hr2)
  · simpa only [vs] using hInput
  · simpa only [Problem18P34Subfield20261003Semantics.clauseRun, vs] using hans

end
end Mathproof.Problem18P34Subfield20261003NConcreteClausePointBridge
end

-- Module 1333/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedStaticBounds
section
/-! Computed maxima for every finite, generated obligation of the fixed test. -/

set_option autoImplicit false

namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18P34Subfield20261003Semantics (SolverSize)

open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList_of_mem {x : Nat} :
    ∀ {xs : List Nat}, x ∈ xs → x ≤ maxList xs
  | [], h => by simp at h
  | y :: ys, h => by
      simp only [List.mem_cons] at h
      simp only [maxList]
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (le_maxList_of_mem h).trans (Nat.le_max_right _ _)

def depthValues (n d : Nat) : List Nat :=
  (patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).flatMap fun cl =>
      (sysExprs cl).flatMap fun p =>
        (rowExprs p (clauseDeg cl)).map polyDepth

def constValues (n d : Nat) : List Nat :=
  (patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).flatMap fun cl =>
      (sysExprs cl).flatMap fun p =>
        (rowExprs p (clauseDeg cl)).map constBound

def requiredDepth (n d : Nat) : Nat := maxList (depthValues n d)

def wordNeed {n d : Nat}
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int) : Nat :=
  (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
    lenM (pat.1 * boxSize n (cpE n d) + 1)
      (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
    lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
    lenM (pat.1 * boxSize n (cpE n d) + 1)
      (geoE (pat.1 * boxSize n (cpE n d) + 1)
        (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
    rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)

def wordValues (n d : Nat) : List Nat :=
  (patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).map fun cl => wordNeed pat cl

def requiredWord (n d : Nat) : Nat :=
  max (maxList (constValues n d)) (maxList (wordValues n d))

theorem depth_bound (n d : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat ∈ patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int)
    (hcl : cl ∈ clauses (qe (template n d pat)))
    (p : PolyExpr (Fin (boxSize n d * boxSize n d) ⊕
      Fin (pat.1 * boxSize n (cpE n d) + 1)) Int)
    (hp : p ∈ sysExprs cl)
    (e : PolyExpr (Fin (boxSize n d * boxSize n d)) Int)
    (he : e ∈ rowExprs p (clauseDeg cl)) :
    polyDepth e ≤ requiredDepth n d := by
  apply le_maxList_of_mem
  simp only [depthValues, List.mem_flatMap, List.mem_map]
  exact ⟨pat, hpat, cl, hcl, p, hp, e, he, rfl⟩

theorem const_bound_lt (n d B : Nat)
    (hB : requiredWord n d < B)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat ∈ patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int)
    (hcl : cl ∈ clauses (qe (template n d pat)))
    (p : PolyExpr (Fin (boxSize n d * boxSize n d) ⊕
      Fin (pat.1 * boxSize n (cpE n d) + 1)) Int)
    (hp : p ∈ sysExprs cl)
    (e : PolyExpr (Fin (boxSize n d * boxSize n d)) Int)
    (he : e ∈ rowExprs p (clauseDeg cl)) :
    constBound e < B := by
  have hm : constBound e ≤ maxList (constValues n d) := by
    apply le_maxList_of_mem
    simp only [constValues, List.mem_flatMap, List.mem_map]
    exact ⟨pat, hpat, cl, hcl, p, hp, e, he, rfl⟩
  have hmax := Nat.le_max_left (maxList (constValues n d)) (maxList (wordValues n d))
  exact lt_of_le_of_lt (hm.trans hmax) hB

theorem word_bound_lt (n d B : Nat)
    (hB : requiredWord n d < B)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat ∈ patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d * boxSize n d +
      pat.1 * boxSize n (cpE n d))) Int)
    (hcl : cl ∈ clauses (qe (template n d pat))) :
    wordNeed pat cl < B := by
  have hm : wordNeed pat cl ≤ maxList (wordValues n d) := by
    apply le_maxList_of_mem
    simp only [wordValues, List.mem_flatMap, List.mem_map]
    exact ⟨pat, hpat, cl, hcl, rfl⟩
  have hmax := Nat.le_max_right (maxList (constValues n d)) (maxList (wordValues n d))
  exact lt_of_le_of_lt (hm.trans hmax) hB

end Mathproof.Problem18P34Subfield20261003NConcreteFixedStaticBounds
end

-- Module 1334/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteClauseAutoPoint
section
/-! Constructive sufficient storage and word bounds for every collision clause.
The point workspace and copy separation are derived, not assumed by the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteClauseAutoPoint
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPGeometric20261001
open Problem18FiniteParameterDecision20261001 Problem18FixedComponentTest20261001
open Problem18QuantifierElimination20261001 Problem18ClaudeIMPClauseLoad20261001
open Problem18ClaudePolyExprCom20261001 Problem18ConcreteSolverLayout20261002
open Problem18P34Subfield20261003NConcreteFixedStaticBounds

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
    pointSize cl ≤ Problem18P34Subfield20261003NConcreteClauseDecision.reserve cl (depth cl) := by
  have h₁ : pointSize cl ≤ depth cl := Nat.le_max_right _ _
  have h₂ := Nat.le_max_right
    (Problem18P34Subfield20261003NConcreteFiniteParameterSolver.reserve (m+1) (clauseDeg cl) (sysExprs cl).length)
    (5+c+depth cl)
  change pointSize cl ≤ max _ _
  omega

theorem reserve_le_system (n d R S : Nat) : S ≤ system n d R S := by
  have h : S ≤ source n d R S := Nat.le_max_left _ _
  unfold system temp2 temp1 residueBase coefficients query
  omega

theorem point_size_le {c m : Nat} (cl : Clause (Fin (c+m)) Int) :
    pointSize cl ≤ Problem18P34Subfield20261003NConcreteClauseDecision.size cl (depth cl) := by
  have h := (point_le_reserve cl).trans (reserve_le_system (m+1) (clauseDeg cl)
    (sysExprs cl).length (Problem18P34Subfield20261003NConcreteClauseDecision.reserve cl (depth cl)))
  unfold Problem18P34Subfield20261003NConcreteClauseDecision.size slots original
  omega

theorem point_copy_disjoint {c m : Nat} (cl : Clause (Fin (c+m)) Int) :
    Problem18ConcretePointInputLoader20261002.destination (m+1) (pointDegree cl) (pointCount cl) +
      Problem18ConcretePointInputLoader20261002.words (m+1) (pointDegree cl) (pointCount cl) ≤
    system (m+1) (clauseDeg cl) (sysExprs cl).length
      (Problem18P34Subfield20261003NConcreteClauseDecision.reserve cl (depth cl)) := by
  have h := (point_le_reserve cl).trans (reserve_le_system (m+1) (clauseDeg cl)
    (sysExprs cl).length (Problem18P34Subfield20261003NConcreteClauseDecision.reserve cl (depth cl)))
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

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

/-- Actual clause evaluation, finite-field decision and point-system loading.
Storage separation and expression depth are computed from the clause itself. -/
theorem run (F : FieldPresentation K) {c m : Nat}
    (cl : Clause (Fin (c+m)) Int) (B : Nat) (a : Fin c → K) (σ : Env)
    (hS : Slots F canonical names.q.WS
      (Problem18P34Subfield20261003NConcreteClauseDecision.size cl (depth cl)) B σ)
    (hz : val F canonical names.q.WS σ 0 = 0)
    (hQ : σ.vars names.qr = SolverSize.card K) (hQB : SolverSize.card K < B)
    (hw : wordNeed cl < B)
    (ha : ∀ i : Fin c, val F canonical names.q.WS σ (5+i.val) = a i)
    (htape : σ.InpBounded B) :
    ∃ τ, Run B (Problem18P34Subfield20261003NConcreteClausePointBridge.program cl (depth cl) (SolverSize.card K))
        σ τ (Problem18P34Subfield20261003NConcreteClausePointBridge.cost F cl (depth cl)) ∧
      Problem18ConcretePointStep20261002.Input F (m+1) (pointDegree cl) B
        (frobeniusSystem (SolverSize.card K) (clauseDeg cl)
          ((clauseRows cl a).map Prod.fst)) τ ∧
      (τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z = 1 ↔
        (Problem18P34Subfield20261003Semantics.clauseRun cl a).1 = true) ∧
      τ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≤ 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  apply Problem18P34Subfield20261003NConcreteClausePointBridge.run F cl (depth cl) B a σ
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
end Mathproof.Problem18P34Subfield20261003NConcreteClauseAutoPoint
end

-- Module 1336/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedLevelRoutine
section
/-!
# Fixed-component routine package for the geometric level controller

The checked fixed-test program has an exact cost containing the reference
memory length.  This module replaces that state-dependent quantity by a
static, row-monotone memory cap and packages all remaining finite-profile
obligations in one honest certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseDecision
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
open Mathproof.Problem18P34Subfield20261003NConcreteFixedTestProgram
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18ConcreteSolverLayout20261002
open Mathproof.Problem18IndexedSequencers20261002
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18MacaulayAlgorithm20260930

noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

/-- Static code and resource data.  memoryCap d R is chosen before execution
and is monotone in the number of input rows. -/
structure Config where
  depth : Nat → Nat
  memoryCap : Nat → Nat → Nat
  memoryCap_mono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R'
  memoryBank : String
  layoutBank : String
  idx : String
  count : String
  clauseFlag : String
  patternFlag : String
  fixedFlag : String

structure Config.Valid (P : Config) : Prop where
  memory_name : P.memoryBank ≠ canonical.mem
  memory_scratch : P.memoryBank ≠ canonical.scratch
  layout_name : P.layoutBank ≠ canonical.mem
  layout_scratch : P.layoutBank ≠ canonical.scratch
  idx_count : P.idx ≠ P.count
  idx_protected : ∀ x ∈ protectedNames P.count, P.idx ≠ x
  count_fresh : P.count ∉ fixedTargets
  clause_flag :
    P.clauseFlag = Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z
  clause_pattern : P.clauseFlag ≠ P.patternFlag
  pattern_reg : P.patternFlag ∉ regNames canonical
  pattern_fixed : P.patternFlag ≠ P.fixedFlag
  fixed_reg : P.fixedFlag ∉ regNames canonical

def Config.program (P : Config) (n d : Nat) : Com :=
  Problem18P34Subfield20261003NConcreteFixedTestProgram.program n d (P.depth d)
    P.memoryBank P.layoutBank P.idx P.count P.clauseFlag P.patternFlag P.fixedFlag

/-- Monotonicity of the static indexed-sequencer cost. -/
theorem existsMappedCost_mono {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) →
      existsMappedCost f xs ≤ existsMappedCost g xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      have hx := h x List.mem_cons_self
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [existsMappedCost]
      omega

def clauseCostBound (F : FieldPresentation K) (D M : Nat)
    {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) : Nat :=
  22 + (12 * M + 6 + Problem18P34Subfield20261003NConcreteClauseDecision.cost F cl D)

def patternCostBound (F : FieldPresentation K) (n d D M : Nat)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) : Nat :=
  2 + existsMappedCost (clauseCostBound F D M)
    (clauses (qe (template n d pat)))

def fixedCostBound (F : FieldPresentation K) (n d D M : Nat) : Nat :=
  2 + existsMappedCost (patternCostBound F n d D M)
    (patterns (boxSize n (cpE n d)))

theorem clauseCostBound_mono (F : FieldPresentation K) (D : Nat) {M M' : Nat}
    (hM : M ≤ M') {c0 m : Nat} (cl : Clause (Fin (c0 + m)) Int) :
    clauseCostBound F D M cl ≤ clauseCostBound F D M' cl := by
  unfold clauseCostBound
  omega

theorem patternCostBound_mono (F : FieldPresentation K) (n d D : Nat)
    {M M' : Nat} (hM : M ≤ M')
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) :
    patternCostBound F n d D M pat ≤ patternCostBound F n d D M' pat := by
  unfold patternCostBound
  have h := existsMappedCost_mono
    (clauseCostBound F D M) (clauseCostBound F D M')
    (clauses (qe (template n d pat)))
    (fun cl _ => clauseCostBound_mono F D hM cl)
  omega

theorem fixedCostBound_mono (F : FieldPresentation K) (n d D : Nat)
    {M M' : Nat} (hM : M ≤ M') :
    fixedCostBound F n d D M ≤ fixedCostBound F n d D M' := by
  unfold fixedCostBound
  have h := existsMappedCost_mono
    (patternCostBound F n d D M) (patternCostBound F n d D M')
    (patterns (boxSize n (cpE n d)))
    (fun pat _ => patternCostBound_mono F n d D hM pat)
  omega

def Config.fixedCost (P : Config) (F : FieldPresentation K)
    (n d R : Nat) : Nat :=
  fixedCostBound F n d (P.depth d) (P.memoryCap d R)

theorem Config.fixedCost_mono (P : Config) (F : FieldPresentation K)
    (n d R R' : Nat) (hR : R ≤ R') :
    P.fixedCost F n d R ≤ P.fixedCost F n d R' :=
  fixedCostBound_mono F n d (P.depth d) (P.memoryCap_mono d R R' hR)

/-- All obligations that depend on the immutable reference state.  This is the
smallest direct certificate consumed by the checked fixed-test theorem after
register-name validity is moved to Config.Valid. -/
structure Reference (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)),
      Slots F canonical names.q.WS (size cl (P.depth d)) B ρ
  memory_words : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
    (ρ.arrs canonical.mem)[k] < B
  memory_length : (ρ.arrs canonical.mem).length ≤ P.memoryCap d rows.length
  count_value : ρ.vars P.count = (ρ.arrs canonical.mem).length
  seven : 7 < B
  image_bound : ∀ v ∈ image P.count ρ, v < B
  zero : val F canonical names.q.WS ρ 0 = 0
  cardinal : ρ.vars names.qr = SolverSize.card K
  cardinal_word : SolverSize.card K < B
  expressions : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)), ∀ p ∈ sysExprs cl,
      ∀ e ∈ rowExprs p (clauseDeg cl),
        polyDepth e ≤ P.depth d ∧ constBound e < B
  data : ∀ i : Fin (boxSize n d * boxSize n d),
    val F canonical names.q.WS ρ (5 + i.val) =
      flatData (rowData n d rows) i
  words : ∀ pat ∈ patterns (boxSize n (cpE n d)),
    ∀ cl ∈ clauses (qe (template n d pat)),
      (sysExprs cl).length + (pat.1 * boxSize n (cpE n d) + 1) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (eliminantShift (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl)) +
        lenD (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) +
        lenM (pat.1 * boxSize n (cpE n d) + 1)
          (geoE (pat.1 * boxSize n (cpE n d) + 1)
            (frobeniusDegree (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl))) +
        rowLength (pat.1 * boxSize n (cpE n d) + 1) (clauseDeg cl) < B
  tape : ρ.InpBounded B

/-- Current mutable state: the reference certificate is existentially hidden,
while Ready is exactly the invariant preserved by the concrete program. -/
def Loaded (P : Config) (F : FieldPresentation K) (n l d B : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  ∃ ρ, Reference P F n d B rows ρ ∧
    Ready F B ρ P.memoryBank P.layoutBank P.count σ

theorem patternCost_le_bound (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env)
    (href : Reference P F n d B rows ρ)
    (pat : Σ k : Nat, Fin k → Fin (boxSize n (cpE n d))) :
    Problem18P34Subfield20261003NConcreteFixedTestProgram.patternCost F ρ n d (P.depth d) pat ≤
      patternCostBound F n d (P.depth d) (P.memoryCap d rows.length) pat := by
  unfold Problem18P34Subfield20261003NConcreteFixedTestProgram.patternCost patternCostBound
  have hc : ∀ cl ∈ clauses (qe (template n d pat)),
      22 + (12 * (ρ.arrs canonical.mem).length + 6 +
        Problem18P34Subfield20261003NConcreteClauseDecision.cost F cl (P.depth d)) ≤
      clauseCostBound F (P.depth d) (P.memoryCap d rows.length) cl := by
    intro cl _
    unfold clauseCostBound
    have hm := href.memory_length
    omega
  have h := existsMappedCost_mono
    (fun cl => 22 + (12 * (ρ.arrs canonical.mem).length + 6 +
      Problem18P34Subfield20261003NConcreteClauseDecision.cost F cl (P.depth d)))
    (clauseCostBound F (P.depth d) (P.memoryCap d rows.length))
    (clauses (qe (template n d pat))) hc
  omega

theorem exactCost_le_fixedCost (P : Config) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (ρ : Env)
    (href : Reference P F n d B rows ρ) :
    2 + existsMappedCost
      (Problem18P34Subfield20261003NConcreteFixedTestProgram.patternCost F ρ n d (P.depth d))
      (patterns (boxSize n (cpE n d))) ≤
      P.fixedCost F n d rows.length := by
  unfold Config.fixedCost fixedCostBound
  have h := existsMappedCost_mono
    (Problem18P34Subfield20261003NConcreteFixedTestProgram.patternCost F ρ n d (P.depth d))
    (patternCostBound F n d (P.depth d) (P.memoryCap d rows.length))
    (patterns (boxSize n (cpE n d)))
    (fun pat _ => patternCost_le_bound P F n d B rows ρ href pat)
  omega

/-- Fixed-component execution with a state-independent, row-monotone cost.
This is the fixed_spec contract at one actual machine word bound B. -/
theorem fixed_spec_at_B (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (n d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (hload : Loaded P F n 1 d B rows σ) :
    ∃ τ, Run B (P.program n d) σ τ (P.fixedCost F n d rows.length) ∧
      τ.vars P.fixedFlag = (if (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 then 1 else 0) ∧
      Loaded P F n 1 d B rows τ := by
  obtain ⟨ρ, href, hready⟩ := hload
  obtain ⟨τ, hr, hready', hflag⟩ :=
    Problem18P34Subfield20261003NConcreteFixedTestProgram.run F n d (P.depth d) B rows
      P.memoryBank P.layoutBank P.idx P.count P.clauseFlag P.patternFlag P.fixedFlag
      ρ σ hready href.slots href.memory_words href.count_value
      hP.memory_name hP.memory_scratch hP.layout_name hP.layout_scratch
      hP.idx_count hP.idx_protected hP.count_fresh href.seven href.image_bound
      href.zero href.cardinal href.cardinal_word href.expressions href.data
      href.words href.tape hP.clause_flag hP.clause_pattern hP.pattern_reg
      hP.pattern_fixed hP.fixed_reg
  refine ⟨τ, hr.mono (exactCost_le_fixedCost P F n d B rows ρ href),
    hflag, ⟨ρ, href, hready'⟩⟩

/-- The level index is inert for the fixed test, exactly as required by
LevelRoutines.fixed_spec; it is retained here to make the adapter literal. -/
theorem fixed_spec (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (n d0 l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (hload : Loaded P F n (l + 1) d B rows σ) :
    ∃ τ, Run B (P.program n d) σ τ (P.fixedCost F n d rows.length) ∧
      τ.vars P.fixedFlag = (if (Problem18P34Subfield20261003Semantics.fixedTest n d rows).1 then 1 else 0) ∧
      Loaded P F n (l + 1) d B rows τ := by
  simpa only [Loaded] using fixed_spec_at_B P hP F n d B rows σ hload

end
end Mathproof.Problem18P34Subfield20261003NConcreteFixedLevelRoutine
end

-- Module 1337/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteFixedReferenceLoader
section
/-!
# B-independent certified banks for the fixed-component routine

The controller's `Loaded` predicate cannot mention the machine word bound `B`.
The threshold is therefore stored in an immutable one-cell bank, and the
certificate carries a family of concrete references above that threshold.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteFixedReferenceLoader
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteClauseBatch
open Mathproof.Problem18P34Subfield20261003NConcreteClauseSandbox
open Mathproof.Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18ComponentParameters20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

def thresholdValue (thresholdBank : String) (σ : Env) : Nat :=
  (σ.arrs thresholdBank).getD 0 0

/-- Bounded raw-row witness needed by the geometric-feasibility routine. -/
structure RawReady (F : FieldPresentation K) (q : RNames) (cn : CNames)
    (n d B : Nat) (rows : List (DenseInput n d K)) (S : Nat)
    (ρ : Env) : Prop where
  loaded : Mathproof.Problem18ClaudeIMPLoaded20261001.Loaded
    F canonical q cn d rows ρ
  slots : Slots F canonical q.WS S B ρ
  zero : val F canonical q.WS ρ 0 = 0
  workspace : rowStart (lenL n d (geoE n d))
      (rows.length * lenM n (geoE n d)) +
      rows.length * boxSize n d ≤ S
  separated : inStart (boxSize n d) 0 + rows.length * boxSize n d ≤
      rowStart (lenL n d (geoE n d))
        (rows.length * lenM n (geoE n d))
  rows_word : rows.length < B
  monomials_word : lenM n (geoE n d) < B
  dense_word : lenD n d < B
  rowsize_word : lenL n d (geoE n d) < B
  memory_words : ∀ k (hk : k < (ρ.arrs canonical.mem).length),
    (ρ.arrs canonical.mem)[k] < B

/-- `RawReady` depends only on the field layout, the two input-size
registers, canonical memory, scratch length, and input tape. -/
theorem RawReady.of_equiv
    {F : FieldPresentation K} {q : RNames} {cn : CNames}
    {n d B S : Nat} {rows : List (DenseInput n d K)} {ρ τ : Env}
    (h : RawReady F q cn n d B rows S ρ)
    (he : τ.vars canonical.e = ρ.vars canonical.e)
    (hp : τ.vars canonical.p = ρ.vars canonical.p)
    (hm : τ.vars canonical.modBase = ρ.vars canonical.modBase)
    (hx : τ.vars canonical.exp = ρ.vars canonical.exp)
    (hws : τ.vars q.WS = ρ.vars q.WS)
    (hN : τ.vars q.N = ρ.vars q.N)
    (hR : τ.vars cn.R = ρ.vars cn.R)
    (hmem : τ.arrs canonical.mem = ρ.arrs canonical.mem)
    (hscratch : (τ.arrs canonical.scratch).length =
      (ρ.arrs canonical.scratch).length)
    (hinp : τ.inp = ρ.inp) :
    RawReady F q cn n d B rows S τ := by
  have hval : ∀ s, val F canonical q.WS τ s = val F canonical q.WS ρ s := by
    intro s
    unfold val
    apply congrArg (Mathproof.Problem18IMPFieldPresentation20261001.decode F)
    funext i
    simp only [Mathproof.Problem18IMPFieldPresentation20261001.slice, hws, hmem]
  refine
    { loaded := ?_
      slots := ?_
      zero := by simpa [hval] using h.zero
      workspace := h.workspace
      separated := h.separated
      rows_word := h.rows_word
      monomials_word := h.monomials_word
      dense_word := h.dense_word
      rowsize_word := h.rowsize_word
      memory_words := ?_ }
  · refine ⟨?_, ?_, ?_⟩
    · rw [hN]
      exact h.loaded.1
    · rw [hR]
      exact h.loaded.2.1
    · intro t ht k
      rw [hval]
      exact h.loaded.2.2 t ht k
  · exact
      { base :=
          { names := h.slots.base.names
            degree := he.trans h.slots.base.degree
            prime := hp.trans h.slots.base.prime
            arithmetic_word := h.slots.base.arithmetic_word
            inverse_word := h.slots.base.inverse_word
            memory_word := by simpa [hmem] using h.slots.base.memory_word
            scratch_word := by
              rw [hscratch]
              exact h.slots.base.scratch_word
            scratch_fit := by
              rw [hscratch]
              exact h.slots.base.scratch_fit
            modulus_fit := by
              rw [hm, hmem]
              exact h.slots.base.modulus_fit
            modulus_value := by
              intro i
              rw [hm, hmem]
              exact h.slots.base.modulus_value i
            exp_word := by rw [hx]; exact h.slots.base.exp_word
            priv := h.slots.base.priv }
        ws_reg := h.slots.ws_reg
        fit := by rw [hws, hmem]; exact h.slots.fit
        modulus_apart := by rw [hm, hws]; exact h.slots.modulus_apart
        canon := by
          intro s hs
          intro i
          change (τ.arrs canonical.mem).getD
            (τ.vars q.WS + s * F.e + i.val) 0 < F.p
          rw [hws, hmem]
          exact h.slots.canon s hs i
        slots_word := h.slots.slots_word }
  · intro k hk
    have hk' : k < (ρ.arrs canonical.mem).length := by
      simpa only [hmem] using hk
    simpa only [hmem] using h.memory_words k hk'

/-- Executable raw-row snapshot.  Besides the row memory it records the one
layout image needed to decode that memory after a destructive routine. -/
def RestorableRawBank (P : Config) (F : FieldPresentation K) (cn : CNames)
    (thresholdBank rowCountBank rawRowsBank : String) (n l d : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  ∃ ρ : Env,
    (∀ B, thresholdValue thresholdBank σ < B →
      ∃ S, RawReady F names.q cn n d B rows S ρ) ∧
    σ.arrs rawRowsBank = ρ.arrs canonical.mem ∧
    σ.arrs P.layoutBank = image P.count ρ ∧
    ρ.vars P.count = (ρ.arrs canonical.mem).length ∧
    (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
    (σ.arrs canonical.scratch).length = (ρ.arrs canonical.scratch).length ∧
    σ.inp = ρ.inp ∧
    (σ.arrs rowCountBank)[0]? = some rows.length

def rawMaterializeCost (P : Config) (d R : Nat) : Nat :=
  12 * P.memoryCap d R + 33

theorem rawMaterializeCost_mono (P : Config) (d R R' : Nat) (h : R ≤ R') :
    rawMaterializeCost P d R ≤ rawMaterializeCost P d R' := by
  unfold rawMaterializeCost
  have := P.memoryCap_mono d R R' h
  omega

def CertifiedBankLoaded (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String) (n l d : Nat)
    (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  ∃ ρ : Env,
    (∀ B, thresholdValue thresholdBank σ < B →
      Reference P F n d B rows ρ) ∧
    σ.arrs P.memoryBank = ρ.arrs canonical.mem ∧
    σ.arrs P.layoutBank = image P.count ρ ∧
    (σ.arrs canonical.mem).length = (ρ.arrs canonical.mem).length ∧
    σ.inp = ρ.inp ∧
    (σ.arrs rowCountBank)[0]? = some rows.length ∧
    0 < (σ.arrs thresholdBank).length

/-- Exact details needed by the fixed adapter.  The materializer is a real
`skip` command because the immutable banks already form `Ready`. -/
def materializeProgram : Com := .skip

def materializeCost (_d _R : Nat) : Nat := 1

theorem materializeCost_mono (d R R' : Nat) (h : R ≤ R') :
    materializeCost d R ≤ materializeCost d R' := by
  rfl

theorem materialize_details
    (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String)
    (n l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : CertifiedBankLoaded P F rowCountBank thresholdBank n l d rows σ)
    (hbase : Base F canonical B σ)
    (hbound : thresholdValue thresholdBank σ < B) :
    ∃ ξ ρ, Run B materializeProgram σ ξ (materializeCost d rows.length) ∧
      Reference P F n d B rows ρ ∧
      Ready F B ρ P.memoryBank P.layoutBank P.count ξ ∧
      (ξ.arrs rowCountBank)[0]? = some rows.length ∧
      thresholdValue thresholdBank ξ < B := by
  obtain ⟨ρ, href, hm, hl, hml, hi, hrc, _⟩ := h
  refine ⟨σ, ρ, ?_, href B hbound, ?_, hrc, hbound⟩
  · simpa only [materializeProgram, materializeCost] using
      (Run.skip (B := B) (σ := σ))
  · exact
      { base := hbase
        memory := hm
        layout := hl
        memLength := hml
        input := hi }

/-- The compact form consumed by the fixed-component adapter. -/
theorem materialize_run
    (P : Config) (F : FieldPresentation K)
    (rowCountBank thresholdBank : String)
    (n l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : CertifiedBankLoaded P F rowCountBank thresholdBank n l d rows σ)
    (hbase : Base F canonical B σ)
    (hbound : thresholdValue thresholdBank σ < B) :
    ∃ ξ, Run B materializeProgram σ ξ (materializeCost d rows.length) ∧
      Loaded P F n l d B rows ξ ∧
      (ξ.arrs rowCountBank)[0]? = some rows.length ∧
      thresholdValue thresholdBank ξ < B := by
  obtain ⟨ξ, ρ, hr, href, hready, hrow, hthreshold⟩ :=
    materialize_details P F rowCountBank thresholdBank n l d B rows σ
      h hbase hbound
  exact ⟨ξ, hr, ⟨ρ, href, hready⟩, hrow, hthreshold⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteFixedReferenceLoader
end

-- Module 1338/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteRawBankInitializer
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteRawBankInitializer
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ConcreteLayoutBank20261002
open Mathproof.Problem18ConcreteScalarCell20261002
open Mathproof.Problem18ConcreteArrayBank20261002
open Mathproof.Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18P34Subfield20261003NConcreteFixedReferenceLoader
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCompress20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

def saveLayoutProgram (bank count : String) : Com :=
  .seq (.store bank (.lit 0) (.var canonical.e))
    (.seq (.store bank (.lit 1) (.var canonical.p))
      (.seq (.store bank (.lit 2) (.var canonical.modBase))
        (.seq (.store bank (.lit 3) (.var canonical.exp))
          (.seq (.store bank (.lit 4) (.var names.q.WS))
            (.seq (.store bank (.lit 5) (.var names.qr))
              (.store bank (.lit 6) (.var count)))))))

def savedLayout (bank count : String) (σ : Env) : Env :=
  ((((((σ.setArr bank 0 (σ.vars canonical.e)).setArr bank 1 (σ.vars canonical.p)).setArr
    bank 2 (σ.vars canonical.modBase)).setArr bank 3 (σ.vars canonical.exp)).setArr
    bank 4 (σ.vars names.q.WS)).setArr bank 5 (σ.vars names.qr)).setArr
    bank 6 (σ.vars count)

theorem saveLayout_run (bank count : String) (B : Nat) (σ : Env)
    (hlen : (σ.arrs bank).length = 7)
    (hbound : ∀ v ∈ image count σ, v < B)
    (hindex : 7 < B) :
    Run B (saveLayoutProgram bank count) σ (savedLayout bank count σ) 21 ∧
      (savedLayout bank count σ).arrs bank = image count σ ∧
      (∀ a, a ≠ bank → (savedLayout bank count σ).arrs a = σ.arrs a) ∧
      (savedLayout bank count σ).vars = σ.vars ∧
      (savedLayout bank count σ).inp = σ.inp ∧
      (savedLayout bank count σ).out = σ.out := by
  let σ1 := σ.setArr bank 0 (σ.vars canonical.e)
  let σ2 := σ1.setArr bank 1 (σ.vars canonical.p)
  let σ3 := σ2.setArr bank 2 (σ.vars canonical.modBase)
  let σ4 := σ3.setArr bank 3 (σ.vars canonical.exp)
  let σ5 := σ4.setArr bank 4 (σ.vars names.q.WS)
  let σ6 := σ5.setArr bank 5 (σ.vars names.qr)
  have h0 := Run.store (a := bank) (σ := σ)
    (evalB_lit (by omega : 0 < B))
    (evalB_var (hbound (σ.vars canonical.e) (by simp [image]))) (by omega : 0 < (σ.arrs bank).length)
  have h1 := Run.store (a := bank) (σ := σ1)
    (evalB_lit (by omega : 1 < B))
    (evalB_var (by simpa [σ1, vars_setArr] using hbound (σ.vars canonical.p) (by simp [image])))
    (by simpa [σ1, arrs_setArr] using (show 1 < (σ.arrs bank).length by omega))
  have h2 := Run.store (a := bank) (σ := σ2)
    (evalB_lit (by omega : 2 < B))
    (evalB_var (by simpa [σ2, σ1, vars_setArr] using hbound (σ.vars canonical.modBase) (by simp [image])))
    (by simpa [σ2, σ1, arrs_setArr] using (show 2 < (σ.arrs bank).length by omega))
  have h3 := Run.store (a := bank) (σ := σ3)
    (evalB_lit (by omega : 3 < B))
    (evalB_var (by simpa [σ3, σ2, σ1, vars_setArr] using hbound (σ.vars canonical.exp) (by simp [image])))
    (by simpa [σ3, σ2, σ1, arrs_setArr] using (show 3 < (σ.arrs bank).length by omega))
  have h4 := Run.store (a := bank) (σ := σ4)
    (evalB_lit (by omega : 4 < B))
    (evalB_var (by simpa [σ4, σ3, σ2, σ1, vars_setArr] using hbound (σ.vars names.q.WS) (by simp [image])))
    (by simpa [σ4, σ3, σ2, σ1, arrs_setArr] using (show 4 < (σ.arrs bank).length by omega))
  have h5 := Run.store (a := bank) (σ := σ5)
    (evalB_lit (by omega : 5 < B))
    (evalB_var (by simpa [σ5, σ4, σ3, σ2, σ1, vars_setArr] using hbound (σ.vars names.qr) (by simp [image])))
    (by simpa [σ5, σ4, σ3, σ2, σ1, arrs_setArr] using (show 5 < (σ.arrs bank).length by omega))
  have h6 := Run.store (a := bank) (σ := σ6)
    (evalB_lit (by omega : 6 < B))
    (evalB_var (by simpa [σ6, σ5, σ4, σ3, σ2, σ1, vars_setArr] using hbound (σ.vars count) (by simp [image])))
    (by simpa [σ6, σ5, σ4, σ3, σ2, σ1, arrs_setArr] using (show 6 < (σ.arrs bank).length by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [saveLayoutProgram, savedLayout, σ1, σ2, σ3, σ4, σ5, σ6,
      Expr.size, Nat.reduceAdd, vars_setArr] using
      h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6)))))
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < 7
    · interval_cases i <;> simp [savedLayout, image, hlen]
    · have hi' : 7 ≤ i := by omega
      have hl : ((savedLayout bank count σ).arrs bank).length = 7 := by
        simp [savedLayout, hlen]
      have hr : (image count σ).length = 7 := by simp [image]
      rw [List.getElem?_eq_none (by rw [hl]; exact hi'),
        List.getElem?_eq_none (by rw [hr]; exact hi')]
  · intro a ha
    simp [savedLayout, ha]
  · simp [savedLayout]
  · simp [savedLayout]
  · simp [savedLayout]

end
end Mathproof.Problem18P34Subfield20261003NConcreteRawBankInitializer
end

-- Module 1339/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteCollisionChildProgram
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18DenseMonomialEnumeration20260930 Problem18ConcreteSolverNames20261002
open Problem18ComponentParameters20261001
open Problem18ClaudeIMPSlots20261001 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18PointExtraction20261001
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18ConcretePointStep20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

/-- Number of quantified coordinates in a collision clause, including the
nonvanishing witness coordinate used by `extractPoint`. -/
def parameterCount {n d : Nat} (pc : Cand n d) : Nat :=
  pc.1.1 * childBox n d + 1

/-- The concrete finite-field system from which `Problem18P34Subfield20261003Semantics.childFrom` extracts its
parameter vector. -/
def pointSystem (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) :
    List (DenseInput (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) K) :=
  frobeniusSystem (SolverSize.card K) (clauseDeg pc.2)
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

/-- The output prefix containing the actual Problem18P34Subfield20261003Semantics.child coefficient vector. -/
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
      (Problem18P34Subfield20261003Semantics.childFrom n d a pc).1 = childRowsOf pc.1.1 (extracted F n d a pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hv,hi,ho⟩ :=
    Problem18ConcretePointLoop20261002.run_bounded F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d a pc) σ h
  refine ⟨τ,?_,hτ,?_,hi,ho⟩
  · simpa only [program,polynomialCost] using hr
  · unfold Problem18P34Subfield20261003Semantics.childFrom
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
Problem18P34Subfield20261003Semantics.child. This isolates the remaining selector/loading bridge from point
extraction and its cost. -/
theorem selected_child_run_bounded (n d B : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d)
    (hfind : (childCands n d).find? (fun pc =>
      (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1) = some pc)
    (σ : Env)
    (h : Input F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d (flatData (rowData n d rows)) pc) σ) :
    ∃ τ, Run B (program n d (flatData (rowData n d rows)) pc) σ τ
        (polynomialCost F n d (flatData (rowData n d rows)) pc) ∧
      Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
        (pointSystem n d (flatData (rowData n d rows)) pc) τ ∧
      (Problem18P34Subfield20261003Semantics.child n d rows).1 =
        childRowsOf pc.1.1
          (extracted F n d (flatData (rowData n d rows)) pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hrows,hi,ho⟩ := selected_candidate_run_bounded F n d B
    (flatData (rowData n d rows)) pc σ h
  refine ⟨τ,hr,hτ,?_,hi,ho⟩
  rw [show (Problem18P34Subfield20261003Semantics.child n d rows).1 =
      (Problem18P34Subfield20261003Semantics.childFrom n d (flatData (rowData n d rows)) pc).1 by
    simp only [Problem18P34Subfield20261003Semantics.child,hfind]]
  exact hrows

end
end Mathproof.Problem18P34Subfield20261003NConcreteCollisionChildProgram
end

-- Module 1340/1686: Mathproof.Meta.Problem18P34Subfield20261003NCFirstChildAssembly
section
/-!
Literal binding of the C-written Problem18P34Subfield20261003Semantics.child controller to existing executable IMP
routines. This file constructs program bodies, not the remaining child_spec.
No solver/point-extraction implementation is supplied as a hypothesis.
The only configurable inputs are static dimensions, depth and memory-bank names.
Field coefficients, characteristic, extension degree and cardinality are runtime data.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NCFirstChildAssembly
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18CollisionChild20261001
open Problem18FixedComponentTest20261001
open Problem18FiniteParameterDecision20261001

open Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPCompress20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929
open Problem18ClaudeIMPLoad20261001

noncomputable section

private def anchor_m1339 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def rawRowsBank : String := "P34.controller.rawRows"
def rowCountBank : String := "P34.controller.rowCount"

def restoreReference (P : Config) : Com :=
  .seq (Problem18ConcreteLayoutBank20261002.program P.layoutBank P.count)
    (Problem18ConcreteArrayCopy20261002.program P.memoryBank canonical.mem P.idx P.count)

def pointRows {n d : Nat} (pc : Cand n d) : Nat :=
  (sysExprs pc.2).length + (pc.1.1 * childBox n d + 1)

def extractCandidate {n d : Nat} (D : Nat) (pc : Cand n d) : Com :=
  let N := pc.1.1 * childBox n d + 1
  let e := frobeniusDegree N (clauseDeg pc.2)
  .seq (Problem18P34Subfield20261003NConcreteClausePointBridge.program pc.2 D 0)
    (Problem18ConcretePointLoop20261002.program N e (pointRows pc) N)

/-- Static finite dispatch: branches are actual project programs. -/
def dispatch : List Com → Nat → Expr → Com
  | [], _, _ => .skip
  | c :: cs, index, e => .ite (.eq e (.lit index)) c (dispatch cs (index + 1) e)

/- Complete C-authored scan/extract/pack/rebuild program, with all external calls
resolved to existing project implementations. Its memory and execution theorem
remains to be proved; this definition alone is not a package closure. -/

/-- The nominal Q parameter of the reused clause bridge is erased from its code:
the actual field cardinality is already read from the runtime layout. -/
theorem clause_bridge_code_uniform {c0 m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c0 + m)) Int)
    (D Q Q' : Nat) :
    Problem18P34Subfield20261003NConcreteClausePointBridge.program cl D Q =
      Problem18P34Subfield20261003NConcreteClausePointBridge.program cl D Q' := by
  rfl

/-- The C binding invokes exactly the previously proved selected-candidate
extractor, with no field-dependent program syntax or parameter-data oracle. -/
theorem extractCandidate_eq_certified
    {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]
    {n d : Nat} (D : Nat) (pc : Cand n d)
    (a : Fin (Problem18ComponentParameters20261001.boxSize n d *
      Problem18ComponentParameters20261001.boxSize n d) → K) :
    extractCandidate D pc =
      .seq (Problem18P34Subfield20261003NConcreteClausePointBridge.program pc.2 D (SolverSize.card K))
        (Problem18P34Subfield20261003NConcreteCollisionChildProgram.program n d a pc) := by
  have hlen : (Problem18P34Subfield20261003NConcreteCollisionChildProgram.pointSystem n d a pc).length =
      pointRows pc := by
    simp only [Problem18P34Subfield20261003NConcreteCollisionChildProgram.pointSystem,
      frobeniusSystem, List.length_append, List.length_map, coordinateSteps,
      List.length_finRange, clauseRows, pointRows,
      Problem18P34Subfield20261003NConcreteCollisionChildProgram.parameterCount]
  simp only [extractCandidate, Problem18P34Subfield20261003NConcreteCollisionChildProgram.program,
    hlen, Problem18P34Subfield20261003NConcreteCollisionChildProgram.parameterCount]
  rw [clause_bridge_code_uniform pc.2 D 0 (SolverSize.card K)]

end
end Mathproof.Problem18P34Subfield20261003NCFirstChildAssembly
end

-- Module 1341/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoCollision
section
/-! Concrete coefficient-to-Problem18P34Subfield20261003Semantics.child extraction with automatically sufficient
point workspace. This is a transitive P34 leaf, not the full machine theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoCollision
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003NConcreteCollisionChildProgram
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

/-- Only physical input/layout conditions; no execution or extraction oracle. -/
structure Input (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d) (σ : Env) : Prop where
  slots : Slots F canonical names.q.WS
    (Problem18P34Subfield20261003NConcreteClauseDecision.size pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)) B σ
  zero : val F canonical names.q.WS σ 0 = 0
  cardinal : σ.vars names.qr = SolverSize.card K
  cardinal_word : SolverSize.card K < B
  format_word : Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed pc.2 < B
  data : ∀ i : Fin (boxSize n d*boxSize n d),
    val F canonical names.q.WS σ (5+i.val) = flatData (rowData n d rows) i
  tape : σ.InpBounded B

def program {n d : Nat} (pc : Cand n d) : Com :=
  Problem18P34Subfield20261003NCFirstChildAssembly.extractCandidate
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2) pc

def cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d) : Nat :=
  Problem18P34Subfield20261003NConcreteClausePointBridge.cost F pc.2
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2) +
  polynomialCost F n d (flatData (rowData n d rows)) pc

/-- From the runtime coefficient block all the way to the selected collision
Problem18P34Subfield20261003Semantics.child's actual output coordinates, using the existing C-authored binding. -/
theorem selected_child_run (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d)
    (hfind : (childCands n d).find? (fun pc =>
      (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1) = some pc)
    (σ : Env) (h : Input F n d B rows pc σ) :
    ∃ τ, Run B (program pc) σ τ (cost F n d rows pc) ∧
      Problem18ConcretePointStep20261002.Input F (parameterCount pc)
        (Problem18FiniteParameterDecision20261001.frobeniusDegree (parameterCount pc)
          (clauseDeg pc.2)) B
        (pointSystem n d (flatData (rowData n d rows)) pc) τ ∧
      (Problem18P34Subfield20261003Semantics.child n d rows).1 = childRowsOf pc.1.1
        (extracted F n d (flatData (rowData n d rows)) pc τ) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ, hr₁, hInput, _, _, hi₁, ho₁⟩ :=
    Problem18P34Subfield20261003NConcreteClauseAutoPoint.run F pc.2 B
      (flatData (rowData n d rows)) σ h.slots h.zero h.cardinal h.cardinal_word
      h.format_word h.data h.tape
  obtain ⟨τ, hr₂, hτ, hrows, hi₂, ho₂⟩ :=
    selected_child_run_bounded F n d B rows pc hfind ξ hInput
  refine ⟨τ, ?_, hτ, hrows, hi₂.trans hi₁, ho₂.trans ho₁⟩
  rw [program, Problem18P34Subfield20261003NCFirstChildAssembly.extractCandidate_eq_certified
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2) pc
    (flatData (rowData n d rows))]
  exact hr₁.seq hr₂

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoCollision
end

-- Module 1342/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoScan
section
/-! Actual first-passing collision candidate scan. All candidate programs are
concrete prepared clause solvers; no predicate-testing oracle is supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoScan
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def index : String := "P34.autoChild.index"
def flag : String := Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z

def candidate {n d : Nat} (P : Config) (pc : Cand n d) : Com :=
  Problem18P34Subfield20261003NConcretePreparedClause.program pc.2
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)
    P.memoryBank P.layoutBank P.idx P.count

def program (P : Config) (n d : Nat) : Com :=
  Problem18FirstMappedScan20261002.program (candidate P) flag index 0 (childCands n d)

def candidateCost (F : FieldPresentation K) (ρ : Env) {n d : Nat} (pc : Cand n d) : Nat :=
  22+(12*(ρ.arrs canonical.mem).length+6+
    Problem18P34Subfield20261003NConcreteClauseDecision.cost F pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2))

def cost (F : FieldPresentation K) (ρ : Env) (n d : Nat) :=
  Problem18FirstMappedScan20261002.cost (candidateCost F ρ) (childCands n d)

/-- Concrete bank contents and sufficient finite-format bounds. These are
ordinary machine input conditions, not assumed candidate executions. -/
structure Reference (P : Config) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Prop where
  slots : ∀ pc∈childCands n d, Slots F canonical names.q.WS
    (Problem18P34Subfield20261003NConcreteClauseDecision.size pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)) B ρ
  memory_words : ∀ k (hk : k<(ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k]<B
  count : ρ.vars P.count=(ρ.arrs canonical.mem).length
  seven : 7<B
  image_bound : ∀ v∈image P.count ρ, v<B
  zero : val F canonical names.q.WS ρ 0=0
  cardinal : ρ.vars names.qr=SolverSize.card K
  cardinal_word : SolverSize.card K<B
  format_word : ∀ pc∈childCands n d, Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed pc.2<B
  data : ∀ i : Fin (boxSize n d*boxSize n d),
    val F canonical names.q.WS ρ (5+i.val)=flatData (rowData n d rows) i
  tape : ρ.InpBounded B
  candidates_word : (childCands n d).length<B
  descends : Descends rows

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ, Run B (program P n d) σ τ (cost F ρ n d) ∧
      Ready F B ρ P.memoryBank P.layoutBank P.count τ ∧
      τ.out=σ.out ∧
      (match Problem18FirstMappedScan20261002.select
        (fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1) 0 (childCands n d) with
        | none => τ.vars flag=0
        | some (j,_) => τ.vars flag=1 ∧ τ.vars index=j) := by
  have hC : ∀ pc∈childCands n d, ∀ ξ,
      (Ready F B ρ P.memoryBank P.layoutBank P.count ξ ∧ ξ.out=σ.out) →
      ∃ υ, Run B (candidate P pc) ξ υ (candidateCost F ρ pc) ∧
        (Ready F B ρ P.memoryBank P.layoutBank P.count υ ∧ υ.out=σ.out) ∧
        υ.vars flag=(if (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1 then 1 else 0) := by
    intro pc hpc ξ hξpair
    obtain ⟨hξ,houtξ⟩ := hξpair
    have hw := href.format_word pc hpc
    have hwords : Problem18P34Subfield20261003NConcreteClauseAutoPoint.words pc.2<B := by
      unfold Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed at hw
      have h := Nat.le_max_right
        (Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
          ((sysExprs pc.2).flatMap fun p =>
            (Problem18ClaudeIMPClauseLoad20261001.rowExprs p (clauseDeg pc.2)).map
              Problem18ClaudePolyExprCom20261001.constBound))
        (Problem18P34Subfield20261003NConcreteClauseAutoPoint.words pc.2+
          Problem18ClaudeIMPMacaulay20261001.lenM (pc.1.1*childBox n d+1)
            (Problem18ConcretePointStep20261002.E (pc.1.1*childBox n d+1)
              (Problem18P34Subfield20261003NConcreteClauseAutoPoint.pointDegree pc.2)))
      omega
    obtain ⟨υ,hr,ha,hv,hbase,hmem,hlay,hlen,hin,houtυ⟩ :=
      Problem18P34Subfield20261003NConcretePreparedClause.run F pc.2
        (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2) B
        (flatData (rowData n d rows)) P.memoryBank P.layoutBank P.idx P.count ρ ξ
        (href.slots pc hpc) hξ.base hξ.memory href.memory_words hξ.layout hξ.memLength
        href.count hP.memory_name hP.memory_scratch hP.layout_name hP.layout_scratch
        hP.idx_count hP.idx_protected hP.count_fresh href.seven href.image_bound
        href.zero href.cardinal href.cardinal_word
        (Problem18P34Subfield20261003NConcreteClauseAutoPoint.expression_bounds pc.2 B hw)
        href.data hwords href.tape hξ.input
    refine ⟨υ,?_,⟨⟨hbase,hmem,hlay,hlen,hin⟩,houtυ.trans houtξ⟩,?_⟩
    · simpa only [candidate,candidateCost,hξ.memory] using hr
    · change υ.vars flag=(if (Problem18P34Subfield20261003Semantics.clauseRun pc.2 (flatData (rowData n d rows))).1 then 1 else 0)
      by_cases hp : (Problem18P34Subfield20261003Semantics.clauseRun pc.2 (flatData (rowData n d rows))).1=true
      · simpa [flag,hp] using ha.mpr hp
      · have hn : υ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z ≠ 1 := fun he => hp (ha.mp he)
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        change υ.vars Problem18P34Subfield20261003NConcreteFiniteParameterSolver.geoNames.z=0
        omega

  obtain ⟨τ,hr,hτ,hout⟩ := Problem18FirstMappedScan20261002.run
    (α:=Cand n d) (B:=B) (flag:=flag) (index:=index)
    (I:=fun ξ => Ready F B ρ P.memoryBank P.layoutBank P.count ξ ∧ ξ.out=σ.out)
    (test:=candidate (n:=n) (d:=d) P) (testCost:=candidateCost F ρ (n:=n) (d:=d))
    (p:=fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1)
    (by have := href.seven; omega) (by decide)
    (fun ξ hξ v => ⟨Ready.setVar F hξ.1 (by decide) v,hξ.2⟩)
    (fun ξ hξ => ⟨Ready.setVar F hξ.1 (by decide) 0,hξ.2⟩)
    (childCands n d) 0 (by simpa using href.candidates_word) hC σ ⟨hready,rfl⟩
  refine ⟨τ,hr,hτ.1,hτ.2,?_⟩
  cases heq : Problem18FirstMappedScan20261002.select
      (fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1) 0 (childCands n d) with
  | none => simpa only [heq] using hout
  | some v => rcases v with ⟨j,pc⟩; simpa only [heq] using hout

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoScan
end

-- Module 1343/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoRestore
section
/-! Actual restoration of the selected candidate's coefficient workspace. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoRestore
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18MacaulayAlgorithm20260930
open Problem18IMPFieldPresentation20261001
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18FiniteParameterDecision20261001
open Problem18ConcreteSlotTransport20261002 Problem18ConcreteArrayBank20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def program (P : Config) : Com :=
  Problem18P34Subfield20261003NCFirstChildAssembly.restoreReference P

def cost (ρ : Env) := 22+(12*(ρ.arrs canonical.mem).length+6)

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18P34Subfield20261003NConcreteAutoScan.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (pc : Cand n d) (hpc : pc∈childCands n d) :
    ∃ τ, Run B (program P) σ τ (cost ρ) ∧
      Problem18P34Subfield20261003NConcreteAutoCollision.Input F n d B rows pc τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ₀ := restored P.layoutBank P.count ρ σ
  obtain ⟨hr₀,hkeys₀,harr₀,hin₀,hout₀⟩ :=
    Problem18ConcreteLayoutBank20261002.run P.layoutBank P.count B ρ σ
      hready.layout href.image_bound href.seven hP.count_fresh
  have hbank : σ₀.arrs P.memoryBank=ρ.arrs canonical.mem := by
    rw [harr₀,hready.memory]
  have hcount : σ₀.vars P.count=(σ₀.arrs P.memoryBank).length := by
    rw [hkeys₀ P.count (by simp [targets]),hbank,href.count]
  have hword : ∀ k (hk : k<(σ₀.arrs P.memoryBank).length),
      (σ₀.arrs P.memoryBank)[k]<B := by
    simpa only [hbank] using href.memory_words
  obtain ⟨τ,hr₁,hmem,harr,hvars,hin,hout⟩ :=
    copy_all P.memoryBank canonical.mem P.idx P.count hP.memory_name hP.idx_count B σ₀
      (by rw [hbank]; exact (href.slots pc hpc).base.memory_word)
      hcount (by rw [harr₀,hready.memory,hready.memLength]) hword
  have hkey : ∀ x∈protectedNames P.count,τ.vars x=ρ.vars x := by
    intro x hx
    rw [hvars x (hP.idx_protected x hx).symm]
    exact hkeys₀ x (by simpa [targets,protectedNames] using hx)
  have hmem' : τ.arrs canonical.mem=ρ.arrs canonical.mem := hmem.trans hbank
  have hs : Slots F canonical names.q.WS
      (Problem18P34Subfield20261003NConcreteClauseDecision.size pc.2
        (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)) B τ := by
    apply Slots.restoreMemoryFrom (href.slots pc hpc) hready.base
    · exact hkey canonical.e (by simp [protectedNames])
    · exact hkey canonical.p (by simp [protectedNames])
    · exact hkey canonical.modBase (by simp [protectedNames])
    · exact hkey canonical.exp (by simp [protectedNames])
    · exact hkey names.q.WS (by simp [protectedNames])
    · exact hmem'
    · rw [harr canonical.scratch (by decide),harr₀]
  have hval : ∀ s,val F canonical names.q.WS τ s=val F canonical names.q.WS ρ s := by
    intro s
    unfold val slice
    rw [hmem',hkey names.q.WS (by simp [protectedNames])]
  refine ⟨τ,?_,⟨hs,?_,?_,href.cardinal_word,href.format_word pc hpc,?_,?_⟩,
    hin.trans hin₀,hout.trans hout₀⟩
  · simpa only [program,Problem18P34Subfield20261003NCFirstChildAssembly.restoreReference,cost,hbank]
      using hr₀.seq hr₁
  · rw [hval]; exact href.zero
  · rw [hkey names.qr (by simp [protectedNames])]; exact href.cardinal
  · intro i; rw [hval]; exact href.data i
  · simpa only [Env.InpBounded,hin,σ₀,hin₀,hready.input] using href.tape

/-- Restoring and extracting the selected Problem18P34Subfield20261003Semantics.child is one actual program. -/
def extract {n d : Nat} (P : Config) (pc : Cand n d) : Com :=
  .seq (program P) (Problem18P34Subfield20261003NConcreteAutoCollision.program pc)

theorem extract_run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18P34Subfield20261003NConcreteAutoScan.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (pc : Cand n d) (hpc : pc∈childCands n d)
    (hfind : (childCands n d).find? (fun pc =>
      (Problem18P34Subfield20261003Semantics.candRun n d (Problem18FixedComponentTest20261001.flatData
        (Problem18FixedComponentTest20261001.rowData n d rows)) pc).1)=some pc) :
    ∃ τ, Run B (extract P pc) σ τ
        (cost ρ+Problem18P34Subfield20261003NConcreteAutoCollision.cost F n d rows pc) ∧
      Problem18ConcretePointStep20261002.Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (Problem18FixedComponentTest20261001.clauseDeg pc.2)) B
        (pointSystem n d (Problem18FixedComponentTest20261001.flatData
          (Problem18FixedComponentTest20261001.rowData n d rows)) pc) τ ∧
      (Problem18P34Subfield20261003Semantics.child n d rows).1=Problem18CollisionChild20261001.childRowsOf pc.1.1
        (Problem18P34Subfield20261003NConcreteCollisionChildProgram.extracted F n d
          (Problem18FixedComponentTest20261001.flatData
            (Problem18FixedComponentTest20261001.rowData n d rows)) pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr₁,hξ,hi₁,ho₁⟩ := run P hP F n d B rows ρ σ href hready pc hpc
  obtain ⟨τ,hr₂,hpoint,hrows,hi₂,ho₂⟩ :=
    Problem18P34Subfield20261003NConcreteAutoCollision.selected_child_run F n d B rows pc hfind ξ hξ
  exact ⟨τ,hr₁.seq hr₂,hpoint,hrows,hi₂.trans hi₁,ho₂.trans ho₁⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoRestore
end

-- Module 1344/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveWorkspaceRestore
section
/-! Restore the entire reserved workspace, not just the candidate's local prefix.
The reference is a saved concrete memory image; restoration is a counted IMP run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceRestore
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ConcreteArrayBank20261002 Problem18ConcreteSlotTransport20261002
open Problem18IMPFieldPresentation20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (S B : Nat)
    (ρ σ : Env) (hS : Slots F canonical names.q.WS S B ρ)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars P.count=(ρ.arrs canonical.mem).length)
    (hseven : 7 < B) (hi : ∀ v ∈ image P.count ρ, v < B)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ, Run B (Problem18P34Subfield20261003NConcreteAutoRestore.program P) σ τ
        (Problem18P34Subfield20261003NConcreteAutoRestore.cost ρ) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀ x ∈ protectedNames P.count, τ.vars x=ρ.vars x) ∧
      τ.arrs canonical.mem=ρ.arrs canonical.mem ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let σ₀ := restored P.layoutBank P.count ρ σ
  obtain ⟨hr₀,hkeys₀,harr₀,hin₀,hout₀⟩ :=
    Problem18ConcreteLayoutBank20261002.run P.layoutBank P.count B ρ σ
      hready.layout hi hseven hP.count_fresh
  have hbank : σ₀.arrs P.memoryBank=ρ.arrs canonical.mem := by
    rw [harr₀,hready.memory]
  obtain ⟨τ,hr₁,hmem,harr,hvars,hin,hout⟩ :=
    copy_all P.memoryBank canonical.mem P.idx P.count hP.memory_name hP.idx_count B σ₀
      (by rw [hbank]; exact hS.base.memory_word)
      (by rw [hkeys₀ P.count (by simp [targets]),hbank,hc])
      (by rw [harr₀,hready.memory,hready.memLength])
      (by simpa only [hbank] using hwords)
  have hkey : ∀ x ∈ protectedNames P.count,τ.vars x=ρ.vars x := by
    intro x hx
    rw [hvars x (hP.idx_protected x hx).symm]
    exact hkeys₀ x (by simpa [targets,protectedNames] using hx)
  have hmem' : τ.arrs canonical.mem=ρ.arrs canonical.mem := hmem.trans hbank
  refine ⟨τ,?_,?_,hkey,hmem',?_,hin.trans hin₀,hout.trans hout₀⟩
  · simpa only [Problem18P34Subfield20261003NConcreteAutoRestore.program,
      Problem18P34Subfield20261003NCFirstChildAssembly.restoreReference,
      Problem18P34Subfield20261003NConcreteAutoRestore.cost,hbank] using hr₀.seq hr₁
  · apply Slots.restoreMemoryFrom hS hready.base
    · exact hkey canonical.e (by simp [protectedNames])
    · exact hkey canonical.p (by simp [protectedNames])
    · exact hkey canonical.modBase (by simp [protectedNames])
    · exact hkey canonical.exp (by simp [protectedNames])
    · exact hkey names.q.WS (by simp [protectedNames])
    · exact hmem'
    · rw [harr canonical.scratch (by decide),harr₀]
  · intro a ha
    rw [harr a ha,harr₀]
end
end Mathproof.Problem18P34Subfield20261003NRecursiveWorkspaceRestore
end

-- Module 1345/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveRebase
section
/-! Stage a local block, restore the full global workspace, and reinstall the
block at the global origin. Both copies and the restore are real IMP commands. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveRebase
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSlotTransport20261002 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18RecursivePreparedCopy20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def stageBank : String := "P34.recursive.staged.digits"
def address (lo : Nat) : Expr :=
  .bin .add (.var names.q.WS) (.bin .mul (.lit lo) (.var canonical.e))
def digits (W : Nat) : Expr := .bin .mul (.lit W) (.var canonical.e)
def stage (lo W : Nat) : Com :=
  Problem18RecursivePreparedCopy20261002.program canonical.mem stageBank (address lo) (.lit 0) (digits W)
def install (lo W : Nat) : Com :=
  Problem18RecursivePreparedCopy20261002.program stageBank canonical.mem (.lit 0) (address lo) (digits W)
def program (P : Config) (lo W : Nat) : Com :=
  if W=0 then Problem18P34Subfield20261003NConcreteAutoRestore.program P else
    .seq (stage lo W) (.seq (Problem18P34Subfield20261003NConcreteAutoRestore.program P) (install lo W))
def cost (e M W : Nat) : Nat := 32*(W*e)+12*M+64

private theorem keys_fresh_m1344 (x : String)
    (hx : x ∈ [canonical.e,canonical.p,canonical.modBase,canonical.exp,names.q.WS]) : x ∉ work := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
private theorem independent_m1344 (lo W : Nat) :
    Independent (address lo) (.lit 0) (digits W) ∧
      Independent (.lit 0) (address lo) (digits W) := by
  constructor <;> intro x hx <;>
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    rcases hx with rfl|rfl|rfl|rfl <;> simp [address,digits,NoVar,ix,nr,sr,dr,names,canonical]

private theorem eval_address_m1344 (F : FieldPresentation K) {S B : Nat} {σ : Env}
    (hS : Slots F canonical names.q.WS S B σ) (lo : Nat) (hlo : lo ≤ S) :
    (address lo).evalB B σ=some (σ.vars names.q.WS+lo*F.e) := by
  have hf:=hS.fit
  have hm:=hS.base.memory_word
  have hs:=hS.slots_word
  have hl:=Nat.mul_le_mul_right F.e hlo
  have he : (Expr.var canonical.e).evalB B σ=some F.e := by
    calc
      _ = some (σ.vars canonical.e) := evalB_var (by rw [hS.base.degree]; exact e_lt F canonical hS.base)
      _ = some F.e := congrArg some hS.base.degree
  exact evalB_bin (evalB_var (by omega))
    (evalB_bin (evalB_lit (by omega)) he (by change lo*F.e < B; omega))
    (by change σ.vars names.q.WS+lo*F.e < B; omega)
private theorem eval_digits_m1344 (F : FieldPresentation K) {S B : Nat} {σ : Env}
    (hS : Slots F canonical names.q.WS S B σ) (W : Nat) (hW : W ≤ S) :
    (digits W).evalB B σ=some (W*F.e) := by
  have hf:=hS.fit
  have hm:=hS.base.memory_word
  have hs:=hS.slots_word
  have hl:=Nat.mul_le_mul_right F.e hW
  have he : (Expr.var canonical.e).evalB B σ=some F.e := by
    calc
      _ = some (σ.vars canonical.e) := evalB_var (by rw [hS.base.degree]; exact e_lt F canonical hS.base)
      _ = some F.e := congrArg some hS.base.degree
  exact evalB_bin (evalB_lit (by omega)) he (by change W*F.e < B; omega)

/-- Reconstruct the whole reserved workspace from any local extraction workspace.
The block is relocated through runtime origins, so no equality of origins is
assumed. The empty block executes only the restore, with no invalid address read. -/
theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (S T B lo W : Nat) (ρ σ : Env)
    (hglobal : Slots F canonical names.q.WS S B ρ)
    (hlocal : Slots F canonical names.q.WS T B σ)
    (hfit : lo+W ≤ S) (hlfit : W ≠ 0 → lo+W ≤ T)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars P.count=(ρ.arrs canonical.mem).length)
    (hseven : 7 < B) (himage : ∀ v ∈ image P.count ρ, v < B)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hstage : W*F.e ≤ (σ.arrs stageBank).length)
    (hstageMem : P.memoryBank ≠ stageBank) (hstageLayout : P.layoutBank ≠ stageBank) :
    ∃ τ, Run B (program P lo W) σ τ (cost F.e (ρ.arrs canonical.mem).length W) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀ k, k < W → val F canonical names.q.WS τ (lo+k)=val F canonical names.q.WS σ (lo+k)) ∧
      (∀ k, k < S → k < lo ∨ lo+W ≤ k → val F canonical names.q.WS τ k=val F canonical names.q.WS ρ k) ∧
      (∀ x ∈ protectedNames P.count, x ∉ work → τ.vars x=ρ.vars x) ∧
      (∀ a, a ≠ canonical.mem → a ≠ stageBank → τ.arrs a=σ.arrs a) ∧
      Problem18RecursiveMemoryWords20261002.Words B canonical.mem τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hρwords : Problem18RecursiveMemoryWords20261002.Words B canonical.mem ρ := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwords i hi
  by_cases hW : W=0
  · subst W
    obtain ⟨τ,hr,hs,hkeys,hm,ha,hi,ho⟩ :=
      Problem18P34Subfield20261003NRecursiveWorkspaceRestore.run P hP F S B ρ σ hglobal hwords hc hseven himage hready
    refine ⟨τ,?_,hs,by simp,?_,fun x hx _ => hkeys x hx,fun a h _ => ha a h,by simpa only [Problem18RecursiveMemoryWords20261002.Words,hm] using hρwords,hi,ho⟩
    · apply hr.mono
      simp only [cost,Problem18P34Subfield20261003NConcreteAutoRestore.cost,Nat.zero_mul,Nat.zero_add]
      omega
    · intro k _ _
      unfold val slice
      rw [hkeys names.q.WS (by simp [protectedNames]),hm]
  have hlfit:=hlfit hW
  have hL:=hlocal.fit
  have hM:=hlocal.base.memory_word
  have hmul:=Nat.mul_le_mul_right F.e hlfit
  rw [Nat.add_mul] at hmul
  let start:=σ.vars names.q.WS+lo*F.e
  have hword : ∀ j, j < W*F.e → (σ.arrs canonical.mem).getD (start+j) 0 < B := by
    intro j hj
    have hepos:=F.degree_pos
    have hk : j/F.e < W := (Nat.div_lt_iff_lt_mul hepos).mpr hj
    have hv:=hlocal.canon (lo+j/F.e) (by omega) ⟨j%F.e,Nat.mod_lt j hepos⟩
    change (σ.arrs canonical.mem).getD (σ.vars names.q.WS+(lo+j/F.e)*F.e+j%F.e) 0 < F.p at hv
    have heq : σ.vars names.q.WS+(lo+j/F.e)*F.e+j%F.e=start+j := by
      dsimp [start]; nlinarith [Nat.div_add_mod j F.e]
    rw [heq] at hv
    have hpB : F.p < B := by have := hlocal.base.arithmetic_word; nlinarith
    exact hv.trans hpB
  obtain ⟨ξ,hr1,hcopy1,_,ha1,hv1,hi1,ho1⟩ :=
    Problem18RecursivePreparedCopy20261002.run canonical.mem stageBank (address lo) (.lit 0) (digits W)
      B start 0 (W*F.e) σ (independent_m1344 lo W).1 (by decide)
      (eval_address_m1344 F hlocal lo (by omega)) (evalB_lit (by omega))
      (eval_digits_m1344 F hlocal W (by omega)) (by omega) (by dsimp [start]; omega) (by omega)
      (by dsimp [start]; omega) (by simpa using hstage) hword
  have hlocalξ : Slots F canonical names.q.WS T B ξ := by
    apply Slots.transport hlocal
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact hv1 _ (by decide)
    · exact ha1 _ (by decide)
    · exact ha1 _ (by decide)
  have hreadyξ : Ready F B ρ P.memoryBank P.layoutBank P.count ξ :=
    ⟨hlocalξ.base,(ha1 _ hstageMem).trans hready.memory,
      (ha1 _ hstageLayout).trans hready.layout,
      ((run_frame hr1).2.2.1 canonical.mem).trans hready.memLength,hi1.trans hready.input⟩
  obtain ⟨υ,hr2,hSυ,hkeyυ,hmemυ,ha2,hi2,ho2⟩ :=
    Problem18P34Subfield20261003NRecursiveWorkspaceRestore.run P hP F S B ρ ξ hglobal hwords hc hseven himage hreadyξ
  have hbank (j : Nat) (hj : j < W*F.e) :
      (υ.arrs stageBank).getD j 0=(σ.arrs canonical.mem).getD (start+j) 0 := by
    rw [ha2 stageBank (by decide)]
    simpa using hcopy1 j hj
  have hcan : ∀ k, k < W → Canonical F (fun i => (υ.arrs stageBank).getD (0+k*F.e+i.val) 0) := by
    intro k hk i
    have hj : k*F.e+i.val < W*F.e := by
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hh
      have := i.isLt
      omega
    simp only [Nat.zero_add]
    rw [hbank (k*F.e+i.val) hj]
    simpa [slice,start,Nat.add_mul,Nat.add_assoc] using hlocal.canon (lo+k) (by omega) i
  have hGF:=hSυ.fit
  have hGM:=hSυ.base.memory_word
  have hGmul:=Nat.mul_le_mul_right F.e hfit
  rw [Nat.add_mul] at hGmul
  have hstageυ : W*F.e ≤ (υ.arrs stageBank).length := by
    rw [(run_frame hr2).2.2.1 stageBank,(run_frame hr1).2.2.1 stageBank]
    exact hstage
  obtain ⟨τ,hr3,hcopy3,hout3,ha3,hv3,hi3,ho3⟩ :=
    Problem18RecursivePreparedCopy20261002.run stageBank canonical.mem (.lit 0) (address lo) (digits W)
      B 0 (υ.vars names.q.WS+lo*F.e) (W*F.e) υ (independent_m1344 lo W).2 (by decide)
      (evalB_lit (by omega)) (eval_address_m1344 F hSυ lo (by omega))
      (eval_digits_m1344 F hSυ W (by omega)) (by omega) (by omega) (by omega)
      (by simpa using hstageυ) (by omega) (by
        intro j hj
        simpa only [Nat.zero_add,hbank j hj] using hword j hj)
  have hf:=Problem18RecursiveSlotInstall20261002.slots_of_copy F canonical names.q.WS
    S B lo W 0 stageBank υ τ hSυ hfit hcan
    (fun x hx => hv3 x (keys_fresh_m1344 x hx)) ((run_frame hr3).2.2.1 canonical.mem)
    (ha3 _ (by decide)) hcopy3 hout3
  have hυwords : Problem18RecursiveMemoryWords20261002.Words B canonical.mem υ := by
    simpa only [Problem18RecursiveMemoryWords20261002.Words,hmemυ] using hρwords
  refine ⟨τ,?_,hf.1,?_,?_,?_,?_,Problem18RecursiveMemoryWords20261002.run_words hr3 canonical.mem hυwords,hi3.trans (hi2.trans hi1),ho3.trans (ho2.trans ho1)⟩
  · rw [program,if_neg hW]
    apply (hr1.seq (hr2.seq hr3)).mono
    simp only [address,digits,Expr.size,Problem18P34Subfield20261003NConcreteAutoRestore.cost,cost]
    omega
  · intro k hk
    rw [hf.2.1 k hk]
    unfold val
    congr 1
    funext i
    have hj : k*F.e+i.val < W*F.e := by
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at hh
      have := i.isLt
      omega
    simp only [Nat.zero_add]
    rw [hbank (k*F.e+i.val) hj]
    simp [slice,start,Nat.add_mul,Nat.add_assoc]
  · intro k hk ho
    rw [hf.2.2 k hk ho]
    unfold val slice
    rw [hkeyυ names.q.WS (by simp [protectedNames]),hmemυ]
  · intro x hx hwork
    rw [hv3 x hwork,hkeyυ x hx]
  · intro a ham has
    rw [ha3 a ham,ha2 a ham,ha1 a has]
end
end Mathproof.Problem18P34Subfield20261003NRecursiveRebase
end

-- Module 1346/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveRawRebuild
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveRawRebuild
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003NRecursiveRebase
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]
abbrev cn := Problem18P34Subfield20261003NConcreteFixedDataLoader.cn

def program (P : Config) (n d R : Nat) : Com :=
  .seq (Problem18P34Subfield20261003NRecursiveRebase.program P (inStart (boxSize n d) 0) (R*boxSize n d))
    (.seq (.assign names.q.N (.lit (boxSize n d))) (.assign cn.R (.lit R)))
def cost (e M n d R : Nat) := Problem18P34Subfield20261003NRecursiveRebase.cost e M (R*boxSize n d)+4

/-- Actual Problem18P34Subfield20261003Semantics.child raw rows installed in the global reserved workspace. -/
theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K)
    (S T B n d R : Nat) (rows : List (DenseInput n d K)) (ρ σ : Env)
    (hR : rows.length=R) (hload : Loaded F canonical names.q cn d rows σ)
    (hglobal : Slots F canonical names.q.WS S B ρ)
    (hlocal : Slots F canonical names.q.WS T B σ)
    (hzero : val F canonical names.q.WS ρ 0=0)
    (hfit : inStart (boxSize n d) R ≤ S)
    (hlfit : R*boxSize n d ≠ 0 → inStart (boxSize n d) R ≤ T)
    (hwords : ∀ k (hk : k < (ρ.arrs canonical.mem).length), (ρ.arrs canonical.mem)[k] < B)
    (hc : ρ.vars P.count=(ρ.arrs canonical.mem).length)
    (hseven : 7 < B) (himage : ∀ v ∈ image P.count ρ, v < B)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hstage : (R*boxSize n d)*F.e ≤ (σ.arrs stageBank).length)
    (hstageMem : P.memoryBank ≠ stageBank) (hstageLayout : P.layoutBank ≠ stageBank)
    (hRB : R < B) (hNB : boxSize n d < B) :
    ∃ τ, Run B (program P n d R) σ τ (cost F.e (ρ.arrs canonical.mem).length n d R) ∧
      Loaded F canonical names.q cn d rows τ ∧
      Slots F canonical names.q.WS S B τ ∧ val F canonical names.q.WS τ 0=0 ∧
      (∀ a, a ≠ canonical.mem → a ≠ stageBank → τ.arrs a=σ.arrs a) ∧
      Problem18RecursiveMemoryWords20261002.Words B canonical.mem τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hshape : inStart (boxSize n d) 0+R*boxSize n d=inStart (boxSize n d) R := by
    unfold inStart; omega
  obtain ⟨ξ,hr,hS,hcopy,hframe,hkeys,ha,hwordξ,hi,ho⟩ :=
    Problem18P34Subfield20261003NRecursiveRebase.run P hP F S T B (inStart (boxSize n d) 0)
      (R*boxSize n d) ρ σ hglobal hlocal (hshape ▸ hfit)
      (fun h => hshape ▸ hlfit h) hwords hc hseven himage hready hstage hstageMem hstageLayout
  let ξ1:=ξ.setVar names.q.N (boxSize n d)
  let τ:=ξ1.setVar cn.R R
  have hr1 : Run B (.assign names.q.N (.lit (boxSize n d))) ξ ξ1 2 := Run.assign (evalB_lit hNB)
  have hr2 : Run B (.assign cn.R (.lit R)) ξ1 τ 2 := Run.assign (evalB_lit hRB)
  have hs1:=hS.setVar F canonical (x:=names.q.N) (by decide) (by decide) (boxSize n d)
  have hs2:=hs1.setVar F canonical (x:=cn.R) (by decide) (by decide) R
  have hv (j : Nat) : val F canonical names.q.WS τ j=val F canonical names.q.WS ξ j := by
    dsimp [τ,ξ1]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide)]
  refine ⟨τ,hr.seq (hr1.seq hr2),?_,hs2,?_,ha,hwordξ,hi,ho⟩
  · refine ⟨by simp [τ,ξ1,cn,Problem18P34Subfield20261003NConcreteFixedDataLoader.cn,names],by simp [τ,hR],?_⟩
    intro t ht j
    have htR : t < R := by omega
    have hj:=j.isLt
    have hidx : t*boxSize n d+j.val < R*boxSize n d := by
      have hh:=Nat.mul_le_mul_right (boxSize n d) (Nat.succ_le_of_lt htR)
      rw [Nat.succ_mul] at hh
      omega
    have haddr : inStart (boxSize n d) t+j.val=inStart (boxSize n d) 0+(t*boxSize n d+j.val) := by
      unfold inStart; omega
    rw [hv,haddr,hcopy _ hidx,← haddr]
    exact hload.2.2 t ht j
  · rw [hv,hframe 0 (by unfold inStart rowStart at hfit; omega) (Or.inl (by unfold inStart rowStart; omega))]
    exact hzero
end
end Mathproof.Problem18P34Subfield20261003NRecursiveRawRebuild
end

-- Module 1347/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveFixedData
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveFixedData
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001 Problem18ComponentParameters20261001
open Problem18ClaudeIMPChosenPrefix20261002 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPRowGather20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ConcreteSolverNames20261002 Problem18FixedComponentTest20261001
open Problem18PolynomialCompression20261001 Problem18DenseMonomialEnumeration20260930
open Problem18EffectiveEliminationBackend20261001 Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929
noncomputable section

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

open Problem18P34Subfield20261003NConcreteFixedDataLoader
variable (F : FieldPresentation K)

/-! The existing coefficient-loader proof, with its already-proved zero-slot
frame exposed for recursive reconstruction. The executed program is unchanged. -/
theorem run_from_compressed (n d B Sn : Nat) (rows : List (DenseInput n d K))
    (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : σ.vars names.q.N=boxSize n d)
    (hcomp : (compress rows).1=
      chosenOf (val F canonical names.q.WS σ) (boxSize n d) (σ.vars cn.cc))
    (hcount : σ.vars cn.cc ≤ boxSize n d)
    (hfit : inStart (boxSize n d) (σ.vars cn.cc) ≤ Sn)
    (hsquare : 5+boxSize n d*boxSize n d ≤ Sn)
    (hNB : boxSize n d<B) :
    ∃τ,Run B (program F n d) σ τ (cost F n d (σ.vars cn.cc)) ∧
      Slots F canonical names.q.WS Sn B τ ∧
      (∀r:Fin (boxSize n d),∀j:Fin (boxSize n d),
        val F canonical names.q.WS τ
          (5+r.val*boxSize n d+j.val)=rowData n d rows r j) ∧
      (∀i:Fin (boxSize n d*boxSize n d),
        val F canonical names.q.WS τ (5+i.val)=flatData (rowData n d rows) i) ∧
      val F canonical names.q.WS τ 0=0 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let N:=boxSize n d
  let c:=σ.vars cn.cc
  have hNdef : N = boxSize n d := rfl
  have hcdef : c = σ.vars cn.cc := rfl
  have hSnB : Sn<B:=hS.slots_word
  have h5B : 5<B:=by omega
  have hsqB : N*N<B:=by rw [hNdef]; omega
  have hcB : c<B:=by rw [hcdef]; omega
  have hfitNc : inStart N c ≤ Sn := by simpa [hNdef, hcdef] using hfit
  have hindex (r j : Fin (boxSize n d)) : r.val*boxSize n d+j.val < boxSize n d*boxSize n d := by
    have h1:=Nat.add_lt_add_left j.isLt (r.val*boxSize n d)
    have h2:=Nat.mul_le_mul_right (boxSize n d) (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at h2
    omega
  have hq:=names_valid.q
  have hf:=fillNames_valid
  have hg:=gatherNames_valid
  have hbankS : fillNames.bank∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hbankW : fillNames.bank≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  have hLrS : fillNames.Lr∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hLrW : fillNames.Lr≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  let σ0:=(σ.setVar fillNames.bank 5).setVar fillNames.Lr (N*N)
  have hr0 : Run B (setupFill N) σ σ0 4 := by
    have h1:=Run.assign (B:=B) (σ:=σ) (x:=fillNames.bank) (evalB_lit h5B)
    have h2:=Run.assign (B:=B) (σ:=σ.setVar fillNames.bank 5)
      (x:=fillNames.Lr) (evalB_lit hsqB)
    simpa [setupFill,σ0] using h1.seq h2
  have hS0 : Slots F canonical names.q.WS Sn B σ0:=
    (hS.setVar F canonical hbankS hbankW 5).setVar F canonical hLrS hLrW (N*N)
  have hv0 (s:Nat) : val F canonical names.q.WS σ0 s=val F canonical names.q.WS σ s:=by
    dsimp [σ0];rw [val_setVar F canonical hLrW,val_setVar F canonical hbankW]
  have hb0 : σ0.vars fillNames.bank=5:=by
    simp [σ0,fillNames]
  have hL0 : σ0.vars fillNames.Lr=N*N:=by simp [σ0]
  obtain ⟨σ1,hr1,hS1,hzero,hframe1,hvars1,harr1,hi1,ho1⟩:=
    fill_run names.q fillNames
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hS0 hb0 hL0 (by omega)
  have hN1 : σ1.vars names.q.N = N := by
    rw [hvars1 names.q.N (show names.q.N ≠ fillNames.k by decide)
      (show names.q.N ≠ fillNames.ci by decide)]
    have hk : names.q.N ≠ fillNames.Lr := by decide
    have hb : names.q.N ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hN.trans hNdef.symm
  have hcc1 : σ1.vars cn.cc = c := by
    rw [hvars1 cn.cc (show cn.cc ≠ fillNames.k by decide)
      (show cn.cc ≠ fillNames.ci by decide)]
    have hk : cn.cc ≠ fillNames.Lr := by decide
    have hb : cn.cc ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hcdef.symm
  have hcN0 : c ≤ N := by simpa only [c, N] using hcount
  have hchosen1 : (compress rows).1 = chosenOf (val F canonical names.q.WS σ1) N c := by
    rw [hcomp]
    apply chosenOf_congr
    intro s hs k hk
    have hs' : s < c := by simpa only [c] using hs
    have hk' : k < N := by simpa only [N] using hk
    have hsc : stStart N s + k < inStart N c := by
      calc
        stStart N s + k < stStart N s + N := Nat.add_lt_add_left hk' _
        _ ≤ stStart N c := by unfold stStart; nlinarith
        _ ≤ inStart N c := by unfold stStart inStart rowStart; nlinarith
    rw [hframe1 _ (lt_of_lt_of_le hsc hfitNc)
      (Or.inr (by unfold stStart rowStart; omega)), ← hv0]
  obtain ⟨σ2,hr2,hS2,hrows2,hframe2,hN2,hcc2,hvars2,harr2,hi2,ho2⟩ :=
    chosen_run_canonical (F:=F) names.q hq cn.cc chosenT chosenSrc chosenDst
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | rfl <;> decide)
      (by decide) hS1 hN1 hcc1 hcN0 (by simpa only [N, c] using hfit)
  have hlen : (compress rows).1.length = c := by
    rw [hchosen1, chosenOf_length]
  let σ3 := ((σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0)).setVar gatherNames.oB 5
  have hr3 : Run B (setupGather N) σ2 σ3 6 := by
    have hR := Run.assign (B:=B) (σ:=σ2) (x:=gatherNames.R)
      (show (Expr.var cn.cc).evalB B σ2 = some c from by
        have he := evalB_var (show σ2.vars cn.cc < B by rw [hcc2]; exact hcB)
        simpa only [hcc2] using he)
    have hinB : inStart N 0 < B := by
      apply lt_of_le_of_lt (b := Sn) _ hSnB
      exact (by
        calc
          inStart N 0 ≤ inStart N c := by unfold inStart; omega
          _ ≤ Sn := hfitNc)
    have hi := Run.assign (B:=B) (σ:=σ2.setVar gatherNames.R c)
      (x:=gatherNames.inB) (evalB_lit hinB)
    have ho := Run.assign (B:=B)
      (σ:=(σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0))
      (x:=gatherNames.oB) (evalB_lit h5B)
    simpa [setupGather, σ3] using hR.seq (hi.seq ho)
  have hS3 : Slots F canonical names.q.WS Sn B σ3 := by
    refine ((hS2.setVar F canonical (hg.avoid _ (by simp [gatherNames,MNames.list]))
      (by decide) c).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) (inStart N 0)).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) 5
  have hNpos : 0 < N := by
    rw [hNdef]
    exact (by simp [boxSize, boundedExponents_length])
  have hz3 : val F canonical names.q.WS σ3 0 = 0 := by
    dsimp [σ3]
    rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
    rw [hframe2 0 (by omega) (Or.inl (by unfold inStart rowStart; omega))]
    rw [hframe1 0 (by omega) (Or.inl (by omega)), hv0]
    exact hz
  have hLd : (boundedExponents n d).length = N := by rfl
  obtain ⟨τ,hr4,hSτ,hout,hframe4,hvars4,harr4,hi4,ho4⟩ :=
    target_run (fieldMacros F) names.q gatherNames hg n d d (compress rows).1
      (B:=B) (Sn:=Sn) (iv:=inStart N 0) (ov:=5) (σ:=σ3) hS3 hz3
      (by simp [σ3, gatherNames, hlen]) (by simp [σ3, gatherNames])
      (by simp [σ3, gatherNames]) (by omega)
      (by
        rw [hlen]
        change 5 + c * N ≤ inStart N 0
        unfold inStart rowStart
        nlinarith)
      (by
        rw [hlen]
        change inStart N 0 + c * N ≤ Sn
        simpa [inStart] using hfitNc)
      (by rw [hlen]; exact hcB) (by exact hNB)
      (by exact hNB)
      (by
        intro u hu k hk
        dsimp [σ3]
        rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
          val_setVar F canonical (by decide)]
        have huC : u < c := by simpa only [hlen] using hu
        have hh := hrows2 u huC ⟨k, hk⟩
        have hget := getElem_congr_coll (c := (compress rows).1)
          (d := chosenOf (val F canonical names.q.WS σ1) N c)
          (i := u) (w := hu) hchosen1
        rw [← hget] at hh
        simpa [inStart, Nat.add_assoc] using hh)
  have hdata : ∀ r : Fin (boxSize n d), ∀ j : Fin (boxSize n d),
      val F canonical names.q.WS τ (5 + r.val * boxSize n d + j.val) =
        rowData n d rows r j := by
    intro r j
    by_cases hr : r.val < c
    · rw [hout r.val (by simpa only [hlen] using hr) j, targetRow_self]
      rw [rowData_of_lt n d rows r (by simpa only [hlen] using hr)]
    · have hidx := hindex r j
      have haddr : 5 + r.val * boxSize n d + j.val < Sn := by omega
      have houtside : 5 + (compress rows).1.length * (boundedExponents n d).length ≤
          5 + r.val * boxSize n d + j.val := by
        rw [hlen]
        calc
          5 + c * (boundedExponents n d).length ≤
              5 + r.val * (boundedExponents n d).length + j.val := by
            have hm := Nat.mul_le_mul_right (boundedExponents n d).length
              (Nat.le_of_not_gt hr)
            omega
          _ = 5 + r.val * boxSize n d + j.val := rfl
      rw [hframe4 _ haddr (Or.inr houtside)]
      dsimp [σ3]
      rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
        val_setVar F canonical (by decide)]
      rw [hframe2 _ haddr (Or.inl (by
        unfold inStart rowStart
        dsimp only [N]
        omega))]
      have hzv := hzero (r.val * N + j.val) (by simpa only [N] using hidx)
      rw [show 5 + r.val * boxSize n d + j.val = 5 + (r.val * N + j.val) by
        dsimp only [N]; omega]
      rw [hzv]
      rw [rowData_of_ge n d rows r (by simpa only [hlen] using hr)]
      simp
  have hzτ : val F canonical names.q.WS τ 0=0 := by
    rw [hframe4 0 (by omega) (Or.inl (by omega))]
    exact hz3
  refine ⟨τ, ?_, hSτ, hdata, ?_, hzτ,
    hi4.trans (by simp [σ3, hi2, hi1, σ0]),
    ho4.trans (by simp [σ3, ho2, ho1, σ0])⟩
  · simpa only [program, cost, N, c, hlen, Nat.add_assoc] using
      hr0.seq (hr1.seq (hr2.seq (hr3.seq hr4)))
  · intro i
    let p := finProdFinEquiv.symm i
    have hi : i.val = p.1.val * boxSize n d + p.2.val := by
      have hh := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
      simpa [finProdFinEquiv, p, Nat.add_comm, Nat.mul_comm] using hh.symm
    change val F canonical names.q.WS τ (5 + i.val) = rowData n d rows p.1 p.2
    rw [hi]
    simpa only [Nat.add_assoc] using hdata p.1 p.2

end
end Mathproof.Problem18P34Subfield20261003NRecursiveFixedData
end

-- Module 1348/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteStaticDispatch
section
/-! Kernel-checked execution of the C binding's finite static dispatch. -/
set_option autoImplicit false
namespace Mathproof.Problem18P34Subfield20261003NConcreteStaticDispatch
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34Subfield20261003NCFirstChildAssembly

def cost (cs : List Com) (t : Nat) := 4*cs.length+t

theorem run (B : Nat) (cs : List Com) (i k : Nat) (e : Expr) (c : Com)
    (σ τ : Env) (t : Nat) (he : e.evalB B σ=some (i+k))
    (hb : i+cs.length<B) (hk : cs[k]?=some c)
    (hc : Run B c σ τ t) :
    Run B (dispatch cs i e) σ τ ((e.size+3)*cs.length+t) := by
  induction cs generalizing i k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hk
      subst c
      have hcond : (Cond.eq e (.lit i)).evalB B σ=some true := by
        rw [evalB_condEq he (evalB_lit (by simp only [List.length_cons] at hb; omega))]
        simp
      exact (Run.ite_true (d:=dispatch as (i+1) e) hcond hc).mono (by
        simp only [Cond.size,Expr.size,List.length_cons,Nat.mul_add,Nat.mul_one]; omega)
    | succ k =>
      have he' : e.evalB B σ=some ((i+1)+k) := by simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he
      have hcond : (Cond.eq e (.lit i)).evalB B σ=some false := by
        rw [evalB_condEq he (evalB_lit (by simp only [List.length_cons] at hb; omega))]
        simp
      have hr := ih (i+1) k he' (by simp only [List.length_cons] at hb; omega)
        (by simpa using hk)
      exact (Run.ite_false (c:=a) hcond hr).mono (by
        simp only [Cond.size,Expr.size,List.length_cons,Nat.mul_add,Nat.mul_one]; omega)

end Mathproof.Problem18P34Subfield20261003NConcreteStaticDispatch
end

-- Module 1349/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoChild
section
/-! Concrete collision-Problem18P34Subfield20261003Semantics.child selection, restoration and extraction. The passing
candidate is computed by the program, not supplied by the caller. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoChild
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18P34Subfield20261003NConcreteClauseBatch
open Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18FiniteParameterDecision20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def program (P : Config) (n d : Nat) : Com :=
  .seq (Problem18P34Subfield20261003NConcreteAutoScan.program P n d)
    (Problem18P34Subfield20261003NCFirstChildAssembly.dispatch
      ((childCands n d).map (Problem18P34Subfield20261003NConcreteAutoRestore.extract P)) 0
      (.var Problem18P34Subfield20261003NConcreteAutoScan.index))

def extractCost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) (pc : Cand n d) : Nat :=
  Problem18P34Subfield20261003NConcreteAutoRestore.cost ρ+
    Problem18P34Subfield20261003NConcreteAutoCollision.cost F n d rows pc

def cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Nat :=
  Problem18P34Subfield20261003NConcreteAutoScan.cost F ρ n d+4*(childCands n d).length+
    Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
      ((childCands n d).map (extractCost F n d rows ρ))

/-- Every coefficient input has a passing candidate, by the already proved
collision-basis theorem over an algebraic closure. -/
theorem select_exists (n d : Nat) (rows : List (DenseInput n d K)) (hdesc : Descends rows) :
    ∃ j pc, Problem18FirstMappedScan20261002.select
      (fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1)
      0 (childCands n d)=some (j,pc) := by
  let p := fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1
  cases h : Problem18FirstMappedScan20261002.select p 0 (childCands n d) with
  | some v => exact ⟨v.1,v.2,rfl⟩
  | none =>
    have hf := Problem18FirstMappedScan20261002.select_find p 0 (childCands n d)
    rw [h] at hf
    have hn : (childCands n d).find? p=none := hf.symm
    rw [List.find?_eq_none] at hn
    obtain ⟨pc,hpc,hpass⟩ := Problem18P34Subfield20261003Descent.passing n d rows hdesc
    exact False.elim (hn pc hpc (by simpa [p] using hpass))

/-- No selected-candidate, decision, or point-extraction oracle remains. Input
conditions describe only physical coefficient storage and finite resource bounds. -/
theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18P34Subfield20261003NConcreteAutoScan.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ) :
    ∃ τ pc, Run B (program P n d) σ τ (cost F n d rows ρ) ∧
      pc∈childCands n d ∧
      Problem18ConcretePointStep20261002.Input F (parameterCount pc)
        (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
        (pointSystem n d (flatData (rowData n d rows)) pc) τ ∧
      (Problem18P34Subfield20261003Semantics.child n d rows).1=childRowsOf pc.1.1
        (extracted F n d (flatData (rowData n d rows)) pc τ) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨j,pc,hsel⟩ := select_exists n d rows href.descends
  have hfind : (childCands n d).find?
      (fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1)=some pc := by
    rw [← Problem18FirstMappedScan20261002.select_find _ 0,hsel]
    rfl
  have hpc := List.mem_of_find?_eq_some hfind
  obtain ⟨k,hjk,hk⟩ := Problem18FirstMappedScan20261002.select_index _ 0 _ j pc hsel
  have hjk' : j=k := by omega
  subst k
  have hj : j<(childCands n d).length := List.getElem?_eq_some_iff.mp hk |>.1
  obtain ⟨ξ,hr₁,hξ,houtξ,hselout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoScan.run P hP F n d B rows ρ σ href hready
  have hindex : ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index=j := by
    exact (show ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.flag=1 ∧ ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index=j from by simpa only [hsel] using hselout).2
  obtain ⟨τ,hr₂,hpoint,hrows,hin,hout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoRestore.extract_run P hP F n d B rows ρ ξ
      href hξ pc hpc hfind
  have hget : ((childCands n d).map
      (Problem18P34Subfield20261003NConcreteAutoRestore.extract P))[j]?=
      some (Problem18P34Subfield20261003NConcreteAutoRestore.extract P pc) := by
    simp only [List.getElem?_map,hk,Option.map_some]
  have he : (Expr.var Problem18P34Subfield20261003NConcreteAutoScan.index).evalB B ξ=some (0+j) := by
    calc
      _ = some (ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index) :=
        evalB_var (by rw [hindex]; exact hj.trans href.candidates_word)
      _ = some (0+j) := by rw [hindex,Nat.zero_add]
  have hr₃ := Problem18P34Subfield20261003NConcreteStaticDispatch.run B _ 0 j _ _ ξ τ _ he
    (by simpa only [List.length_map,Nat.zero_add] using href.candidates_word) hget hr₂
  have hbound : extractCost F n d rows ρ pc ≤
      Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
        ((childCands n d).map (extractCost F n d rows ρ)) :=
    Problem18P34Subfield20261003NConcreteFixedStaticBounds.le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  refine ⟨τ,pc,?_,hpc,hpoint,hrows,hin.trans hξ.input |>.trans hready.input.symm,?_⟩
  · apply (hr₁.seq hr₃).mono
    simp only [Expr.size,List.length_map,cost]
    change _ ≤ _ at hbound ⊢
    unfold extractCost at hbound ⊢
    omega
  · exact hout.trans houtξ

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoChild
end

-- Module 1350/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteChildStatePacking
section
/-! Executable packing of a selected collision Problem18P34Subfield20261003Semantics.child's flat output into the
canonical raw-row ABI consumed by the next controller level. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P34Subfield20261003NConcreteChildStatePacking
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPLoaded20261001
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcretePointStep20261002
open Mathproof.Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Mathproof.Problem18P34Subfield20261003NConcreteFixedReferenceLoader
open Mathproof.Problem18CollisionChild20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929
open Problem18FiniteParameterDecision20261001 Problem18CollisionLocus20261001
open Problem18FixedComponentTest20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCompress20261001

noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def anchor_m1349 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- The first field slot written by the concrete point extractor. -/
def source (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Nat :=
  outBase (parameterCount pc)
    (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
    (pointSystem n d a pc).length

/-- Number of field elements in the selected Problem18P34Subfield20261003Semantics.child's raw row block. -/
def words (n d : Nat) (pc : Cand n d) : Nat :=
  pc.1.1 * childBox n d

/-- Copy the extracted flat prefix to `inStart`, then restore the two scalar
registers required by `Loaded`. -/
def program (cn : CNames) (n d : Nat)
    (a : Fin (boxSize n d * boxSize n d) → K) (pc : Cand n d) : Com :=
  .seq (.assign names.q.N (.lit (words n d pc)))
    (.seq (copyLoop (fieldMacros anchor_m1349) names.q
      (.lit (inStart (childBox n d) 0)) (.lit (source n d a pc)))
      (.seq (.assign names.q.N (.lit (childBox n d)))
        (.assign cn.R (.lit pc.1.1))))

variable (F : FieldPresentation K)

def cost (n d : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) : Nat :=
  2 + copyCost (fieldMacros F)
      (.lit (inStart (childBox n d) 0)) (.lit (source n d a pc))
      (words n d pc) + 4

private theorem childRowsOf_length_m1349 (n d k : Nat)
    (u : Fin (k * childBox n d) → K) :
    (childRowsOf k u).length = k := by
  simp [childRowsOf]

private theorem childRowsOf_read_m1349 (n d k : Nat)
    (u : Fin (k * childBox n d) → K) (t : Nat) (ht : t < k)
    (j : Fin (childBox n d)) :
    read ((childRowsOf k u)[t]'(by simpa [childRowsOf] using ht)) j =
      u ⟨t * childBox n d + j.val, by
        have h := Nat.add_lt_add_left j.isLt (t * childBox n d)
        have h' := Nat.mul_le_mul_right (childBox n d) (Nat.succ_le_of_lt ht)
        rw [Nat.succ_mul] at h'
        omega⟩ := by
  simp [childRowsOf, unflat, finProdFinEquiv,childBox,boxSize,Nat.mul_comm,Nat.add_comm]

/-- Actual IMP packing theorem.  The source is precisely the output prefix of
`SelectedChildContinuation`; the result is the exact raw `Loaded` ABI for the
Problem18P34Subfield20261003Semantics.child rows. -/
theorem run (cn : CNames) (hcn : cn.Valid canonical names.q)
    (n d B Sn : Nat) (a : Fin (boxSize n d * boxSize n d) → K)
    (pc : Cand n d) (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hsource : source n d a pc + words n d pc ≤ Sn)
    (hdest : inStart (childBox n d) 0 + words n d pc ≤ Sn)
    (hdisjoint : inStart (childBox n d) 0 + words n d pc ≤ source n d a pc ∨
      source n d a pc + words n d pc ≤ inStart (childBox n d) 0)
    (hwords : words n d pc < B)
    (hchildBox : childBox n d < B)
    (hrows : pc.1.1 < B) :
    ∃ τ, Run B (program cn n d a pc) σ τ (cost F n d a pc) ∧
      Loaded F canonical names.q cn (collDeg n d)
        (childRowsOf pc.1.1 (extracted F n d a pc σ)) τ ∧
      Slots F canonical names.q.WS Sn B τ ∧
      val F canonical names.q.WS τ 0=val F canonical names.q.WS σ 0 ∧
      (∀ x, x ∉ regNames canonical → x ≠ names.q.j →
        x ≠ names.q.N → x ≠ cn.R → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hq := names_valid.q
  have hNreg : names.q.N ∉ regNames canonical := by decide
  have hNws : names.q.N ≠ names.q.WS := by decide
  have hRreg : cn.R ∉ regNames canonical := hcn.avoid cn.R (by simp [CNames.list])
  have hsep := (List.nodup_append.mp hcn.nodup).2.2
  have hRws : cn.R ≠ names.q.WS := by
    intro he
    exact hsep names.q.WS (by simp [RNames.list]) cn.R (by simp [CNames.list]) he.symm
  have hNR : names.q.N ≠ cn.R := by
    intro he
    exact hsep names.q.N (by simp [RNames.list]) cn.R (by simp [CNames.list]) he
  let σ0 := σ.setVar names.q.N (words n d pc)
  have hr0 : Run B (.assign names.q.N (.lit (words n d pc))) σ σ0 2 :=
    Run.assign (evalB_lit hwords)
  have hS0 : Slots F canonical names.q.WS Sn B σ0 :=
    hS.setVar F canonical hNreg hNws _
  have hN0 : σ0.vars names.q.N = words n d pc := by
    simp [σ0, vars_setVar]
  have hdstB : inStart (childBox n d) 0 < B := by
    have := hS.slots_word
    omega
  have hsrcB : source n d a pc < B := by
    have := hS.slots_word
    omega
  obtain ⟨σ1, hr1, hS1, hcopy, hframe1, hvars1, -, -, hi1, ho1⟩ :=
    copy_run (fieldMacros F) names.q hq [] (by simp)
      (.lit (inStart (childBox n d) 0)) (.lit (source n d a pc))
      trivial trivial hS0 (evalB_lit hdstB) (evalB_lit hsrcB) hN0
      hdest hsource hdisjoint
  let σ2 := σ1.setVar names.q.N (childBox n d)
  have hr2 : Run B (.assign names.q.N (.lit (childBox n d))) σ1 σ2 2 :=
    Run.assign (evalB_lit hchildBox)
  have hS2 : Slots F canonical names.q.WS Sn B σ2 :=
    hS1.setVar F canonical hNreg hNws _
  let τ := σ2.setVar cn.R pc.1.1
  have hr3 : Run B (.assign cn.R (.lit pc.1.1)) σ2 τ 2 :=
    Run.assign (evalB_lit hrows)
  have hSτ : Slots F canonical names.q.WS Sn B τ :=
    hS2.setVar F canonical hRreg hRws _
  have hloaded : Loaded F canonical names.q cn (collDeg n d)
      (childRowsOf pc.1.1 (extracted F n d a pc σ)) τ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [τ, σ2, childBox,hNR]
    · simp [τ, vars_setVar, hNR.symm, childRowsOf_length_m1349]
    · intro t ht j
      have htpc : t < pc.1.1 := by
        simpa [childRowsOf_length_m1349] using ht
      rw [val_setVar F canonical hRws, val_setVar F canonical hNws]
      have hidx : t * childBox n d + j.val < words n d pc := by
        have hj : j.val<childBox n d := j.isLt
        unfold words
        have h := Nat.add_lt_add_left j.isLt (t * childBox n d)
        have h' := Nat.mul_le_mul_right (childBox n d) (Nat.succ_le_of_lt htpc)
        rw [Nat.succ_mul] at h'
        omega
      rw [show inStart (childBox n d) t + j.val =
          inStart (childBox n d) 0 + (t * childBox n d + j.val) by
        unfold inStart; omega,
        hcopy _ hidx]
      rw [childRowsOf_read_m1349 n d pc.1.1 (extracted F n d a pc σ) t htpc j]
      change val F canonical names.q.WS (σ.setVar names.q.N _) _ = _
      rw [val_setVar F canonical hNws]
      rfl
  refine ⟨τ, ?_, hloaded, hSτ, ?_, ?_, ?_, ?_⟩
  · have hc : (fieldMacros anchor_m1349).copy = (fieldMacros F).copy := rfl
    simpa [program, cost, copyLoop, copyBody, hc, σ0, σ2, τ,Nat.add_assoc] using
      hr0.seq (hr1.seq (hr2.seq hr3))
  · change val F canonical names.q.WS (σ2.setVar cn.R _) 0=_
    rw [val_setVar F canonical hRws]
    change val F canonical names.q.WS (σ1.setVar names.q.N _) 0=_
    rw [val_setVar F canonical hNws]
    have hd : 0 < inStart (childBox n d) 0 := by
      unfold inStart Problem18ClaudeIMPPivot20261001.rowStart; omega
    have hs0 : 0<Sn := by omega
    rw [hframe1 0 hs0 (Or.inl hd)]
    exact val_setVar F canonical hNws _ _ _
  · intro x hx hxj hxN hxR
    simp only [τ, σ2, vars_setVar, if_neg hxR, if_neg hxN]
    rw [hvars1 x hx hxj]
    simp only [σ0, vars_setVar, if_neg hxN]
  · simp [τ, σ2, hi1,σ0]
  · simp [τ, σ2, ho1,σ0]

end
end Mathproof.Problem18P34Subfield20261003NConcreteChildStatePacking
end

-- Module 1351/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteChildPackingBounds
section
/-! Nonempty collision outputs fit strictly above the next raw row block in the
existing point workspace. No separate disjointness assumption is needed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace Mathproof.Problem18P34Subfield20261003NConcreteChildPackingBounds
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Problem18CollisionChild20261001 Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18ConcretePointStep20261002 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPLoad20261001
open Problem18MacaulayAlgorithm20260930 Problem18FixedComponentTest20261001
open Problem18BoundedEncoding20260930 Problem18ComponentParameters20261001
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
noncomputable section

theorem multiplier_pos (n E : Nat) : 1≤lenM n E := by
  have hm : (0 : Fin n →₀ Nat)∈multiplierExponents n E := by
    rw [mem_multiplierExponents_iff]; simp
  have hl:=List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
  exact hl

theorem rowsize_large (n d : Nat) : n+1≤L n d := by
  have hE : 1≤E n d := by
    unfold E Problem18EffectiveEliminationBackend20261001.certificateDegree
    omega
  have hpow : n+1≤(d+E n d+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hbase : 2≤d+E (n+1) d+1 := by
        unfold E Problem18EffectiveEliminationBackend20261001.certificateDegree
        omega
      have htwo : n+2≤2^(n+1) := by
        have := (n+1).lt_two_pow_self
        omega
      exact htwo.trans (Nat.pow_le_pow_left hbase _)
  simpa only [L,lenL,boundedExponents_length] using hpow

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

theorem nonempty_disjoint (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K)
    (pc : Cand n d) (hpc : pc∈childCands n d) (hk : 0<pc.1.1) :
    inStart (childBox n d) 0+pc.1.1*childBox n d ≤
      outBase (parameterCount pc) (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
        (pointSystem n d a pc).length := by
  let C := childBox n d
  let N := parameterCount pc
  let D := frobeniusDegree N (clauseDeg pc.2)
  let count := (pointSystem n d a pc).length
  let l := L N D
  let r := R N D count
  have hkC : pc.1.1≤C := patterns_le _ (of_mem_childCands pc hpc).1
  have hNC : C+1≤N := by dsimp [N,parameterCount,C]; nlinarith
  have hcount : N≤ count := by
    dsimp [count,pointSystem]
    simp only [frobeniusSystem,List.length_append,coordinateSteps,List.length_map,
      List.length_finRange]
    omega
  have hm := multiplier_pos N (E N D)
  have hr : N+1≤ r := by dsimp [r,R]; nlinarith
  have hl : N+1≤l := rowsize_large N D
  have hrl : C*C≤ r*l := Nat.mul_le_mul (by omega) (by omega)
  have hrr : C*C≤ r*r := Nat.mul_le_mul (by omega) (by omega)
  have hkCC : pc.1.1*C≤C*C := Nat.mul_le_mul_right C hkC
  change (5+C+C*C+C*C+0*C)+pc.1.1*C ≤ 5+(l+r)+r*(l+r)+r*l+l+r
  nlinarith

end
end Mathproof.Problem18P34Subfield20261003NConcreteChildPackingBounds
end

-- Module 1352/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoPack
section
/-! Collision-row packing with all layout separation bounds discharged, including
an explicit empty-row branch. The code is independent of field coefficients. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoPack
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPLoad20261001
open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18P34Subfield20261003NConcreteCollisionChildProgram Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParameters20261001
open Problem18FiniteParameterDecision20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def emptyProgram (cn : CNames) (n d : Nat) : Com :=
  .seq (.assign names.q.N (.lit (childBox n d))) (.assign cn.R (.lit 0))

def program (cn : CNames) {n d : Nat} (pc : Cand n d) : Com :=
  if pc.1.1=0 then emptyProgram cn n d else
    Problem18P34Subfield20261003NConcreteChildStatePacking.program cn n d (fun _ => (0:ZMod 2)) pc

def pointSize {n d : Nat} (pc : Cand n d) : Nat :=
  Problem18ConcretePointStep20261002.size (parameterCount pc)
    (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
    ((sysExprs pc.2).length+parameterCount pc)

def cost (F : FieldPresentation K) {n d : Nat} (pc : Cand n d) : Nat :=
  if pc.1.1=0 then 4 else
    Problem18P34Subfield20261003NConcreteChildStatePacking.cost F n d (fun _ => 0) pc

theorem point_length (n d : Nat) (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) :
    (pointSystem n d a pc).length=(sysExprs pc.2).length+parameterCount pc := by
  simp [pointSystem,frobeniusSystem,coordinateSteps,clauseRows,parameterCount]

theorem code_uniform (cn : CNames) (n d : Nat)
    (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d) :
    Problem18P34Subfield20261003NConcreteChildStatePacking.program cn n d (fun _=>(0:ZMod 2)) pc=
      Problem18P34Subfield20261003NConcreteChildStatePacking.program cn n d a pc := by
  simp only [Problem18P34Subfield20261003NConcreteChildStatePacking.program,
    Problem18P34Subfield20261003NConcreteChildStatePacking.source,point_length]

theorem run (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat)
    (a : Fin (boxSize n d*boxSize n d)→K) (pc : Cand n d)
    (hpc : pc∈childCands n d) (σ : Env)
    (h : Problem18ConcretePointStep20261002.Input F (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2)) B
      (pointSystem n d a pc) σ)
    (hbox : childBox n d<B) :
    ∃ τ, Run B (program cn pc) σ τ (cost F pc) ∧
      Loaded F canonical names.q cn (collDeg n d)
        (childRowsOf pc.1.1 (extracted F n d a pc σ)) τ ∧
      Slots F canonical names.q.WS (pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hs : Slots F canonical names.q.WS (pointSize pc) B σ := by
    simpa only [pointSize,point_length] using h.slots
  have hsep := (List.nodup_append.mp hcn.nodup).2.2
  have hRreg : cn.R∉regNames canonical := hcn.avoid _ (by simp [CNames.list])
  have hRws : cn.R≠names.q.WS :=
    (hsep _ (by simp [RNames.list]) _ (by simp [CNames.list])).symm
  have hNR : names.q.N≠cn.R := hsep _ (by simp [RNames.list]) _ (by simp [CNames.list])
  have hNreg : names.q.N∉regNames canonical := by decide
  have hNws : names.q.N≠names.q.WS := by decide
  by_cases hk : pc.1.1=0
  · let ξ:=σ.setVar names.q.N (childBox n d)
    let τ:=ξ.setVar cn.R 0
    have hr1 : Run B (.assign names.q.N (.lit (childBox n d))) σ ξ 2 :=
      Run.assign (evalB_lit hbox)
    have hr2 : Run B (.assign cn.R (.lit 0)) ξ τ 2 :=
      Run.assign (evalB_lit (by omega))
    have hξ := hs.setVar F canonical hNreg hNws (childBox n d)
    have hτ := hξ.setVar F canonical hRreg hRws 0
    refine ⟨τ,?_,?_,hτ,?_,rfl,rfl⟩
    · simpa only [program,cost,hk,if_pos,emptyProgram] using hr1.seq hr2
    · refine ⟨?_,?_,?_⟩
      · simp [τ,ξ,vars_setVar,hNR,childBox]
      · simp [τ,vars_setVar,childRowsOf,hk]
      · intro t ht
        simp [childRowsOf,hk] at ht
    · change val F canonical names.q.WS (ξ.setVar cn.R 0) 0=0
      rw [val_setVar F canonical hRws]
      change val F canonical names.q.WS (σ.setVar names.q.N _) 0=0
      rw [val_setVar F canonical hNws]
      exact h.zero
  · have hkpos : 0<pc.1.1 := Nat.pos_of_ne_zero hk
    have hdis := Problem18P34Subfield20261003NConcreteChildPackingBounds.nonempty_disjoint n d a pc hpc hkpos
    have hsource : Problem18P34Subfield20261003NConcreteChildStatePacking.source n d a pc+
        Problem18P34Subfield20261003NConcreteChildStatePacking.words n d pc≤pointSize pc := by
      unfold Problem18P34Subfield20261003NConcreteChildStatePacking.source
        Problem18P34Subfield20261003NConcreteChildStatePacking.words pointSize
        Problem18ConcretePointStep20261002.size Problem18ConcretePointStep20261002.inBase
      rw [point_length]
      have hp : pc.1.1*childBox n d<parameterCount pc := by unfold parameterCount; omega
      omega
    have hdest : inStart (childBox n d) 0+
        Problem18P34Subfield20261003NConcreteChildStatePacking.words n d pc≤pointSize pc := by
      change _ ≤ Problem18P34Subfield20261003NConcreteChildStatePacking.source n d a pc at hdis
      exact hdis.trans (by omega)
    have hw : Problem18P34Subfield20261003NConcreteChildStatePacking.words n d pc<B := by
      have hb:=hs.slots_word; omega
    have hr : pc.1.1<B := (patterns_le _ (of_mem_childCands pc hpc).1).trans_lt hbox
    obtain ⟨τ,hrun,hload,hslots,hzero,_,hin,hout⟩ :=
      Problem18P34Subfield20261003NConcreteChildStatePacking.run F cn hcn n d B (pointSize pc)
        a pc σ hs hsource hdest (Or.inl hdis) hw hbox hr
    refine ⟨τ,?_,hload,hslots,hzero.trans h.zero,hin,hout⟩
    rw [program,if_neg hk,code_uniform cn n d a pc]
    simpa only [cost,if_neg hk,
      Problem18P34Subfield20261003NConcreteChildStatePacking.cost,
      Problem18P34Subfield20261003NConcreteChildStatePacking.source,point_length] using hrun

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoPack
end

-- Module 1353/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoRawChild
section
/-! Concrete collision-Problem18P34Subfield20261003Semantics.child selection, restoration and extraction. The passing
candidate is computed by the program, not supplied by the caller. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoRawChild
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18CollisionChild20261001 Problem18FixedComponentTest20261001
open Problem18MacaulayAlgorithm20260930 Problem18P34Subfield20261003NConcreteClauseBatch
open Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18FiniteParameterDecision20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPLoaded20261001
open Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def branch (P : Config) (cn : CNames) {n d : Nat} (pc : Cand n d) : Com :=
  .seq (Problem18P34Subfield20261003NConcreteAutoRestore.extract P pc)
    (Problem18P34Subfield20261003NConcreteAutoPack.program cn pc)

def program (P : Config) (cn : CNames) (n d : Nat) : Com :=
  .seq (Problem18P34Subfield20261003NConcreteAutoScan.program P n d)
    (Problem18P34Subfield20261003NCFirstChildAssembly.dispatch
      ((childCands n d).map (branch P cn)) 0
      (.var Problem18P34Subfield20261003NConcreteAutoScan.index))

def extractCost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) (pc : Cand n d) : Nat :=
  Problem18P34Subfield20261003NConcreteAutoRestore.cost ρ+
    Problem18P34Subfield20261003NConcreteAutoCollision.cost F n d rows pc+
    Problem18P34Subfield20261003NConcreteAutoPack.cost F pc

def cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) : Nat :=
  Problem18P34Subfield20261003NConcreteAutoScan.cost F ρ n d+4*(childCands n d).length+
    Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
      ((childCands n d).map (extractCost F n d rows ρ))

/-- No selected-candidate, decision, or point-extraction oracle remains. Input
conditions describe only physical coefficient storage and finite resource bounds. -/
theorem run (P : Config) (hP : P.Valid) (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat)
    (rows : List (DenseInput n d K)) (ρ σ : Env)
    (href : Problem18P34Subfield20261003NConcreteAutoScan.Reference P F n d B rows ρ)
    (hready : Ready F B ρ P.memoryBank P.layoutBank P.count σ)
    (hbox : childBox n d<B) :
    ∃ τ pc, Run B (program P cn n d) σ τ (cost F n d rows ρ) ∧
      pc∈childCands n d ∧
      Loaded F canonical names.q cn (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1 τ ∧
      Slots F canonical names.q.WS (Problem18P34Subfield20261003NConcreteAutoPack.pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨j,pc,hsel⟩ := Problem18P34Subfield20261003NConcreteAutoChild.select_exists n d rows href.descends
  have hfind : (childCands n d).find?
      (fun pc => (Problem18P34Subfield20261003Semantics.candRun n d (flatData (rowData n d rows)) pc).1)=some pc := by
    rw [← Problem18FirstMappedScan20261002.select_find _ 0,hsel]
    rfl
  have hpc := List.mem_of_find?_eq_some hfind
  obtain ⟨k,hjk,hk⟩ := Problem18FirstMappedScan20261002.select_index _ 0 _ j pc hsel
  have hjk' : j=k := by omega
  subst k
  have hj : j<(childCands n d).length := List.getElem?_eq_some_iff.mp hk |>.1
  obtain ⟨ξ,hr₁,hξ,houtξ,hselout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoScan.run P hP F n d B rows ρ σ href hready
  have hindex : ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index=j := by
    exact (show ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.flag=1 ∧ ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index=j from by simpa only [hsel] using hselout).2
  obtain ⟨υ,hr₂,hpoint,hrows,hin,hout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoRestore.extract_run P hP F n d B rows ρ ξ
      href hξ pc hpc hfind
  obtain ⟨τ,hrPack,hload,hslots,hzero,hiPack,hoPack⟩ :=
    Problem18P34Subfield20261003NConcreteAutoPack.run cn hcn F n d B
      (flatData (rowData n d rows)) pc hpc υ hpoint hbox
  have hbranch : Run B (branch P cn pc) ξ τ (extractCost F n d rows ρ pc) := by
    exact hr₂.seq hrPack
  have hget : ((childCands n d).map
      (branch P cn))[j]?=
      some (branch P cn pc) := by
    simp only [List.getElem?_map,hk,Option.map_some]
  have he : (Expr.var Problem18P34Subfield20261003NConcreteAutoScan.index).evalB B ξ=some (0+j) := by
    calc
      _ = some (ξ.vars Problem18P34Subfield20261003NConcreteAutoScan.index) :=
        evalB_var (by rw [hindex]; exact hj.trans href.candidates_word)
      _ = some (0+j) := by rw [hindex,Nat.zero_add]
  have hr₃ := Problem18P34Subfield20261003NConcreteStaticDispatch.run B _ 0 j _ _ ξ τ _ he
    (by simpa only [List.length_map,Nat.zero_add] using href.candidates_word) hget hbranch
  have hbound : extractCost F n d rows ρ pc ≤
      Problem18P34Subfield20261003NConcreteFixedStaticBounds.maxList
        ((childCands n d).map (extractCost F n d rows ρ)) :=
    Problem18P34Subfield20261003NConcreteFixedStaticBounds.le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  refine ⟨τ,pc,?_,hpc,?_,hslots,hzero,hiPack.trans (hin.trans hξ.input |>.trans hready.input.symm),?_⟩
  · apply (hr₁.seq hr₃).mono
    simp only [Expr.size,List.length_map,cost]
    change _ ≤ _ at hbound ⊢
    unfold extractCost at hbound ⊢
    omega
  · rw [hrows]; exact hload
  · exact hoPack.trans (hout.trans houtξ)

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoRawChild
end

-- Module 1354/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoChildCost
section
/-! Implementation-derived cost of coefficient evaluation and Problem18P34Subfield20261003Semantics.child extraction.
All coefficients below depend only on the generated finite format. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoChildCost
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCopy20261001
open Problem18ConcreteSolverNames20261002 Problem18P34Subfield20261003NConcreteClauseDecision
open Problem18FixedComponentTest20261001 Problem18CollisionChild20261001
open Problem18FiniteParameterDecision20261001 Problem18MacaulayAlgorithm20260930
open Problem18P34Subfield20261003NConcreteCollisionChildProgram
open Problem18P34Subfield20261003NConcreteFixedStaticBounds
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def bridgeCoefficient {c m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c+m)) Int) (D : Nat) : Nat :=
  Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient cl D+
    100*((sysExprs cl).length+(m+1))*
      Problem18ClaudeIMPMacaulay20261001.lenD (m+1) (frobeniusDegree (m+1) (clauseDeg cl))+100

theorem point_copy_cost (F : FieldPresentation K) (n d R src : Nat) :
    Problem18ConcretePointInputLoader20261002.cost F n d R src ≤
      macroBudget F*(100*Problem18ConcretePointInputLoader20261002.words n d R+100) := by
  have h1 := (concrete_costBound F).one
  have hp := (concrete_costBound F).point
  have hs : 4+copyStep (fieldMacros F)
      (.lit (Problem18ConcretePointInputLoader20261002.destination n d R)) (.lit src) ≤
      100*macroBudget F := by
    simp only [copyStep,Expr.size]
    omega
  have hm := Nat.mul_le_mul_right (Problem18ConcretePointInputLoader20261002.words n d R) hs
  unfold Problem18ConcretePointInputLoader20261002.cost copyCost
  nlinarith

theorem bridge_cost (F : FieldPresentation K) {c m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c+m)) Int) (D : Nat) :
    Problem18P34Subfield20261003NConcreteClausePointBridge.cost F cl D ≤
      macroBudget F*bridgeCoefficient cl D*((SolverSize.card K).size+1) := by
  have hc := Problem18P34Subfield20261003NConcreteClausePolynomial.cost_bound F cl D
  have hp := point_copy_cost F (m+1) (frobeniusDegree (m+1) (clauseDeg cl))
    ((sysExprs cl).length+(m+1))
    (Problem18ConcreteSolverLayout20261002.system (m+1) (clauseDeg cl)
      (sysExprs cl).length (Problem18P34Subfield20261003NConcreteClauseDecision.reserve cl D))
  have hscale := Nat.le_mul_of_pos_right
    (macroBudget F*(100*Problem18ConcretePointInputLoader20261002.words
      (m+1) (frobeniusDegree (m+1) (clauseDeg cl)) ((sysExprs cl).length+(m+1))+100))
    (show 0<(SolverSize.card K).size+1 by omega)
  unfold Problem18P34Subfield20261003NConcreteClausePointBridge.cost
    Problem18P34Subfield20261003NConcreteDecisionPointBridge.cost
  unfold Problem18P34Subfield20261003NConcreteClauseDecision.cost at hc
  unfold bridgeCoefficient
  unfold Problem18ConcretePointInputLoader20261002.words at hp hscale
  nlinarith

def pointRows {n d : Nat} (pc : Cand n d) : Nat :=
  (sysExprs pc.2).length+parameterCount pc

def coefficient {n d : Nat} (pc : Cand n d) : Nat :=
  bridgeCoefficient pc.2 (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)+
    Problem18ConcretePointLoop20261002.coefficient (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
      (pointRows pc)

theorem extraction_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (pc : Cand n d) :
    Problem18P34Subfield20261003NConcreteAutoCollision.cost F n d rows pc ≤
      macroBudget F*coefficient pc*((SolverSize.card K).size+1) := by
  have hb := bridge_cost F pc.2 (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)
  have hlen : (pointSystem n d (flatData (rowData n d rows)) pc).length=pointRows pc := by
    simp [pointSystem,pointRows,frobeniusSystem,coordinateSteps,clauseRows,parameterCount]
  have hscale := Nat.le_mul_of_pos_right
    (macroBudget F*Problem18ConcretePointLoop20261002.coefficient (parameterCount pc)
      (frobeniusDegree (parameterCount pc) (clauseDeg pc.2))
      (pointRows pc))
    (show 0<(SolverSize.card K).size+1 by omega)
  unfold Problem18P34Subfield20261003NConcreteAutoCollision.cost polynomialCost
  rw [hlen]
  unfold coefficient
  nlinarith

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoChildCost
end

-- Module 1355/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoChildTotalCost
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoChildTotalCost
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18CollisionChild20261001 Problem18MacaulayAlgorithm20260930
open Problem18IMPConcreteEliminationBounds20261001
open Problem18P34Subfield20261003NConcreteAutoChildCost Problem18P34Subfield20261003NConcreteFixedStaticBounds
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def budget (F : FieldPresentation K) (ρ : Env) : Nat :=
  (ρ.arrs canonical.mem).length+1+macroBudget F*((SolverSize.card K).size+1)

def scanCoefficient {n d : Nat} (pc : Cand n d) : Nat :=
  28+Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient pc.2
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)

def totalCoefficient (n d : Nat) : Nat :=
  (Problem18FirstMappedScan20261002.cost scanCoefficient (childCands n d))+
    4*(childCands n d).length+maxList ((childCands n d).map fun pc => 28+coefficient pc)

theorem budget_pos (F : FieldPresentation K) (ρ : Env) : 1≤budget F ρ := by
  unfold budget; omega

theorem scan_candidate_cost (F : FieldPresentation K) (ρ : Env)
    {n d : Nat} (pc : Cand n d) :
    Problem18P34Subfield20261003NConcreteAutoScan.candidateCost F ρ pc ≤
      scanCoefficient pc*budget F ρ := by
  have hc := Problem18P34Subfield20261003NConcreteClausePolynomial.cost_bound F pc.2
    (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)
  have hm : (ρ.arrs canonical.mem).length+1 ≤ budget F ρ := by unfold budget; omega
  have hs : macroBudget F*((SolverSize.card K).size+1) ≤ budget F ρ := by unfold budget; omega
  have hs' := Nat.mul_le_mul_left
    (Problem18P34Subfield20261003NConcreteClausePolynomial.coefficient pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2)) hs
  unfold Problem18P34Subfield20261003NConcreteAutoScan.candidateCost scanCoefficient
  nlinarith

theorem extraction_with_restore_cost (F : FieldPresentation K) (ρ : Env)
    (n d : Nat) (rows : List (DenseInput n d K)) (pc : Cand n d) :
    Problem18P34Subfield20261003NConcreteAutoChild.extractCost F n d rows ρ pc ≤
      (28+coefficient pc)*budget F ρ := by
  have hc := extraction_cost F n d rows pc
  have hm : (ρ.arrs canonical.mem).length+1 ≤ budget F ρ := by unfold budget; omega
  have hs : macroBudget F*((SolverSize.card K).size+1) ≤ budget F ρ := by unfold budget; omega
  have hs' := Nat.mul_le_mul_left (coefficient pc) hs
  unfold Problem18P34Subfield20261003NConcreteAutoChild.extractCost Problem18P34Subfield20261003NConcreteAutoRestore.cost
  nlinarith

theorem scan_cost_le {α : Type} (f g : α → Nat) (H : Nat) (hH : 1≤H)
    (as : List α) (h : ∀a∈as,f a≤g a*H) :
    Problem18FirstMappedScan20261002.cost f as ≤
      Problem18FirstMappedScan20261002.cost g as*H := by
  induction as with
  | nil => simp only [Problem18FirstMappedScan20261002.cost]; omega
  | cons a as ih =>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    simp only [Problem18FirstMappedScan20261002.cost]
    nlinarith

theorem max_cost_le {α : Type} (f g : α → Nat) (H : Nat)
    (as : List α) (h : ∀a∈as,f a≤g a*H) :
    maxList (as.map f) ≤ maxList (as.map g)*H := by
  induction as with
  | nil => simp [maxList]
  | cons a as ih =>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons,maxList]
    apply max_le
    · exact ha.trans (Nat.mul_le_mul_right H (Nat.le_max_left _ _))
    · exact ht.trans (Nat.mul_le_mul_right H (Nat.le_max_right _ _))

/-- The whole Problem18P34Subfield20261003Semantics.child program has one format-only coefficient. Its field-size
factor is bit length, never cardinality; memory copying is charged explicitly. -/
theorem total_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) :
    Problem18P34Subfield20261003NConcreteAutoChild.cost F n d rows ρ ≤
      totalCoefficient n d*budget F ρ := by
  have hH := budget_pos F ρ
  have hs := scan_cost_le (Problem18P34Subfield20261003NConcreteAutoScan.candidateCost F ρ)
    scanCoefficient (budget F ρ) hH (childCands n d)
    (fun pc _=>scan_candidate_cost F ρ pc)
  have he := max_cost_le (Problem18P34Subfield20261003NConcreteAutoChild.extractCost F n d rows ρ)
    (fun pc=>28+coefficient pc) (budget F ρ) (childCands n d)
    (fun pc _=>extraction_with_restore_cost F ρ n d rows pc)
  unfold Problem18P34Subfield20261003NConcreteAutoChild.cost totalCoefficient
  unfold Problem18P34Subfield20261003NConcreteAutoScan.cost at *
  nlinarith

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoChildTotalCost
end

-- Module 1356/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoRawCost
section
/-! Uniform operational cost for selection, extraction and raw-row packing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoRawCost
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18CollisionChild20261001 Problem18P34Subfield20261003NConcreteAutoChildCost
open Problem18IMPConcreteEliminationBounds20261001 Problem18P34Subfield20261003NConcreteAutoChildTotalCost
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCopy20261001
open Problem18P34Subfield20261003NConcreteFixedStaticBounds Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ClaudeIMPSlots20261001 Problem18CollisionLocus20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def packCoefficient {n d : Nat} (pc : Cand n d) : Nat := 100*(pc.1.1*childBox n d+1)

theorem pack_cost (F : FieldPresentation K) {n d : Nat} (pc : Cand n d) :
    Problem18P34Subfield20261003NConcreteAutoPack.cost F pc ≤ packCoefficient pc*macroBudget F := by
  have h1 := (concrete_costBound F).one
  have hp := (concrete_costBound F).point
  unfold Problem18P34Subfield20261003NConcreteAutoPack.cost
  split
  · rename_i hk; simp only [packCoefficient,hk,Nat.zero_mul,Nat.zero_add,Nat.mul_one]; omega
  · have hs : 37+(fieldMacros F).costPoint≤100*macroBudget F := by omega
    have hm:=Nat.mul_le_mul_right (pc.1.1*childBox n d) hs
    unfold Problem18P34Subfield20261003NConcreteChildStatePacking.cost copyCost copyStep
      Problem18P34Subfield20261003NConcreteChildStatePacking.words packCoefficient
    simp only [Expr.size]
    nlinarith

def totalCoefficient (n d : Nat) : Nat :=
  Problem18FirstMappedScan20261002.cost scanCoefficient (childCands n d)+
    4*(childCands n d).length+
    maxList ((childCands n d).map fun pc=>28+coefficient pc+packCoefficient pc)

theorem branch_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) (pc : Cand n d) :
    Problem18P34Subfield20261003NConcreteAutoRawChild.extractCost F n d rows ρ pc ≤
      (28+coefficient pc+packCoefficient pc)*budget F ρ := by
  have he := extraction_with_restore_cost F ρ n d rows pc
  have hp := pack_cost F pc
  have hscale : macroBudget F≤budget F ρ := by
    have hs := Nat.le_mul_of_pos_right (macroBudget F) (show 0<(SolverSize.card K).size+1 by omega)
    unfold budget; omega
  have hb := Nat.mul_le_mul_left (packCoefficient pc) hscale
  unfold Problem18P34Subfield20261003NConcreteAutoRawChild.extractCost
  unfold Problem18P34Subfield20261003NConcreteAutoChild.extractCost at he
  nlinarith

theorem total_cost (F : FieldPresentation K) (n d : Nat)
    (rows : List (DenseInput n d K)) (ρ : Env) :
    Problem18P34Subfield20261003NConcreteAutoRawChild.cost F n d rows ρ ≤
      totalCoefficient n d*budget F ρ := by
  have hH := budget_pos F ρ
  have hs := scan_cost_le (Problem18P34Subfield20261003NConcreteAutoScan.candidateCost F ρ)
    scanCoefficient (budget F ρ) hH (childCands n d)
    (fun pc _=>scan_candidate_cost F ρ pc)
  have he := max_cost_le (Problem18P34Subfield20261003NConcreteAutoRawChild.extractCost F n d rows ρ)
    (fun pc=>28+coefficient pc+packCoefficient pc) (budget F ρ) (childCands n d)
    (fun pc _=>branch_cost F n d rows ρ pc)
  unfold Problem18P34Subfield20261003NConcreteAutoRawChild.cost totalCoefficient
  unfold Problem18P34Subfield20261003NConcreteAutoScan.cost at *
  nlinarith

theorem run_bounded
    (P : Problem18P34Subfield20261003NConcreteFixedLevelRoutine.Config) (hP : P.Valid)
    (cn : CNames) (hcn : cn.Valid canonical names.q)
    (F : FieldPresentation K) (n d B : Nat) (rows : List (DenseInput n d K))
    (ρ σ : Env)
    (href : Problem18P34Subfield20261003NConcreteAutoScan.Reference P F n d B rows ρ)
    (hready : Problem18P34Subfield20261003NConcreteClauseBatch.Ready F B ρ
      P.memoryBank P.layoutBank P.count σ) (hbox : childBox n d<B) :
    ∃ τ pc, Run B (Problem18P34Subfield20261003NConcreteAutoRawChild.program P cn n d) σ τ
        (totalCoefficient n d*budget F ρ) ∧ pc∈childCands n d ∧
      Loaded F canonical names.q cn (collDeg n d) (Problem18P34Subfield20261003Semantics.child n d rows).1 τ ∧
      Slots F canonical names.q.WS (Problem18P34Subfield20261003NConcreteAutoPack.pointSize pc) B τ ∧
      val F canonical names.q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,pc,hr,hpc,hload,hslots,hzero,hin,hout⟩ :=
    Problem18P34Subfield20261003NConcreteAutoRawChild.run P hP cn hcn F n d B rows ρ σ href hready hbox
  exact ⟨τ,pc,hr.mono (total_cost F n d rows ρ),hpc,hload,hslots,hzero,hin,hout⟩

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoRawCost
end

-- Module 1357/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteAutoChildBanks
section
/-! The complete Problem18P34Subfield20261003Semantics.child step preserves every caller-owned bank. This is the frame
needed to restore a larger global workspace after extracting and staging rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003NConcreteAutoChildBanks
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18AllFormatRoot20260930
open Problem18P34Subfield20261003NConcreteSolverArrayScope Problem18P34Subfield20261003NConcreteSolverScopeAssembly
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCompress20261001
open Problem18P34Subfield20261003NConcreteFixedLevelRoutine Problem18CollisionChild20261001
open Problem18ConcreteSolverNames20261002 Problem18MacaulayAlgorithm20260930
open Problem18FixedComponentTest20261001 Problem18CollisionLocus20261001
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34Subfield20261003NConcreteClauseBatch
noncomputable section

@[simp] theorem scope_bridge {c m : Nat}
    (cl : Problem18QuantifierElimination20261001.Clause (Fin (c+m)) Int) (D Q : Nat) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteClausePointBridge.program cl D Q) := by
  simp [Problem18P34Subfield20261003NConcreteClausePointBridge.program,
    Problem18P34Subfield20261003NConcreteDecisionPointBridge.program,
    Problem18ConcretePointInputLoader20261002.program,field_scoped]

@[simp] theorem scope_point_step (n d R : Nat) (i : Fin n) :
    Scoped canonical (Problem18ConcretePointStep20261002.program n d R i) := by
  simp [Problem18ConcretePointStep20261002.program,Problem18ConcretePointStep20261002.setup,
    Problem18ConcreteSolverCoordinateValue20261002.program]
  exact (field_scoped _).copy

@[simp] theorem scope_point_loop (n d R k : Nat) :
    Scoped canonical (Problem18ConcretePointLoop20261002.program n d R k) := by
  induction k with
  | zero => simp [Problem18ConcretePointLoop20261002.program]
  | succ k ih =>
    simp only [Problem18ConcretePointLoop20261002.program]
    split <;> simp [ih]

@[simp] theorem scope_extract {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteAutoCollision.program pc) := by
  simp [Problem18P34Subfield20261003NConcreteAutoCollision.program,
    Problem18P34Subfield20261003NCFirstChildAssembly.extractCandidate]

@[simp] theorem scope_restore (P : Config) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteAutoRestore.program P) := by
  simp [Problem18P34Subfield20261003NConcreteAutoRestore.program,
    Problem18P34Subfield20261003NCFirstChildAssembly.restoreReference,
    Problem18ConcreteLayoutBank20261002.program,
    Problem18ConcreteArrayCopy20261002.program,Problem18ConcreteArrayCopy20261002.body]

@[simp] theorem scope_candidate (P : Config) {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteAutoScan.candidate P pc) := by
  simp [Problem18P34Subfield20261003NConcreteAutoScan.candidate,
    Problem18P34Subfield20261003NConcretePreparedClause.program,
    Problem18P34Subfield20261003NConcreteClauseSandbox.program,Problem18ConcreteLayoutBank20261002.program,
    Problem18ConcreteArrayCopy20261002.program,Problem18ConcreteArrayCopy20261002.body]

theorem scope_scan {α : Type} (test : α → Com) (flag index : String)
    (as : List α) (ht : ∀a∈as,Scoped canonical (test a)) (i : Nat) :
    Scoped canonical (Problem18FirstMappedScan20261002.program test flag index i as) := by
  induction as generalizing i with
  | nil => simp [Problem18FirstMappedScan20261002.program]
  | cons a as ih =>
    simp only [Problem18FirstMappedScan20261002.program,scope_seq,scope_ite,scope_assign,true_and]
    exact ⟨ht a List.mem_cons_self,ih (fun x hx=>ht x (List.mem_cons_of_mem a hx)) (i+1)⟩

theorem scope_dispatch (cs : List Com) (hc : ∀c∈cs,Scoped canonical c) (i : Nat) (e : Expr) :
    Scoped canonical (Problem18P34Subfield20261003NCFirstChildAssembly.dispatch cs i e) := by
  induction cs generalizing i with
  | nil => simp [Problem18P34Subfield20261003NCFirstChildAssembly.dispatch]
  | cons c cs ih =>
    simp only [Problem18P34Subfield20261003NCFirstChildAssembly.dispatch,scope_ite]
    exact ⟨hc c List.mem_cons_self,ih (fun x hx=>hc x (List.mem_cons_of_mem c hx)) (i+1)⟩

@[simp] theorem scope_pack (cn : CNames) {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteAutoPack.program cn pc) := by
  unfold Problem18P34Subfield20261003NConcreteAutoPack.program
  split <;> simp [Problem18P34Subfield20261003NConcreteAutoPack.emptyProgram,
    Problem18P34Subfield20261003NConcreteChildStatePacking.program,field_scoped]

@[simp] theorem scope_branch (P : Config) (cn : CNames) {n d : Nat} (pc : Cand n d) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteAutoRawChild.branch P cn pc) := by
  simp [Problem18P34Subfield20261003NConcreteAutoRawChild.branch,Problem18P34Subfield20261003NConcreteAutoRestore.extract]

@[simp] theorem scope_program (P : Config) (cn : CNames) (n d : Nat) :
    Scoped canonical (Problem18P34Subfield20261003NConcreteAutoRawChild.program P cn n d) := by
  rw [Problem18P34Subfield20261003NConcreteAutoRawChild.program,scope_seq]
  constructor
  · exact scope_scan _ _ _ _ (fun pc _=>scope_candidate P pc) 0
  · apply scope_dispatch
    intro c hc
    obtain ⟨pc,_,rfl⟩ := List.mem_map.mp hc
    exact scope_branch P cn pc

variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

end
end Mathproof.Problem18P34Subfield20261003NConcreteAutoChildBanks
end

-- Module 1358/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveCoefficientRebuild
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003NRecursiveCoefficientRebuild
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18ClaudeIMPLoaded20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPLoad20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPChosenPrefix20261002
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ComponentParameters20261001 Problem18MacaulayAlgorithm20260930
open Problem18PolynomialCompression20261001 Problem18FixedComponentTest20261001
open Problem18P34Subfield20261003NConcreteSolverArrayScope Problem18P34Subfield20261003NConcreteSolverScopeAssembly
open Problem18P34Subfield20261003NConcreteFixedDataLoader
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [SolverBase K] [DecidableEq K]

def program (F : FieldPresentation K) (n d : Nat) : Com :=
  .seq (compressCom (fieldMacros F) names.q cn)
    (Problem18P34Subfield20261003NConcreteFixedDataLoader.program F n d)

/-- Compression and square coefficient reconstruction from actual raw rows.
The global slot extent is preserved, and all separate caller banks are framed. -/
theorem run (F : FieldPresentation K) (n d S B : Nat)
    (rows : List (DenseInput n d K)) (σ : Env)
    (hL : Loaded F canonical names.q cn d rows σ)
    (hS : Slots F canonical names.q.WS S B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hR : rows.length < B) (hN : boxSize n d < B)
    (hraw : inStart (boxSize n d) rows.length ≤ S)
    (hcomp : inStart (boxSize n d) (boxSize n d) ≤ S)
    (hsquare : 5+boxSize n d*boxSize n d ≤ S) :
    ∃ τ c, c ≤ boxSize n d ∧
      Run B (program F n d) σ τ
        (compressCost (fieldMacros F) names.q cn (boxSize n d) rows.length+
          Problem18P34Subfield20261003NConcreteFixedDataLoader.cost F n d c) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀ i : Fin (boxSize n d*boxSize n d),
        val F canonical names.q.WS τ (5+i.val)=flatData (rowData n d rows) i) ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr1,hS1,hc1,hcomp1,hframe1,hvars1,ha1,hi1,ho1⟩ :=
    compress_of_loaded (fieldMacros F) names.q cn d rows hL
      ⟨hS,hz,names_valid.q,cn_valid,by rw [hL.2.1]; exact hR,by rw [hL.1,hL.2.1]; exact hraw⟩
  have hc : ξ.vars cn.cc ≤ boxSize n d := by rw [hc1]; exact compress_length rows
  have hNc : ξ.vars names.q.N=boxSize n d := by
    rw [hvars1 names.q.N (by decide) (by decide)]; exact hL.1
  have hzc : val F canonical names.q.WS ξ 0=0 := by
    rw [hframe1 0 (by omega) (Or.inl rfl)]; exact hz
  have hfitc : inStart (boxSize n d) (ξ.vars cn.cc) ≤ S := by
    have hh:=Nat.mul_le_mul_right (boxSize n d) hc
    unfold inStart at *
    omega
  obtain ⟨τ,hr2,hS2,_,hdata,hzero,hi2,ho2⟩ :=
    Problem18P34Subfield20261003NRecursiveFixedData.run_from_compressed F n d B S rows ξ
      hS1 hzc hNc hcomp1 hc hfitc hsquare hN
  have hscope : Scoped canonical (Problem18P34Subfield20261003NConcreteFixedDataLoader.program F n d) := by
    simp [Problem18P34Subfield20261003NConcreteFixedDataLoader.program,setupFill,setupGather,
      Problem18ClaudeIMPBankLoad20261001.fillCom,
      Problem18ClaudeIMPBankLoad20261001.fillBody,
      Problem18ClaudeIMPChosenPrefix20261002.chosenCom,
      Problem18ClaudeIMPChosenPrefix20261002.chosenBody,field_scoped]
  refine ⟨τ,ξ.vars cn.cc,hc,hr1.seq hr2,hS2,hdata,hzero,?_,hi2.trans hi1,ho2.trans ho1⟩
  intro a hm hs
  exact (caller_array_preserved hscope hr2 a hm hs).trans (ha1 a hm hs)
end
end Mathproof.Problem18P34Subfield20261003NRecursiveCoefficientRebuild
end

-- Module 1359/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveSnapshot
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NRecursiveSnapshot
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ConcreteArrayBank20261002 Problem18P34Subfield20261003NConcreteRawBankInitializer
open Problem18ConcreteSlotTransport20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

def program (P : Config) : Com :=
  .seq (Problem18ConcreteArrayCopy20261002.program canonical.mem P.memoryBank P.idx P.count)
    (saveLayoutProgram P.layoutBank P.count)

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (S B : Nat)
    (σ : Env) (hS : Slots F canonical names.q.WS S B σ)
    (hc : σ.vars P.count=(σ.arrs canonical.mem).length)
    (hbank : (σ.arrs P.memoryBank).length=(σ.arrs canonical.mem).length)
    (hlayout : (σ.arrs P.layoutBank).length=7)
    (hwords : ∀ k (hk : k < (σ.arrs canonical.mem).length), (σ.arrs canonical.mem)[k] < B)
    (himage : ∀ v ∈ image P.count σ, v < B) (hseven : 7 < B)
    (hapart : P.memoryBank ≠ P.layoutBank) :
    ∃ τ, Run B (program P) σ τ (12*(σ.arrs canonical.mem).length+27) ∧
      Slots F canonical names.q.WS S B τ ∧
      Ready F B σ P.memoryBank P.layoutBank P.count τ ∧
      τ.arrs canonical.mem=σ.arrs canonical.mem ∧
      (∀ a, a ≠ P.memoryBank → a ≠ P.layoutBank → τ.arrs a=σ.arrs a) ∧
      (∀ x, x ≠ P.idx → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr1,hmem,ha,hv,hi,ho⟩ := copy_all canonical.mem P.memoryBank P.idx P.count
    hP.memory_name.symm hP.idx_count B σ hS.base.memory_word hc hbank hwords
  have himageξ : image P.count ξ=image P.count σ := by
    unfold image
    have hh (x : String) (hx : x ∈ protectedNames P.count) := hv x (hP.idx_protected x hx).symm
    rw [hh canonical.e (by simp [protectedNames]),hh canonical.p (by simp [protectedNames]),
      hh canonical.modBase (by simp [protectedNames]),hh canonical.exp (by simp [protectedNames]),
      hh names.q.WS (by simp [protectedNames]),hh names.qr (by simp [protectedNames]),
      hh P.count (by simp [protectedNames])]
  obtain ⟨hr2,hl2,ha2,hv2,hi2,ho2⟩ := saveLayout_run P.layoutBank P.count B ξ
    (by rw [ha P.layoutBank hapart.symm]; exact hlayout)
    (by rw [himageξ]; exact himage) hseven
  let τ:=savedLayout P.layoutBank P.count ξ
  have hmemτ : τ.arrs canonical.mem=σ.arrs canonical.mem :=
    (ha2 _ hP.layout_name.symm).trans (ha _ hP.memory_name.symm)
  have hsτ : Slots F canonical names.q.WS S B τ := by
    apply Slots.transport hS
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · rw [show τ.vars=ξ.vars from hv2]; exact hv _ (hP.idx_protected _ (by simp [protectedNames])).symm
    · exact hmemτ
    · exact (ha2 _ hP.layout_scratch.symm).trans (ha _ hP.memory_scratch.symm)
  refine ⟨τ,?_,hsτ,?_,hmemτ,?_,?_,hi2.trans hi,ho2.trans ho⟩
  · apply (hr1.seq hr2).mono; omega
  · exact ⟨hsτ.base,(ha2 _ hapart).trans hmem,hl2.trans himageξ,
      congrArg List.length hmemτ,hi2.trans hi⟩
  · intro a hm hl; exact (ha2 a hl).trans (ha a hm)
  · intro x hx; rw [show τ.vars=ξ.vars from hv2]; exact hv x hx
end
end Mathproof.Problem18P34Subfield20261003NRecursiveSnapshot
end

-- Module 1360/1686: Mathproof.Meta.Problem18P34Subfield20261003NRecursiveCapture
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NRecursiveCapture
open Problem18P34Subfield20261003Semantics (SolverSize)

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Subfield20261003NConcreteClauseBatch Problem18P34Subfield20261003NConcreteClauseSandbox
open Problem18ConcreteLayoutBank20261002 Problem18P34Subfield20261003NConcreteFixedLevelRoutine
open Problem18ConcreteSlotTransport20261002 Problem18RecursiveMemoryWords20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [SolverSize K] [DecidableEq K]

def program (P : Config) (capacity : String) : Com :=
  .seq (.assign P.count (.get capacity (.lit 6)))
    (.seq (.assign names.qr (.get capacity (.lit 5))) (Problem18P34Subfield20261003NRecursiveSnapshot.program P))
def prepared (P : Config) (M Q : Nat) (σ : Env) : Env :=
  (σ.setVar P.count M).setVar names.qr Q

theorem run (P : Config) (hP : P.Valid) (F : FieldPresentation K) (S B M Q : Nat)
    (capacity : String) (σ : Env) (hS : Slots F canonical names.q.WS S B σ)
    (hM : (σ.arrs canonical.mem).length=M) (hcap : (σ.arrs capacity)[6]?=some M)
    (hcard : (σ.arrs capacity)[5]?=some Q) (hQ : Q < B)
    (hbank : (σ.arrs P.memoryBank).length=M) (hlayout : (σ.arrs P.layoutBank).length=7)
    (hwords : Words B canonical.mem σ) (hseven : 7 < B)
    (hapart : P.memoryBank ≠ P.layoutBank) (hcount : P.count ∉ regNames canonical) :
    ∃ τ, Run B (program P capacity) σ τ (12*M+33) ∧
      Slots F canonical names.q.WS S B (prepared P M Q σ) ∧
      Slots F canonical names.q.WS S B τ ∧
      Ready F B (prepared P M Q σ) P.memoryBank P.layoutBank P.count τ ∧
      τ.arrs canonical.mem=σ.arrs canonical.mem ∧
      (∀ a, a ≠ P.memoryBank → a ≠ P.layoutBank → τ.arrs a=σ.arrs a) ∧
      (∀ x, x ≠ P.idx → x ≠ P.count → x ≠ names.qr → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hMB : M < B := by rw [← hM]; exact hS.base.memory_word
  let ξ:=σ.setVar P.count M
  let η:=prepared P M Q σ
  have hcw : P.count ≠ names.q.WS := by
    intro h; exact hP.count_fresh (by rw [h]; simp [fixedTargets])
  have hcq : P.count ≠ names.qr := by
    intro h; exact hP.count_fresh (by rw [h]; simp [fixedTargets])
  have hsη : Slots F canonical names.q.WS S B η :=
    (hS.setVar F canonical hcount hcw M).setVar F canonical (by decide) (by decide) Q
  have hr1 : Run B (.assign P.count (.get capacity (.lit 6))) σ ξ 3 :=
    Run.assign (evalB_get (evalB_lit (by omega)) hcap hMB)
  have hr2 : Run B (.assign names.qr (.get capacity (.lit 5))) ξ η 3 :=
    Run.assign (evalB_get (evalB_lit (by omega)) hcard hQ)
  have hcη : η.vars P.count=(η.arrs canonical.mem).length := by
    simp [η,prepared,hcq,hM]
  have hqη : η.vars names.qr=Q := by simp [η,prepared]
  have himage : ∀ v ∈ image P.count η, v < B := by
    intro v hv
    simp only [image,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hsη.base.degree]; exact e_lt F canonical hsη.base
    · rw [hsη.base.prime]; have := hsη.base.arithmetic_word; nlinarith
    · have := hsη.base.modulus_fit; have := hsη.base.memory_word; omega
    · exact hsη.base.exp_word
    · have := hsη.fit; have := hsη.base.memory_word; omega
    · exact hQ
    · rw [hcη]; exact hsη.base.memory_word
  obtain ⟨τ,hr3,hsτ,hrdy,hmτ,ha,hv,hi,ho⟩ :=
    Problem18P34Subfield20261003NRecursiveSnapshot.run P hP F S B η hsη hcη
      (by simpa [η,prepared,hM] using hbank) hlayout
      (fun k hk => hwords _ (List.getElem_mem hk)) himage hseven hapart
  refine ⟨τ,?_,hsη,hsτ,hrdy,hmτ,ha,?_,hi,ho⟩
  · apply (hr1.seq (hr2.seq hr3)).mono
    simp only [η,prepared,arrs_setVar,hM]; omega
  · intro x hi hc hq
    rw [hv x hi]
    simp [η,prepared,hc,hq]
end
end Mathproof.Problem18P34Subfield20261003NRecursiveCapture
end

-- Module 1362/1686: Mathproof.Meta.Problem18P34Subfield20261003NConcreteDescendantBudget
section
/-! A finite allocation envelope covering all collision descendants. The level
index is used here: every descent inherits a proved smaller resource envelope.
This is the numerical part of allocation, not a claim that memory is initialized. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Subfield20261003NConcreteDescendantBudget
open Problem18P34Subfield20261003Descent

open Problem18P34Subfield20261003Semantics (SolverSize)

open Problem18CollisionChild20261001 Problem18CollisionLocus20261001
open Problem18P34Subfield20261003NConcreteFixedStaticBounds
open Problem18FixedComponentTest20261001 Problem18ComponentParameters20261001
open Problem18QuantifiedFormulaElimination20261001 Problem18QuantifierElimination20261001
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParametersGeom20261001
noncomputable section

def childSlots (n d : Nat) : Nat :=
  maxList ((childCands n d).map fun pc =>
    Problem18P34Subfield20261003NConcreteClauseDecision.size pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2))

def childWords (n d : Nat) : Nat :=
  max (childCands n d).length (maxList ((childCands n d).map fun pc =>
    Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed pc.2))

def fixedSlots (n d : Nat) : Nat :=
  maxList ((patterns (boxSize n (cpE n d))).flatMap fun pat =>
    (clauses (qe (template n d pat))).map fun cl =>
      Problem18P34Subfield20261003NConcreteClauseDecision.size cl (requiredDepth n d))

/-- Coefficient reference and Problem18P34Subfield20261003Semantics.child solver allocation, all independent of q. -/
def localSlots (n d : Nat) : Nat := max (childSlots n d) (fixedSlots n d)
def localWords (n d : Nat) : Nat := max (childWords n d) (requiredWord n d)

/-- Maximum over a finite chain of static descendant degrees. -/
def envelope (need : Nat → Nat → Nat) (n : Nat) : Nat → Nat → Nat
  | 0,d => need n d
  | l+1,d => max (need n d) (envelope need n l (collDeg n d))

theorem local_le_envelope (need : Nat → Nat → Nat) (n l d : Nat) :
    need n d ≤ envelope need n l d := by
  cases l with
  | zero => rfl
  | succ l => exact Nat.le_max_left _ _

theorem child_le_envelope (need : Nat → Nat → Nat) (n l d : Nat) :
    envelope need n l (collDeg n d) ≤ envelope need n (l+1) d :=
  Nat.le_max_right _ _

/-- One allocation bound descends without any monotonicity assumption on degree
or on the sizes of generated formulas. -/
theorem descend (need : Nat → Nat → Nat) (n l d S : Nat)
    (h : envelope need n (l+1) d ≤ S) :
    envelope need n l (collDeg n d) ≤ S :=
  (child_le_envelope need n l d).trans h

theorem candidate_slots (n l d : Nat) (pc : Cand n d) (hpc : pc∈childCands n d) :
    Problem18P34Subfield20261003NConcreteClauseDecision.size pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2) ≤ envelope localSlots n l d := by
  have h : Problem18P34Subfield20261003NConcreteClauseDecision.size pc.2
      (Problem18P34Subfield20261003NConcreteClauseAutoPoint.depth pc.2) ≤ childSlots n d :=
    le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  exact (h.trans (Nat.le_max_left _ _)).trans (local_le_envelope localSlots n l d)

theorem candidate_words (n l d : Nat) (pc : Cand n d) (hpc : pc∈childCands n d) :
    Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed pc.2 ≤ envelope localWords n l d := by
  have h : Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed pc.2 ≤
      maxList ((childCands n d).map fun pc =>
        Problem18P34Subfield20261003NConcreteClauseAutoPoint.wordNeed pc.2) :=
    le_maxList_of_mem (List.mem_map.mpr ⟨pc,hpc,rfl⟩)
  exact ((h.trans (Nat.le_max_right _ _)).trans (Nat.le_max_left _ _)).trans
    (local_le_envelope localWords n l d)

theorem candidate_count (n l d : Nat) :
    (childCands n d).length ≤ envelope localWords n l d :=
  ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans
    (local_le_envelope localWords n l d)

theorem fixed_slots (n l d : Nat)
    (pat : Σ k : Nat,Fin k → Fin (boxSize n (cpE n d)))
    (hpat : pat∈patterns (boxSize n (cpE n d)))
    (cl : Clause (Fin (boxSize n d*boxSize n d+pat.1*boxSize n (cpE n d))) Int)
    (hcl : cl∈clauses (qe (template n d pat))) :
    Problem18P34Subfield20261003NConcreteClauseDecision.size cl (requiredDepth n d) ≤
      envelope localSlots n l d := by
  have h : Problem18P34Subfield20261003NConcreteClauseDecision.size cl (requiredDepth n d) ≤
      fixedSlots n d := by
    apply le_maxList_of_mem
    exact List.mem_flatMap.mpr ⟨pat,hpat,List.mem_map.mpr ⟨cl,hcl,rfl⟩⟩
  exact (h.trans (Nat.le_max_right _ _)).trans (local_le_envelope localSlots n l d)

end
end Mathproof.Problem18P34Subfield20261003NConcreteDescendantBudget
end

-- Module 1399/1686: Mathproof.Meta.Problem18IMPIntertwinerScan20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPIntertwinerScan20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPCopy20261001 Problem18IMPConcreteElimination20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
noncomputable section

def q : RNames := ⟨"P18.kernel.WS","P18.kernel.N","P18.kernel.c","P18.kernel.n",
  "P18.kernel.u","P18.kernel.w","P18.kernel.j","P18.kernel.i","P18.kernel.pv","P18.kernel.f"⟩
def flag : String := "P18.kernel.flag"
def zeroIndex : String := "P18.kernel.zeroIndex"
def bank : String := "P18.kernel.bank"
def index : String := "P18.kernel.index"
def selected : String := "P18.kernel.selected"

def blockSize (n m : ℕ) : ℕ := rowStart ((n+1)+m) m

def bankAddress (n m j : ℕ) : ℕ := (j+1)*blockSize n m

def bankExpr : Expr := .bin .mul (.bin .add (.var index) (.lit 1)) (rowBase q (.var q.c))

def body : Com := .seq (.assign bank bankExpr)
  (.seq (Problem18IMPIntertwinerTrialBank20261001.program q flag zeroIndex bank)
    (.ite (.eq (.var flag) (.lit 0))
      (.seq (.assign selected (.var index)) (.assign index (.var q.c)))
      (.assign index (.bin .add (.var index) (.lit 1)))))

def program : Com := .seq (.assign index (.lit 0))
  (.seq (.assign selected (.lit 0)) (.seq (.assign flag (.lit 1))
    (.while (.lt (.var index) (.var q.c)) body)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def Banks {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (σ : Env) : Prop :=
  ∀j : Fin m,
    val F canonical q.WS σ (bankAddress n m j.val)=0 ∧
    (∀t : Fin ((n+1)+m), val F canonical q.WS σ (bankAddress n m j.val+5+t.val)=
      read (query (m:=m) Problem18EliminationKernelWitness20261001.target) t) ∧
    (∀i : Fin m, ∀t : Fin ((n+1)+m),
      val F canonical q.WS σ (bankAddress n m j.val+rowStart ((n+1)+m) i.val+t.val)=
        read (augmented (Problem18EliminationKernelWitness20261001.columns A j) i) t)

def cost (n m : ℕ) : ℕ :=
  (copyCost (fieldMacros F) (.lit 0) (.var bank) (blockSize n m)+
    reduceCost (fieldMacros F) q ((n+1)+m) (n+1) m + zeroCost (fieldMacros F) (n+1)+58)*m+12

theorem q_valid : q.Valid canonical := by constructor <;> decide

private theorem addr_fit {n m Sn : ℕ} (hfit : (m+1)*blockSize n m ≤ Sn) (j : Fin m) :
    blockSize n m ≤ bankAddress n m j.val ∧ bankAddress n m j.val+blockSize n m ≤ Sn := by
  have h1:=Nat.mul_le_mul_right (blockSize n m) (show 1 ≤ j.val+1 by omega)
  have h2:=Nat.mul_le_mul_right (blockSize n m) (show j.val+2 ≤ m+1 by omega)
  simp only [one_mul] at h1
  unfold bankAddress
  constructor
  · exact h1
  · nlinarith

private theorem row_offset_lt {n m : ℕ} (i : Fin m) (t : Fin ((n+1)+m)) :
    rowStart ((n+1)+m) i.val+t.val < blockSize n m := by
  have h:=Nat.mul_le_mul_right ((n+1)+m) (show i.val+1 ≤ m by omega)
  have ht:=t.isLt
  unfold blockSize rowStart
  nlinarith

private theorem banks_of_frame {n m Sn : ℕ} (A : Matrix (Fin n) (Fin m) K) {σ τ : Env}
    (hfit : (m+1)*blockSize n m ≤ Sn) (hdata : Banks F A σ)
    (hmem : ∀s < Sn,blockSize n m ≤ s → val F canonical q.WS τ s=val F canonical q.WS σ s) :
    Banks F A τ := by
  intro j
  have hf:=addr_fit hfit j
  have hL:0 < blockSize n m:=by unfold blockSize rowStart; omega
  refine ⟨?_,?_,?_⟩
  · rw [hmem _ (by omega) hf.1]; exact (hdata j).1
  · intro t
    have ht:=t.isLt
    have hs:5+t.val < blockSize n m:=by unfold blockSize rowStart; omega
    rw [hmem _ (by omega) (by omega)]
    exact (hdata j).2.1 t
  · intro i t
    have hs:=row_offset_lt i t
    rw [hmem _ (by omega) (by omega)]
    exact (hdata j).2.2 i t

private theorem bank_inputs {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) {σ : Env}
    (hdata : Banks F A σ) (j : Fin m) :
    val F canonical q.WS σ (bankAddress n m j.val)=0 ∧
    restRows (fun s=>val F canonical q.WS σ (bankAddress n m j.val+s)) ((n+1)+m) m 0 =
      (rows (Problem18EliminationKernelWitness20261001.columns A j)).map read ∧
    rowVec (fun s=>val F canonical q.WS σ (bankAddress n m j.val+s)) 5 ((n+1)+m)=
      read (query (m:=m) Problem18EliminationKernelWitness20261001.target) := by
  refine ⟨(hdata j).1,?_,?_⟩
  · apply List.ext_getElem
    · simp [restRows,rows]
    · intro i hi hi'
      funext t
      have him : i < m:=by simpa [restRows] using hi
      simpa [restRows,rows,rowVec,Nat.add_assoc] using (hdata j).2.2 ⟨i,him⟩ t
  · funext t
    simpa only [rowVec,Nat.add_assoc] using (hdata j).2.1 t

private structure Invariant_m1398 {n m : ℕ} (B Sn : ℕ) (A : Matrix (Fin n) (Fin m) K)
    (σ τ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B τ
  dim : τ.vars q.N=(n+1)+m
  prefix_len : τ.vars q.n=n+1
  cols : τ.vars q.c=m
  index_le : τ.vars index ≤ m
  flag_le : τ.vars flag ≤ 1
  running : τ.vars index < m → τ.vars flag=1
  failed : τ.vars flag=1 → ∀j : Fin m,j.val < τ.vars index →
    Problem18EliminationKernelWitness20261001.test A j=false
  success : τ.vars flag=0 → ∃j : Fin m,
    (List.finRange m).find? (Problem18EliminationKernelWitness20261001.test A)=some j ∧
    τ.vars selected=j.val ∧
    ∀i : Fin m,val F canonical q.WS τ (5+((n+1)+i.val))=
      -Problem18EliminationKernelWitness20261001.candidate A j i
  memory : ∀s < Sn,blockSize n m ≤ s → val F canonical q.WS τ s=val F canonical q.WS σ s
  input : τ.inp=σ.inp
  output : τ.out=σ.out

/-- Complete finite normalized-trial selector over explicitly encoded banks.
The input contents and allocation are representation data, not Run premises. -/
theorem scan_run_framed {B Sn n m : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (A : Matrix (Fin n) (Fin m) K)
    (hN : σ.vars q.N=(n+1)+m) (hn : σ.vars q.n=n+1) (hc : σ.vars q.c=m)
    (hfit : (m+1)*blockSize n m ≤ Sn) (hdata : Banks F A σ) :
    ∃τ, Run B program σ τ (cost F n m) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars flag ≤ 1 ∧
      (τ.vars flag=1 ↔ Problem18EliminationKernelWitness20261001.witness A=none) ∧
      (τ.vars flag=0 → ∃j : Fin m,
        (List.finRange m).find? (Problem18EliminationKernelWitness20261001.test A)=some j ∧
        τ.vars selected=j.val ∧
        ∀i : Fin m, val F canonical q.WS τ (5+((n+1)+i.val))=
          -Problem18EliminationKernelWitness20261001.candidate A j i) ∧
      (∀s < Sn,blockSize n m ≤ s → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧ τ.vars q.N=(n+1)+m ∧ τ.vars q.n=n+1 ∧ τ.vars q.c=m := by
  have hL : 0 < blockSize n m := by unfold blockSize rowStart; omega
  have hLS : blockSize n m ≤ Sn := by nlinarith
  have hLB : blockSize n m < B := lt_of_le_of_lt hLS hS.slots_word
  have hmB : m < B := by nlinarith [hS.slots_word]
  have hNB : (n+1)+m < B := by unfold blockSize rowStart at hLB; omega
  have hB : 1 < B := by unfold blockSize rowStart at hLB; omega
  let I := Invariant_m1398 F B Sn A σ
  let P := copyCost (fieldMacros F) (.lit 0) (.var bank) (blockSize n m)+
    reduceCost (fieldMacros F) q ((n+1)+m) (n+1) m+zeroCost (fieldMacros F) (n+1)+38
  let start := ((σ.setVar index 0).setVar selected 0).setVar flag 1
  have hstart : I start := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
    · exact Slots.setVar F canonical (Slots.setVar F canonical
        (Slots.setVar F canonical hS (by decide) (by decide) 0) (by decide) (by decide) 0)
        (by decide) (by decide) 1
    · simpa [start,index,selected,flag,q] using hN
    · simpa [start,index,selected,flag,q] using hn
    · simpa [start,index,selected,flag,q] using hc
    · simp [start,index,selected,flag]
    · simp [start,index,selected,flag]
    · intro _; simp [start,index,selected,flag]
    · intro _ j hj; simp [start,index,selected,flag] at hj
    · intro hf; simp [start,index,selected,flag] at hf
    · intro s hs hg
      simp only [start,val_setVar F canonical (show flag≠q.WS by decide),
        val_setVar F canonical (show selected≠q.WS by decide),
        val_setVar F canonical (show index≠q.WS by decide)]
  have hdef : ∀τ,I τ → ∃v,(Cond.lt (.var index) (.var q.c)).evalB B τ=some v := by
    intro τ ht
    exact evalB_condLt_vars (by have := ht.index_le; omega) (by rw [ht.cols]; omega)
  have hstep : ∀τ,I τ → (Cond.lt (.var index) (.var q.c)).evalB B τ=some true →
      ∃ν,Run B body τ ν P ∧ I ν ∧ m-ν.vars index < m-τ.vars index := by
    intro τ ht hcond
    have hi : τ.vars index < m := by
      rw [evalB_condLt (evalB_var (by have := ht.index_le; omega))
        (evalB_var (by rw [ht.cols]; omega))] at hcond
      simpa only [Option.some.injEq,decide_eq_true_eq,ht.cols] using hcond
    let j : Fin m := ⟨τ.vars index,hi⟩
    have hf:=addr_fit hfit j
    have he : bankExpr.evalB B τ=some (bankAddress n m j.val) := by
      unfold bankExpr bankAddress
      apply evalB_bin
      · exact evalB_bin (evalB_var (by omega)) (evalB_lit hB)
          (by change τ.vars index+1 < B; omega)
      · exact evalB_rowBase q (by rw [←ht.cols]; exact evalB_var (by rw [ht.cols]; omega)) ht.dim hLB
      · change (τ.vars index+1)*blockSize n m < B
        have := hS.slots_word; dsimp only [j] at hf; unfold bankAddress at hf; omega
    let η := τ.setVar bank (bankAddress n m j.val)
    have hη : Slots F canonical q.WS Sn B η :=
      Slots.setVar F canonical ht.slots (by decide) (by decide) _
    have hηdata : Banks F A η := by
      have hh:=banks_of_frame F A hfit hdata ht.memory
      simpa only [Banks,η,val_setVar F canonical (show bank≠q.WS by decide)] using hh
    have hin:=bank_inputs F A hηdata j
    obtain ⟨ξ,hr,hξ,hNξ,hzξ,hiff,hcoord,hmem,hregs,hinp,hout⟩ :=
      Problem18IMPIntertwinerTrialBank20261001.bank_trial_run F q q_valid flag zeroIndex bank
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hη
        (Problem18EliminationKernelWitness20261001.columns A j)
        Problem18EliminationKernelWitness20261001.target
        (by simpa [η,q,bank] using ht.dim) (by simpa [η,q,bank] using ht.prefix_len)
        (by simpa [η,q,bank] using ht.cols)
        (by simpa only [η,vars_setVar,if_true,blockSize] using hf.2)
        (by simpa only [η,vars_setVar,if_true,blockSize] using hf.1)
        (by simpa only [η,vars_setVar,if_true,blockSize] using hin.1)
        (by simpa only [η,vars_setVar,if_true,blockSize] using hin.2.1)
        (by simpa only [η,vars_setVar,if_true,blockSize] using hin.2.2)
    have hiξ : ξ.vars index=τ.vars index := by
      rw [hregs index (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [η,index,bank]
    have hnξ : ξ.vars q.n=n+1 := by
      rw [hregs q.n (by decide) (by decide) (by decide) (by decide) (by decide)]
      simpa [η,q,bank] using ht.prefix_len
    have hcξ : ξ.vars q.c=m := by
      rw [hregs q.c (by decide) (by decide) (by decide) (by decide) (by decide)]
      simpa [η,q,bank] using ht.cols
    have hmemξ : ∀s < Sn,blockSize n m ≤ s → val F canonical q.WS ξ s=val F canonical q.WS σ s := by
      intro s hs hg
      rw [hmem s hs hg,val_setVar F canonical (show bank≠q.WS by decide)]
      exact ht.memory s hs hg
    have hrunprefix := (Run.assign (x:=bank) he).seq hr
    by_cases hz0 : ξ.vars flag=0
    · have htest : Problem18EliminationKernelWitness20261001.test A j=true :=
        (Problem18EliminationKernelWitness20261001.test_iff A j).mpr (hiff.mp hz0)
      have hfind := find_finRange_some m (Problem18EliminationKernelWitness20261001.test A) j htest
        (ht.failed (ht.running hi))
      let ν := (ξ.setVar selected (τ.vars index)).setVar index m
      have hfirst : Run B (.assign selected (.var index)) ξ (ξ.setVar selected (τ.vars index)) 2 := by
        apply Run.assign
        rw [←hiξ]; exact evalB_var (by rw [hiξ]; omega)
      have hlast : Run B (.assign index (.var q.c)) (ξ.setVar selected (τ.vars index)) ν 2 := by
        apply Run.assign
        have hh : (ξ.setVar selected (τ.vars index)).vars q.c=m := by simpa only [vars_setVar,show q.c≠selected by decide,if_false] using hcξ
        rw [←hh]; exact evalB_var (by rw [hh]; omega)
      have hc0 : (Cond.eq (.var flag) (.lit 0)).evalB B ξ=some true := by
        rw [evalB_condEq (evalB_var (show ξ.vars flag < B by omega))
          (evalB_lit (show 0 < B by omega)),hz0]; rfl
      have htail := Run.ite_true (d:=.assign index (.bin .add (.var index) (.lit 1))) hc0 (hfirst.seq hlast)
      refine ⟨ν,?_,?_,?_⟩
      · have hh := (Run.assign (x:=bank) he).seq (hr.seq htail)
        change Run B body τ ν _ at hh
        exact hh.mono (by dsimp [P,bankExpr,rowBase,plus,Expr.size,Cond.size,blockSize]; omega)
      · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · exact Slots.setVar F canonical (Slots.setVar F canonical hξ (by decide) (by decide) _)
            (by decide) (by decide) _
        · simpa [ν,q,selected,index] using hNξ
        · simpa [ν,q,selected,index] using hnξ
        · simpa [ν,q,selected,index] using hcξ
        · simp [ν,index]
        · simp only [ν,vars_setVar,show flag≠index by decide,show flag≠selected by decide,if_false,hz0]; omega
        · intro hh; simp [ν,index] at hh
        · intro hh; simp only [ν,vars_setVar,show flag≠index by decide,show flag≠selected by decide,if_false,hz0] at hh; omega
        · intro _
          refine ⟨j,hfind,?_,?_⟩
          · simp [ν,selected,index,j]
          · intro i
            simpa only [ν,val_setVar F canonical (show index≠q.WS by decide),
              val_setVar F canonical (show selected≠q.WS by decide),
              Problem18EliminationKernelWitness20261001.candidate] using hcoord i
        · intro s hs hg
          simpa only [ν,val_setVar F canonical (show index≠q.WS by decide),
            val_setVar F canonical (show selected≠q.WS by decide)] using hmemξ s hs hg
        · exact hinp.trans ht.input
        · exact hout.trans ht.output
      · simp only [ν,vars_setVar,if_true,Nat.sub_self]
        omega
    · have hz1 : ξ.vars flag=1 := by omega
      have htest : Problem18EliminationKernelWitness20261001.test A j=false := by
        cases he : Problem18EliminationKernelWitness20261001.test A j
        · rfl
        · exact False.elim (hz0 (hiff.mpr ((Problem18EliminationKernelWitness20261001.test_iff A j).mp he)))
      let ν := ξ.setVar index (τ.vars index+1)
      have hlast : Run B (.assign index (.bin .add (.var index) (.lit 1))) ξ ν 4 := by
        apply Run.assign
        apply evalB_bin
        · rw [←hiξ]; exact evalB_var (by rw [hiξ]; omega)
        · exact evalB_lit hB
        · change τ.vars index+1 < B; omega
      have hc1 : (Cond.eq (.var flag) (.lit 0)).evalB B ξ=some false := by
        rw [evalB_condEq (evalB_var (show ξ.vars flag < B by omega))
          (evalB_lit (show 0 < B by omega)),hz1]; rfl
      have htail := Run.ite_false
        (c:=.seq (.assign selected (.var index)) (.assign index (.var q.c))) hc1 hlast
      refine ⟨ν,?_,?_,?_⟩
      · have hh := (Run.assign (x:=bank) he).seq (hr.seq htail)
        change Run B body τ ν _ at hh
        exact hh.mono (by dsimp [P,bankExpr,rowBase,plus,Expr.size,Cond.size,blockSize]; omega)
      · refine ⟨Slots.setVar F canonical hξ (by decide) (by decide) _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simpa [ν,q,index] using hNξ
        · simpa [ν,q,index] using hnξ
        · simpa [ν,q,index] using hcξ
        · simp only [ν,vars_setVar,if_true]; omega
        · simp only [ν,vars_setVar,show flag≠index by decide,if_false,hz1]; omega
        · intro _; simp only [ν,vars_setVar,show flag≠index by decide,if_false,hz1]
        · intro _ l hl
          have hl' : l.val < τ.vars index+1 := by simpa [ν,index] using hl
          by_cases he : l.val=τ.vars index
          · have he' : l=j := Fin.ext he
            exact he' ▸ htest
          · exact ht.failed (ht.running hi) l (by omega)
        · intro hh; simp only [ν,vars_setVar,show flag≠index by decide,if_false,hz1] at hh; omega
        · intro s hs hg
          simpa only [ν,val_setVar F canonical (show index≠q.WS by decide)] using hmemξ s hs hg
        · exact hinp.trans ht.input
        · exact hout.trans ht.output
      · simp only [ν,vars_setVar,if_true]
        omega
  obtain ⟨τ,hr,ht,hstop⟩ := Run.while_count I (fun τ=>m-τ.vars index) P hdef hstep hstart
  have hend : τ.vars index=m := by
    rw [evalB_condLt (evalB_var (by have := ht.index_le; omega))
      (evalB_var (by rw [ht.cols]; omega))] at hstop
    have hi:=ht.index_le
    simp only [Option.some.injEq,Bool.false_eq_true,decide_eq_false_iff_not,not_lt,ht.cols] at hstop
    omega
  have hinit : Run B (.seq (.assign index (.lit 0))
      (.seq (.assign selected (.lit 0)) (.assign flag (.lit 1)))) σ start 6 := by
    exact (Run.assign (evalB_lit (by omega))).seq
      ((Run.assign (evalB_lit (by omega))).seq (Run.assign (evalB_lit hB)))
  refine ⟨τ,?_,ht.slots,ht.flag_le,?_,ht.success,ht.memory,ht.input,ht.output,ht.dim,ht.prefix_len,ht.cols⟩
  · have hh := (Run.assign (x:=index) (σ:=σ) (evalB_lit (by omega))).seq
      ((Run.assign (x:=selected) (σ:=σ.setVar index 0) (evalB_lit (by omega))).seq
      ((Run.assign (x:=flag) (σ:=(σ.setVar index 0).setVar selected 0) (evalB_lit hB)).seq hr))
    change Run B program σ τ _ at hh
    exact hh.mono (by simp only [start,vars_setVar,show index≠flag by decide,show index≠selected by decide,
      if_false,if_true,Nat.sub_zero,Cond.size,Expr.size]; dsimp [P,cost]; nlinarith)
  · constructor
    · intro hz1
      have hn : (List.finRange m).find? (Problem18EliminationKernelWitness20261001.test A)=none :=
        find_finRange_none m _ (fun j=>ht.failed hz1 j (by rw [hend]; exact j.isLt))
      simp [Problem18EliminationKernelWitness20261001.witness,hn]
    · intro hn
      by_contra hne
      have hz0 : τ.vars flag=0 := by have := ht.flag_le; omega
      obtain ⟨j,hj,_⟩:=ht.success hz0
      simp [Problem18EliminationKernelWitness20261001.witness,hj] at hn

theorem scan_run {B Sn n m : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (A : Matrix (Fin n) (Fin m) K)
    (hN : σ.vars q.N=(n+1)+m) (hn : σ.vars q.n=n+1) (hc : σ.vars q.c=m)
    (hfit : (m+1)*blockSize n m ≤ Sn) (hdata : Banks F A σ) :
    ∃τ, Run B program σ τ (cost F n m) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars flag ≤ 1 ∧
      (τ.vars flag=1 ↔ Problem18EliminationKernelWitness20261001.witness A=none) ∧
      (τ.vars flag=0 → ∃j : Fin m,
        (List.finRange m).find? (Problem18EliminationKernelWitness20261001.test A)=some j ∧
        τ.vars selected=j.val ∧
        ∀i : Fin m, val F canonical q.WS τ (5+((n+1)+i.val))=
          -Problem18EliminationKernelWitness20261001.candidate A j i) ∧
      (∀s < Sn,blockSize n m ≤ s → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hf,he,hc,hm,hi,ho,_⟩ := scan_run_framed F hS A hN hn hc hfit hdata
  exact ⟨τ,hr,hs,hf,he,hc,hm,hi,ho⟩

/-- Concrete field-macro bounds turn the actual loop count into a polynomial
in matrix dimensions and field-presentation parameters. -/
theorem cost_le (n m : ℕ) : cost F n m ≤ 3000*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+m+2)*(m+1)^3 := by
  let W := Problem18IMPConcreteEliminationBounds20261001.macroBudget F
  let N := (n+1)+m
  let T := W*(N+1)*(m+1)^2
  have hW : 1 ≤ W := (Problem18IMPConcreteEliminationBounds20261001.concrete_costBound F).one
  have hsq : m+1 ≤ (m+1)^2 := by nlinarith
  have hfactor : N+1 ≤ (N+1)*(m+1)^2 := by nlinarith
  have hT : 1 ≤ T := by dsimp [T]; exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _))
  have hL : blockSize n m+1 ≤ 6*((N+1)*(m+1)^2) := by
    have hmul:=Nat.mul_le_mul_left N hsq
    unfold blockSize rowStart
    dsimp [N] at *
    nlinarith
  have hc := Problem18ClaudeIMPCostBounds20261001.copyCost_le
    (Problem18IMPConcreteEliminationBounds20261001.concrete_costBound F)
    (Expr.lit 0) (Expr.var bank) (by decide) (by decide) (blockSize n m)
  have hc' : copyCost (fieldMacros F) (.lit 0) (.var bank) (blockSize n m) ≤ 1200*T := by
    calc _ ≤ 200*W*(blockSize n m+1) := hc
         _ ≤ 200*W*(6*((N+1)*(m+1)^2)) := Nat.mul_le_mul_left _ hL
         _ =1200*T := by dsimp [T]; ring
  have hr := Problem18IMPConcreteEliminationBounds20261001.reduce_cost F q N (n+1) m (by dsimp [N]; omega)
  have hr' : reduceCost (fieldMacros F) q N (n+1) m ≤ 1200*T := by simpa [T,mul_assoc] using hr
  have hz := Problem18ClaudeIMPCostBounds20261001.zeroCost_le
    (Problem18IMPConcreteEliminationBounds20261001.concrete_costBound F) (n+1)
  have hz' : zeroCost (fieldMacros F) (n+1) ≤ 50*T := by
    calc _ ≤ 50*W*(n+1+1) := hz
         _ ≤ 50*W*((N+1)*(m+1)^2) := Nat.mul_le_mul_left _ (by dsimp [N] at hfactor ⊢; omega)
         _ =50*T := by dsimp [T]; ring
  have hs : copyCost (fieldMacros F) (.lit 0) (.var bank) (blockSize n m)+
      reduceCost (fieldMacros F) q N (n+1) m+zeroCost (fieldMacros F) (n+1)+58 ≤ 2600*T := by omega
  have hm := Nat.mul_le_mul_right m hs
  unfold cost
  change _ ≤ 3000*W*(n+m+2)*(m+1)^3
  have he : 3000*W*(n+m+2)*(m+1)^3=3000*T*(m+1) := by dsimp [T,N]; ring
  rw [he]
  change _+12 ≤ _
  dsimp only [N] at hm
  nlinarith

end
end Mathproof.Problem18IMPIntertwinerScan20261001
end

-- Module 1400/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeScanBanksValues20261002
section
/-! # Explicit slot values of the intertwiner-scan banks

`query_target_value` and `row_columns_value` evaluate the query and the augmented rows of the
kernel-witness trial banks entry by entry; `banks_of_clauses` turns explicit per-slot clauses into
`Problem18IMPIntertwinerScan20261001.Banks`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeScanBanksValues20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPPivot20261001
open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open Problem18ClaudeIMPNormalizedBanks20261001

variable {K : Type} [Field K]

/-- The value of row `i` of bank `j` at position `t`. -/
def rowVal {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j i t : ℕ) : K :=
  if h : t < n ∧ i < m then A ⟨t, h.1⟩ ⟨i, h.2⟩
  else if t = n then (if i = j then 1 else 0) else if t = n + 1 + i then 1 else 0

variable [DecidableEq K]

theorem query_target_value {n m : ℕ} (t : Fin ((n + 1) + m)) :
    read (query (m := m) (Problem18EliminationKernelWitness20261001.target : Fin (n + 1) → K)) t =
      if t.val = n then 1 else 0 := by
  induction t using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left b =>
      simp [query, Problem18EliminationKernelWitness20261001.target, read_ofFn, Fin.addCases_left,
        Fin.coe_castAdd, b.isLt.ne]
    | right b =>
      have hb : b.val = 0 := by omega
      simp [query, Problem18EliminationKernelWitness20261001.target, read_ofFn, Fin.addCases_left,
        Fin.addCases_right, Fin.coe_castAdd, Fin.coe_natAdd, hb]
  | right b =>
    have hb : n + 1 + b.val ≠ n := by omega
    simp [query, read_ofFn, Fin.addCases_right, Fin.coe_natAdd, hb]

theorem row_columns_value {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (j i : Fin m)
    (t : Fin ((n + 1) + m)) :
    read (augmented (Problem18EliminationKernelWitness20261001.columns A j) i) t =
      rowVal A j.val i.val t.val := by
  induction t using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left b =>
      simp [augmented, Problem18EliminationKernelWitness20261001.columns, read_ofFn, rowVal,
        Fin.addCases_left, Fin.coe_castAdd, b.isLt, i.isLt]
    | right b =>
      have hb : b.val = 0 := by omega
      simp [augmented, Problem18EliminationKernelWitness20261001.columns, read_ofFn, rowVal,
        Fin.addCases_left, Fin.addCases_right, Fin.coe_castAdd, Fin.coe_natAdd, hb, Fin.ext_iff]
  | right b =>
    have h1 : ¬ (n + 1 + b.val < n) := by omega
    have h2 : n + 1 + b.val ≠ n := by omega
    simp only [augmented, read_ofFn, Fin.addCases_right, Fin.coe_natAdd, rowVal, h2, if_false]
    rw [dif_neg (fun h => h1 h.1), Pi.single_apply]
    by_cases hb : b = i
    · subst hb; simp
    · rw [if_neg hb, if_neg (fun e => hb (Fin.ext (by omega)))]

variable [Fintype K] (F : FieldPresentation K)

theorem bankL_eq_blockSize (n m : ℕ) :
    bankL n m = Problem18IMPIntertwinerScan20261001.blockSize n m := rfl

/-- **The scan banks from the explicit slot clauses of the normalized banks.** -/
theorem banks_of_clauses {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (τ : Env)
    (h0 : ∀ j < m, ∀ s < 5, val F canonical Problem18IMPIntertwinerScan20261001.q.WS τ
      ((j + 1) * bankL n m + s) = 0)
    (hq : ∀ j < m, ∀ t < bankN n m, val F canonical Problem18IMPIntertwinerScan20261001.q.WS τ
      ((j + 1) * bankL n m + 5 + t) = if t = n then 1 else 0)
    (hr : ∀ j < m, ∀ i < m, ∀ t < bankN n m,
      val F canonical Problem18IMPIntertwinerScan20261001.q.WS τ
        ((j + 1) * bankL n m + 5 + bankN n m + i * bankN n m + t) = rowVal A j i t) :
    Problem18IMPIntertwinerScan20261001.Banks F A τ := by
  intro j
  refine ⟨?_, fun t => ?_, fun i t => ?_⟩
  · have h := h0 j.val j.isLt 0 (by omega)
    rw [Nat.add_zero, bankL_eq_blockSize] at h
    exact h
  · rw [query_target_value]
    have h := hq j.val j.isLt t.val t.isLt
    rw [bankL_eq_blockSize] at h
    exact h
  · rw [row_columns_value]
    have h := hr j.val j.isLt i.val i.isLt t.val t.isLt
    have e : Problem18IMPIntertwinerScan20261001.bankAddress n m j.val +
        rowStart ((n + 1) + m) i.val + t.val =
        (j.val + 1) * bankL n m + 5 + bankN n m + i.val * bankN n m + t.val := by
      rw [bankL_eq_blockSize]
      unfold Problem18IMPIntertwinerScan20261001.bankAddress rowStart bankN; omega
    rw [e]
    exact h

end Mathproof.Problem18ClaudeScanBanksValues20261002
end

