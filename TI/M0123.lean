/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0034
public import TI.M0092

import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs

@[expose] public section
set_option linter.all false

-- Module 123/1686: Mathproof.Meta.Problem18AllFormatRoot20260930
section
namespace Mathproof.Problem18AllFormatRoot20260930
open scoped BigOperators Matrix
open Mathproof.Problem18OperationalMachine20260930
open Problem18OrthogonalAssembly

/-- The standard orthogonal branch uses exactly the already specified action. -/
theorem equivalent_orthogonal {K : Type} [Field K] {a b c : ℕ}
    (q : ℕ) (A B : RectTensor a b c K) :
    equivalent false q A B ↔ RectOrthogonalEquivalent A B := by
  simp only [equivalent, isometry, Bool.false_eq_true, ↓reduceIte,
    RectOrthogonalEquivalent]

/-- The root's q-power matrix action agrees with conjugate-transpose unitarity. -/
theorem isometry_unitary {K : Type} [Field K] [StarRing K]
    {q n : ℕ} (hstar : ∀ x : K, star x = x^q)
    (P : Matrix (Fin n) (Fin n) K) :
    isometry true q P ↔ Problem18Assembly.IsUnitary P := by
  change (P.map (fun x => x^q)).transpose * P = 1 ↔ Pᴴ * P = 1
  have hm : (P.map (fun x => x^q)).transpose = Pᴴ := by
    ext i j
    exact (hstar (P j i)).symm
  rw [hm]

/-- Compatibility with the existing concrete unitary tensor action. -/
theorem equivalent_unitary {K : Type} [Field K] [StarRing K]
    {q a b c : ℕ} (hstar : ∀ x : K, star x = x^q)
    (A B : RectTensor a b c K) :
    equivalent true q A B ↔ Problem18Assembly.RectUnitaryEquivalent A B := by
  simp only [equivalent, isometry_unitary hstar, Problem18Assembly.RectUnitaryEquivalent]
  rfl

end Mathproof.Problem18AllFormatRoot20260930
end

-- Module 124/1686: Mathproof.Meta.Problem18DimensionOneBoundary20260930
section
/-! Actual dimension-one reduction for the frozen standard-form action.
No complexity or density conclusion is asserted by these algebraic reductions. -/
namespace Mathproof.Problem18DimensionOneBoundary20260930
open Matrix Problem18OrthogonalAssembly
variable {K : Type} [Field K] {b c : ℕ}

def matrixOf (A : RectTensor 1 b c K) : Matrix (Fin c) (Fin b) K :=
  fun i j => A i (0,j)

theorem matrixOf_injective : Function.Injective (matrixOf (K := K) (b := b) (c := c)) := by
  intro A B h
  ext i j
  rcases j with ⟨j,k⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact congrFun (congrFun h i) k

theorem matrixOf_action (A : RectTensor 1 b c K)
    (P : Matrix (Fin 1) (Fin 1) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) :
    matrixOf (rectAction P Q R A) = R * matrixOf A * (P 0 0 • Q).transpose := by
  ext i j
  simp only [matrixOf, rectAction, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kronecker, Matrix.kronecker_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul]

theorem orthogonal_one_scalar (P : Matrix (Fin 1) (Fin 1) K)
    (hP : IsOrthogonal P) : P 0 0 * P 0 0 = 1 := by
  have h := congrFun (congrFun hP 0) 0
  simpa [Matrix.mul_apply] using h

theorem orthogonal_smul {n : ℕ} (z : K) (Q : Matrix (Fin n) (Fin n) K)
    (hz : z*z = 1) (hQ : IsOrthogonal Q) : IsOrthogonal (z • Q) := by
  unfold IsOrthogonal at *
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul, hQ]

theorem orthogonal_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) K)
    (hQ : IsOrthogonal Q) : IsOrthogonal Q.transpose := by
  simpa only [IsOrthogonal, Matrix.transpose_transpose] using (mul_eq_one_comm.mp hQ)

def MatrixOrthogonalEquivalent (F G : Matrix (Fin c) (Fin b) K) : Prop :=
  ∃ (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K),
    IsOrthogonal R ∧ IsOrthogonal Q ∧ R*F*Q=G

/-- The one-dimensional factor is absorbed exactly, in every characteristic. -/
theorem orthogonal_dimension_one_iff (A B : RectTensor 1 b c K) :
    RectOrthogonalEquivalent A B ↔ MatrixOrthogonalEquivalent (matrixOf A) (matrixOf B) := by
  constructor
  · rintro ⟨P,Q,R,hP,hQ,hR,hact⟩
    refine ⟨R, (P 0 0 • Q).transpose, hR,
      orthogonal_transpose _ (orthogonal_smul _ Q (orthogonal_one_scalar P hP) hQ), ?_⟩
    rw [← matrixOf_action, hact]
  · rintro ⟨R,Q,hR,hQ,hact⟩
    refine ⟨1,Q.transpose,R,?_,orthogonal_transpose Q hQ,hR,?_⟩
    · simp [IsOrthogonal]
    · apply matrixOf_injective
      simpa [matrixOf_action] using hact

/-- Exact agreement with the frozen root's orthogonal branch. -/
theorem root_orthogonal_dimension_one_iff (q : ℕ) (A B : RectTensor 1 b c K) :
    Mathproof.Problem18AllFormatRoot20260930.equivalent false q A B ↔
      MatrixOrthogonalEquivalent (matrixOf A) (matrixOf B) :=
  (Mathproof.Problem18AllFormatRoot20260930.equivalent_orthogonal q A B).trans
    (orthogonal_dimension_one_iff A B)

section Unitary
variable [StarRing K]

theorem unitary_one_scalar (P : Matrix (Fin 1) (Fin 1) K)
    (hP : Problem18Assembly.IsUnitary P) : star (P 0 0) * P 0 0 = 1 := by
  have h := congrFun (congrFun hP 0) 0
  simpa [Matrix.mul_apply] using h

theorem unitary_smul {n : ℕ} (z : K) (Q : Matrix (Fin n) (Fin n) K)
    (hz : star z*z = 1) (hQ : Problem18Assembly.IsUnitary Q) :
    Problem18Assembly.IsUnitary (z • Q) := by
  unfold Problem18Assembly.IsUnitary at *
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul, hQ]

theorem unitary_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) K)
    (hQ : Problem18Assembly.IsUnitary Q) : Problem18Assembly.IsUnitary Q.transpose := by
  have h := congrArg Matrix.transpose (mul_eq_one_comm.mp hQ)
  simpa [Problem18Assembly.IsUnitary, Matrix.transpose_mul, Matrix.conjTranspose,
    Matrix.transpose_map] using h

def MatrixUnitaryEquivalent (F G : Matrix (Fin c) (Fin b) K) : Prop :=
  ∃ (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K),
    Problem18Assembly.IsUnitary R ∧ Problem18Assembly.IsUnitary Q ∧ R*F*Q=G

theorem unitary_dimension_one_iff (A B : RectTensor 1 b c K) :
    Problem18Assembly.RectUnitaryEquivalent A B ↔
      MatrixUnitaryEquivalent (matrixOf A) (matrixOf B) := by
  constructor
  · rintro ⟨P,Q,R,hP,hQ,hR,hact⟩
    refine ⟨R, (P 0 0 • Q).transpose, hR,
      unitary_transpose _ (unitary_smul _ Q (unitary_one_scalar P hP) hQ), ?_⟩
    rw [← matrixOf_action]
    exact congrArg matrixOf hact
  · rintro ⟨R,Q,hR,hQ,hact⟩
    refine ⟨1,Q.transpose,R,?_,unitary_transpose Q hQ,hR,?_⟩
    · simp [Problem18Assembly.IsUnitary]
    · apply matrixOf_injective
      change matrixOf (rectAction 1 Q.transpose R A) = matrixOf B
      simpa [matrixOf_action] using hact

theorem root_unitary_dimension_one_iff (q : ℕ) (hstar : ∀ x : K, star x=x^q)
    (A B : RectTensor 1 b c K) :
    Mathproof.Problem18AllFormatRoot20260930.equivalent true q A B ↔
      MatrixUnitaryEquivalent (matrixOf A) (matrixOf B) :=
  (Mathproof.Problem18AllFormatRoot20260930.equivalent_unitary hstar A B).trans
    (unitary_dimension_one_iff A B)
end Unitary

/-- The exact regular-semismiple matrix source predicate from the written proof. -/
def OrthogonalGood (F : Matrix (Fin c) (Fin b) K) : Prop :=
  (F.transpose*F).det ≠ 0 ∧ Squarefree (F.transpose*F).charpoly

theorem orthogonal_gram_covariance
    (F : Matrix (Fin c) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K)
    (hR : IsOrthogonal R) :
    (R*F*Q).transpose*(R*F*Q) = Q.transpose*(F.transpose*F)*Q := by
  calc
    _ = Q.transpose * (F.transpose * (R.transpose*R) * F) * Q := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [show R.transpose*R=1 from hR]; simp

theorem orthogonal_gram_charpoly
    (F : Matrix (Fin c) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K)
    (hR : IsOrthogonal R) (hQ : IsOrthogonal Q) :
    ((R*F*Q).transpose*(R*F*Q)).charpoly = (F.transpose*F).charpoly := by
  rw [orthogonal_gram_covariance F R Q hR, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, show Q*Q.transpose=1 from mul_eq_one_comm.mp hQ,
    Matrix.one_mul]

theorem orthogonal_gram_det
    (F : Matrix (Fin c) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K)
    (hR : IsOrthogonal R) (hQ : IsOrthogonal Q) :
    ((R*F*Q).transpose*(R*F*Q)).det = (F.transpose*F).det := by
  rw [orthogonal_gram_covariance F R Q hR]
  calc
    _ = (Q.transpose*Q).det * (F.transpose*F).det := by
      simp only [Matrix.det_mul]; ring
    _ = _ := by rw [show Q.transpose*Q=1 from hQ, Matrix.det_one, one_mul]

/-- The proposed source set is invariant under actual standard orthogonal equivalence. -/
theorem orthogonal_good_invariant (F G : Matrix (Fin c) (Fin b) K)
    (h : MatrixOrthogonalEquivalent F G) : OrthogonalGood F ↔ OrthogonalGood G := by
  obtain ⟨R,Q,hR,hQ,rfl⟩ := h
  simp only [OrthogonalGood, orthogonal_gram_charpoly F R Q hR hQ,
    orthogonal_gram_det F R Q hR hQ]

/-- Necessary and sufficient recovery test; the marker preserves characteristic-two correctness. -/
theorem orthogonal_boundary_recovery [Fintype K]
    (F G : Matrix (Fin c) (Fin b) K) :
    MatrixOrthogonalEquivalent F G ↔
      ∃ Q : Matrix (Fin b) (Fin b) K, IsOrthogonal Q ∧
        LinearMap.ker (Problem18MarkedRecovery20260929.augment (F*Q).toLin'
          (Mathproof.Problem18FinalFactor20260930.standardMarker c)) =
        LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin'
          (Mathproof.Problem18FinalFactor20260930.standardMarker c)) ∧
        Q.transpose*(F.transpose*F)*Q = G.transpose*G := by
  constructor
  · rintro ⟨R,Q,hR,hQ,he⟩
    have hr := (Mathproof.Problem18FinalFactor20260930.final_orthogonal_factor_iff
      (F*Q) G).mp ⟨R,hR,by simpa only [Matrix.mul_assoc] using he⟩
    exact ⟨Q,hQ,hr.1,by simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hr.2⟩
  · rintro ⟨Q,hQ,hker,hgram⟩
    obtain ⟨R,hR,he⟩ :=
      (Mathproof.Problem18FinalFactor20260930.final_orthogonal_factor_iff (F*Q) G).mpr
        ⟨hker,by simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hgram⟩
    exact ⟨R,Q,hR,hQ,by simpa only [Matrix.mul_assoc] using he⟩

section UnitaryInvariant
variable [StarRing K]

def UnitaryGood (F : Matrix (Fin c) (Fin b) K) : Prop :=
  (Fᴴ*F).det ≠ 0 ∧ Squarefree (Fᴴ*F).charpoly

theorem unitary_gram_covariance
    (F : Matrix (Fin c) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K)
    (hR : Problem18Assembly.IsUnitary R) :
    (R*F*Q)ᴴ*(R*F*Q) = Qᴴ*(Fᴴ*F)*Q := by
  calc
    _ = Qᴴ * (Fᴴ * (Rᴴ*R) * F) * Q := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [show Rᴴ*R=1 from hR]; simp

theorem unitary_gram_charpoly
    (F : Matrix (Fin c) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K)
    (hR : Problem18Assembly.IsUnitary R) (hQ : Problem18Assembly.IsUnitary Q) :
    ((R*F*Q)ᴴ*(R*F*Q)).charpoly = (Fᴴ*F).charpoly := by
  rw [unitary_gram_covariance F R Q hR, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, show Q*Qᴴ=1 from mul_eq_one_comm.mp hQ, Matrix.one_mul]

theorem unitary_gram_det
    (F : Matrix (Fin c) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (Q : Matrix (Fin b) (Fin b) K)
    (hR : Problem18Assembly.IsUnitary R) (hQ : Problem18Assembly.IsUnitary Q) :
    ((R*F*Q)ᴴ*(R*F*Q)).det = (Fᴴ*F).det := by
  rw [unitary_gram_covariance F R Q hR]
  calc
    _ = (Qᴴ*Q).det * (Fᴴ*F).det := by simp only [Matrix.det_mul]; ring
    _ = _ := by rw [show Qᴴ*Q=1 from hQ, Matrix.det_one, one_mul]

theorem unitary_good_invariant (F G : Matrix (Fin c) (Fin b) K)
    (h : MatrixUnitaryEquivalent F G) : UnitaryGood F ↔ UnitaryGood G := by
  obtain ⟨R,Q,hR,hQ,rfl⟩ := h
  simp only [UnitaryGood, unitary_gram_charpoly F R Q hR hQ,
    unitary_gram_det F R Q hR hQ]

/-- The unitary criterion has no hidden rank or nonsingularity promise. -/
theorem unitary_boundary_recovery [Fintype K]
    {k : Type*} [Field k] [Fintype k] [Algebra k K]
    (hcard : Nat.card K = Nat.card k ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card k)
    (F G : Matrix (Fin c) (Fin b) K) :
    MatrixUnitaryEquivalent F G ↔
      ∃ Q : Matrix (Fin b) (Fin b) K, Problem18Assembly.IsUnitary Q ∧
        LinearMap.ker (F*Q).toLin' = LinearMap.ker G.toLin' ∧
        Qᴴ*(Fᴴ*F)*Q = Gᴴ*G := by
  constructor
  · rintro ⟨R,Q,hR,hQ,he⟩
    have hr := (Mathproof.Problem18UnitaryFinalFactor20260930.final_unitary_factor_iff
      hcard hstar (F*Q) G).mp ⟨R,hR,by simpa only [Matrix.mul_assoc] using he⟩
    exact ⟨Q,hQ,hr.1,by simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hr.2⟩
  · rintro ⟨Q,hQ,hker,hgram⟩
    obtain ⟨R,hR,he⟩ :=
      (Mathproof.Problem18UnitaryFinalFactor20260930.final_unitary_factor_iff
        hcard hstar (F*Q) G).mpr
        ⟨hker,by simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hgram⟩
    exact ⟨R,Q,hR,hQ,by simpa only [Matrix.mul_assoc] using he⟩
end UnitaryInvariant
end Mathproof.Problem18DimensionOneBoundary20260930
end

-- Module 125/1686: Mathproof.Meta.Problem18DimensionOnePermutation20260930
section
namespace Mathproof.Problem18DimensionOnePermutation20260930
open Matrix Problem18OrthogonalAssembly
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18AllFormatRoot20260930
variable {K : Type} [Field K] {a b c : ℕ}

def swapAB (A : RectTensor a b c K) : RectTensor b a c K :=
  fun k ij => A k (ij.2,ij.1)

def swapAC (A : RectTensor a b c K) : RectTensor c b a K :=
  fun i kj => A kj.1 (i,kj.2)

theorem swapAB_involutive (A : RectTensor a b c K) : swapAB (swapAB A)=A := rfl
theorem swapAC_involutive (A : RectTensor a b c K) : swapAC (swapAC A)=A := rfl

theorem action_apply (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (i : Fin a) (j : Fin b) (k : Fin c) :
    rectAction P Q R A k (i,j) =
      ∑ u, ∑ v, ∑ w, P i u * Q j v * R k w * A w (u,v) := by
  simp only [rectAction, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem swapAB_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) :
    swapAB (rectAction P Q R A) = rectAction Q P R (swapAB A) := by
  ext k ij
  rcases ij with ⟨j,i⟩
  change rectAction P Q R A k (i,j) = rectAction Q P R (swapAB A) k (j,i)
  simp only [action_apply,swapAB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem swapAC_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) :
    swapAC (rectAction P Q R A) = rectAction R Q P (swapAC A) := by
  ext i kj
  rcases kj with ⟨k,j⟩
  change rectAction P Q R A k (i,j) = rectAction R Q P (swapAC A) i (k,j)
  simp only [action_apply,swapAC]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  ring

/-- Factor permutation preserves the exact frozen root action, uniformly in its branch bit. -/
theorem root_swapAB_iff (unitary : Bool) (q : ℕ) (A B : RectTensor a b c K) :
    equivalent unitary q A B ↔ equivalent unitary q (swapAB A) (swapAB B) := by
  constructor
  · rintro ⟨P,Q,R,hP,hQ,hR,he⟩
    refine ⟨Q,P,R,hQ,hP,hR,?_⟩
    rw [← swapAB_action,he]
  · rintro ⟨Q,P,R,hQ,hP,hR,he⟩
    refine ⟨P,Q,R,hP,hQ,hR,?_⟩
    have h := congrArg swapAB he
    simpa only [swapAB_action,swapAB_involutive] using h

theorem root_swapAC_iff (unitary : Bool) (q : ℕ) (A B : RectTensor a b c K) :
    equivalent unitary q A B ↔ equivalent unitary q (swapAC A) (swapAC B) := by
  constructor
  · rintro ⟨P,Q,R,hP,hQ,hR,he⟩
    refine ⟨R,Q,P,hR,hQ,hP,?_⟩
    rw [← swapAC_action,he]
  · rintro ⟨R,Q,P,hR,hQ,hP,he⟩
    refine ⟨P,Q,R,hP,hQ,hR,?_⟩
    have h := congrArg swapAC he
    simpa only [swapAC_action,swapAC_involutive] using h

section Unitary
variable [StarRing K]

end Unitary
end Mathproof.Problem18DimensionOnePermutation20260930
end

-- Module 126/1686: Mathproof.Meta.Problem18TensorSorting20261001
section
/-! One deterministic six-orientation interface for every branch. -/
namespace Mathproof.Problem18TensorSorting20261001
open Problem18OrthogonalAssembly (RectTensor)
open Problem18AllFormatRoot20260930 Problem18DimensionOnePermutation20260930

inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq

def shape : Order → ℕ → ℕ → ℕ → ℕ×ℕ×ℕ
  | .abc,a,b,c => (a,b,c)
  | .acb,a,b,c => (a,c,b)
  | .bac,a,b,c => (b,a,c)
  | .bca,a,b,c => (b,c,a)
  | .cab,a,b,c => (c,a,b)
  | .cba,a,b,c => (c,b,a)

/-- Ties retain the original order of their axes. -/
def sortOrder (a b c : ℕ) : Order :=
  if a≤b then
    if b≤ c then .abc else if a≤ c then .acb else .cab
  else if a≤ c then .bac else if b≤ c then .bca else .cba

variable {K : Type} [Field K] {a b c : ℕ}

def swapABEquiv : RectTensor a b c K ≃ RectTensor b a c K :=
  ⟨swapAB,swapAB,swapAB_involutive,swapAB_involutive⟩
def swapACEquiv : RectTensor a b c K ≃ RectTensor c b a K :=
  ⟨swapAC,swapAC,swapAC_involutive,swapAC_involutive⟩

def tensorEquiv : (o : Order) → RectTensor a b c K ≃
    RectTensor (shape o a b c).1 (shape o a b c).2.1 (shape o a b c).2.2 K
  | .abc => Equiv.refl _
  | .acb => swapABEquiv.trans (swapACEquiv.trans swapABEquiv)
  | .bac => swapABEquiv
  | .bca => swapACEquiv.trans swapABEquiv
  | .cab => swapABEquiv.trans swapACEquiv
  | .cba => swapACEquiv

theorem tensorEquiv_equivalent (o : Order) (u : Bool) (q : ℕ)
    (A B : RectTensor a b c K) :
    equivalent u q A B ↔ equivalent u q (tensorEquiv o A) (tensorEquiv o B) := by
  cases o with
  | abc => rfl
  | acb =>
    exact (root_swapAB_iff u q A B).trans
      ((root_swapAC_iff u q (swapAB A) (swapAB B)).trans
        (root_swapAB_iff u q (swapAC (swapAB A)) (swapAC (swapAB B))))
  | bac => exact root_swapAB_iff u q A B
  | bca =>
    exact (root_swapAC_iff u q A B).trans
      (root_swapAB_iff u q (swapAC A) (swapAC B))
  | cab =>
    exact (root_swapAB_iff u q A B).trans
      (root_swapAC_iff u q (swapAB A) (swapAB B))
  | cba => exact root_swapAC_iff u q A B

theorem shape_product (o : Order) (a b c : ℕ) :
    (shape o a b c).1*(shape o a b c).2.1*(shape o a b c).2.2=a*b*c := by
  cases o <;> simp [shape,mul_comm,mul_assoc,mul_left_comm]

theorem shape_median (o : Order) (a b c : ℕ) :
    median (shape o a b c).1 (shape o a b c).2.1 (shape o a b c).2.2=median a b c := by
  cases o <;> simp only [shape,median] <;> omega

theorem sorted_shape (a b c : ℕ) :
    let s:=shape (sortOrder a b c) a b c
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 := by
  simp only [sortOrder]
  split_ifs <;> simp_all [shape] <;> omega

theorem sorted_middle_median (a b c : ℕ) :
    (shape (sortOrder a b c) a b c).2.1=median a b c := by
  have hs:=sorted_shape a b c
  have hm:=shape_median (sortOrder a b c) a b c
  dsimp at hs
  rw [←hm]
  simp only [median,min_eq_left hs.2,min_eq_left hs.1,max_eq_right hs.2,
    max_eq_right (le_trans hs.1 hs.2)]
  omega

theorem shape_positive (o : Order) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0<(shape o a b c).1 ∧ 0<(shape o a b c).2.1 ∧ 0<(shape o a b c).2.2 := by
  cases o <;> simp_all [shape]

end Mathproof.Problem18TensorSorting20261001
end

-- Module 127/1686: Mathproof.Meta.Problem18ArrayBirdCharpoly20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ArrayBirdCharpoly20260930
open Matrix CompPoly Polynomial
variable {R : Type*} [CommRing R]

/-- Materialize a finite matrix as a row-major array. -/
def arrayOf {n : ℕ} (F : Matrix (Fin n) (Fin n) R) : Array R :=
  Array.ofFn fun k : Fin (n*n) => F k.divNat k.modNat

theorem arrayOf_size {n : ℕ} (F : Matrix (Fin n) (Fin n) R) : (arrayOf F).size=n*n := by
  simp [arrayOf]

theorem get_arrayOf {n : ℕ} (F : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    BirdDet.get n (arrayOf F) i.val j.val=F i j := by
  have h := congrFun (congrFun (Matrix.ofArray_ofFn F) i) j
  rw [Matrix.ofArray_eq_of_getD] at h
  exact h

/-- One complete shared recurrence stage. Unlike nested function evaluation, each matrix
entry is stored once before the next stage begins. -/
def stage (n : ℕ) (A F : Array R) : Array R :=
  arrayOf (fun i j : Fin n => BirdDet.stepEntry n A (BirdDet.get n F) i.val j.val)

def stages (n : ℕ) (A : Array R) : ℕ→Array R
  | 0 => A
  | t+1 => let F := stages n A t; stage n A F

theorem sumFrom_congr (n lo : ℕ) (f g : ℕ→R)
    (h : ∀ k,lo≤k→k<n→f k=g k) : BirdDet.sumFrom n lo f=BirdDet.sumFrom n lo g := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih =>
    rw [BirdDet.sumFrom_step n lo f hlo,BirdDet.sumFrom_step n lo g hlo,h lo le_rfl hlo]
    congr 1
    exact ih (fun k hk hkn => h k (by omega) hkn)
  | stop lo hlo => rw [BirdDet.sumFrom_stop n lo f hlo,BirdDet.sumFrom_stop n lo g hlo]

theorem stepEntry_congr (n : ℕ) (A : Array R) (F G : ℕ→ℕ→R)
    (h : ∀ i j,i<n→j<n→F i j=G i j) (i j : ℕ) (hi : i<n) (hj : j<n) :
    BirdDet.stepEntry n A F i j=BirdDet.stepEntry n A G i j := by
  unfold BirdDet.stepEntry
  rw [sumFrom_congr n (i+1) (fun k => F k k) (fun k => G k k)
    (fun k _ hk => h k k hk hk)]
  congr 1
  apply sumFrom_congr
  intro k hk hkn
  rw [h i k hi hkn]

theorem stages_get (n t : ℕ) (A : Array R) (i j : Fin n) :
    BirdDet.get n (stages n A t) i.val j.val=
      ((BirdDet.stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    rw [stages,stage,get_arrayOf,Function.iterate_succ_apply']
    apply stepEntry_congr
    · intro i j hi hj
      exact ih ⟨i,hi⟩ ⟨j,hj⟩
    · exact i.isLt
    · exact j.isLt

/-- Actual determinant implementation: n-1 materialized array stages, without division. -/
def determinant (n : ℕ) (A : Array R) : R :=
  match n with
  | 0 => 1
  | t+1 => (-1:R)^t*BirdDet.get (t+1) (stages (t+1) A t) 0 0

theorem determinant_eq_bird (n : ℕ) (A : Array R) : determinant n A=BirdDet.birdDet n A := by
  cases n with
  | zero => rfl
  | succ t =>
    rw [BirdDet.birdDet_succ]
    change (-1:R)^t*BirdDet.get (t+1) (stages (t+1) A t) 0 0=
      (-1:R)^t*((BirdDet.stepEntry (t+1) A)^[t] (BirdDet.get (t+1) A)) 0 0
    congr 1
    exact stages_get (t+1) t A 0 0

theorem determinant_correct {n : ℕ} (A : Array R) (hA : A.size=n*n) :
    determinant n A=(Matrix.ofArray A hA).det := by
  rw [determinant_eq_bird,BirdDet.det_eq_birdDet]

theorem determinant_arrayOf {n : ℕ} (F : Matrix (Fin n) (Fin n) R) :
    determinant n (arrayOf F)=F.det := by
  rw [determinant_correct _ (arrayOf_size F)]
  exact congrArg Matrix.det (Matrix.ofArray_ofFn F)

section Characteristic
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Literal computable X*I-C(A), using only row-major input lookup. -/
def characteristicArray (n : ℕ) (A : Array K) : Array (CPolynomial K) :=
  arrayOf (fun i j : Fin n => (if i=j then CPolynomial.X else 0)-
    CPolynomial.C (BirdDet.get n A i.val j.val))

/-- Division-free computable characteristic polynomial with every Bird stage materialized. -/
def characteristic (n : ℕ) (A : Array K) : CPolynomial K :=
  determinant n (characteristicArray n A)

theorem characteristic_correct {n : ℕ} (A : Array K) (hA : A.size=n*n) :
    (characteristic n A).toPoly=(Matrix.ofArray A hA).charpoly := by
  rw [characteristic,characteristicArray,determinant_arrayOf]
  let M : Matrix (Fin n) (Fin n) (CPolynomial K) :=
    fun i j => (if i=j then CPolynomial.X else 0)-CPolynomial.C (BirdDet.get n A i.val j.val)
  change CPolynomial.ringEquiv M.det=(Matrix.ofArray A hA).charpoly
  rw [(CPolynomial.ringEquiv (R:=K)).map_det M]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change (M i j).toPoly=(Matrix.ofArray A hA).charmatrix i j
  simp only [M,CPolynomial.toPoly_sub,
    Matrix.charmatrix_apply,Matrix.diagonal_apply,Matrix.ofArray_eq_of_getD,Matrix.of_apply,
    CPolynomial.C_toPoly]
  split_ifs <;> simp only [CPolynomial.X_toPoly,CPolynomial.toPoly_zero,BirdDet.get]

/-- Adjugate entries are computed by n² materialized Bird determinant calls. -/
def inverse (n : ℕ) (A : Array K) : Array K :=
  let d := determinant n A
  let M : Matrix (Fin n) (Fin n) K := fun i j => BirdDet.get n A i.val j.val
  arrayOf (fun i j => d⁻¹*determinant n (arrayOf (M.updateRow j (Pi.single i 1))))

theorem inverse_size (n : ℕ) (A : Array K) : (inverse n A).size=n*n := by
  simp [inverse,arrayOf]

theorem inverse_correct {n : ℕ} (A : Array K) (hA : A.size=n*n) :
    Matrix.ofArray (inverse n A) (inverse_size n A)=(Matrix.ofArray A hA)⁻¹ := by
  have he : (fun i j : Fin n => BirdDet.get n A i.val j.val)=Matrix.ofArray A hA := by
    rw [Matrix.ofArray_eq_of_getD]
    rfl
  have hx : Matrix.ofArray (inverse n A) (inverse_size n A)=
      (fun i j : Fin n => (determinant n A)⁻¹*determinant n
        (arrayOf (Matrix.updateRow (fun r s : Fin n => BirdDet.get n A r.val s.val) j (Pi.single i 1)))) :=
    by
      simpa only [inverse,arrayOf] using (Matrix.ofArray_ofFn
        (fun i j : Fin n => (determinant n A)⁻¹*determinant n
          (arrayOf (Matrix.updateRow (fun r s : Fin n => BirdDet.get n A r.val s.val) j (Pi.single i 1)))))
  rw [hx]
  ext i j
  simp only [determinant_arrayOf,he,determinant_correct A hA,Matrix.inv_def,
    Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]

end Characteristic

end Mathproof.Problem18ArrayBirdCharpoly20260930
end

-- Module 128/1686: Mathproof.Meta.Problem18CompPolyBoundaryRecognizer20260930
/-
Derivative loop and its coefficient proof adapted from CompPoly/Univariate/Deriv.lean.
Copyright (c) 2025 CompPoly. Released under Apache 2.0. Author: Dimitris Mitsios.
-/
-- Third-party (see NOTICE B2): Contains portions (the derivative loop) adapted from CompPoly (https://github.com/Verified-zkEVM/CompPoly@ac87a1bc6e6b8665c8a70a83768b15767fd4c6d8, CompPoly/Univariate/Deriv.lean, Dimitris Mitsios), Copyright (c) 2025 CompPoly, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CompPolyBoundaryRecognizer20260930
open CompPoly Polynomial
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Linear array traversal; no abstract polynomial enumeration is executed. -/
def derivative (p : CPolynomial K) : CPolynomial K :=
  let arr : Array K := (p.val.extract 1 p.val.size).mapIdx
    fun i c => c * (Nat.cast (i+1) : K)
  ⟨(CPolynomial.Raw.mk arr).trim,CPolynomial.Raw.Trim.isCanonical_trim _⟩

theorem coeff_derivative (p : CPolynomial K) (n : ℕ) :
    (derivative p).coeff n=p.coeff (n+1)*(↑(n+1):K) := by
  simp only [derivative,CPolynomial.coeff,CPolynomial.Raw.Trim.coeff_eq_coeff,
    CPolynomial.Raw.coeff,CPolynomial.Raw.mk]
  by_cases hn : n+1<Array.size p.val
  · unfold Array.getD
    simp only [Array.size_mapIdx,Array.size_extract,Nat.min_self,hn,dite_true]
    split
    · simp [Array.getElem_mapIdx,Array.getElem_extract,Nat.add_comm 1 n]
    · omega
  · unfold Array.getD
    simp only [Array.size_mapIdx,Array.size_extract,Nat.min_self,hn,dite_false]
    split
    · omega
    · simp

theorem derivative_toPoly (p : CPolynomial K) :
    (derivative p).toPoly=p.toPoly.derivative := by
  ext n
  rw [← CPolynomial.coeff_toPoly,coeff_derivative,CPolynomial.coeff_toPoly,
    Polynomial.coeff_derivative]
  push_cast
  ring

/-- A zero-degree gcd must also have nonzero constant coefficient. -/
def unitCheck (p : CPolynomial K) : Bool :=
  (p.natDegree==0) && !(p.coeff 0==0)

theorem unitCheck_correct (p : CPolynomial K) :
    unitCheck p=true ↔ IsUnit p.toPoly := by
  simp only [unitCheck,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true_eq_eq_false,
    beq_eq_false_iff_ne,CPolynomial.natDegree_toPoly,CPolynomial.coeff_toPoly]
  constructor
  · rintro ⟨hd,hc⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  · intro hu
    refine ⟨Polynomial.natDegree_eq_zero_of_isUnit hu,?_⟩
    have h := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
    exact isUnit_iff_ne_zero.mp (Polynomial.isUnit_C.mp (h ▸ hu))

/-- Actual executable squarefree test using the existing certified xgcd loop. -/
def squarefreeCheck (p : CPolynomial K) : Bool :=
  unitCheck (CPolynomial.xgcd p (derivative p)).1

theorem squarefreeCheck_correct [PerfectField K] (p : CPolynomial K) :
    squarefreeCheck p=true ↔ Squarefree p.toPoly := by
  rw [squarefreeCheck,unitCheck_correct,CPolynomial.xgcd_toPoly_eq_gcd,derivative_toPoly,
    EuclideanDomain.gcd_isUnit_iff]
  exact (show IsCoprime p.toPoly p.toPoly.derivative ↔ p.toPoly.Separable from Iff.rfl).trans
    PerfectField.separable_iff_squarefree

/-- Boundary recognizer after computing the actual Gram characteristic polynomial. -/
def regularSquarefreeCheck (p : CPolynomial K) : Bool :=
  squarefreeCheck p && !(p.coeff 0==0)

theorem regularSquarefreeCheck_correct [PerfectField K] (p : CPolynomial K) :
    regularSquarefreeCheck p=true ↔ Squarefree p.toPoly ∧ p.toPoly.coeff 0≠0 := by
  simp only [regularSquarefreeCheck,Bool.and_eq_true,squarefreeCheck_correct,
    Bool.not_eq_true_eq_eq_false,beq_eq_false_iff_ne,CPolynomial.coeff_toPoly]

end Mathproof.Problem18CompPolyBoundaryRecognizer20260930
end

-- Module 129/1686: Mathproof.Meta.Problem18SpectralBlocks20260930
-- End of third-party portion.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
open scoped Polynomial

namespace Mathproof.Meta.Problem18SpectralBlocks20260930

universe u v

variable {K : Type u} {V : Type v}
variable [Field K] [AddCommGroup V] [Module K V]

/-- Self-adjointness relative to an arbitrary bilinear form. -/
def IsSelfAdjointFor (B : LinearMap.BilinForm K V) (S : Module.End K V) : Prop :=
  ∀ x y, B (S x) y = B x (S y)

/-- Polynomial functional calculus for an endomorphism. -/
noncomputable def polyEval (S : Module.End K V) (p : K[X]) : Module.End K V :=
  Polynomial.aeval S p

theorem isSelfAdjointFor_add {B : LinearMap.BilinForm K V} {S T : Module.End K V}
    (hS : IsSelfAdjointFor B S) (hT : IsSelfAdjointFor B T) :
    IsSelfAdjointFor B (S + T) := by
  intro x y
  simp only [LinearMap.add_apply, map_add]
  rw [hS, hT]

theorem isSelfAdjointFor_smul {B : LinearMap.BilinForm K V} {S : Module.End K V}
    (hS : IsSelfAdjointFor B S) (c : K) :
    IsSelfAdjointFor B (c • S) := by
  intro x y
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [hS]

theorem isSelfAdjointFor_pow {B : LinearMap.BilinForm K V} {S : Module.End K V}
    (hS : IsSelfAdjointFor B S) (n : ℕ) :
    IsSelfAdjointFor B (S ^ n) := by
  induction n with
  | zero =>
      intro x y
      simp
  | succ n ih =>
      intro x y
      simp only [pow_succ, Module.End.mul_apply]
      rw [ih, hS]
      congr 1
      simpa only [Module.End.mul_apply] using
        congrArg (fun T : Module.End K V => T y) ((Commute.refl S).pow_right n).eq

theorem isSelfAdjointFor_polyEval {B : LinearMap.BilinForm K V} {S : Module.End K V}
    (hS : IsSelfAdjointFor B S) (p : K[X]) :
    IsSelfAdjointFor B (polyEval S p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [polyEval, Polynomial.aeval_add] using isSelfAdjointFor_add hp hq
  | monomial n a =>
      simpa only [polyEval, Polynomial.aeval_monomial, ← Algebra.smul_def] using
        isSelfAdjointFor_smul (isSelfAdjointFor_pow hS n) a

/-- The kernel cut out by a polynomial in an endomorphism.  Powers of an
irreducible polynomial give the usual primary spaces. -/
noncomputable def primarySpace (S : Module.End K V) (p : K[X]) : Submodule K V :=
  LinearMap.ker (polyEval S p)

/-- Bézout orthogonality: kernels of coprime polynomials in a self-adjoint
operator pair to zero.  No characteristic assumption is used. -/
theorem coprime_kernels_pairing_eq_zero
    {B : LinearMap.BilinForm K V} {S : Module.End K V} {p q : K[X]}
    (hS : IsSelfAdjointFor B S) (hpq : IsCoprime p q)
    {x y : V} (hx : x ∈ primarySpace S p) (hy : y ∈ primarySpace S q) :
    B x y = 0 := by
  rcases hpq with ⟨a, b, hab⟩
  have hpx : polyEval S p x = 0 := LinearMap.mem_ker.mp hx
  have hqy : polyEval S q y = 0 := LinearMap.mem_ker.mp hy
  change (Polynomial.aeval S p) x = 0 at hpx
  change (Polynomial.aeval S q) y = 0 at hqy
  have hxproject : x = polyEval S (b * q) x := by
    calc
      x = polyEval S 1 x := by simp [polyEval]
      _ = polyEval S (a * p + b * q) x := by rw [hab]
      _ = polyEval S (a * p) x + polyEval S (b * q) x := by
        simp only [polyEval, Polynomial.aeval_add, LinearMap.add_apply]
      _ = polyEval S (b * q) x := by
        simp only [polyEval, Polynomial.aeval_mul, Module.End.mul_apply]
        simp [hpx]
  rw [hxproject, isSelfAdjointFor_polyEval hS]
  simp [polyEval, Polynomial.aeval_mul, Module.End.mul_apply, hqy]

/-- Submodule form of coprime primary orthogonality. -/
theorem primarySpace_le_orthogonalBilin
    {B : LinearMap.BilinForm K V} {S : Module.End K V} {p q : K[X]}
    (hS : IsSelfAdjointFor B S) (hpq : IsCoprime p q) :
    primarySpace S q ≤ (primarySpace S p).orthogonalBilin B := by
  intro y hy x hx
  exact coprime_kernels_pairing_eq_zero hS hpq hx hy

/-- Binary CRT supplies a polynomial operator which is the identity on the
`p`-kernel and zero on the `q`-kernel. -/
theorem exists_crt_projector_polynomial
    {S : Module.End K V} {p q : K[X]} (hpq : IsCoprime p q) :
    ∃ e : K[X],
      (∀ x ∈ primarySpace S p, polyEval S e x = x) ∧
      (∀ y ∈ primarySpace S q, polyEval S e y = 0) := by
  rcases hpq with ⟨a, b, hab⟩
  refine ⟨b * q, ?_, ?_⟩
  · intro x hx
    have hpx : polyEval S p x = 0 := LinearMap.mem_ker.mp hx
    change (Polynomial.aeval S p) x = 0 at hpx
    calc
      polyEval S (b * q) x = polyEval S (a * p) x + polyEval S (b * q) x := by
        simp only [polyEval, Polynomial.aeval_mul, Module.End.mul_apply]
        simp [hpx]
      _ = polyEval S (a * p + b * q) x := by
        simp only [polyEval, Polynomial.aeval_add, LinearMap.add_apply]
      _ = x := by rw [hab]; simp [polyEval]
  · intro y hy
    have hqy : polyEval S q y = 0 := LinearMap.mem_ker.mp hy
    change (Polynomial.aeval S q) y = 0 at hqy
    simp [polyEval, Polynomial.aeval_mul, Module.End.mul_apply, hqy]

/-- A polynomial operator may be reduced modulo any monic annihilator without
changing the induced endomorphism, with the standard strict degree bound. -/
theorem reduce_polyEval_mod_annihilator
    {S : Module.End K V} {e χ : K[X]} (hχ : χ.Monic)
    (hann : polyEval S χ = 0) :
    polyEval S (e %ₘ χ) = polyEval S e ∧ (e %ₘ χ).degree < χ.degree := by
  constructor
  · exact Polynomial.aeval_modByMonic_eq_self_of_root hann
  · exact Polynomial.degree_modByMonic_lt e hχ

/-- A CRT projector can be chosen below the degree of any monic ambient
annihilator.  Taking the characteristic polynomial gives the usual bound by
the ambient dimension. -/
theorem exists_degree_bounded_crt_projector_polynomial
    {S : Module.End K V} {p q χ : K[X]} (hpq : IsCoprime p q)
    (hχ : χ.Monic) (hann : polyEval S χ = 0) :
    ∃ e : K[X],
      e.degree < χ.degree ∧
      (∀ x ∈ primarySpace S p, polyEval S e x = x) ∧
      (∀ y ∈ primarySpace S q, polyEval S e y = 0) := by
  obtain ⟨e, hep, heq⟩ := exists_crt_projector_polynomial (S := S) hpq
  refine ⟨e %ₘ χ, Polynomial.degree_modByMonic_lt e hχ, ?_, ?_⟩
  · intro x hx
    rw [(reduce_polyEval_mod_annihilator hχ hann).1]
    exact hep x hx
  · intro y hy
    rw [(reduce_polyEval_mod_annihilator hχ hann).1]
    exact heq y hy

/-- If an ambient nondegenerate reflexive bilinear space is the sum of a
submodule and a submodule orthogonal to it, then the first block is
nondegenerate.  Directness is not needed: it follows for the relevant radical
element from ambient nondegeneracy. -/
theorem nondegenerate_restrict_of_orthogonal_complement
    {B : LinearMap.BilinForm K V} (hB : B.IsRefl) (hNondeg : B.Nondegenerate)
    {U W : Submodule K V} (hsum : U ⊔ W = ⊤)
    (horth : W ≤ U.orthogonalBilin B) :
    (B.domRestrict₁₂ U U).Nondegenerate := by
  apply LinearMap.nondegenerate_restrict_of_disjoint_orthogonal hB
  refine Submodule.disjoint_def.mpr fun x hxU hxUorth => ?_
  apply hNondeg.1 x
  intro y
  have hy : y ∈ U ⊔ W := by rw [hsum]; exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  have hxu : B x u = 0 := hB.eq_zero (hxUorth u hu)
  have hxw : B x w = 0 := horth hw x hxU
  rw [hxu, hxw, add_zero]

/-- Two coprime primary spaces which exhaust the ambient space are both
regular blocks of a nondegenerate reflexive bilinear form. -/
theorem coprime_primarySpaces_nondegenerate
    {B : LinearMap.BilinForm K V} (hB : B.IsRefl) (hNondeg : B.Nondegenerate)
    {S : Module.End K V} (hS : IsSelfAdjointFor B S)
    {p q : K[X]} (hpq : IsCoprime p q) (m n : ℕ)
    (hsum : primarySpace S (p ^ m) ⊔ primarySpace S (q ^ n) = ⊤) :
    (B.domRestrict₁₂ (primarySpace S (p ^ m))
      (primarySpace S (p ^ m))).Nondegenerate ∧
    (B.domRestrict₁₂ (primarySpace S (q ^ n))
      (primarySpace S (q ^ n))).Nondegenerate := by
  constructor
  · exact nondegenerate_restrict_of_orthogonal_complement hB hNondeg hsum
      (primarySpace_le_orthogonalBilin hS hpq.pow)
  · exact nondegenerate_restrict_of_orthogonal_complement hB hNondeg
      (by simpa only [sup_comm] using hsum)
      (primarySpace_le_orthogonalBilin hS hpq.symm.pow)

/-- Cayley--Hamilton specializes the degree-bounded CRT construction to a
projector polynomial of degree strictly below the ambient dimension. -/
theorem exists_finrank_bounded_crt_projector_polynomial
    [FiniteDimensional K V] {S : Module.End K V} {p q : K[X]}
    (hpq : IsCoprime p q) :
    ∃ e : K[X],
      e.degree < (Module.finrank K V : WithBot ℕ) ∧
      (∀ x ∈ primarySpace S p, polyEval S e x = x) ∧
      (∀ y ∈ primarySpace S q, polyEval S e y = 0) := by
  obtain ⟨e, hedeg, hep, heq⟩ :=
    exists_degree_bounded_crt_projector_polynomial (S := S) hpq
      S.charpoly_monic (by simpa only [polyEval] using S.aeval_self_charpoly)
  refine ⟨e, ?_, hep, heq⟩
  rw [Polynomial.degree_eq_natDegree S.charpoly_monic.ne_zero,
    S.charpoly_natDegree] at hedeg
  exact hedeg

end Mathproof.Meta.Problem18SpectralBlocks20260930
end

-- Module 130/1686: Mathproof.Meta.Problem18HermitianSpectral20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
open scoped Polynomial

namespace Mathproof.Meta.Problem18HermitianSpectral20260930

universe u v
open Mathproof.Meta.Problem18SpectralBlocks20260930

variable {K : Type u} {V : Type v}
variable [Field K] [AddCommGroup V] [Module K V]

/-- All coefficients lie in the fixed field of the semilinearity. -/
def CoefficientsFixed (sigma : K ≃+* K) (p : K[X]) : Prop :=
  p.map sigma.toRingHom = p

/-- Self-adjointness relative to a Hermitian/sesquilinear form. -/
def IsSelfAdjointFor (sigma : K ≃+* K)
    (B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K) (S : Module.End K V) : Prop :=
  ∀ x y, B (S x) y = B x (S y)

theorem isSelfAdjointFor_pow {sigma : K ≃+* K}
    {B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K} {S : Module.End K V}
    (hS : IsSelfAdjointFor sigma B S) (n : ℕ) :
    IsSelfAdjointFor sigma B (S ^ n) := by
  induction n with
  | zero =>
      intro x y
      simp
  | succ n ih =>
      intro x y
      simp only [pow_succ, Module.End.mul_apply]
      rw [ih, hS]
      congr 1
      simpa only [Module.End.mul_apply] using
        congrArg (fun T : Module.End K V => T y) ((Commute.refl S).pow_right n).eq

/-- The adjoint of polynomial evaluation is evaluation of the coefficientwise
conjugate polynomial. This is the safe statement for arbitrary coefficients. -/
theorem pairing_polyEval_eq_map {sigma : K ≃+* K}
    {B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K} {S : Module.End K V}
    (hS : IsSelfAdjointFor sigma B S) (p : K[X]) (x y : V) :
    B (polyEval S p x) y =
      B x (polyEval S (p.map sigma.toRingHom) y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [polyEval, Polynomial.aeval_add, LinearMap.add_apply,
        map_add, Polynomial.map_add]
      simpa only [polyEval] using congrArg₂ (· + ·) hp hq
  | monomial n a =>
      simp only [polyEval, Polynomial.aeval_monomial, ← Algebra.smul_def,
        LinearMap.smul_apply, map_smulₛₗ, map_smul, smul_eq_mul,
        Polynomial.map_monomial]
      rw [isSelfAdjointFor_pow hS n]
      rfl

theorem coefficientsFixed_pow {sigma : K ≃+* K} {p : K[X]}
    (hp : CoefficientsFixed sigma p) (n : ℕ) :
    CoefficientsFixed sigma (p ^ n) := by
  unfold CoefficientsFixed at hp ⊢
  rw [Polynomial.map_pow, hp]

/-- Hermitian Bézout orthogonality for fixed-coefficient coprime kernels.
The Bézout coefficients themselves need not be fixed: conjugating the
projector preserves the fixed right factor that kills the second vector. -/
theorem coprime_kernels_pairing_eq_zero
    {sigma : K ≃+* K}
    {B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K}
    {S : Module.End K V} {p q : K[X]}
    (hS : IsSelfAdjointFor sigma B S)
    (hp : CoefficientsFixed sigma p) (hq : CoefficientsFixed sigma q)
    (hpq : IsCoprime p q)
    {x y : V} (hx : x ∈ primarySpace S p) (hy : y ∈ primarySpace S q) :
    B x y = 0 := by
  rcases hpq with ⟨a, b, hab⟩
  have hpx : polyEval S p x = 0 := LinearMap.mem_ker.mp hx
  have hqy : polyEval S q y = 0 := LinearMap.mem_ker.mp hy
  change (Polynomial.aeval S p) x = 0 at hpx
  change (Polynomial.aeval S q) y = 0 at hqy
  have hxproject : x = polyEval S (b * q) x := by
    calc
      x = polyEval S 1 x := by simp [polyEval]
      _ = polyEval S (a * p + b * q) x := by rw [hab]
      _ = polyEval S (a * p) x + polyEval S (b * q) x := by
        simp only [polyEval, Polynomial.aeval_add, LinearMap.add_apply]
      _ = polyEval S (b * q) x := by
        simp only [polyEval, Polynomial.aeval_mul, Module.End.mul_apply]
        simp [hpx]
  rw [hxproject, pairing_polyEval_eq_map hS]
  simp only [Polynomial.map_mul, hq, polyEval, Polynomial.aeval_mul,
    Module.End.mul_apply]
  rw [show q.map sigma.toRingHom = q from hq, hqy, map_zero, map_zero]

theorem primarySpace_le_orthogonal
    {sigma : K ≃+* K}
    {B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K}
    {S : Module.End K V} {p q : K[X]}
    (hS : IsSelfAdjointFor sigma B S)
    (hp : CoefficientsFixed sigma p) (hq : CoefficientsFixed sigma q)
    (hpq : IsCoprime p q) :
    primarySpace S q ≤ (primarySpace S p).orthogonalBilin B := by
  intro y hy x hx
  exact coprime_kernels_pairing_eq_zero hS hp hq hpq hx hy

/-- CRT projector action on the two Hermitian spectral blocks. -/
theorem exists_crt_projector_polynomial
    {S : Module.End K V} {p q : K[X]} (hpq : IsCoprime p q) :
    ∃ e : K[X],
      (∀ x ∈ primarySpace S p, polyEval S e x = x) ∧
      (∀ y ∈ primarySpace S q, polyEval S e y = 0) :=
  Problem18SpectralBlocks20260930.exists_crt_projector_polynomial hpq

theorem nondegenerate_restrict_of_orthogonal_complement
    {sigma : K ≃+* K}
    {B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K}
    (hB : B.IsRefl) (hNondeg : B.Nondegenerate)
    {U W : Submodule K V} (hsum : U ⊔ W = ⊤)
    (horth : W ≤ U.orthogonalBilin B) :
    (B.domRestrict₁₂ U U).Nondegenerate := by
  constructor
  · intro x hx
    apply Subtype.ext
    apply hNondeg.1 x.val
    intro y
    have hy : y ∈ U ⊔ W := by rw [hsum]; exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    have hxu : B x.val u = 0 := by
      simpa only [LinearMap.domRestrict₁₂_apply] using hx ⟨u, hu⟩
    have hxw : B x.val w = 0 := horth hw x.val x.property
    rw [hxu, hxw, add_zero]
  · intro y hy
    apply Subtype.ext
    apply hNondeg.2 y.val
    intro x
    have hx : x ∈ U ⊔ W := by rw [hsum]; exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    have huy : B u y.val = 0 := by
      simpa only [LinearMap.domRestrict₁₂_apply] using hy ⟨u, hu⟩
    have hwy : B w y.val = 0 := hB.eq_zero (horth hw y.val y.property)
    rw [LinearMap.add_apply, huy, hwy, add_zero]

/-- Complementary coprime Hermitian primary blocks inherit nondegenerate
restrictions from the ambient nondegenerate Hermitian form. -/
theorem coprime_primarySpaces_nondegenerate
    {sigma : K ≃+* K}
    {B : V →ₛₗ[sigma.toRingHom] V →ₗ[K] K}
    (hB : B.IsSymm) (hNondeg : B.Nondegenerate)
    {S : Module.End K V} (hS : IsSelfAdjointFor sigma B S)
    {p q : K[X]} (hp : CoefficientsFixed sigma p)
    (hq : CoefficientsFixed sigma q) (hpq : IsCoprime p q) (m n : ℕ)
    (hsum : primarySpace S (p ^ m) ⊔ primarySpace S (q ^ n) = ⊤) :
    (B.domRestrict₁₂ (primarySpace S (p ^ m))
      (primarySpace S (p ^ m))).Nondegenerate ∧
    (B.domRestrict₁₂ (primarySpace S (q ^ n))
      (primarySpace S (q ^ n))).Nondegenerate := by
  constructor
  · exact nondegenerate_restrict_of_orthogonal_complement hB.isRefl hNondeg hsum
      (primarySpace_le_orthogonal hS (coefficientsFixed_pow hp m)
        (coefficientsFixed_pow hq n) hpq.pow)
  · exact nondegenerate_restrict_of_orthogonal_complement hB.isRefl hNondeg
      (by simpa only [sup_comm] using hsum)
      (primarySpace_le_orthogonal hS (coefficientsFixed_pow hq n)
        (coefficientsFixed_pow hp m) hpq.symm.pow)

end Mathproof.Meta.Problem18HermitianSpectral20260930
end

-- Module 131/1686: Mathproof.Meta.Problem18SpectralDecomposition20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
open scoped Polynomial

namespace Mathproof.Meta.Problem18SpectralDecomposition20260930

universe u v

open Mathproof.Meta.Problem18SpectralBlocks20260930

variable {K : Type u} {V : Type v}
variable [Field K] [AddCommGroup V] [Module K V]

/-- Coprime polynomial kernels are complementary whenever their product
annihilates the operator. -/
theorem isCompl_primarySpaces_of_mul_eq_zero
    {S : Module.End K V} {p q : K[X]} (hpq : IsCoprime p q)
    (hann : polyEval S (p * q) = 0) :
    IsCompl (primarySpace S p) (primarySpace S q) := by
  refine ⟨?_, ?_⟩
  · simpa only [primarySpace, polyEval] using
      Polynomial.disjoint_ker_aeval_of_isCoprime S hpq
  · show Codisjoint (primarySpace S p) (primarySpace S q)
    rw [codisjoint_iff]
    rw [show primarySpace S p ⊔ primarySpace S q =
        primarySpace S (p * q) by
      simpa only [primarySpace, polyEval] using
        Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime S hpq]
    unfold primarySpace
    rw [LinearMap.ker_eq_top]
    exact hann

/-- A coprime factorization of the characteristic polynomial gives the actual
complementary kernel decomposition, by Cayley--Hamilton. -/
theorem isCompl_primarySpaces_of_charpoly_eq_mul
    [FiniteDimensional K V] {S : Module.End K V} {p q : K[X]}
    (hpq : IsCoprime p q) (hfactor : S.charpoly = p * q) :
    IsCompl (primarySpace S p) (primarySpace S q) := by
  apply isCompl_primarySpaces_of_mul_eq_zero hpq
  rw [← hfactor]
  simpa only [polyEval] using S.aeval_self_charpoly

/-- Powered form of the characteristic-polynomial decomposition. -/
theorem isCompl_primarySpaces_pow_of_charpoly_eq_mul
    [FiniteDimensional K V] {S : Module.End K V} {p q : K[X]}
    (hpq : IsCoprime p q) (m n : ℕ)
    (hfactor : S.charpoly = p ^ m * q ^ n) :
    IsCompl (primarySpace S (p ^ m)) (primarySpace S (q ^ n)) :=
  isCompl_primarySpaces_of_charpoly_eq_mul hpq.pow hfactor

/-- Cayley--Hamilton supplies the annihilator needed by the bilinear primary
nondegeneracy theorem. -/
theorem bilinear_primarySpaces_nondegenerate_of_charpoly_eq_mul
    [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsRefl)
    (hNondeg : B.Nondegenerate) {S : Module.End K V}
    (hS : Problem18SpectralBlocks20260930.IsSelfAdjointFor B S)
    {p q : K[X]} (hpq : IsCoprime p q) (m n : ℕ)
    (hfactor : S.charpoly = p ^ m * q ^ n) :
    (B.domRestrict₁₂ (primarySpace S (p ^ m))
      (primarySpace S (p ^ m))).Nondegenerate ∧
    (B.domRestrict₁₂ (primarySpace S (q ^ n))
      (primarySpace S (q ^ n))).Nondegenerate :=
  Problem18SpectralBlocks20260930.coprime_primarySpaces_nondegenerate
    hB hNondeg hS hpq m n
      (isCompl_primarySpaces_pow_of_charpoly_eq_mul hpq m n hfactor).sup_eq_top

end Mathproof.Meta.Problem18SpectralDecomposition20260930
end

-- Module 132/1686: Mathproof.Meta.Problem18CyclicIsotropy20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Direct translation of the cyclic-isotropy argument in
`Problem18PfaffianInformalProof20260930.md`. It supplies the exclusion of a
cyclic h²-primary block needed by the exact Pfaffian orbit count. -/
namespace Mathproof.Problem18CyclicIsotropy20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Powers of a self-adjoint operator move across the bilinear pairing. -/
theorem selfAdjoint_pow_move (B : LinearMap.BilinForm K V) (S : Module.End K V)
    (hS : B.IsSelfAdjoint S) (i : ℕ) (x y : V) :
    B ((S ^ i) x) y = B x ((S ^ i) y) := by
  induction i generalizing x y with
  | zero => simp
  | succ i ih =>
    calc
      B ((S ^ (i + 1)) x) y = B (S ((S ^ i) x)) y := by
        rw [pow_succ']
        rfl
      _ = B ((S ^ i) x) (S y) := hS _ _
      _ = B x ((S ^ i) (S y)) := ih _ _
      _ = B x ((S ^ (i + 1)) y) := by
        rw [pow_succ]
        rfl

end Mathproof.Problem18CyclicIsotropy20260930
end

-- Module 133/1686: Mathproof.Meta.Problem18PfaffianSimplePrimary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# The actual simple-primary bridge for the Pfaffian spectral count

If the characteristic polynomial of a nonsingular alternating self-adjoint
block is `h^2`, cyclic isotropy rules out minimal polynomial `h^2`.
Irreducibility then forces the minimal polynomial to be `h`, so the block is
a two-dimensional module over `K[X]/(h)`.

The falsifier for this leaf is a block satisfying the displayed hypotheses
with `h(S) ≠ 0`. The proof constructs the resulting cyclic vector explicitly
through the PID module theorem and contradicts the audited cyclic-span
exclusion.
-/

namespace Mathproof.Problem18PfaffianSimplePrimary20260930

open scoped Polynomial
open Module


variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

/-- Evaluation on a vector, restricted to polynomials of degree below `n`. -/
noncomputable def cyclicEvalMap (S : Module.End K V) (v : V) (n : ℕ) :
    Polynomial.degreeLT K n →ₗ[K] V where
  toFun p := (Polynomial.aeval S p.1) v
  map_add' p q := by simp
  map_smul' c p := by simp

end Mathproof.Problem18PfaffianSimplePrimary20260930
end

-- Module 134/1686: Mathproof.Meta.Problem18PfaffianSimplePrimaryModule20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# The extension-field structure on a simple Pfaffian primary block

The quotient `E = K[X]/(h)` acts by polynomial evaluation at `S` once
`h(S)=0`. The scalar-tower dimension formula and
`charpoly S = h^2` then give `dim_E V = 2`.

A falsifier would be either failure of the quotient action to respect the
original K-action, or an E-dimension other than two under the displayed
characteristic-polynomial hypothesis.
-/

namespace Mathproof.Problem18PfaffianSimplePrimaryModule20260930

open scoped Polynomial
open Module

variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Polynomial evaluation at S as a ring homomorphism into the endomorphism
ring; scalar endomorphisms commute with S. -/
noncomputable def simplePrimaryEvalRingHom (S : Module.End K V) :
    K[X] →+* Module.End K V :=
  Polynomial.eval₂RingHom' (algebraMap K (Module.End K V)) S
    (fun a => Algebra.commutes a S)

@[simp]
theorem simplePrimaryEvalRingHom_apply
    (S : Module.End K V) (p : K[X]) :
    simplePrimaryEvalRingHom S p =
      Polynomial.eval₂ (algebraMap K (Module.End K V)) S p := rfl

theorem simplePrimaryEvalRingHom_vanishes
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0) :
    ∀ p ∈ Ideal.span ({h} : Set K[X]), simplePrimaryEvalRingHom S p = 0 := by
  intro p hp
  rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
  rw [map_mul]
  have heval : simplePrimaryEvalRingHom S h = 0 := by
    change Polynomial.eval₂ (algebraMap K (Module.End K V)) S h = 0
    simpa only [Polynomial.aeval_def] using hzero
  rw [heval, zero_mul]

/-- Polynomial evaluation at S, descended through K[X]/(h) into the
(noncommutative) endomorphism ring. -/
noncomputable def simplePrimaryRingHom
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0) :
    AdjoinRoot h →+* Module.End K V :=
  Ideal.Quotient.lift (Ideal.span ({h} : Set K[X]))
    (simplePrimaryEvalRingHom S)
    (simplePrimaryEvalRingHom_vanishes S h hzero)

@[simp]
theorem simplePrimaryRingHom_mk
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0)
    (p : K[X]) :
    simplePrimaryRingHom S h hzero (AdjoinRoot.mk h p) =
      simplePrimaryEvalRingHom S p := rfl

@[simp]
theorem simplePrimaryRingHom_algebraMap
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0)
    (a : K) :
    simplePrimaryRingHom S h hzero (algebraMap K (AdjoinRoot h) a) =
      algebraMap K (Module.End K V) a := by
  rw [AdjoinRoot.algebraMap_eq]
  change simplePrimaryRingHom S h hzero
    (AdjoinRoot.mk h (Polynomial.C a)) = algebraMap K (Module.End K V) a
  rw [simplePrimaryRingHom_mk]
  change Polynomial.eval₂ (algebraMap K (Module.End K V)) S
    (Polynomial.C a) = algebraMap K (Module.End K V) a
  rw [Polynomial.eval₂_C]

@[simp]
theorem simplePrimaryRingHom_root
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0) :
    simplePrimaryRingHom S h hzero (AdjoinRoot.root h) = S := by
  change simplePrimaryRingHom S h hzero
    (AdjoinRoot.mk h Polynomial.X) = S
  rw [simplePrimaryRingHom_mk]
  change Polynomial.eval₂ (algebraMap K (Module.End K V)) S
    Polynomial.X = S
  rw [Polynomial.eval₂_X]
/-- The actual extension-field module structure supplied by `h(S)=0`. -/
noncomputable def simplePrimaryModule
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0) :
    Module (AdjoinRoot h) V :=
  Module.compHom V (simplePrimaryRingHom S h hzero)

/-- The induced extension action restricts to the original K-action. -/
noncomputable def simplePrimaryScalarTower
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0) :
    letI := simplePrimaryModule S h hzero
    IsScalarTower K (AdjoinRoot h) V := by
  letI := simplePrimaryModule S h hzero
  apply IsScalarTower.of_algebraMap_smul
  intro a v
  change (simplePrimaryRingHom S h hzero
    (algebraMap K (AdjoinRoot h) a)) v = a • v
  rw [simplePrimaryRingHom_algebraMap]
  rfl

/-- On the induced E-module, the residue class of X acts exactly as S. -/
theorem root_smul_eq
    (S : Module.End K V) (h : K[X]) (hzero : Polynomial.aeval S h = 0)
    (v : V) :
    letI := simplePrimaryModule S h hzero
    AdjoinRoot.root h • v = S v := by
  letI := simplePrimaryModule S h hzero
  change simplePrimaryRingHom S h hzero (AdjoinRoot.root h) v = S v
  rw [simplePrimaryRingHom_root]

end Mathproof.Problem18PfaffianSimplePrimaryModule20260930
end

-- Module 135/1686: Mathproof.Meta.Problem18PrimaryScalarCharpolyBoundary20260930
/- Clean-room rewrite (2026-10-04); no third-party code. -/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PrimaryScalarCharpolyBoundary20260930
open Polynomial Module
open Mathproof.Problem18PfaffianSimplePrimaryModule20260930

/-- A block-diagonal matrix with every block equal to `M` has characteristic polynomial
`M.charpoly ^ (number of blocks)`. -/
theorem charpoly_blockDiagonal_const {R : Type*} [CommRing R]
    {n m : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (M : Matrix n n R) :
    (Matrix.blockDiagonal (fun _ : m => M)).charpoly=M.charpoly^Fintype.card m := by
  have hc : (Matrix.blockDiagonal (fun _ : m => M)).charmatrix =
      Matrix.blockDiagonal (fun _ : m => M.charmatrix) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hkl : k=l
    · subst hkl
      by_cases hij : i=j
      · subst hij
        simp [Matrix.blockDiagonal_apply]
      · simp [Matrix.blockDiagonal_apply, hij]
    · simp [Matrix.blockDiagonal_apply, hkl]
  rw [Matrix.charpoly, hc, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Matrix.charpoly]

variable {K E V : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]

/-- A scalar operator in a scalar-tower basis is an actual constant block matrix. -/
theorem scalar_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : Basis ι K E) (c : Basis κ E V)
    (S : Module.End K V) (t : E) (hS : ∀ v, S v=t • v) :
    LinearMap.toMatrix (b.smulTower c) (b.smulTower c) S =
      Matrix.blockDiagonal (fun _ : κ => Algebra.leftMulMatrix b t) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [LinearMap.toMatrix_apply,Basis.smulTower_apply,hS,← mul_smul,
    Basis.smulTower_repr,map_smul,Basis.repr_self,Finsupp.smul_apply,smul_eq_mul,
    Matrix.blockDiagonal_apply,Algebra.leftMulMatrix_apply]
  by_cases h : k=l
  · subst l
    simp
  · simp [h,Ne.symm h]

/-- The quotient-field action proves the full characteristic-polynomial power formula. -/
theorem simplePrimary_charpoly_pow {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Module.End K V) (h : K[X]) (hm : h.Monic) (hirr : Irreducible h)
    (hzero : Polynomial.aeval S h=0) :
    letI : Fact (Irreducible h) := ⟨hirr⟩
    letI := simplePrimaryModule S h hzero
    S.charpoly=h^Module.finrank (AdjoinRoot h) V := by
  classical
  letI : Fact (Irreducible h) := ⟨hirr⟩
  letI := simplePrimaryModule S h hzero
  letI : IsScalarTower K (AdjoinRoot h) V := simplePrimaryScalarTower S h hzero
  letI : FiniteDimensional (AdjoinRoot h) V := FiniteDimensional.right K (AdjoinRoot h) V
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let c := Module.finBasis (AdjoinRoot h) V
  rw [← LinearMap.charpoly_toMatrix S (pb.basis.smulTower c),
    scalar_toMatrix pb.basis c S (AdjoinRoot.root h) (fun v => (root_smul_eq S h hzero v).symm),
    charpoly_blockDiagonal_const,Fintype.card_fin]
  change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly ^ _ = _
  rw [charpoly_leftMulMatrix,AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]

end Mathproof.Problem18PrimaryScalarCharpolyBoundary20260930
end

-- Module 136/1686: Mathproof.Meta.Problem18PrimaryRestrictionBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Polynomial Module
open Mathproof.Problem18PfaffianSimplePrimaryModule20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The characteristic polynomial factors across actual invariant complementary subspaces. -/
theorem charpoly_eq_restrict_mul (S : Module.End K V) (P Q : Submodule K V)
    (hc : IsCompl P Q) (hP : ∀ x ∈ P, S x ∈ P) (hQ : ∀ x ∈ Q, S x ∈ Q) :
    S.charpoly = (S.restrict hP).charpoly * (S.restrict hQ).charpoly := by
  let e := Submodule.prodEquivOfIsCompl P Q hc
  have he : (S.restrict hP).prodMap (S.restrict hQ) = e.symm.conj S := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp only [LinearEquiv.conj_apply,LinearEquiv.symm_symm,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    simp only [e,Submodule.coe_prodEquivOfIsCompl,LinearMap.prodMap_apply,
      LinearMap.coprod_apply,LinearMap.coe_restrict_apply,Submodule.coe_subtype]
    change S x.1.val + S x.2.val = S (x.1.val+x.2.val)
    exact (map_add S _ _).symm
  rw [← LinearMap.charpoly_prodMap,he,LinearEquiv.charpoly_conj]

theorem restrict_charpoly_dvd (S : Module.End K V) (P Q : Submodule K V)
    (hc : IsCompl P Q) (hP : ∀ x ∈ P, S x ∈ P) (hQ : ∀ x ∈ Q, S x ∈ Q) :
    (S.restrict hP).charpoly ∣ S.charpoly := by
  rw [charpoly_eq_restrict_mul S P Q hc hP hQ]
  exact dvd_mul_right _ _

theorem squarefree_restrict_charpoly (S : Module.End K V) (P Q : Submodule K V)
    (hc : IsCompl P Q) (hP : ∀ x ∈ P, S x ∈ P) (hQ : ∀ x ∈ Q, S x ∈ Q)
    (hs : Squarefree S.charpoly) : Squarefree (S.restrict hP).charpoly :=
  fun x hx => hs x (hx.trans (restrict_charpoly_dvd S P Q hc hP hQ))

/-- Once an actual restricted operator has irreducible characteristic polynomial,
its canonical quotient-field action has rank one. -/
theorem simplePrimary_finrank_eq_one [Fintype K]
    (S : Module.End K V) (h : K[X]) (hirr : Irreducible h)
    (hzero : Polynomial.aeval S h = 0) (hchar : S.charpoly=h) :
    letI : Fact (Irreducible h) := ⟨hirr⟩
    letI := simplePrimaryModule S h hzero
    Module.finrank (AdjoinRoot h) V=1 := by
  letI : Fact (Irreducible h) := ⟨hirr⟩
  letI := simplePrimaryModule S h hzero
  letI : IsScalarTower K (AdjoinRoot h) V := simplePrimaryScalarTower S h hzero
  have hE : Module.finrank K (AdjoinRoot h)=h.natDegree := finrank_quotient_span_eq_natDegree
  have hV : Module.finrank K V=h.natDegree := by rw [← S.charpoly_natDegree,hchar]
  have htower := Module.finrank_mul_finrank K (AdjoinRoot h) V
  rw [hE,hV] at htower
  exact Nat.eq_of_mul_eq_mul_right hirr.natDegree_pos (by simpa [mul_comm] using htower)

/-- Concrete existence of field coordinates intertwining the original operator.
The field action is constructed from the operator, not supplied as an oracle. -/
theorem exists_primary_coordinates [Fintype K]
    (S : Module.End K V) (h : K[X]) (hirr : Irreducible h) (hchar : S.charpoly=h) :
    ∃ e : AdjoinRoot h ≃ₗ[K] V, ∀ x, e (AdjoinRoot.root h*x)=S (e x) := by
  have hzero : Polynomial.aeval S h=0 := by rw [← hchar]; exact S.aeval_self_charpoly
  letI : Fact (Irreducible h) := ⟨hirr⟩
  letI := simplePrimaryModule S h hzero
  letI : IsScalarTower K (AdjoinRoot h) V := simplePrimaryScalarTower S h hzero
  letI : FiniteDimensional (AdjoinRoot h) V := FiniteDimensional.right K (AdjoinRoot h) V
  let e : AdjoinRoot h ≃ₗ[AdjoinRoot h] V := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_self,simplePrimary_finrank_eq_one S h hirr hzero hchar])
  refine ⟨e.restrictScalars K,fun x => ?_⟩
  change e (AdjoinRoot.root h • x)=S (e x)
  rw [map_smul,root_smul_eq]

/-- Polynomial evaluation commutes with taking an invariant restriction. -/
theorem restrict_aeval_coe (S : Module.End K V) (P : Submodule K V)
    (hP : ∀ x ∈ P, S x ∈ P) (p : K[X]) (x : P) :
    ((Polynomial.aeval (S.restrict hP) p) x : V)=(Polynomial.aeval S p) x := by
  have hp (n : ℕ) (y : P) : (((S.restrict hP)^n) y : V)=(S^n) y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ',Module.End.mul_apply,LinearMap.coe_restrict_apply,ih]
  induction p using Polynomial.induction_on' with
  | add p q ih iq => simpa only [map_add,LinearMap.add_apply,Submodule.coe_add,ih,iq]
  | monomial n a =>
      simp only [Polynomial.aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,
        Submodule.coe_smul_of_tower,hp]

theorem primary_kernel_invariant (S : Module.End K V) (h : K[X]) :
    ∀ x ∈ LinearMap.ker (Polynomial.aeval S h), S x ∈ LinearMap.ker (Polynomial.aeval S h) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  have he := congrArg (fun T : Module.End K V => T x)
    (((Commute.all h X).map (Polynomial.aeval S)).eq)
  simpa only [Polynomial.aeval_X,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]
    using he

theorem primary_restriction_annihilated (S : Module.End K V) (h : K[X]) :
    Polynomial.aeval (S.restrict (primary_kernel_invariant S h)) h=0 := by
  ext x
  rw [restrict_aeval_coe]
  exact LinearMap.mem_ker.mp x.property

/-- A squarefree characteristic polynomial and an irreducible annihilator force
an actual primary operator to have characteristic polynomial one or that irreducible. -/
theorem primary_charpoly_one_or_eq [Fintype K]
    (S : Module.End K V) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hz : Polynomial.aeval S h=0) (hs : Squarefree S.charpoly) :
    S.charpoly=1 ∨ S.charpoly=h := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  letI := simplePrimaryModule S h hz
  have hc := Problem18PrimaryScalarCharpolyBoundary20260930.simplePrimary_charpoly_pow S h hm hi hz
  have hd : Module.finrank (AdjoinRoot h) V ≤ 1 := by
    by_contra hn
    have hn2 : 2 ≤ Module.finrank (AdjoinRoot h) V := by omega
    have hh : h*h ∣ S.charpoly := by
      rw [hc]
      refine ⟨h^(Module.finrank (AdjoinRoot h) V-2),?_⟩
      rw [← pow_two,← pow_add,Nat.add_sub_of_le hn2]
    exact hi.not_isUnit (hs h hh)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hd | hd
  · left; simpa [hd] using hc
  · right; simpa [hd] using hc

/-- Every actual primary kernel of a squarefree operator is either zero or has
explicit field coordinates; no field-module structure is assumed. -/
theorem primary_kernel_zero_or_coordinates [Fintype K]
    (S : Module.End K V) (h q : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hc : IsCoprime h q) (hf : S.charpoly=h*q) (hs : Squarefree S.charpoly) :
    LinearMap.ker (Polynomial.aeval S h)=⊥ ∨
    ∃ e : AdjoinRoot h ≃ₗ[K] LinearMap.ker (Polynomial.aeval S h),
      ∀ x, e (AdjoinRoot.root h*x)=(S.restrict (primary_kernel_invariant S h)) (e x) := by
  have hcompl : IsCompl (LinearMap.ker (Polynomial.aeval S h))
      (LinearMap.ker (Polynomial.aeval S q)) :=
    Mathproof.Meta.Problem18SpectralDecomposition20260930.isCompl_primarySpaces_of_charpoly_eq_mul hc hf
  have hsf := squarefree_restrict_charpoly S _ _ hcompl
    (primary_kernel_invariant S h) (primary_kernel_invariant S q) hs
  rcases primary_charpoly_one_or_eq (S.restrict (primary_kernel_invariant S h)) h hm hi
    (primary_restriction_annihilated S h) hsf with he | he
  · left
    apply Submodule.finrank_eq_zero.mp
    rw [← (S.restrict (primary_kernel_invariant S h)).charpoly_natDegree,he]
    exact Polynomial.natDegree_one
  · right
    exact exists_primary_coordinates (S.restrict (primary_kernel_invariant S h)) h hi he

/-- The factorization and complementary coprimality are derived from squarefreeness. -/
theorem squarefree_primary_kernel_coordinates [Fintype K]
    (S : Module.End K V) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : h ∣ S.charpoly) (hs : Squarefree S.charpoly) :
    LinearMap.ker (Polynomial.aeval S h)=⊥ ∨
    ∃ e : AdjoinRoot h ≃ₗ[K] LinearMap.ker (Polynomial.aeval S h),
      ∀ x, e (AdjoinRoot.root h*x)=(S.restrict (primary_kernel_invariant S h)) (e x) := by
  obtain ⟨q,hq⟩ := hd
  have hc : IsCoprime h q := isRelPrime_iff_isCoprime.mp
    (squarefree_mul_iff.mp (hq ▸ hs)).1
  exact primary_kernel_zero_or_coordinates S h q hm hi hc hq hs

end Mathproof.Problem18PrimaryRestrictionBoundary20260930
end

-- Module 137/1686: Mathproof.Meta.Problem18PrimaryNonzeroBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Polynomial Module
open scoped TensorProduct
open Mathproof.Problem18PrimaryRestrictionBoundary20260930

/-- Polynomial functional calculus on an eigenvector, retaining its original coefficient field. -/
theorem eigenvector_aeval_apply {K E W : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup W] [Module K W] [Module E W] [IsScalarTower K E W]
    (T : Module.End E W) (a : E) (v : W) (hv : T.HasEigenvector a v) (p : K[X]) :
    (Polynomial.aeval T p) v=(Polynomial.aeval a p) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ih iq => simp only [map_add,LinearMap.add_apply,ih,iq,add_smul]
  | monomial n c =>
      simp only [Polynomial.aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,
        hv.pow_apply,smul_assoc]

/-- Every irreducible factor of the characteristic polynomial has a nonzero actual primary kernel.
The proof passes to AdjoinRoot only to detect a nonzero eigenvector, then descends noninvertibility. -/
theorem primary_kernel_ne_bot {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (S : Module.End K V) (h : K[X]) (hi : Irreducible h) (hd : h ∣ S.charpoly) :
    LinearMap.ker (Polynomial.aeval S h) ≠ ⊥ := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  let E := AdjoinRoot h
  let T : Module.End E (E ⊗[K] V) := S.baseChange E
  have hr : (S.charpoly.map (algebraMap K E)).IsRoot (AdjoinRoot.root h) := by
    obtain ⟨q,hq⟩ := hd
    rw [hq,Polynomial.map_mul]
    apply Polynomial.root_mul_right_of_isRoot
    exact AdjoinRoot.isRoot_root h
  have hev : T.HasEigenvalue (AdjoinRoot.root h) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly T _).mpr
    simpa only [T,LinearMap.charpoly_baseChange] using hr
  obtain ⟨v,hv⟩ := hev.exists_hasEigenvector
  have ha : Polynomial.aeval (AdjoinRoot.root h) h=0 := by
    rw [AdjoinRoot.aeval_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h))
  have hz : (Polynomial.aeval T h) v=0 := by
    rw [eigenvector_aeval_apply T _ v hv h,ha,zero_smul]
  intro hk
  have hu : IsUnit (Polynomial.aeval S h) := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hk
  have hbu : IsUnit (Polynomial.aeval T h) := by
    have hh := hu.map (Module.End.baseChangeHom K E V)
    rwa [← Polynomial.aeval_algHom_apply] at hh
  have hinj := ((Module.End.isUnit_iff _).mp hbu).injective
  exact hv.2 (hinj (hz.trans (map_zero _).symm))

/-- Full nonzero primary field coordinates for every monic irreducible characteristic factor. -/
theorem squarefree_primary_coordinates {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Module.End K V) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : h ∣ S.charpoly) (hs : Squarefree S.charpoly) :
    ∃ e : AdjoinRoot h ≃ₗ[K] LinearMap.ker (Polynomial.aeval S h),
      ∀ x, e (AdjoinRoot.root h*x)=(S.restrict (primary_kernel_invariant S h)) (e x) :=
  (squarefree_primary_kernel_coordinates S h hm hi hd hs).resolve_left
    (primary_kernel_ne_bot S h hi hd)

/-- Exact characteristic polynomial of each actual irreducible primary restriction. -/
theorem squarefree_primary_restriction_charpoly {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Module.End K V) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : h ∣ S.charpoly) (hs : Squarefree S.charpoly) :
    (S.restrict (primary_kernel_invariant S h)).charpoly=h := by
  obtain ⟨q,hq⟩ := hd
  have hc : IsCoprime h q := isRelPrime_iff_isCoprime.mp
    (squarefree_mul_iff.mp (hq ▸ hs)).1
  have hcompl : IsCompl (LinearMap.ker (Polynomial.aeval S h))
      (LinearMap.ker (Polynomial.aeval S q)) :=
    Mathproof.Meta.Problem18SpectralDecomposition20260930.isCompl_primarySpaces_of_charpoly_eq_mul hc hq
  have hsf := squarefree_restrict_charpoly S _ _ hcompl
    (primary_kernel_invariant S h) (primary_kernel_invariant S q) hs
  rcases primary_charpoly_one_or_eq (S.restrict (primary_kernel_invariant S h)) h hm hi
    (primary_restriction_annihilated S h) hsf with he | he
  · exfalso
    apply primary_kernel_ne_bot S h hi ⟨q,hq⟩
    apply Submodule.finrank_eq_zero.mp
    rw [← (S.restrict (primary_kernel_invariant S h)).charpoly_natDegree,he]
    exact Polynomial.natDegree_one
  · exact he

end Mathproof.Problem18PrimaryNonzeroBoundary20260930
end

-- Module 138/1686: Mathproof.Meta.Problem18PrimaryTraceBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Constructive algebraic description of simple symmetric primary blocks.
The coefficient is constructed by trace duality, and the isometry test is an exact
square equation. No decomposition algorithm or complexity bound is postulated. -/
namespace Mathproof.Problem18PrimaryTraceBoundary20260930
open LinearMap
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

def Balanced (B : LinearMap.BilinForm K E) : Prop := ∀ t x y, B (t*x) y = B x (t*y)

noncomputable def traceCoefficient (B : LinearMap.BilinForm K E) : E :=
  ((Algebra.traceForm K E).toDual (traceForm_nondegenerate K E)).symm (B 1)

theorem traceCoefficient_spec (B : LinearMap.BilinForm K E) (x : E) :
    Algebra.trace K E (traceCoefficient B*x) = B 1 x := by
  exact LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm K E) (B 1) x

theorem balanced_trace_representation (B : LinearMap.BilinForm K E) (hB : Balanced B) (x y : E) :
    B x y = Algebra.trace K E (traceCoefficient B*x*y) := by
  have h := hB x 1 y
  rw [mul_one] at h
  rw [h, ← traceCoefficient_spec B (x*y), mul_assoc]

theorem trace_coefficient_ext (c d : E)
    (h : ∀ x, Algebra.trace K E (c*x) = Algebra.trace K E (d*x)) : c=d := by
  apply ((Algebra.traceForm K E).toDual (traceForm_nondegenerate K E)).injective
  ext x
  exact h x

theorem traceCoefficient_ne_zero (B : LinearMap.BilinForm K E) (hB : Balanced B)
    (hnd : B.Nondegenerate) : traceCoefficient B ≠ 0 := by
  intro hzero
  apply hnd.ne_zero
  ext x y
  rw [balanced_trace_representation B hB, hzero, zero_mul, zero_mul, map_zero]
  rfl

/-- Self-adjointness for one algebra generator propagates to every field scalar. -/
theorem balanced_of_generator (B : LinearMap.BilinForm K E) (t : E)
    (ht : Algebra.adjoin K ({t} : Set E) = ⊤)
    (hadj : ∀ x y, B (t*x) y = B x (t*y)) : Balanced B := by
  intro z
  have hz : z ∈ Algebra.adjoin K ({t} : Set E) := by rw [ht]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
      have he : z=t := Set.mem_singleton_iff.mp hz
      subst z
      exact hadj
  | algebraMap r =>
      intro x y
      simp only [← Algebra.smul_def, map_smul, LinearMap.smul_apply]
  | add u v hu hv ihu ihv =>
      intro x y
      simp only [add_mul, map_add, LinearMap.add_apply, ihu, ihv]
  | mul u v hu hv ihu ihv =>
      intro x y
      rw [mul_assoc, ihu, ihv]
      congr 1
      ring

end Mathproof.Problem18PrimaryTraceBoundary20260930
end

-- Module 139/1686: Mathproof.Meta.Problem18PrimaryAssemblyBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18PrimaryAssemblyBoundary20260930
open Polynomial Module
open scoped BigOperators
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Meta.Problem18SpectralBlocks20260930

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

abbrev Primary (S : Module.End K V) (g : ι → K[X]) (i : ι) :=
  LinearMap.ker (Polynomial.aeval S (g i))

noncomputable def primarySum (S : Module.End K V) (g : ι → K[X]) :
    (∀ i, Primary S g i) →ₗ[K] V where
  toFun x := ∑ i, (x i : V)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem kernel_le_of_dvd (S : Module.End K V) {p q : K[X]} (h : p ∣ q) :
    LinearMap.ker (Polynomial.aeval S p) ≤ LinearMap.ker (Polynomial.aeval S q) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  obtain ⟨r,rfl⟩ := h
  rw [mul_comm,Polynomial.aeval_mul,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]

/-- Actual CRT projectors make summation over primary kernels injective. -/
theorem primarySum_injective (S : Module.End K V) (g : ι → K[X])
    (hc : ∀ i, IsCoprime (g i) (∏ j ∈ Finset.univ.erase i, g j)) :
    Function.Injective (primarySum S g) := by
  intro x y hxy
  funext i
  apply Subtype.ext
  obtain ⟨e,he,hz⟩ := exists_crt_projector_polynomial (S := S) (hc i)
  have hproj (z : ∀ j, Primary S g j) : polyEval S e (primarySum S g z)=(z i : V) := by
    change polyEval S e (∑ j, (z j : V))=(z i : V)
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · exact he _ (z i).property
    · intro j hj hji
      apply hz
      exact kernel_le_of_dvd S (Finset.dvd_prod_of_mem g (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩))
        (z j).property
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  exact (hproj x).symm.trans ((congrArg (polyEval S e) hxy).trans (hproj y))

variable [FiniteDimensional K V] [Fintype K]

theorem factor_coprime_complement (S : Module.End K V) (g : ι → K[X])
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly) (i : ι) :
    IsCoprime (g i) (∏ j ∈ Finset.univ.erase i,g j) := by
  apply isRelPrime_iff_isCoprime.mp
  apply (squarefree_mul_iff.mp _).1
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i),← hf]
  exact hs

theorem primarySum_bijective (S : Module.End K V) (g : ι → K[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly) :
    Function.Bijective (primarySum S g) := by
  have hinj := primarySum_injective S g (factor_coprime_complement S g hf hs)
  refine ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [Module.finrank_pi_fintype]
  calc
    (∑ i,Module.finrank K (Primary S g i)) = ∑ i,(g i).natDegree := by
      apply Finset.sum_congr rfl
      intro i hi'
      rw [← (S.restrict (primary_kernel_invariant S (g i))).charpoly_natDegree,
        squarefree_primary_restriction_charpoly S (g i) (hm i) (hi i)]
      · rw [hf]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)
      · exact hs
    _ = (∏ i,g i).natDegree := (Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hm i)).symm
    _ = Module.finrank K V := by rw [← hf,S.charpoly_natDegree]

/-- A simultaneous equivalence onto the original space, constructed from its actual primary kernels. -/
noncomputable def primarySumEquiv (S : Module.End K V) (g : ι → K[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly) :
    (∀ i,Primary S g i) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (primarySum S g) (primarySum_bijective S g hm hi hf hs)

/-- All field coordinates can be chosen simultaneously, with the diagonal operator action proved. -/
theorem exists_simultaneous_primary_coordinates (S : Module.End K V) (g : ι → K[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly) :
    ∃ (e : ∀ i,AdjoinRoot (g i) ≃ₗ[K] Primary S g i)
      (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V),
      (∀ x,E x=∑ i,(e i (x i) : V)) ∧
      ∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x) := by
  have hh (i : ι) := squarefree_primary_coordinates S (g i) (hm i) (hi i)
    (by rw [hf]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)) hs
  choose e he using hh
  let E := (LinearEquiv.piCongrRight e).trans (primarySumEquiv S g hm hi hf hs)
  refine ⟨e,E,fun x => rfl,?_⟩
  intro x
  change (∑ i, (e i (AdjoinRoot.root (g i)*x i) : V))=S (∑ i,(e i (x i) : V))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  exact congrArg Subtype.val (he i (x i))

/-- The original bilinear form is the orthogonal sum of its actual primary restrictions. -/
theorem primarySum_form (S : Module.End K V) (g : ι → K[X])
    (B : LinearMap.BilinForm K V) (hS : IsSelfAdjointFor B S)
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly)
    (x y : ∀ i,Primary S g i) :
    B (primarySum S g x) (primarySum S g y)=∑ i,B (x i) (y i) := by
  change B (∑ i,(x i : V)) (∑ j,(y j : V))=∑ i,B (x i) (y i)
  rw [B.map_sum₂]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [map_sum,Finset.sum_eq_single i]
  · intro j hj hji
    have hc := (factor_coprime_complement S g hf hs i).of_prod_right j
      (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
    exact coprime_kernels_pairing_eq_zero hS hc (x i).property (y j).property
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- The trace coefficient for an actual primary restriction is nonzero. -/
theorem primary_coordinates_trace (S : Module.End K V) (h : K[X])
    (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (hnd : B.Nondegenerate)
    (hS : IsSelfAdjointFor B S) (hm : h.Monic) (hi : Irreducible h)
    (hd : h ∣ S.charpoly) (hs : Squarefree S.charpoly)
    (e : AdjoinRoot h ≃ₗ[K] LinearMap.ker (Polynomial.aeval S h))
    (he : ∀ x,e (AdjoinRoot.root h*x)=(S.restrict (primary_kernel_invariant S h)) (e x)) :
    ∃ c : AdjoinRoot h, c ≠ 0 ∧ ∀ x y,
      B (e x) (e y)=Algebra.trace K (AdjoinRoot h) (c*x*y) := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  letI : FiniteDimensional K (AdjoinRoot h) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  obtain ⟨q,hq⟩ := hd
  have hc : IsCoprime h q := isRelPrime_iff_isCoprime.mp
    (squarefree_mul_iff.mp (hq ▸ hs)).1
  have hn : (B.domRestrict₁₂ (LinearMap.ker (Polynomial.aeval S h))
      (LinearMap.ker (Polynomial.aeval S h))).Nondegenerate := by
    exact nondegenerate_restrict_of_orthogonal_complement hB hnd
      (Mathproof.Meta.Problem18SpectralDecomposition20260930.isCompl_primarySpaces_of_charpoly_eq_mul hc hq).sup_eq_top
      (primarySpace_le_orthogonalBilin hS hc)
  let C := LinearMap.BilinForm.congr e.symm
    (B.domRestrict₁₂ (LinearMap.ker (Polynomial.aeval S h)) (LinearMap.ker (Polynomial.aeval S h)))
  have hC : C.Nondegenerate := LinearMap.BilinForm.Nondegenerate.congr e.symm hn
  have ha : ∀ x y,C (AdjoinRoot.root h*x) y=C x (AdjoinRoot.root h*y) := by
    intro x y
    change B (e (AdjoinRoot.root h*x)) (e y)=B (e x) (e (AdjoinRoot.root h*y))
    rw [he,he]
    exact hS _ _
  have hb := Mathproof.Problem18PrimaryTraceBoundary20260930.balanced_of_generator C
    (AdjoinRoot.root h) (AdjoinRoot.adjoinRoot_eq_top (f := h)) ha
  refine ⟨Mathproof.Problem18PrimaryTraceBoundary20260930.traceCoefficient C,
    Mathproof.Problem18PrimaryTraceBoundary20260930.traceCoefficient_ne_zero C hb hC,?_⟩
  exact Mathproof.Problem18PrimaryTraceBoundary20260930.balanced_trace_representation C hb

/-- A simultaneous primary trace normal form for the actual self-adjoint operator and form,
valid also for nonalternating forms in characteristic two. -/
theorem exists_simultaneous_primary_trace_form (S : Module.End K V) (g : ι → K[X])
    (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (hnd : B.Nondegenerate)
    (hS : IsSelfAdjointFor B S)
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly) :
    ∃ (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V) (c : ∀ i,AdjoinRoot (g i)),
      (∀ i,c i ≠ 0) ∧
      (∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x)) ∧
      ∀ x y,B (E x) (E y)=∑ i,Algebra.trace K (AdjoinRoot (g i)) (c i*x i*y i) := by
  have hh (i : ι) := squarefree_primary_coordinates S (g i) (hm i) (hi i)
    (by rw [hf]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)) hs
  choose e he using hh
  have ht (i : ι) := primary_coordinates_trace S (g i) B hB hnd hS (hm i) (hi i)
    (by rw [hf]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)) hs (e i) (he i)
  choose c hc htrace using ht
  let E := (LinearEquiv.piCongrRight e).trans (primarySumEquiv S g hm hi hf hs)
  refine ⟨E,c,hc,?_,?_⟩
  · intro x
    change (∑ i, (e i (AdjoinRoot.root (g i)*x i) : V))=S (∑ i,(e i (x i) : V))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    exact congrArg Subtype.val (he i (x i))
  · intro x y
    change B (primarySum S g (fun i => e i (x i)))
      (primarySum S g (fun i => e i (y i)))=_
    rw [primarySum_form S g B hS hf hs]
    exact Finset.sum_congr rfl (fun i _ => htrace i (x i) (y i))

end Mathproof.Problem18PrimaryAssemblyBoundary20260930
end
end

-- Module 140/1686: Mathproof.Meta.Problem18BoundaryNormalizedFactors20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18BoundaryNormalizedFactors20260930
open Polynomial UniqueFactorizationMonoid
open Mathproof.Problem18PrimaryAssemblyBoundary20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def factorSet (f : K[X]) : Finset K[X] := by
  classical
  exact (normalizedFactors f).toFinset

abbrev FactorIndex (f : K[X]) := {p // p ∈ factorSet f}

instance (f : K[X]) : Fintype (FactorIndex f) := by
  classical
  exact Finset.fintypeCoeSort (factorSet f)

theorem factor_monic (f : K[X]) (p : FactorIndex f) : p.val.Monic := by
  classical
  have hp : p.val ∈ normalizedFactors f := Multiset.mem_toFinset.mp p.property
  exact (Polynomial.normalize_eq_self_iff_monic
    (irreducible_of_normalized_factor p.val hp).ne_zero).mp
    (normalize_normalized_factor p.val hp)

theorem factor_irreducible (f : K[X]) (p : FactorIndex f) : Irreducible p.val := by
  classical
  exact irreducible_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)

theorem factor_product (f : K[X]) (hm : f.Monic) (hs : Squarefree f) :
    f=∏ p : FactorIndex f,p.val := by
  classical
  change f=∏ p : (factorSet f), (p : K[X])
  rw [Finset.prod_coe_sort (f := fun p : K[X] => p)]
  have hn := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  change f=(factorSet f).prod id
  rw [← Finset.prod_val]
  rw [factorSet,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn,
    prod_normalizedFactors_eq hm.ne_zero,hm.normalize_eq_self]

/-- No decomposition or choice of irreducible factors is assumed by this trace-form classification. -/
theorem squarefree_trace_form (S : Module.End K V)
    (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (hnd : B.Nondegenerate)
    (hS : Mathproof.Meta.Problem18SpectralBlocks20260930.IsSelfAdjointFor B S)
    (hs : Squarefree S.charpoly) :
    ∃ (E : (∀ p : FactorIndex S.charpoly,AdjoinRoot p.val) ≃ₗ[K] V)
      (c : ∀ p : FactorIndex S.charpoly,AdjoinRoot p.val),
      (∀ p,c p≠0) ∧
      (∀ x,E (fun p => AdjoinRoot.root p.val*x p)=S (E x)) ∧
      ∀ x y,B (E x) (E y)=∑ p,Algebra.trace K (AdjoinRoot p.val) (c p*x p*y p) := by
  classical
  exact exists_simultaneous_primary_trace_form S (fun p : FactorIndex S.charpoly => p.val)
    B hB hnd hS (factor_monic S.charpoly) (factor_irreducible S.charpoly)
    (factor_product S.charpoly S.charpoly_monic hs) hs

end Mathproof.Problem18BoundaryNormalizedFactors20260930
end
end

-- Module 141/1686: Mathproof.Meta.Problem18HermitianPairedBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18HermitianPairedBoundary20260930
open Polynomial Module
open Mathproof.Meta.Problem18SpectralBlocks20260930
open Mathproof.Problem18PrimaryAssemblyBoundary20260930
open Mathproof.Meta.Problem18HermitianSpectral20260930
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The correct orthogonality criterion compares a conjugate factor with the other factor. -/
theorem conjugate_coprime_pairing_zero
    {σ : K ≃+* K} {B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K}
    {S : Module.End K V} {p q : K[X]}
    (hS : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ B S)
    (hc : IsCoprime (p.map σ.toRingHom) q)
    {x y : V} (hx : x ∈ primarySpace S p) (hy : y ∈ primarySpace S q) :
    B x y = 0 := by
  obtain ⟨a,b,hab⟩ := hc
  have hpx : polyEval S p x = 0 := LinearMap.mem_ker.mp hx
  have hqy : polyEval S q y = 0 := LinearMap.mem_ker.mp hy
  have hyproject : y = polyEval S (p.map σ.toRingHom) (polyEval S a y) := by
    calc
      y = polyEval S 1 y := by simp [polyEval]
      _ = polyEval S (a * p.map σ.toRingHom + b*q) y := by rw [hab]
      _ = polyEval S (a * p.map σ.toRingHom) y := by
        simp only [polyEval,Polynomial.aeval_add,Polynomial.aeval_mul,
          LinearMap.add_apply,Module.End.mul_apply]
        change _ + (aeval S b) (polyEval S q y) = _
        rw [hqy,map_zero,add_zero]
      _ = polyEval S (p.map σ.toRingHom) (polyEval S a y) := by
        rw [mul_comm]
        simp only [polyEval,Polynomial.aeval_mul,Module.End.mul_apply]
  rw [hyproject,← pairing_polyEval_eq_map hS,hpx,map_zero,LinearMap.zero_apply]

variable [Fintype ι] [DecidableEq ι]

/-- With the actual conjugate-factor matching, all terms outside matched blocks vanish. -/
theorem primarySum_paired_form
    {σ : K ≃+* K} (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (S : Module.End K V) (g : ι → K[X]) (τ : ι → ι)
    (hS : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ B S)
    (hc : ∀ i j, j ≠ τ i → IsCoprime ((g i).map σ.toRingHom) (g j))
    (x y : ∀ i,Primary S g i) :
    B (primarySum S g x) (primarySum S g y)=
      ∑ i,B (x i).val (y (τ i)).val := by
  change B (∑ i,(x i : V)) (∑ j,(y j : V))=_
  rw [B.map_sum₂]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Finset.sum_eq_single (τ i)]
  · intro j _ hji
    exact conjugate_coprime_pairing_zero hS (hc i j hji) (x i).property (y j).property
  · intro h
    exact False.elim (h (Finset.mem_univ _))

section CrossTrace
open Mathproof.Problem18PrimaryTraceBoundary20260930
variable {E L : Type*} [Field E] [Field L] [Algebra K E] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable (σ : K ≃+* K) (φ : E ≃+* L)

abbrev CrossForm := E →ₛₗ[σ.toRingHom] L →ₗ[K] K

def CrossBalanced (B : CrossForm (E := E) (L := L) σ) : Prop :=
  ∀ t x y,B (t*x) y=B x (φ t*y)

noncomputable def crossCoefficient (B : CrossForm (E := E) (L := L) σ) : L :=
  ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).symm (B 1)

theorem crossCoefficient_spec (B : CrossForm (E := E) (L := L) σ) (y : L) :
    Algebra.trace K L (crossCoefficient σ B*y)=B 1 y :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm K L) (B 1) y

theorem cross_trace_representation (B : CrossForm (E := E) (L := L) σ)
    (hB : CrossBalanced σ φ B) (x : E) (y : L) :
    B x y=Algebra.trace K L (crossCoefficient σ B*φ x*y) := by
  have h := hB x 1 y
  rw [mul_one] at h
  rw [h,← crossCoefficient_spec σ B (φ x*y),mul_assoc]

theorem cross_balanced_of_generator (B : CrossForm (E := E) (L := L) σ)
    (t : E) (ht : Algebra.adjoin K ({t} : Set E)=⊤)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K L (σ a))
    (hS : ∀ x y,B (t*x) y=B x (φ t*y)) : CrossBalanced σ φ B := by
  intro z
  have hz : z∈Algebra.adjoin K ({t} : Set E) := by rw [ht]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    have he : z=t := Set.mem_singleton_iff.mp hz
    subst z
    exact hS
  | algebraMap a =>
    intro x y
    rw [hc]
    simp only [← Algebra.smul_def,map_smulₛₗ,map_smul,LinearMap.smul_apply,
      RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,RingHom.id_apply]
  | add u v hu hv ihu ihv =>
    intro x y
    simp only [add_mul,map_add,LinearMap.add_apply,ihu,ihv]
  | mul u v hu hv ihu ihv =>
    intro x y
    rw [mul_assoc,ihu,ihv,φ.map_mul]
    congr 1
    ring

theorem cross_coefficient_ne_zero (B : CrossForm (E := E) (L := L) σ)
    (hB : CrossBalanced σ φ B) (hsep : B.SeparatingLeft) :
    crossCoefficient σ B≠0 := by
  intro hc
  have h : (1:E)=0 := hsep 1 (by
    intro y
    rw [cross_trace_representation σ φ B hB,hc,zero_mul,zero_mul,map_zero])
  exact one_ne_zero h

/-- The independent scalar on a conjugate partner removes every nonzero cross coefficient. -/
theorem cross_scalar_isometry_iff (c d : L) (z : E) (w : L) :
    (∀ x y,Algebra.trace K L (c*φ (z*x)*(w*y))=
      Algebra.trace K L (d*φ x*y)) ↔ c*φ z*w=d := by
  constructor
  · intro h
    apply trace_coefficient_ext (K := K)
    intro y
    simpa only [mul_one,map_one,mul_assoc] using h 1 y
  · intro h x y
    have he : c*φ (z*x)*(w*y)=(c*φ z*w)*φ x*y := by rw [map_mul]; ring
    rw [he,h]

end CrossTrace

section ActualPrimary
variable [Fintype K] [FiniteDimensional K V]

/-- The ambient nondegenerate form induces a perfect pairing with the matched primary block. -/
theorem primary_cross_separatingLeft
    {σ : K ≃+* K} (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (S : Module.End K V) (g : ι → K[X]) (i j : ι)
    (hS : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ B S)
    (hB : B.SeparatingLeft)
    (hm : ∀ k,(g k).Monic) (hi : ∀ k,Irreducible (g k))
    (hf : S.charpoly=∏ k,g k) (hs : Squarefree S.charpoly)
    (hc : ∀ k,k≠j → IsCoprime ((g i).map σ.toRingHom) (g k)) :
    (B.domRestrict₁₂ (Primary S g i) (Primary S g j)).SeparatingLeft := by
  intro x hx
  apply Subtype.ext
  apply hB x.val
  intro y
  obtain ⟨v,rfl⟩ := (primarySum_bijective S g hm hi hf hs).surjective y
  change B x.val (∑ k,(v k : V))=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hkj : k=j
  · subst k
    exact hx (v j)
  · exact conjugate_coprime_pairing_zero hS (hc k hkj) x.property (v k).property

/-- Every actual matched primary pairing has a nonzero cross-trace coefficient. -/
theorem actual_primary_cross_trace
    {σ : K ≃+* K} (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (S : Module.End K V) (g : ι → K[X]) (i j : ι)
    (hS : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ B S)
    (hB : B.SeparatingLeft)
    (hm : ∀ k,(g k).Monic) (hi : ∀ k,Irreducible (g k))
    (hf : S.charpoly=∏ k,g k) (hs : Squarefree S.charpoly)
    (hc : ∀ k,k≠j → IsCoprime ((g i).map σ.toRingHom) (g k))
    (hp : Associated ((g i).map σ.toRingHom) (g j))
    (e : AdjoinRoot (g i) ≃ₗ[K] Primary S g i)
    (f : AdjoinRoot (g j) ≃ₗ[K] Primary S g j)
    (he : ∀ x,(e (AdjoinRoot.root (g i)*x) : V)=S (e x))
    (hf' : ∀ y,(f (AdjoinRoot.root (g j)*y) : V)=S (f y)) :
    ∃ c : AdjoinRoot (g j),c≠0 ∧ ∀ x y,
      B (e x) (f y)=Algebra.trace K (AdjoinRoot (g j))
        (c*AdjoinRoot.mapRingEquiv σ (g i) (g j) hp x*y) := by
  letI : Fact (Irreducible (g i)) := ⟨hi i⟩
  letI : Fact (Irreducible (g j)) := ⟨hi j⟩
  letI : FiniteDimensional K (AdjoinRoot (g j)) :=
    (AdjoinRoot.powerBasis (hi j).ne_zero).finite
  let φ := AdjoinRoot.mapRingEquiv σ (g i) (g j) hp
  let C : CrossForm (E := AdjoinRoot (g i)) (L := AdjoinRoot (g j)) σ :=
    (B.comp ((Primary S g i).subtype.comp e.toLinearMap)).compl₂
      ((Primary S g j).subtype.comp f.toLinearMap)
  have hC : CrossBalanced σ φ C := by
    apply cross_balanced_of_generator σ φ C (AdjoinRoot.root (g i))
      (AdjoinRoot.adjoinRoot_eq_top (f := g i))
    · intro a
      change AdjoinRoot.map σ.toRingHom (g i) (g j) hp.symm.dvd
        (AdjoinRoot.of (g i) a)=AdjoinRoot.of (g j) (σ a)
      exact AdjoinRoot.map_of σ.toRingHom (g i) (g j) hp.symm.dvd a
    · intro x y
      change B (e (AdjoinRoot.root (g i)*x)) (f y)=B (e x) (f (φ (AdjoinRoot.root (g i))*y))
      have hroot : φ (AdjoinRoot.root (g i))=AdjoinRoot.root (g j) := by
        change AdjoinRoot.map σ.toRingHom (g i) (g j) hp.symm.dvd
          (AdjoinRoot.root (g i))=AdjoinRoot.root (g j)
        exact AdjoinRoot.map_root σ.toRingHom (g i) (g j) hp.symm.dvd
      rw [hroot,he,hf']
      exact hS _ _
  have hsep : C.SeparatingLeft := by
    intro x hx
    apply e.injective
    rw [map_zero]
    apply primary_cross_separatingLeft B S g i j hS hB hm hi hf hs hc
    intro y
    obtain ⟨z,rfl⟩ := f.surjective y
    exact hx z
  exact ⟨crossCoefficient σ C,cross_coefficient_ne_zero σ φ C hC hsep,
    cross_trace_representation σ φ C hC⟩

end ActualPrimary

end Mathproof.Problem18HermitianPairedBoundary20260930
end
end

-- Module 142/1686: Mathproof.Meta.Problem18InvolutionNorm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18InvolutionNorm20260930
noncomputable section
open Classical
open scoped BigOperators
variable {E : Type*} [Field E] [Fintype E]

/-- The actual fixed field of the cyclic group generated by a field automorphism. -/
def fixedField (φ : E ≃+* E) : Subfield E :=
  FixedPoints.subfield (Subgroup.zpowers φ) E

local instance : Fintype (E ≃+* E) := Fintype.ofInjective (fun φ : E ≃+* E => (φ : E → E)) DFunLike.coe_injective

local instance (φ : E ≃+* E) : Fintype (fixedField φ) := Fintype.ofFinite _
local instance (φ : E ≃+* E) : Fintype (Subgroup.zpowers φ) := Fintype.ofFinite _

@[simp] theorem mem_fixedField (φ : E ≃+* E) (x : E) :
    x ∈ fixedField φ ↔ φ x=x := by
  change (∀ g : Subgroup.zpowers φ, g • x=x) ↔ _
  constructor
  · intro h
    exact h ⟨φ,Subgroup.mem_zpowers φ⟩
  · intro hx g
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp g.property
    change g.val • x=x
    rw [← hj]
    exact MulAction.mem_fixedBy_zpow hx j

/-- A nonidentity involution has a quadratic fixed field, with no chosen base field. -/
theorem finrank_fixedField (φ : E ≃+* E)
    (hinv : Function.Involutive φ) (hne : φ ≠ 1) :
    Module.finrank (fixedField φ) E=2 := by
  rw [fixedField,FixedPoints.finrank_eq_card,← Nat.card_eq_fintype_card, Nat.card_zpowers]
  apply orderOf_eq_prime
  · ext x
    exact hinv x
  · exact hne

/-- Exact field cardinality follows from the proved extension degree. -/
theorem card_fixedField (φ : E ≃+* E)
    (hinv : Function.Involutive φ) (hne : φ ≠ 1) :
    Nat.card E=Nat.card (fixedField φ)^2 := by
  rw [← finrank_fixedField φ hinv hne]
  simpa only [Nat.card_eq_fintype_card] using (Module.card_eq_pow_finrank (K := fixedField φ) (V := E))

noncomputable def fixedFieldAlgEquiv (φ : E ≃+* E) : E ≃ₐ[fixedField φ] E where
  toRingEquiv := φ
  commutes' x := (mem_fixedField φ x.val).mp x.property

/-- The nontrivial involution is the Frobenius of its actual fixed field. -/
theorem involution_eq_frobenius (φ : E ≃+* E)
    (hinv : Function.Involutive φ) (hne : φ ≠ 1) (x : E) :
    φ x=x^Nat.card (fixedField φ) := by
  obtain ⟨i,hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (fixedField φ) E).surjective (fixedFieldAlgEquiv φ)
  have hi2 : i.val<2 := by simpa [finrank_fixedField φ hinv hne] using i.isLt
  have hi0 : i.val ≠ 0 := by
    intro h
    apply hne
    apply RingEquiv.ext
    intro y
    have he := congrArg (fun f : E ≃ₐ[fixedField φ] E => f y) hi
    simpa [h,fixedFieldAlgEquiv] using he.symm
  have hi1 : i.val=1 := by omega
  have he := congrArg (fun f : E ≃ₐ[fixedField φ] E => f x) hi
  simpa [hi1,fixedFieldAlgEquiv,Nat.card_eq_fintype_card] using he.symm

/-- The actual fixed-field norm is conjugate times original. -/
theorem fixedField_norm (φ : E ≃+* E)
    (hinv : Function.Involutive φ) (hne : φ ≠ 1) (x : E) :
    algebraMap (fixedField φ) E (Algebra.norm (fixedField φ) x)=φ x*x := by
  have hq : 1<Nat.card (fixedField φ) := Finite.one_lt_card
  have hexp : (Nat.card E-1)/(Nat.card (fixedField φ)-1)=Nat.card (fixedField φ)+1 := by
    rw [card_fixedField φ hinv hne]
    have hp : Nat.card (fixedField φ)^2-1=
        (Nat.card (fixedField φ)+1)*(Nat.card (fixedField φ)-1) := by
      have hs := Nat.sub_add_cancel (show 1 ≤ Nat.card (fixedField φ) by omega)
      have ht := Nat.sub_add_cancel (show 1 ≤ Nat.card (fixedField φ)^2 by nlinarith)
      nlinarith
    rw [hp,Nat.mul_div_cancel _ (by omega)]
  rw [FiniteField.algebraMap_norm_eq_pow,hexp,pow_succ,involution_eq_frobenius φ hinv hne]

/-- Every fixed scalar is a conjugate norm; no unproved fixed-field hypothesis. -/
theorem involution_norm_surjective (φ : E ≃+* E)
    (hinv : Function.Involutive φ) (hne : φ ≠ 1)
    (c : E) (hc : φ c=c) : ∃ z : E, φ z*z=c := by
  let d : fixedField φ := ⟨c,(mem_fixedField φ c).mpr hc⟩
  obtain ⟨z,hz⟩ := FiniteField.norm_surjective (fixedField φ) E d
  refine ⟨z,?_⟩
  rw [← fixedField_norm φ hinv hne,hz]
  rfl

end
end Mathproof.Problem18InvolutionNorm20260930
end

-- Module 143/1686: Mathproof.Meta.Problem18PrimaryIntertwinerBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact primary operator isometry from field multiplication and trace duality.
These are algebraic sufficient-and-necessary results, independent of runtime. -/
namespace Mathproof.Problem18PrimaryIntertwinerBoundary20260930
open Mathproof.Problem18PrimaryTraceBoundary20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem commutes_all_scalars (T : E →ₗ[K] E) (t : E)
    (ht : Algebra.adjoin K ({t} : Set E) = ⊤)
    (hT : ∀ x, T (t*x)=t*T x) : ∀ z x, T (z*x)=z*T x := by
  intro z
  have hz : z ∈ Algebra.adjoin K ({t} : Set E) := by rw [ht]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
      have he : z=t := Set.mem_singleton_iff.mp hz
      subst z
      exact hT
  | algebraMap r =>
      intro x
      simp only [← Algebra.smul_def, map_smul]
  | add u v hu hv ihu ihv =>
      intro x
      simp only [add_mul, map_add, ihu, ihv]
  | mul u v hu hv ihu ihv =>
      intro x
      rw [mul_assoc, ihu, ihv, mul_assoc]

/-- Every linear intertwiner of a field generator is multiplication by its value at one. -/
theorem primary_intertwiner_scalar (T : E →ₗ[K] E) (t : E)
    (ht : Algebra.adjoin K ({t} : Set E) = ⊤)
    (hT : ∀ x, T (t*x)=t*T x) (x : E) : T x=T 1*x := by
  simpa only [mul_one, mul_comm] using commutes_all_scalars T t ht hT x 1

noncomputable def scalarEquiv (z : E) (hz : z ≠ 0) : E ≃ₗ[K] E :=
  { LinearMap.mulLeft K z with
    invFun := fun x => z⁻¹*x
    left_inv := by intro x; simp [← mul_assoc,hz]
    right_inv := by intro x; simp [← mul_assoc,hz] }

section Hermitian
variable [StarRing E]

end Hermitian
end Mathproof.Problem18PrimaryIntertwinerBoundary20260930
end

-- Module 144/1686: Mathproof.Meta.Problem18HermitianFixedPrimaryBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18HermitianFixedPrimaryBoundary20260930

open Polynomial
open Problem18HermitianPairedBoundary20260930 Problem18PrimaryTraceBoundary20260930
open Problem18PrimaryIntertwinerBoundary20260930 Problem18InvolutionNorm20260930

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- Trace commutes with the actual compatible pair of coefficient automorphisms. -/
theorem trace_conjugate (σ : K ≃+* K) (φ : E ≃+* E)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a)) (x : E) :
    σ (Algebra.trace K E x)=Algebra.trace K E (φ x) := by
  have he : (algebraMap K E).comp σ.toRingHom=φ.toRingHom.comp (algebraMap K E) := by
    ext a
    exact (hc a).symm
  have h := congrArg σ (Algebra.trace_eq_of_equiv_equiv σ φ he x)
  simpa only [RingEquiv.apply_symm_apply] using h

/-- Hermitian symmetry forces the balanced trace coefficient to lie in the fixed field. -/
theorem crossCoefficient_fixed (σ : K ≃+* K) (φ : E ≃+* E)
    (hφ : Function.Involutive φ)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a))
    (B : CrossForm (E := E) (L := E) σ) (hb : CrossBalanced σ φ B)
    (hh : ∀ x y,B x y=σ (B y x)) :
    φ (crossCoefficient σ B)=crossCoefficient σ B := by
  apply trace_coefficient_ext (K := K)
  intro y
  calc
    Algebra.trace K E (φ (crossCoefficient σ B)*y)=
        σ (Algebra.trace K E (crossCoefficient σ B*φ y)) := by
      rw [trace_conjugate σ φ hc,φ.map_mul,hφ]
    _ = σ (B y 1) := by rw [cross_trace_representation σ φ B hb,mul_one]
    _ = B 1 y := (hh 1 y).symm
    _ = Algebra.trace K E (crossCoefficient σ B*y) := (crossCoefficient_spec σ B y).symm

/-- Every two nonsingular Hermitian forms balanced by the same nontrivial field involution
are isometric by scalar multiplication, hence by an operator intertwiner. -/
theorem fixed_primary_isometry [Fintype E]
    (σ : K ≃+* K) (φ : E ≃+* E) (hφ : Function.Involutive φ) (hne : φ≠1)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a))
    (B C : CrossForm (E := E) (L := E) σ)
    (hb : CrossBalanced σ φ B) (hc' : CrossBalanced σ φ C)
    (hB : ∀ x y,B x y=σ (B y x)) (hC : ∀ x y,C x y=σ (C y x))
    (hndB : B.SeparatingLeft) (hndC : C.SeparatingLeft) (t : E) :
    ∃ T : E ≃ₗ[K] E,(∀ x,T (t*x)=t*T x) ∧ ∀ x y,B (T x) (T y)=C x y := by
  have hcb := cross_coefficient_ne_zero σ φ B hb hndB
  have hcc := cross_coefficient_ne_zero σ φ C hc' hndC
  have hbfix := crossCoefficient_fixed σ φ hφ hc B hb hB
  have hcfix := crossCoefficient_fixed σ φ hφ hc C hc' hC
  obtain ⟨z,hz⟩ := involution_norm_surjective φ hφ hne
    (crossCoefficient σ C/crossCoefficient σ B) (by rw [map_div₀,hbfix,hcfix])
  have hz0 : z≠0 := by
    intro h
    rw [h,map_zero,zero_mul] at hz
    exact div_ne_zero hcc hcb hz.symm
  refine ⟨scalarEquiv (K := K) z hz0,?_,?_⟩
  · intro x
    change z*(t*x)=t*(z*x)
    ring
  · intro x y
    rw [cross_trace_representation σ φ B hb,cross_trace_representation σ φ C hc']
    apply (cross_scalar_isometry_iff (K := K) φ
      (crossCoefficient σ B) (crossCoefficient σ C) z z).mpr ?_ x y
    rw [mul_assoc,hz,mul_div_cancel₀ _ hcb]

/-- The coefficient-conjugation automorphism on a fixed irreducible factor is involutive. -/
theorem adjoinRoot_conjugation_involutive (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (p : K[X]) (hp : Associated (p.map σ.toRingHom) p) :
    Function.Involutive (AdjoinRoot.mapRingEquiv σ p p hp) := by
  let φ := AdjoinRoot.mapRingEquiv σ p p hp
  have hc (a : K) : φ (AdjoinRoot.of p a)=AdjoinRoot.of p (σ a) :=
    AdjoinRoot.map_of σ.toRingHom p p hp.symm.dvd a
  have hr : φ (AdjoinRoot.root p)=AdjoinRoot.root p :=
    AdjoinRoot.map_root σ.toRingHom p p hp.symm.dvd
  have he : φ.toRingHom.comp φ.toRingHom=RingHom.id (AdjoinRoot p) := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      change φ (φ (AdjoinRoot.of p a))=AdjoinRoot.of p a
      rw [hc,hc,hσ]
    · change φ (φ (AdjoinRoot.root p))=AdjoinRoot.root p
      rw [hr,hr]
  intro x
  exact congrArg (fun f : AdjoinRoot p →+* AdjoinRoot p => f x) he

/-- A nontrivial base-field conjugation remains nontrivial on every fixed primary field. -/
theorem adjoinRoot_conjugation_ne_one (σ : K ≃+* K) (hne : σ≠1)
    (p : K[X]) [Fact (Irreducible p)] (hp : Associated (p.map σ.toRingHom) p) :
    AdjoinRoot.mapRingEquiv σ p p hp≠1 := by
  intro h
  apply hne
  ext a
  apply (algebraMap K (AdjoinRoot p)).injective
  have hc := AdjoinRoot.map_of σ.toRingHom p p hp.symm.dvd a
  change AdjoinRoot.mapRingEquiv σ p p hp (AdjoinRoot.of p a)=AdjoinRoot.of p (σ a) at hc
  rw [h] at hc
  exact hc.symm

/-- Quadratic Frobenius conjugation is nontrivial, proved by the actual polynomial root bound. -/
theorem quadratic_automorphism_ne_one {F : Type*} [Field F] [Fintype F] [Fintype K]
    (hcard : Nat.card K=Nat.card F^2) (σ : K ≃+* K)
    (hpow : ∀ x : K,σ x=x^Nat.card F) : σ≠1 := by
  classical
  intro hσ
  have hq : 1<Nat.card F := Finite.one_lt_card
  have hfix (x : K) : x^Nat.card F=x := by rw [← hpow x,hσ]; rfl
  have hp : (X^(Nat.card F)-X : K[X])≠0 :=
    FiniteField.X_pow_card_sub_X_ne_zero hq
  have hr : (Finset.univ : Finset K).val ⊆ (X^(Nat.card F)-X : K[X]).roots := by
    intro x _
    apply (Polynomial.mem_roots hp).mpr
    simp only [Polynomial.IsRoot,eval_sub,eval_pow,eval_X,hfix,sub_self]
  have hb := Polynomial.card_le_degree_of_subset_roots hr
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq hq] at hb
  have hk : Nat.card K≤Nat.card F := by simpa only [Finset.card_univ,Nat.card_eq_fintype_card] using hb
  rw [hcard] at hk
  nlinarith

/-- The standard quadratic-field star has no hidden nontriviality hypothesis. -/
theorem quadratic_star_ne_one {F : Type*} [Field F] [Fintype F] [Fintype K] [StarRing K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ x : K,star x=x^Nat.card F) :
    (starRingAut : K ≃+* K)≠1 :=
  quadratic_automorphism_ne_one hcard starRingAut hstar

end Mathproof.Problem18HermitianFixedPrimaryBoundary20260930
end

-- Module 145/1686: Mathproof.Meta.Problem18PrimaryCentralizerCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PrimaryCentralizerCard20260930
open Classical
open Mathproof.Problem18PrimaryTraceBoundary20260930
open Mathproof.Problem18PrimaryIntertwinerBoundary20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

section Hermitian
variable [StarRing E]

end Hermitian
end Mathproof.Problem18PrimaryCentralizerCard20260930
end

-- Module 146/1686: Mathproof.Meta.Problem18PrimaryTraceCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PrimaryTraceCount20260930
open Classical
open Mathproof.Problem18PrimaryTraceBoundary20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

noncomputable def scalarTraceForm (c : E) : LinearMap.BilinForm K E :=
  (Algebra.traceForm K E).comp (LinearMap.mulLeft K c) LinearMap.id

@[simp] theorem scalarTraceForm_apply (c x y : E) :
    scalarTraceForm (K := K) c x y = Algebra.trace K E (c*x*y) := rfl

theorem scalarTraceForm_nondegenerate (c : E) (hc : c ≠ 0) :
    (scalarTraceForm (K := K) c).Nondegenerate := by
  constructor
  · intro x hx
    have hcx : c*x=0 := (traceForm_nondegenerate K E).1 _ (by
      intro y
      exact hx y)
    exact (mul_eq_zero.mp hcx).resolve_left hc
  · intro y hy
    have hcy : c*y=0 := (traceForm_nondegenerate K E).2 _ (by
      intro x
      change Algebra.trace K E (x*(c*y))=0
      convert hy x using 1 <;> rw [scalarTraceForm_apply] <;> congr 1 <;> ring)
    exact (mul_eq_zero.mp hcy).resolve_left hc

end Mathproof.Problem18PrimaryTraceCount20260930
end

-- Module 147/1686: Mathproof.Meta.Problem18PrimaryOperatorOrbit20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false

namespace Mathproof.Problem18PrimaryOperatorOrbit20260930
noncomputable section
open Classical


variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Actual linear isometries. No chosen transitivity or orbit representative is assumed. -/
def isometrySubgroup (B : V → V → K) : Subgroup (V ≃ₗ[K] V) where
  carrier := {T | ∀ x y,B (T x) (T y)=B x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro T U hT hU x y
    exact (hT (U x) (U y)).trans (hU x y)
  inv_mem' := by
    intro T hT x y
    have h := hT (T.symm x) (T.symm y)
    simpa only [LinearEquiv.coe_inv,LinearEquiv.apply_symm_apply] using h.symm

instance (priority := 2000) operatorSMul (B : V → V → K) :
    SMul (isometrySubgroup B) (Module.End K V) := ⟨fun Q T => Q.val.conj T⟩

instance operatorAction (B : V → V → K) :
    MulAction (isometrySubgroup B) (Module.End K V) where
  smul Q T := Q.val.conj T
  one_smul T := by ext x; rfl
  mul_smul Q R T := by ext x; rfl

@[simp] theorem operator_smul_apply (B : V → V → K) (Q : isometrySubgroup B)
    (T : Module.End K V) (x : V) : (Q • T) x=Q.val (T (Q.val.symm x)) := rfl

abbrev OperatorCentralizer (B : V → V → K) (S : Module.End K V) :=
  {T : V ≃ₗ[K] V // (∀ x y,B (T x) (T y)=B x y) ∧ ∀ x,T (S x)=S (T x)}

noncomputable def stabilizerEquivCentralizer (B : V → V → K) (S : Module.End K V) :
    MulAction.stabilizer (isometrySubgroup B) S ≃ OperatorCentralizer B S where
  toFun Q := ⟨Q.val.val,Q.val.property,by
    intro x
    have h := congrArg (fun T : Module.End K V => T (Q.val.val x)) Q.property
    simpa only [operator_smul_apply,LinearEquiv.symm_apply_apply] using h⟩
  invFun Q := ⟨⟨Q.val,Q.property.1⟩,by
    ext x
    change Q.val (S (Q.val.symm x))=S x
    simpa only [LinearEquiv.apply_symm_apply] using Q.property.2 (Q.val.symm x)⟩
  left_inv Q := rfl
  right_inv Q := rfl

/-- Exact count of the actual conjugation orbit, with its actual commuting isometries. -/
theorem operator_orbit_card (B : V → V → K) (S : Module.End K V) :
    Nat.card (MulAction.orbit (isometrySubgroup B) S)*Nat.card (OperatorCentralizer B S)=
      Nat.card (isometrySubgroup B) := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (isometrySubgroup B) S)
  rw [Nat.card_prod,Nat.card_congr (stabilizerEquivCentralizer B S)] at h
  exact h

section Primary
variable {E : Type*} [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable [StarRing E]

end Primary
end
end Mathproof.Problem18PrimaryOperatorOrbit20260930
end

-- Module 148/1686: Mathproof.Meta.Problem18IrreducibleOperatorCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false

namespace Mathproof.Problem18IrreducibleOperatorCard20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18PrimaryOperatorOrbit20260930
open Mathproof.Problem18PrimaryIntertwinerBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
variable {K : Type*} [Field K] [Fintype K]

noncomputable local instance finiteAdjoinRoot (h : K[X]) [Fact (Irreducible h)] :
    FiniteDimensional K (AdjoinRoot h) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible h).ne_zero).finite

local instance finiteRoot (h : K[X]) [Fact (Irreducible h)] : Finite (AdjoinRoot h) :=
  Finite.of_injective (Module.finBasis K (AdjoinRoot h)).equivFun
    (Module.finBasis K (AdjoinRoot h)).equivFun.injective

local instance finiteEnd {V : Type*} [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Module.End K V) :=
  Finite.of_injective (fun T : Module.End K V => (T : V → V)) DFunLike.coe_injective

/-- Jev round27: the actual primary coordinates cover all of V by Cayley-Hamilton. -/
theorem irreducible_charpoly_coordinates {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : Module.End K V)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h) (hS : S.charpoly=h) :
    ∃ e : AdjoinRoot h ≃ₗ[K] V,∀ x,e (AdjoinRoot.root h*x)=S (e x) := by
  have hs : Squarefree S.charpoly := hS.symm ▸ hi.squarefree
  have hd : h ∣ S.charpoly := by rw [hS]
  obtain ⟨e,he⟩ := squarefree_primary_coordinates S h hm hi hd hs
  have hz : Polynomial.aeval S h=0 := hS ▸ S.aeval_self_charpoly
  have hk : LinearMap.ker (Polynomial.aeval S h)=⊤ := by rw [hz,LinearMap.ker_zero]
  let E := e.trans ((LinearEquiv.ofEq _ _ hk).trans Submodule.topEquiv)
  refine ⟨E,?_⟩
  intro x
  exact congrArg Subtype.val (he x)

/-- The constructed coordinates give literal conjugation of endomorphisms. -/
theorem irreducible_charpoly_conjugate (h : K[X]) [Fact (Irreducible h)]
    (hm : h.Monic) (S : Module.End K (AdjoinRoot h))
    (hS : S.charpoly=h) :
    ∃ e : AdjoinRoot h ≃ₗ[K] AdjoinRoot h,
      e.conj (LinearMap.mulLeft K (AdjoinRoot.root h))=S := by
  obtain ⟨e,he⟩ := irreducible_charpoly_coordinates S h hm Fact.out hS
  refine ⟨e,?_⟩
  ext x
  simpa only [LinearEquiv.conj_apply_apply,LinearMap.mulLeft_apply,
    LinearEquiv.apply_symm_apply] using he (e.symm x)

/-- The reference field-multiplication operator has the prescribed polynomial. -/
theorem root_mul_charpoly (h : K[X]) [Fact (Irreducible h)] (hm : h.Monic) :
    (LinearMap.mulLeft K (AdjoinRoot.root h)).charpoly=h := by
  let pb := AdjoinRoot.powerBasis (Fact.out : Irreducible h).ne_zero
  rw [← LinearMap.charpoly_toMatrix _ pb.basis]
  change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly=h
  rw [charpoly_leftMulMatrix,AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]

section Scalar
variable {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]

noncomputable def scalarCentralizerEquiv (t : E)
    (ht : Algebra.adjoin K ({t} : Set E)=⊤) :
    OperatorCentralizer (fun _ _ : E => (0:K)) (LinearMap.mulLeft K t) ≃ Eˣ where
  toFun T := Units.mk0 (T.val 1) (by
    intro hz
    exact one_ne_zero (T.val.injective (hz.trans (map_zero T.val).symm)))
  invFun z := ⟨scalarEquiv z.val z.ne_zero,by
    constructor
    · intro x y; rfl
    · intro x
      change z.val*(t*x)=t*(z.val*x)
      ring⟩
  left_inv T := by
    apply Subtype.ext
    ext x
    exact (primary_intertwiner_scalar T.val.toLinearMap t ht T.property.2 x).symm
  right_inv z := by apply Units.ext; exact mul_one z.val

end Scalar

/-- Exact irreducible characteristic-polynomial count in the actual full endomorphism ensemble. -/
theorem irreducible_operator_card (h : K[X]) [Fact (Irreducible h)] (hm : h.Monic) :
    Nat.card {S : Module.End K (AdjoinRoot h) // S.charpoly=h}*(Nat.card (AdjoinRoot h)-1)=
      Nat.card (AdjoinRoot h ≃ₗ[K] AdjoinRoot h) := by
  let E := AdjoinRoot h
  let t := AdjoinRoot.root h
  let B : E → E → K := fun _ _ => 0
  have he : MulAction.orbit (isometrySubgroup B) (LinearMap.mulLeft K t) ≃
      {S : Module.End K E // S.charpoly=h} := Equiv.subtypeEquivRight (fun S => by
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨Q,rfl⟩
      change (Q.val.conj (LinearMap.mulLeft K t)).charpoly=h
      rw [Q.val.charpoly_conj,root_mul_charpoly h hm]
    · intro hS
      obtain ⟨Q,hQ⟩ := irreducible_charpoly_conjugate h hm S hS
      exact ⟨⟨Q,fun _ _ => rfl⟩,hQ⟩)
  have hg : isometrySubgroup B ≃ (E ≃ₗ[K] E) :=
    Equiv.subtypeUnivEquiv (fun _ => by intro x y; rfl)
  have hcount := operator_orbit_card B (LinearMap.mulLeft K t)
  rw [Nat.card_congr he,Nat.card_congr (scalarCentralizerEquiv t
    (AdjoinRoot.adjoinRoot_eq_top (f := h))),Nat.card_congr hg] at hcount
  letI : Fintype E := Fintype.ofFinite E
  simpa only [Nat.card_eq_fintype_card,Fintype.card_units] using hcount

/-- A uniform 2/|E| occurrence bound, with no assumed random-matrix law. -/
theorem irreducible_operator_card_bound (h : K[X]) [Fact (Irreducible h)] (hm : h.Monic) :
    Nat.card {S : Module.End K (AdjoinRoot h) // S.charpoly=h}*Nat.card (AdjoinRoot h) ≤
      2*Nat.card (Module.End K (AdjoinRoot h)) := by
  let E := AdjoinRoot h
  have hc : Nat.card E ≤ 2*(Nat.card E-1) := by
    have hp : 2 ≤ Nat.card E := by
      letI : Fintype E := Fintype.ofFinite E
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_iff.mpr (Fintype.one_lt_card (α := E)))
    omega
  have hg : Nat.card (E ≃ₗ[K] E) ≤ Nat.card (Module.End K E) :=
    Nat.card_le_card_of_injective (fun T : E ≃ₗ[K] E => T.toLinearMap)
      (fun T U hTU => LinearEquiv.toLinearMap_injective hTU)
  calc
    _ ≤ Nat.card {S : Module.End K E // S.charpoly=h}*(2*(Nat.card E-1)) :=
      Nat.mul_le_mul_left _ hc
    _ = 2*(Nat.card {S : Module.End K E // S.charpoly=h}*(Nat.card E-1)) := by ring
    _ = 2*Nat.card (E ≃ₗ[K] E) := by rw [irreducible_operator_card h hm]
    _ ≤ _ := Nat.mul_le_mul_left 2 hg

/-- The same actual occurrence bound in every finite-dimensional coordinate space. -/
theorem irreducible_operator_card_bound_any {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : K[X]) (hm : h.Monic) (hi : Irreducible h) :
    Nat.card {S : Module.End K V // S.charpoly=h}*Nat.card K^h.natDegree ≤
      2*Nat.card (Module.End K V) := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  by_cases hn : Nonempty {S : Module.End K V // S.charpoly=h}
  · obtain ⟨S,hS⟩ := hn
    obtain ⟨e,he⟩ := irreducible_charpoly_coordinates S h hm hi hS
    let E := AdjoinRoot h
    let ee : Module.End K E ≃ Module.End K V := e.conj.toEquiv
    let ec : {T : Module.End K E // T.charpoly=h} ≃
        {T : Module.End K V // T.charpoly=h} :=
      ee.subtypeEquiv (fun T => by
        change T.charpoly=h ↔ (e.conj T).charpoly=h
        rw [LinearEquiv.charpoly_conj])
    have hd : Module.finrank K E=h.natDegree := finrank_quotient_span_eq_natDegree
    have hc : Nat.card E=Nat.card K^h.natDegree := by
      letI : Fintype E := Fintype.ofFinite E
      simp only [Nat.card_eq_fintype_card]
      rw [Module.card_eq_pow_finrank (K := K) (V := E),hd]
    rw [← Nat.card_congr ec,← Nat.card_congr ee,← hc]
    exact irreducible_operator_card_bound h hm
  · haveI : IsEmpty {S : Module.End K V // S.charpoly=h} := not_nonempty_iff.mp hn
    simp only [Nat.card_of_isEmpty,zero_mul,Nat.zero_le]
end
end Mathproof.Problem18IrreducibleOperatorCard20260930
end

-- Module 149/1686: Mathproof.Meta.Problem18HermitianIrreducibleIsometry20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianIrreducibleIsometry20260930
open Polynomial
open Mathproof.Problem18HermitianPairedBoundary20260930
open Mathproof.Problem18HermitianFixedPrimaryBoundary20260930
open Mathproof.Problem18IrreducibleOperatorCard20260930
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Actual irreducible primary Hermitian operators with the same characteristic polynomial
are isometric, over every finite field with nontrivial involution. -/
theorem irreducible_hermitian_operator_isometry
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hne : σ≠1)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hfix : h.map σ.toRingHom=h)
    (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (C : W →ₛₗ[σ.toRingHom] W →ₗ[K] K)
    (hB : ∀ x y,B x y=σ (B y x)) (hC : ∀ x y,C x y=σ (C y x))
    (hnB : B.SeparatingLeft) (hnC : C.SeparatingLeft)
    (S : Module.End K V) (R : Module.End K W)
    (hS : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ B S)
    (hR : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ C R)
    (hcS : S.charpoly=h) (hcR : R.charpoly=h) :
    ∃ T : V ≃ₗ[K] W,(∀ x,T (S x)=R (T x)) ∧ ∀ x y,C (T x) (T y)=B x y := by
  classical
  letI : Fact (Irreducible h) := ⟨hi⟩
  letI : FiniteDimensional K (AdjoinRoot h) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  letI : Finite (AdjoinRoot h) := Finite.of_injective (Module.finBasis K (AdjoinRoot h)).equivFun
    (Module.finBasis K (AdjoinRoot h)).equivFun.injective
  letI : Fintype (AdjoinRoot h) := Fintype.ofFinite _
  have hp : Associated (h.map σ.toRingHom) h := by rw [hfix]
  let φ := AdjoinRoot.mapRingEquiv σ h h hp
  have hφ : Function.Involutive φ := adjoinRoot_conjugation_involutive σ hσ h hp
  have hφne : φ≠1 := adjoinRoot_conjugation_ne_one σ hne h hp
  have hbase (a : K) : φ (algebraMap K (AdjoinRoot h) a)=algebraMap K (AdjoinRoot h) (σ a) :=
    AdjoinRoot.map_of σ.toRingHom h h hp.symm.dvd a
  have hroot : φ (AdjoinRoot.root h)=AdjoinRoot.root h :=
    AdjoinRoot.map_root σ.toRingHom h h hp.symm.dvd
  obtain ⟨E,hE⟩ := irreducible_charpoly_coordinates S h hm hi hcS
  obtain ⟨F,hF⟩ := irreducible_charpoly_coordinates R h hm hi hcR
  let b : CrossForm (E:=AdjoinRoot h) (L:=AdjoinRoot h) σ :=
    (B.comp E.toLinearMap).compl₂ E.toLinearMap
  let c : CrossForm (E:=AdjoinRoot h) (L:=AdjoinRoot h) σ :=
    (C.comp F.toLinearMap).compl₂ F.toLinearMap
  have hb : CrossBalanced σ φ b := by
    apply cross_balanced_of_generator σ φ b (AdjoinRoot.root h)
      (AdjoinRoot.adjoinRoot_eq_top (f:=h)) hbase
    intro x y
    change B (E (AdjoinRoot.root h*x)) (E y)=B (E x) (E (φ (AdjoinRoot.root h)*y))
    rw [hroot,hE,hE]
    exact hS _ _
  have hc : CrossBalanced σ φ c := by
    apply cross_balanced_of_generator σ φ c (AdjoinRoot.root h)
      (AdjoinRoot.adjoinRoot_eq_top (f:=h)) hbase
    intro x y
    change C (F (AdjoinRoot.root h*x)) (F y)=C (F x) (F (φ (AdjoinRoot.root h)*y))
    rw [hroot,hF,hF]
    exact hR _ _
  have hbn : b.SeparatingLeft := by
    intro x hx
    apply E.injective
    rw [map_zero]
    apply hnB
    intro y
    obtain ⟨y,rfl⟩ := E.surjective y
    exact hx y
  have hcn : c.SeparatingLeft := by
    intro x hx
    apply F.injective
    rw [map_zero]
    apply hnC
    intro y
    obtain ⟨y,rfl⟩ := F.surjective y
    exact hx y
  obtain ⟨D,hD,hform⟩ := fixed_primary_isometry σ φ hφ hφne hbase c b hc hb
    (fun x y => hC (F x) (F y)) (fun x y => hB (E x) (E y)) hcn hbn (AdjoinRoot.root h)
  let T := E.symm.trans (D.trans F)
  have hT (x : AdjoinRoot h) : T (E x)=F (D x) := by
    simp only [T,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  refine ⟨T,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := E.surjective x
    rw [← hE,hT,hT,hD,hF]
  · intro x y
    obtain ⟨x,rfl⟩ := E.surjective x
    obtain ⟨y,rfl⟩ := E.surjective y
    rw [hT,hT]
    exact hform x y

end Mathproof.Problem18HermitianIrreducibleIsometry20260930
end
end

-- Module 150/1686: Mathproof.Meta.Problem18HermitianSquarefreeIsometry20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18HermitianSquarefreeIsometry20260930
open Polynomial UniqueFactorizationMonoid
open Mathproof.Problem18BoundaryNormalizedFactors20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Coefficient conjugation acts on the actual normalized primary factors. -/
noncomputable def factorConjugate (σ : K ≃+* K) (f : K[X]) (hf : f≠0)
    (hfix : f.map σ.toRingHom=f) (p : FactorIndex f) : FactorIndex f := by
  classical
  refine ⟨p.val.map σ.toRingHom,Multiset.mem_toFinset.mpr ?_⟩
  apply (mem_normalizedFactors_iff' hf).mpr
  have hm := (factor_monic f p).map σ.toRingHom
  have hi : Irreducible (p.val.map σ.toRingHom) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv σ).toMulEquiv).mpr (factor_irreducible f p)
  refine ⟨hi,hm.normalize_eq_self,?_⟩
  have hd := Polynomial.map_dvd σ.toRingHom
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp p.property))
  rwa [hfix] at hd

@[simp] theorem factorConjugate_val (σ : K ≃+* K) (f : K[X]) (hf : f≠0)
    (hfix : f.map σ.toRingHom=f) (p : FactorIndex f) :
    (factorConjugate σ f hf hfix p).val=p.val.map σ.toRingHom := rfl

theorem factorConjugate_involutive (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (f : K[X]) (hf : f≠0) (hfix : f.map σ.toRingHom=f) :
    Function.Involutive (factorConjugate σ f hf hfix) := by
  intro p
  apply Subtype.ext
  ext n
  simp only [factorConjugate_val,coeff_map,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe]
  exact hσ _

/-- The partner is unique: every other primary factor is coprime to the conjugated factor. -/
theorem conjugate_coprime_of_ne (σ : K ≃+* K) (f : K[X]) (hf : f≠0)
    (hfix : f.map σ.toRingHom=f) (p r : FactorIndex f)
    (hne : r≠factorConjugate σ f hf hfix p) :
    IsCoprime (p.val.map σ.toRingHom) r.val := by
  classical
  let q := factorConjugate σ f hf hfix p
  have hi := factor_irreducible f q
  apply hi.coprime_iff_not_dvd.mpr
  intro hd
  have hass := (hi.dvd_irreducible_iff_associated (factor_irreducible f r)).mp hd
  have he : q.val=r.val := Polynomial.eq_of_monic_of_associated (factor_monic f q) (factor_monic f r) hass
  exact hne (Subtype.ext he.symm)

/-- Hermitian matrices have coefficient-conjugation invariant characteristic polynomial. -/
theorem hermitian_charpoly_fixed [StarRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (hM : M.IsHermitian) :
    M.charpoly.map (starRingAut : K ≃+* K).toRingHom=M.charpoly := by
  rw [← Matrix.charpoly_map]
  have he : M.map (starRingAut : K ≃+* K).toRingHom=M.transpose := by
    ext i j
    exact congrArg (fun A : Matrix ι ι K => A j i) hM
  rw [he,Matrix.charpoly_transpose]

end Mathproof.Problem18HermitianSquarefreeIsometry20260930

noncomputable section
namespace Mathproof.Problem18HermitianSquarefreeIsometry20260930
open scoped BigOperators

/-- Compatible solutions on the one- and two-element orbits of an involution glue globally.
The coordinate types may vary with the primary factor. -/
theorem involution_pair_glue {ι : Type*} [Fintype ι]
    (τ : ι → ι) (hτ : Function.Involutive τ) (A : ι → Type*)
    (P : ∀ i,A i → A (τ i) → Prop)
    (hlocal : ∀ i,∃ f : ∀ j,A j,
      P i (f i) (f (τ i)) ∧ P (τ i) (f (τ i)) (f (τ (τ i)))) :
    ∃ f : ∀ i,A i,∀ i,P i (f i) (f (τ i)) := by
  classical
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let r (i : ι) := min i (τ i)
  have hrτ (i : ι) : r (τ i)=r i := by
    dsimp only [r]
    rw [hτ,min_comm]
  have hr (i : ι) : i=r i ∨ i=τ (r i) := by
    by_cases hi : i≤τ i
    · left
      exact (min_eq_left hi).symm
    · right
      dsimp only [r]
      rw [min_eq_right (le_of_not_ge hi),hτ]
  choose f hf using hlocal
  refine ⟨fun i => f (r i) i,?_⟩
  intro i
  change P i (f (r i) i) (f (r (τ i)) (τ i))
  rw [hrτ]
  have hp (k j : ι) (hj : j=k ∨ j=τ k) : P j (f k j) (f k (τ j)) := by
    rcases hj with hj | hj
    · subst j
      exact (hf k).1
    · subst j
      exact (hf k).2
  exact hp (r i) i (hr i)

section Ambient
variable {K ι V W : Type*} [Field K] [Fintype ι]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (L : ι → Type*) [∀ i,AddCommGroup (L i)] [∀ i,Module K (L i)]

/-- Simultaneous primary coordinates turn the constructed local paired isometries into
an ambient form isometry intertwining the actual operators. -/
theorem assemble_paired_primary_isometry
    (σ : K ≃+* K) (τ : ι → ι) (hτ : Function.Involutive τ)
    (S : Module.End K V) (R : Module.End K W) (a : ∀ i,Module.End K (L i))
    (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K) (C : W →ₛₗ[σ.toRingHom] W →ₗ[K] K)
    (E : (∀ i,L i) ≃ₗ[K] V) (F : (∀ i,L i) ≃ₗ[K] W)
    (hE : ∀ x,E (fun i => a i (x i))=S (E x))
    (hF : ∀ x,F (fun i => a i (x i))=R (F x))
    (b c : ∀ i,L i → L (τ i) → K)
    (hB : ∀ x y,B (E x) (E y)=∑ i,b i (x i) (y (τ i)))
    (hC : ∀ x y,C (F x) (F y)=∑ i,c i (x i) (y (τ i)))
    (hlocal : ∀ i,∃ T : ∀ j,L j ≃ₗ[K] L j,
      (∀ j x,T j (a j x)=a j (T j x)) ∧
      (∀ x y,c i (T i x) (T (τ i) y)=b i x y) ∧
      (∀ x y,c (τ i) (T (τ i) x) (T (τ (τ i)) y)=b (τ i) x y)) :
    ∃ T : V ≃ₗ[K] W,(∀ x,T (S x)=R (T x)) ∧ ∀ x y,C (T x) (T y)=B x y := by
  classical
  let A (i : ι) := {T : L i ≃ₗ[K] L i // ∀ x,T (a i x)=a i (T x)}
  let P (i : ι) (T : A i) (U : A (τ i)) := ∀ x y,c i (T.val x) (U.val y)=b i x y
  have hl (i : ι) : ∃ f : ∀ j,A j,P i (f i) (f (τ i)) ∧
      P (τ i) (f (τ i)) (f (τ (τ i))) := by
    obtain ⟨T,hT,hi,hτi⟩ := hlocal i
    exact ⟨fun j => ⟨T j,hT j⟩,hi,hτi⟩
  obtain ⟨t,ht⟩ := involution_pair_glue τ hτ A P hl
  let D : (∀ i,L i) ≃ₗ[K] (∀ i,L i) := LinearEquiv.piCongrRight (fun i => (t i).val)
  let T : V ≃ₗ[K] W := E.symm.trans (D.trans F)
  have hT (x : ∀ i,L i) : T (E x)=F (fun i => (t i).val (x i)) := by
    change F (D (E.symm (E x)))=F (fun i => (t i).val (x i))
    rw [E.symm_apply_apply]
    rfl
  refine ⟨T,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := E.surjective x
    rw [← hE,hT,hT,← hF]
    congr 1
    funext i
    exact (t i).property (x i)
  · intro x y
    obtain ⟨x,rfl⟩ := E.surjective x
    obtain ⟨y,rfl⟩ := E.surjective y
    rw [hT,hT,hC,hB]
    apply Finset.sum_congr rfl
    intro i _
    exact ht i (x i) (y (τ i))

end Ambient
end Mathproof.Problem18HermitianSquarefreeIsometry20260930

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianSquarefreeIsometry20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18PrimaryAssemblyBoundary20260930
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Problem18HermitianPairedBoundary20260930
open Mathproof.Problem18HermitianIrreducibleIsometry20260930
open Mathproof.Problem18PrimaryIntertwinerBoundary20260930
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Simultaneous primary coordinates with their actual restricted operator actions retained. -/
theorem simultaneous_coordinates_with_actions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Module.End K V) (g : ι→K[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (hf : S.charpoly=∏ i,g i) (hs : Squarefree S.charpoly) :
    ∃ (e : ∀ i,AdjoinRoot (g i) ≃ₗ[K] Primary S g i)
      (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V),
      (∀ i x,e i (AdjoinRoot.root (g i)*x)=
        (S.restrict (primary_kernel_invariant S (g i))) (e i x)) ∧
      (∀ x,E x=∑ i,(e i (x i):V)) ∧
      ∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x) := by
  have hh (i : ι) := squarefree_primary_coordinates S (g i) (hm i) (hi i)
    (by rw [hf]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)) hs
  choose e he using hh
  let E := (LinearEquiv.piCongrRight e).trans (primarySumEquiv S g hm hi hf hs)
  refine ⟨e,E,he,fun _ => rfl,?_⟩
  intro x
  change (∑ i,(e i (AdjoinRoot.root (g i)*x i):V))=S (∑ i,(e i (x i):V))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => congrArg Subtype.val (he i (x i)))

/-- Full actual squarefree Hermitian operator classification, assembling fixed primary
fields and distinct conjugate pairs without any supplied local isometries. -/
theorem squarefree_hermitian_operator_isometry
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hne : σ≠1)
    (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (C : W →ₛₗ[σ.toRingHom] W →ₗ[K] K)
    (hB : ∀ x y,B x y=σ (B y x)) (hC : ∀ x y,C x y=σ (C y x))
    (hnB : B.SeparatingLeft) (hnC : C.SeparatingLeft)
    (S : Module.End K V) (R : Module.End K W)
    (hS : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ B S)
    (hR : Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor σ C R)
    (hs : Squarefree S.charpoly) (hχ : S.charpoly=R.charpoly)
    (hfix : S.charpoly.map σ.toRingHom=S.charpoly) :
    ∃ T : V ≃ₗ[K] W,(∀ x,T (S x)=R (T x)) ∧ ∀ x y,C (T x) (T y)=B x y := by
  classical
  let I := FactorIndex S.charpoly
  let g : I→K[X] := fun i => i.val
  let L : I→Type _ := fun i => AdjoinRoot (g i)
  letI : ∀ i : I,Fact (Irreducible (g i)) := fun i => ⟨factor_irreducible S.charpoly i⟩
  letI : ∀ i : I,Field (L i) := fun i => inferInstance
  letI : ∀ i : I,FiniteDimensional K (L i) :=
    fun i => (AdjoinRoot.powerBasis (factor_irreducible S.charpoly i).ne_zero).finite
  let τ : I→I := factorConjugate σ S.charpoly S.charpoly_monic.ne_zero hfix
  have hτ : Function.Involutive τ := factorConjugate_involutive σ hσ S.charpoly S.charpoly_monic.ne_zero hfix
  have hm : ∀ i,(g i).Monic := factor_monic S.charpoly
  have hi : ∀ i,Irreducible (g i) := factor_irreducible S.charpoly
  have hf : S.charpoly=∏ i,g i := factor_product S.charpoly S.charpoly_monic hs
  have hfR : R.charpoly=∏ i,g i := hχ.symm.trans hf
  have hsR : Squarefree R.charpoly := hχ ▸ hs
  have hcop (i j : I) (hj : j≠τ i) : IsCoprime ((g i).map σ.toRingHom) (g j) :=
    conjugate_coprime_of_ne σ S.charpoly S.charpoly_monic.ne_zero hfix i j hj
  obtain ⟨e,E,he,hEsum,hE⟩ := simultaneous_coordinates_with_actions S g hm hi hf hs
  obtain ⟨f,F,hf',hFsum,hF⟩ := simultaneous_coordinates_with_actions R g hm hi hfR hsR
  have heval (i : I) (x : L i) : (e i (AdjoinRoot.root (g i)*x):V)=S (e i x) :=
    congrArg Subtype.val (he i x)
  have hfval (i : I) (x : L i) : (f i (AdjoinRoot.root (g i)*x):W)=R (f i x) :=
    congrArg Subtype.val (hf' i x)
  let a (i : I) : Module.End K (L i) := LinearMap.mulLeft K (AdjoinRoot.root (g i))
  let b (i : I) (x : L i) (y : L (τ i)) := B (e i x) (e (τ i) y)
  let c (i : I) (x : L i) (y : L (τ i)) := C (f i x) (f (τ i) y)
  have hformB (x y : ∀ i,L i) : B (E x) (E y)=∑ i,b i (x i) (y (τ i)) := by
    rw [hEsum,hEsum]
    exact primarySum_paired_form B S g τ hS hcop (fun i => e i (x i)) (fun i => e i (y i))
  have hformC (x y : ∀ i,L i) : C (F x) (F y)=∑ i,c i (x i) (y (τ i)) := by
    rw [hFsum,hFsum]
    exact primarySum_paired_form C R g τ hR hcop (fun i => f i (x i)) (fun i => f i (y i))
  have reverse_pair (i : I) (T : ∀ j,L j ≃ₗ[K] L j)
      (hforward : ∀ x y,c i (T i x) (T (τ i) y)=b i x y) :
      ∀ x y,c (τ i) (T (τ i) x) (T (τ (τ i)) y)=b (τ i) x y := by
    have hh (x : L (τ i)) (y : L i) :
        C (f (τ i) (T (τ i) x)) (f i (T i y))=B (e (τ i) x) (e i y) := by
      rw [hC,hB]
      exact congrArg σ (hforward y x)
    have hh' (j : I) (hj : j=i) : ∀ (x : L (τ i)) (y : L j),
        C (f (τ i) (T (τ i) x)) (f j (T j y))=B (e (τ i) x) (e j y) := by
      subst j
      exact hh
    exact hh' (τ (τ i)) (hτ i)
  have hlocal (i : I) : ∃ T : ∀ j,L j ≃ₗ[K] L j,
      (∀ j x,T j (a j x)=a j (T j x)) ∧
      (∀ x y,c i (T i x) (T (τ i) y)=b i x y) ∧
      (∀ x y,c (τ i) (T (τ i) x) (T (τ (τ i)) y)=b (τ i) x y) := by
    by_cases hfixed : τ i=i
    · let Bi := B.domRestrict₁₂ (Primary S g i) (Primary S g i)
      let Ci := C.domRestrict₁₂ (Primary R g i) (Primary R g i)
      let Si := S.restrict (primary_kernel_invariant S (g i))
      let Ri := R.restrict (primary_kernel_invariant R (g i))
      have hgi : (g i).map σ.toRingHom=g i := congrArg Subtype.val hfixed
      have hnBi : Bi.SeparatingLeft := primary_cross_separatingLeft B S g i i hS hnB hm hi hf hs
        (by intro j hj; apply hcop i j; simpa only [hfixed] using hj)
      have hnCi : Ci.SeparatingLeft := primary_cross_separatingLeft C R g i i hR hnC hm hi hfR hsR
        (by intro j hj; apply hcop i j; simpa only [hfixed] using hj)
      have hSi : Si.charpoly=g i := squarefree_primary_restriction_charpoly S (g i) (hm i) (hi i)
        (by rw [hf]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)) hs
      have hRi : Ri.charpoly=g i := squarefree_primary_restriction_charpoly R (g i) (hm i) (hi i)
        (by rw [hfR]; exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)) hsR
      obtain ⟨Z,hZ,hZform⟩ := irreducible_hermitian_operator_isometry σ hσ hne (g i) (hm i) (hi i) hgi
        Bi Ci (fun x y => hB x y) (fun x y => hC x y) hnBi hnCi Si Ri
        (fun x y => hS x y) (fun x y => hR x y) hSi hRi
      let D : L i ≃ₗ[K] L i := (e i).trans (Z.trans (f i).symm)
      have hD (x : L i) : D (a i x)=a i (D x) := by
        apply (f i).injective
        change f i ((f i).symm (Z (e i (a i x))))=f i (a i ((f i).symm (Z (e i x))))
        rw [LinearEquiv.apply_symm_apply]
        change Z (e i (AdjoinRoot.root (g i)*x))=
          f i (AdjoinRoot.root (g i)*(f i).symm (Z (e i x)))
        rw [he,hf',hZ,LinearEquiv.apply_symm_apply]
      have hDf (x y : L i) : C (f i (D x)) (f i (D y))=B (e i x) (e i y) := by
        change C (f i ((f i).symm (Z (e i x)))) (f i ((f i).symm (Z (e i y))))=B (e i x) (e i y)
        rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
        exact hZform _ _
      let T : ∀ j,L j ≃ₗ[K] L j := Function.update (fun j => LinearEquiv.refl K (L j)) i D
      have hcomm (j : I) (x : L j) : T j (a j x)=a j (T j x) := by
        by_cases hj : j=i
        · subst j; simpa only [T,Function.update_self] using hD x
        · simp only [T,Function.update_of_ne hj,LinearEquiv.refl_apply]
      have hforward : ∀ x y,c i (T i x) (T (τ i) y)=b i x y := by
        have hh (j : I) (hj : j=i) : ∀ (x : L i) (y : L j),
            C (f i (T i x)) (f j (T j y))=B (e i x) (e j y) := by
          subst j
          simpa only [T,Function.update_self] using hDf
        exact hh (τ i) hfixed
      exact ⟨T,hcomm,hforward,reverse_pair i T hforward⟩
    · have hp : Associated ((g i).map σ.toRingHom) (g (τ i)) := by rfl
      obtain ⟨cb,hcb,hcbform⟩ := actual_primary_cross_trace B S g i (τ i) hS hnB hm hi hf hs
        (hcop i) hp (e i) (e (τ i)) (heval i) (heval (τ i))
      obtain ⟨cc,hcc,hccform⟩ := actual_primary_cross_trace C R g i (τ i) hR hnC hm hi hfR hsR
        (hcop i) hp (f i) (f (τ i)) (hfval i) (hfval (τ i))
      let w : L (τ i) := cb/cc
      have hw : w≠0 := div_ne_zero hcb hcc
      let D : L (τ i) ≃ₗ[K] L (τ i) := scalarEquiv (K:=K) w hw
      let T : ∀ j,L j ≃ₗ[K] L j := Function.update (fun j => LinearEquiv.refl K (L j)) (τ i) D
      have hcomm (j : I) (x : L j) : T j (a j x)=a j (T j x) := by
        by_cases hj : j=τ i
        · subst j
          simp only [T,Function.update_self]
          change w*(AdjoinRoot.root (g (τ i))*x)=AdjoinRoot.root (g (τ i))*(w*x)
          ring
        · simp only [T,Function.update_of_ne hj,LinearEquiv.refl_apply]
      have hforward : ∀ x y,c i (T i x) (T (τ i) y)=b i x y := by
        intro x y
        simp only [c,b,T,Function.update_self,Function.update_of_ne (Ne.symm hfixed),LinearEquiv.refl_apply]
        change C (f i x) (f (τ i) (w*y))=B (e i x) (e (τ i) y)
        rw [hccform,hcbform]
        apply congrArg (Algebra.trace K (AdjoinRoot (g (τ i))))
        have hcw : cc*w=cb := mul_div_cancel₀ _ hcc
        calc
          cc*AdjoinRoot.mapRingEquiv σ (g i) (g (τ i)) hp x*(w*y)=
              (cc*w)*AdjoinRoot.mapRingEquiv σ (g i) (g (τ i)) hp x*y := by ring
          _ = _ := by rw [hcw]
      exact ⟨T,hcomm,hforward,reverse_pair i T hforward⟩
  exact assemble_paired_primary_isometry L σ τ hτ S R a B C E F hE hF b c hformB hformC hlocal

end Mathproof.Problem18HermitianSquarefreeIsometry20260930
end
end
end
end

-- Module 151/1686: Mathproof.Meta.Problem18UnitaryBoundaryDecision20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UnitaryBoundaryDecision20260930
open Matrix
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18HermitianSquarefreeIsometry20260930
open Mathproof.Problem18HermitianFixedPrimaryBoundary20260930
variable {K : Type} [Field K] [Fintype K] [StarRing K] {b c : ℕ}

/-- Invertible Gram matrices give literal full-column injectivity. -/
theorem gram_det_ne_zero_ker (A : Matrix (Fin c) (Fin b) K) (hA : (Aᴴ*A).det≠0) :
    LinearMap.ker A.toLin'=⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro x y hxy
  have hi : Function.Injective (fun v => (Aᴴ*A)*ᵥv) :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
  apply hi
  change (Aᴴ*A)*ᵥx=(Aᴴ*A)*ᵥy
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact congrArg (fun z => Aᴴ*ᵥz) hxy

theorem hermitian_standard_selfAdjoint (M : Matrix (Fin b) (Fin b) K) (hM : M.IsHermitian) :
    Mathproof.Meta.Problem18HermitianSpectral20260930.IsSelfAdjointFor
      (starRingAut : K ≃+* K) (standardHermitian b) M.toLin' := by
  intro x y

  have hh : star (M*ᵥx) ⬝ᵥ y=star x ⬝ᵥ (M*ᵥy) := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,hM.eq]
  exact (standardHermitian_apply _ _).trans (hh.trans (standardHermitian_apply _ _).symm)

variable {k : Type*} [Field k] [Fintype k] [Algebra k K]

/-- The complete regular-squarefree unitary matrix boundary is decided by characteristic
polynomial equality, with actual quadratic-field structure and no classification oracle. -/
theorem regular_unitary_equivalence_iff_charpoly
    (hcard : Nat.card K=Nat.card k^2) (hstar : ∀ x : K,star x=x^Nat.card k)
    (F G : Matrix (Fin c) (Fin b) K) (hF : UnitaryGood F) (hG : UnitaryGood G) :
    MatrixUnitaryEquivalent F G ↔ (Fᴴ*F).charpoly=(Gᴴ*G).charpoly := by
  constructor
  · rintro ⟨R,Q,hR,hQ,rfl⟩
    exact (unitary_gram_charpoly F R Q hR hQ).symm
  · intro hχ
    let H := standardHermitian (K:=K) b
    have hH : ∀ x y,H x y=(starRingAut : K ≃+* K) (H y x) := by
      intro x y
      exact ((standardHermitian_symm (K:=K) b).eq y x).symm
    have hσ : Function.Involutive (starRingAut : K ≃+* K) := fun x => star_star x
    have hne := quadratic_star_ne_one hcard hstar
    have hS := hermitian_standard_selfAdjoint (Gᴴ*G) (Matrix.isHermitian_conjTranspose_mul_self G)
    have hR := hermitian_standard_selfAdjoint (Fᴴ*F) (Matrix.isHermitian_conjTranspose_mul_self F)
    have hs : Squarefree (Gᴴ*G).toLin'.charpoly := by simpa only [Matrix.charpoly_toLin'] using hG.2
    have hc : (Gᴴ*G).toLin'.charpoly=(Fᴴ*F).toLin'.charpoly := by
      simpa only [Matrix.charpoly_toLin'] using hχ.symm
    have hfix : (Gᴴ*G).toLin'.charpoly.map (starRingAut : K ≃+* K).toRingHom=(Gᴴ*G).toLin'.charpoly := by
      rw [Matrix.charpoly_toLin']
      exact hermitian_charpoly_fixed (Gᴴ*G) (Matrix.isHermitian_conjTranspose_mul_self G)
    obtain ⟨T,hT,hform⟩ := squarefree_hermitian_operator_isometry
      (starRingAut : K ≃+* K) hσ hne H H hH hH
      (standardHermitian_separating b) (standardHermitian_separating b)
      (Gᴴ*G).toLin' (Fᴴ*F).toLin' hS hR hs hc hfix
    let Q : Matrix (Fin b) (Fin b) K := T.toLinearMap.toMatrix'
    have hQx (x : Fin b→K) : Q*ᵥx=T x := by
      change (Matrix.toLin' T.toLinearMap.toMatrix') x=T x
      rw [Matrix.toLin'_toMatrix']
      rfl
    have hQ : Problem18Assembly.IsUnitary Q := by
      have hh := (gram_eq_iff_pairing_eq Q (1:Matrix (Fin b) (Fin b) K)).mp (by
        intro x y
        simpa only [hQx,Matrix.one_mulVec] using hform x y)
      simpa [Problem18Assembly.IsUnitary] using hh
    have hcomm : Q*(Gᴴ*G)=(Fᴴ*F)*Q := by
      apply Matrix.toLin'.injective

      apply LinearMap.ext
      intro x
      change (Q*(Gᴴ*G))*ᵥx=((Fᴴ*F)*Q)*ᵥx
      calc
        (Q*(Gᴴ*G))*ᵥx=Q*ᵥ((Gᴴ*G)*ᵥx) := (Matrix.mulVec_mulVec _ _ _).symm
        _=T ((Gᴴ*G)*ᵥx) := hQx _
        _=(Fᴴ*F)*ᵥ(T x) := hT x
        _=((Fᴴ*F)*Q)*ᵥx := by rw [← hQx,Matrix.mulVec_mulVec]
    have hgram : Qᴴ*(Fᴴ*F)*Q=Gᴴ*G := by
      rw [Matrix.mul_assoc,← hcomm,← Matrix.mul_assoc,
        show Qᴴ*Q=1 from hQ,Matrix.one_mul]
    have hFQ : (F*Q)ᴴ*(F*Q)=Gᴴ*G := by
      simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hgram
    have hker : LinearMap.ker (F*Q).toLin'=LinearMap.ker G.toLin' := by
      rw [gram_det_ne_zero_ker (F*Q) (by rw [hFQ]; exact hG.1),gram_det_ne_zero_ker G hG.1]
    exact (unitary_boundary_recovery hcard hstar F G).mpr ⟨Q,hQ,hker,hgram⟩

/-- Source-only regularity promise is sufficient: an arbitrary target is accepted exactly
when its explicit recognizer passes and the two Gram characteristic polynomials agree. -/
theorem unitary_boundary_iff_checks
    (hcard : Nat.card K=Nat.card k^2) (hstar : ∀ x : K,star x=x^Nat.card k)
    (F G : Matrix (Fin c) (Fin b) K) (hF : UnitaryGood F) :
    MatrixUnitaryEquivalent F G ↔ UnitaryGood G ∧ (Fᴴ*F).charpoly=(Gᴴ*G).charpoly := by
  constructor
  · intro h
    have hG := (unitary_good_invariant F G h).mp hF
    exact ⟨hG,(regular_unitary_equivalence_iff_charpoly hcard hstar F G hF hG).mp h⟩
  · rintro ⟨hG,hχ⟩
    exact (regular_unitary_equivalence_iff_charpoly hcard hstar F G hF hG).mpr hχ

end Mathproof.Problem18UnitaryBoundaryDecision20260930
end
end

-- Module 152/1686: Mathproof.Meta.Problem18BoundaryBooleanChecks20260930
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BoundaryBooleanChecks20260930
open Matrix CompPoly Polynomial
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18CompPolyBoundaryRecognizer20260930
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18UnitaryBoundaryDecision20260930
variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K] {b c : ℕ}

def matrixCharacteristic (S : Matrix (Fin b) (Fin b) K) : CPolynomial K :=
  characteristic b (arrayOf S)

theorem matrixCharacteristic_correct (S : Matrix (Fin b) (Fin b) K) :
    (matrixCharacteristic S).toPoly=S.charpoly := by
  rw [matrixCharacteristic,characteristic_correct _ (arrayOf_size S)]
  exact congrArg Matrix.charpoly (Matrix.ofArray_ofFn S)

def regularCheck (S : Matrix (Fin b) (Fin b) K) : Bool :=
  regularSquarefreeCheck (matrixCharacteristic S)

theorem regularCheck_correct [PerfectField K] (S : Matrix (Fin b) (Fin b) K) :
    regularCheck S=true ↔ S.det≠0 ∧ Squarefree S.charpoly := by
  rw [regularCheck,regularSquarefreeCheck_correct,matrixCharacteristic_correct]
  constructor
  · rintro ⟨hs,hc⟩
    refine ⟨?_,hs⟩
    rw [Matrix.det_eq_sign_charpoly_coeff]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc
  · rintro ⟨hd,hs⟩
    refine ⟨hs,?_⟩
    intro hc
    apply hd
    rw [Matrix.det_eq_sign_charpoly_coeff,hc,mul_zero]

def orthogonalSourceCheck (A : Matrix (Fin c) (Fin b) K) : Bool :=
  regularCheck (A.transpose*A)

theorem orthogonalSourceCheck_correct [PerfectField K] (A : Matrix (Fin c) (Fin b) K) :
    orthogonalSourceCheck A=true ↔ OrthogonalGood A := regularCheck_correct _

section Unitary
variable [StarRing K]

def unitarySourceCheck (A : Matrix (Fin c) (Fin b) K) : Bool :=
  regularCheck (A.conjTranspose*A)

theorem unitarySourceCheck_correct [PerfectField K] (A : Matrix (Fin c) (Fin b) K) :
    unitarySourceCheck A=true ↔ UnitaryGood A := regularCheck_correct _

def unitaryQueryCheck (A B : Matrix (Fin c) (Fin b) K) : Bool :=
  unitarySourceCheck B &&
    (matrixCharacteristic (A.conjTranspose*A)==matrixCharacteristic (B.conjTranspose*B))

/-- A complete computable unitary boundary query: only actual Gram arithmetic,
materialized characteristic polynomial, derivative/xgcd, and coefficient equality. -/
theorem unitaryQueryCheck_correct {F : Type} [Field F] [Fintype F] [Fintype K]
    [Algebra F K] (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F)
    (A B : Matrix (Fin c) (Fin b) K) (hA : unitarySourceCheck A=true) :
    unitaryQueryCheck A B=true ↔ MatrixUnitaryEquivalent A B := by
  rw [unitaryQueryCheck,Bool.and_eq_true,unitarySourceCheck_correct,beq_iff_eq]
  have hp : matrixCharacteristic (A.conjTranspose*A)=matrixCharacteristic (B.conjTranspose*B) ↔
      (A.conjTranspose*A).charpoly=(B.conjTranspose*B).charpoly := by
    rw [← matrixCharacteristic_correct,← matrixCharacteristic_correct]
    exact CPolynomial.ringEquiv.injective.eq_iff.symm
  rw [hp]
  exact (unitary_boundary_iff_checks hcard hstar A B
    ((unitarySourceCheck_correct A).mp hA)).symm
end Unitary

end Mathproof.Problem18BoundaryBooleanChecks20260930
end

-- Module 153/1686: Mathproof.Meta.Problem18EtaleTraceCoefficient20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleTraceCoefficient20260930
noncomputable section
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [FiniteDimensional K E]

noncomputable def traceCoefficient (htr : (Algebra.traceForm K E).Nondegenerate)
    (B : LinearMap.BilinForm K E) : E :=
  ((Algebra.traceForm K E).toDual htr).symm (B 1)

theorem traceCoefficient_spec (htr : (Algebra.traceForm K E).Nondegenerate)
    (B : LinearMap.BilinForm K E) (x : E) :
    Algebra.trace K E (traceCoefficient htr B*x)=B 1 x :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B:=Algebra.traceForm K E) (B 1) x

theorem balanced_trace_representation (htr : (Algebra.traceForm K E).Nondegenerate)
    (B : LinearMap.BilinForm K E) (hbal : ∀ t x y,B (t*x) y=B x (t*y)) (x y : E) :
    B x y=Algebra.trace K E (traceCoefficient htr B*x*y) := by
  have h := hbal x 1 y
  rw [mul_one] at h
  rw [h,← traceCoefficient_spec htr B (x*y),mul_assoc]

theorem trace_coefficient_ext (htr : (Algebra.traceForm K E).Nondegenerate) (c d : E)
    (h : ∀ x,Algebra.trace K E (c*x)=Algebra.trace K E (d*x)) : c=d := by
  apply ((Algebra.traceForm K E).toDual htr).injective
  ext x
  exact h x

/-- Jev round47: trace duality, followed by actual injective multiplication and finite-dimensional inversion. -/
theorem balanced_trace_coefficient_units
    (htr : (Algebra.traceForm K E).Nondegenerate) (B : LinearMap.BilinForm K E)
    (hbal : ∀ t x y,B (t*x) y=B x (t*y)) (hn : B.Nondegenerate) :
    ∃! c : Eˣ,∀ x y,B x y=Algebra.trace K E ((c:E)*x*y) := by
  let c := traceCoefficient htr B
  have hi : Function.Injective (LinearMap.mulLeft K c) := by
    apply (injective_iff_map_eq_zero (LinearMap.mulLeft K c)).mpr
    intro x hx
    apply hn.1
    intro y
    rw [balanced_trace_representation htr B hbal]
    change Algebra.trace K E ((c*x)*y)=0
    change c*x=0 at hx
    rw [hx,zero_mul,map_zero]
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hi (1:E)
  change c*z=1 at hz
  let u : Eˣ := ⟨c,z,hz,by rw [mul_comm]; exact hz⟩
  refine ⟨u,?_,?_⟩
  · exact balanced_trace_representation htr B hbal
  · intro v hv
    apply Units.ext
    apply trace_coefficient_ext htr
    intro x
    simpa only [mul_one] using (hv x 1).symm.trans (balanced_trace_representation htr B hbal x 1)

/-- Generator self-adjointness gives actual balance over the whole quotient algebra. -/
theorem balanced_of_generator (B : LinearMap.BilinForm K E) (t : E)
    (ht : Algebra.adjoin K ({t}:Set E)=⊤) (hadj : ∀ x y,B (t*x) y=B x (t*y)) :
    ∀ z x y,B (z*x) y=B x (z*y) := by
  intro z
  have hz : z∈Algebra.adjoin K ({t}:Set E) := by rw [ht]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    have he : z=t := Set.mem_singleton_iff.mp hz
    subst z
    exact hadj
  | algebraMap r =>
    intro x y
    simp only [← Algebra.smul_def,map_smul,LinearMap.smul_apply]
  | add u v hu hv ihu ihv =>
    intro x y
    simp only [add_mul,map_add,LinearMap.add_apply,ihu,ihv]
  | mul u v hu hv ihu ihv =>
    intro x y
    rw [mul_assoc,ihu,ihv]
    congr 1
    ring
end
end Mathproof.Problem18EtaleTraceCoefficient20260930
end

-- Module 154/1686: Mathproof.Meta.Problem18DistinctDegreeSquare20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18DistinctDegreeSquare20260930
open Polynomial UniqueFactorizationMonoid
variable {K : Type*} [Field K] [Fintype K]

/-- All tests use only gcd and polynomial powering; no equal-degree factorization occurs. -/
def FrobeniusSquareTests (f a : K[X]) : Prop := by
  classical
  exact ∀ d : ℕ,1≤d → d≤f.natDegree →
    gcd f (X^(Nat.card K^d)-X) ∣ a^((Nat.card K^d)/2)-1

def PrimarySquares (f a : K[X]) : Prop :=
  ∀ p : K[X],Irreducible p → p ∣ f → IsSquare (aeval (AdjoinRoot.root p) a)

theorem aeval_root_zero_iff (p a : K[X]) :
    aeval (AdjoinRoot.root p) a=0 ↔ p ∣ a := by
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]

theorem adjoinRoot_card (p : K[X]) [Fact (Irreducible p)] :
    Nat.card (AdjoinRoot p)=Nat.card K^p.natDegree := by
  letI : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finite
  have hd : Module.finrank K (AdjoinRoot p)=p.natDegree := finrank_quotient_span_eq_natDegree
  let b := Module.finBasis K (AdjoinRoot p)
  letI : Finite (AdjoinRoot p) := Finite.of_injective b.equivFun b.equivFun.injective
  letI : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  rw [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot p),hd]

/-- If a primary factor divides a Frobenius polynomial, that Frobenius fixes its entire field. -/
theorem frobenius_divisor_fixed (p : K[X]) [Fact (Irreducible p)] (d : ℕ)
    (hp : p ∣ X^(Nat.card K^d)-X) (z : AdjoinRoot p) : z^(Nat.card K^d)=z := by
  let F := FiniteField.frobeniusAlgHom K (AdjoinRoot p)
  have hF (x : AdjoinRoot p) : (F^d) x=x^(Nat.card K^d) := by
    simp only [F,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,Nat.card_eq_fintype_card]
  have hr : (AdjoinRoot.root p)^(Nat.card K^d)=AdjoinRoot.root p := by
    have h := (aeval_root_zero_iff p (X^(Nat.card K^d)-X)).mpr hp
    simpa only [map_sub,map_pow,aeval_X,sub_eq_zero] using h
  have he : F^d=1 := by
    apply AdjoinRoot.algHom_ext
    rw [hF]
    exact hr
  rw [← hF,he]
  rfl

/-- A nonzero square satisfies the half-order test for every odd Frobenius fixing the field. -/
theorem square_pow_half_eq_one {E : Type*} [Field E] (Q : ℕ) (hQ : Q%2=1)
    (hfix : ∀ z : E,z^Q=z) (a : E) (ha : a≠0) (hs : IsSquare a) : a^(Q/2)=1 := by
  obtain ⟨z,rfl⟩ := hs
  have hz : z≠0 := by intro h; apply ha; rw [h,zero_mul]
  rw [← pow_two,← pow_mul,Nat.two_mul_odd_div_two hQ]
  apply mul_right_cancel₀ hz
  rw [one_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1≤Q)]
  exact hfix z

/-- Squarefree divisibility is exactly divisibility by every actual irreducible factor. -/
theorem squarefree_dvd_of_irreducible (g r : K[X]) (hg : Squarefree g) (hg0 : g≠0)
    (h : ∀ p : K[X],Irreducible p → p ∣ g → p ∣ r) : g ∣ r := by
  classical
  by_cases hr : r=0
  · simp [hr]
  apply (dvd_iff_normalizedFactors_le_normalizedFactors hg0 hr).mpr
  apply (Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hg0).mp hg)).mpr
  intro p hp
  have hi := irreducible_of_normalized_factor p hp
  exact (mem_normalizedFactors_iff' hr).mpr
    ⟨hi,normalize_normalized_factor p hp,h p hi (dvd_of_mem_normalizedFactors hp)⟩

/-- Exact primary square-class decision by bounded gcd/Frobenius tests. -/
theorem primarySquares_iff_frobeniusSquareTests
    (f a : K[X]) (hf : Squarefree f) (hf0 : f≠0) (hcop : IsCoprime f a)
    (hchar : ringChar K≠2) : PrimarySquares f a ↔ FrobeniusSquareTests f a := by
  classical
  have hqodd : Nat.card K%2=1 := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.odd_card_of_char_ne_two hchar
  have hqpow (d : ℕ) : (Nat.card K^d)%2=1 := by rw [Nat.pow_mod,hqodd]; simp
  have hnonzero (p : K[X]) (hi : Irreducible p) (hp : p ∣ f) :
      aeval (AdjoinRoot.root p) a≠0 := by
    intro hz
    exact hi.not_isUnit (hcop.isUnit_of_dvd' hp ((aeval_root_zero_iff p a).mp hz))
  constructor
  · intro hs d hd hdf
    let g := gcd f (X^(Nat.card K^d)-X)
    have hgf : g ∣ f := gcd_dvd_left _ _
    have hg0 : g≠0 := by intro h; exact hf0 (zero_dvd_iff.mp (h ▸ hgf))
    apply squarefree_dvd_of_irreducible g _ (hf.squarefree_of_dvd hgf) hg0
    intro p hi hpg
    letI : Fact (Irreducible p) := ⟨hi⟩
    have hpf : p ∣ f := hpg.trans hgf
    have hpF : p ∣ X^(Nat.card K^d)-X := hpg.trans (gcd_dvd_right _ _)
    apply (aeval_root_zero_iff p _).mp
    have hh := square_pow_half_eq_one (Nat.card K^d) (hqpow d)
      (frobenius_divisor_fixed p d hpF) (aeval (AdjoinRoot.root p) a)
      (hnonzero p hi hpf) (hs p hi hpf)
    simpa only [map_sub,map_pow,map_one,sub_eq_zero] using hh
  · intro ht p hi hpf
    letI : Fact (Irreducible p) := ⟨hi⟩
    letI : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let b := Module.finBasis K (AdjoinRoot p)
    letI : Finite (AdjoinRoot p) := Finite.of_injective b.equivFun b.equivFun.injective
    letI : Fintype (AdjoinRoot p) := Fintype.ofFinite _
    have hc : Fintype.card (AdjoinRoot p)=Nat.card K^p.natDegree := by
      simpa only [Nat.card_eq_fintype_card] using adjoinRoot_card p
    have hEchar : ringChar (AdjoinRoot p)≠2 := by
      intro he
      have heven := FiniteField.even_card_of_char_two he
      rw [hc] at heven
      have hodd := hqpow p.natDegree
      omega
    have hpF : p ∣ X^(Nat.card K^p.natDegree)-X := by
      apply (aeval_root_zero_iff p _).mp
      have he := FiniteField.pow_card (AdjoinRoot.root p)
      rw [hc] at he
      simpa only [map_sub,map_pow,aeval_X,sub_eq_zero] using he
    have htest := ht p.natDegree hi.natDegree_pos (natDegree_le_of_dvd hpf hf0)
    have hdiv : p ∣ a^((Nat.card K^p.natDegree)/2)-1 :=
      (dvd_gcd hpf hpF).trans htest
    apply (FiniteField.isSquare_iff hEchar (hnonzero p hi hpf)).mpr
    rw [hc]
    have he := (aeval_root_zero_iff p _).mpr hdiv
    simpa only [map_sub,map_pow,map_one,sub_eq_zero] using he

end Mathproof.Problem18DistinctDegreeSquare20260930
end
end

-- Module 155/1686: Mathproof.Meta.Problem18CyclicPrimaryVectors20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CyclicPrimaryVectors20260930
open Polynomial
open scoped BigOperators
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V]

def PolynomiallyCyclic (S : Module.End K V) (x : V) : Prop :=
  Function.Surjective (fun p : K[X] => (aeval S p) x)

/-- The simultaneous primary coordinates intertwine every polynomial, not merely the operator. -/
theorem primary_polynomial_action (S : Module.End K V) (g : ι → K[X])
    (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V)
    (hE : ∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x))
    (p : K[X]) (x : ∀ i,AdjoinRoot (g i)) :
    E (fun i => aeval (AdjoinRoot.root (g i)) p*x i)=(aeval S p) (E x) := by
  have hp (n : ℕ) : E (fun i => AdjoinRoot.root (g i)^n*x i)=(S^n) (E x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,← ih,← hE]
      congr 1
      funext i
      rw [pow_succ',mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add,add_mul,LinearMap.add_apply]
    change E ((fun i => aeval (AdjoinRoot.root (g i)) p*x i)+(fun i => aeval (AdjoinRoot.root (g i)) q*x i))=_
    rw [E.map_add,ihp,ihq]
  | monomial n a =>
    simp only [aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply]
    rw [← hp]
    rw [← E.map_smul]
    congr 1
    funext i
    exact smul_mul_assoc a (AdjoinRoot.root (g i)^n) (x i)

/-- CRT proves the exact cyclic-vector criterion for actual primary coordinates. -/
theorem polynomiallyCyclic_iff_primary_nonzero (S : Module.End K V) (g : ι → K[X])
    [∀ i,Fact (Irreducible (g i))]
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V)
    (hE : ∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x))
    (x : ∀ i,AdjoinRoot (g i)) :
    PolynomiallyCyclic S (E x) ↔ ∀ i,x i≠0 := by
  classical
  constructor
  · intro hx i hxi
    obtain ⟨p,hp⟩ := hx (E (Pi.single i 1))
    change (aeval S p) (E x)=E (Pi.single i 1) at hp
    rw [← primary_polynomial_action S g E hE] at hp
    have hi := congrFun (E.injective hp) i
    simpa [hxi] using hi
  · intro hx y
    let z := E.symm y
    have hc : Pairwise (fun i j => IsCoprime
        (Ideal.span ({g i} : Set K[X])) (Ideal.span ({g j} : Set K[X]))) := by
      intro i j hij
      exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij)
    obtain ⟨p,hp⟩ := Ideal.pi_quotient_surjective hc (fun i => z i/x i)
    refine ⟨p,?_⟩
    change (aeval S p) (E x)=y
    rw [← primary_polynomial_action S g E hE]
    have he : (fun i => aeval (AdjoinRoot.root (g i)) p*x i)=z := by
      funext i
      rw [AdjoinRoot.aeval_eq]
      change (AdjoinRoot.mk (g i) p)*x i=z i
      have hpi : AdjoinRoot.mk (g i) p=z i/x i := hp i
      rw [hpi,div_mul_cancel₀ _ (hx i)]
    rw [he,E.apply_symm_apply]

/-- The actual cyclic-vector set has the product of the nonzero primary-field sizes. -/
theorem cyclic_vector_card (S : Module.End K V) (g : ι → K[X])
    [∀ i,Fact (Irreducible (g i))]
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V)
    (hE : ∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x)) :
    Nat.card {x : V // PolynomiallyCyclic S x}=∏ i,(Nat.card K^(g i).natDegree-1) := by
  classical
  let e : {x : ∀ i,AdjoinRoot (g i) // ∀ i,x i≠0} ≃
      {x : V // PolynomiallyCyclic S x} :=
    E.toEquiv.subtypeEquiv (fun x => (polynomiallyCyclic_iff_primary_nonzero S g hcop E hE x).symm)
  rw [← Nat.card_congr e,Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i (z : AdjoinRoot (g i)) => z≠0)),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let b := (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).basis
  letI : Finite (AdjoinRoot (g i)) := Finite.of_injective b.equivFun b.equivFun.injective
  letI : Fintype (AdjoinRoot (g i)) := Fintype.ofFinite _
  have he : Nat.card {x : AdjoinRoot (g i) // x≠0}=Nat.card (AdjoinRoot (g i))-1 := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  rw [he,Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card]

end Mathproof.Problem18CyclicPrimaryVectors20260930
end
end

-- Module 156/1686: Mathproof.Meta.Problem18SquarefreeModelAlgebra20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeModelAlgebra20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped BigOperators
open Mathproof.Problem18CyclicPrimaryVectors20260930

/-- The actual commutant of the squarefree primary model consists of coordinate scalars. -/
theorem model_intertwiner_scalar {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (T : Module.End K (∀ i, AdjoinRoot (g i)))
    (hT : ∀ x, T (fun i => AdjoinRoot.root (g i)*x i) =
              fun i => AdjoinRoot.root (g i)*(T x i)) :
    ∀ x i, T x i = (T 1 i)*x i := by
  let S : Module.End K (∀ i,AdjoinRoot (g i)) :=
    { toFun := fun x i => AdjoinRoot.root (g i)*x i
      map_add' := by intro x y; funext i; exact mul_add _ _ _
      map_smul' := by
        intro a x; funext i
        change AdjoinRoot.root (g i)*(a • x i)=a • (AdjoinRoot.root (g i)*x i)
        exact mul_smul_comm _ _ _ }
  have hc : PolynomiallyCyclic S 1 :=
    (polynomiallyCyclic_iff_primary_nonzero S g hcop (LinearEquiv.refl K _) (fun _ => rfl) 1).mpr
      (fun _ => one_ne_zero)
  have hpow (n : ℕ) (x : ∀ i,AdjoinRoot (g i)) : T ((S^n) x)=(S^n) (T x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      change T (S ((S^n) x))=S ((S^n) (T x))
      rw [show T (S ((S^n) x))=S (T ((S^n) x)) from hT _,ih]
  have hp (p : K[X]) (x : ∀ i,AdjoinRoot (g i)) :
      T ((aeval S p) x)=(aeval S p) (T x) := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add,LinearMap.add_apply,ihp,ihq]
    | monomial n a =>
      simp only [aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,T.map_smul,hpow]
  intro x i
  obtain ⟨p,hpx⟩ := hc x
  have hact (y : ∀ i,AdjoinRoot (g i)) :=
    primary_polynomial_action S g (LinearEquiv.refl K _) (fun _ => rfl) p y
  have hx : aeval (AdjoinRoot.root (g i)) p=x i := by
    have hh := congrFun ((hact 1).trans hpx) i
    simpa using hh
  have hty := congrFun (hact (T 1)) i
  change aeval (AdjoinRoot.root (g i)) p*T 1 i=((aeval S p) (T 1)) i at hty
  calc T x i=((aeval S p) (T 1)) i := by rw [← hpx,hp]
       _ = T 1 i*x i := by rw [← hty,hx,mul_comm]

variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]

abbrev ModelCentralizer :=
  {T : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] (∀ i,AdjoinRoot (g i)) //
    ∀ x,T (fun i => AdjoinRoot.root (g i)*x i)=fun i => AdjoinRoot.root (g i)*T x i}

/-- The full invertible centralizer is the product of the actual primary unit groups. -/
noncomputable def modelCentralizerEquivUnits
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    ModelCentralizer g ≃ (∀ i,(AdjoinRoot (g i))ˣ) where
  toFun T i := Units.mk0 (T.val 1 i) (by
    obtain ⟨x,hx⟩ := T.val.surjective 1
    have hs := model_intertwiner_scalar g hcop T.val.toLinearMap T.property x i
    have hi : T.val x i=1 := congrFun hx i
    intro hz
    change T.val x i=T.val 1 i*x i at hs
    rw [hz,zero_mul,hi] at hs
    exact one_ne_zero hs)
  invFun z := ⟨LinearEquiv.piCongrRight (fun i =>
    Mathproof.Problem18PrimaryIntertwinerBoundary20260930.scalarEquiv (z i).val (z i).ne_zero),by
      intro x
      funext i
      change (z i).val*(AdjoinRoot.root (g i)*x i)=AdjoinRoot.root (g i)*((z i).val*x i)
      ring⟩
  left_inv T := by
    apply Subtype.ext
    ext x i
    exact (model_intertwiner_scalar g hcop T.val.toLinearMap T.property x i).symm
  right_inv z := by
    funext i
    apply Units.ext
    exact mul_one (z i).val

theorem model_centralizer_card
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    Nat.card (ModelCentralizer g)=∏ i,(Nat.card K^(g i).natDegree-1) := by
  classical
  letI (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite
  letI (i : ι) : Finite (AdjoinRoot (g i)) :=
    Finite.of_injective (Module.finBasis K (AdjoinRoot (g i))).equivFun
      (Module.finBasis K (AdjoinRoot (g i))).equivFun.injective
  rw [Nat.card_congr (modelCentralizerEquivUnits g hcop),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_units,Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card]
noncomputable def modelOperator : Module.End K (∀ i,AdjoinRoot (g i)) where
  toFun x i := AdjoinRoot.root (g i)*x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' a x := by
    funext i
    change AdjoinRoot.root (g i)*(a • x i)=a • (AdjoinRoot.root (g i)*x i)
    exact mul_smul_comm _ _ _

noncomputable local instance (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite

/-- The primary model's characteristic polynomial is the actual squarefree product.
The proof constructs the quotient multiplication operator first, so no block determinant
formula or characteristic-polynomial premise is assumed. -/
theorem modelOperator_charpoly (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    (modelOperator g).charpoly=∏ i,g i := by
  classical
  letI (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite
  let f := ∏ i,g i
  have hfm : f.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hm i)
  let pb := AdjoinRoot.powerBasis hfm.ne_zero
  letI : FiniteDimensional K (AdjoinRoot f) := pb.finite
  let S := LinearMap.mulLeft K (AdjoinRoot.root f)
  have hf : S.charpoly=f := by
    rw [← LinearMap.charpoly_toMatrix S pb.basis]
    change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly=f
    rw [charpoly_leftMulMatrix,AdjoinRoot.minpoly_powerBasis_gen_of_monic hfm]
  have hsq : Squarefree S.charpoly := by
    rw [hf]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact (hcop hij).isRelPrime
    · intro i _
      exact (Fact.out : Irreducible (g i)).squarefree
  obtain ⟨e,E,hE,hact⟩ :=
    Mathproof.Problem18PrimaryAssemblyBoundary20260930.exists_simultaneous_primary_coordinates
      S g hm (fun i => Fact.out) hf hsq
  have he : modelOperator g=E.symm.conj S := by
    apply LinearMap.ext
    intro x
    funext i
    have hh := congrArg E.symm (hact x)
    have hh' : E.symm (S (E x))=(fun i => AdjoinRoot.root (g i)*x i) := by
      simpa only [LinearEquiv.symm_apply_apply] using hh.symm
    exact (congrFun hh' i).symm
  rw [he,LinearEquiv.charpoly_conj]
  exact hf
end
end Mathproof.Problem18SquarefreeModelAlgebra20260930
end

-- Module 157/1686: Mathproof.Meta.Problem18SquarefreeQuotientAlgebra20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeQuotientAlgebra20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial
open scoped BigOperators
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]
noncomputable local instance (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite

/-- Each actual primary root is a root of the full squarefree product. -/
theorem product_aeval_root (i : ι) :
    Polynomial.aeval (AdjoinRoot.root (g i)) (∏ j,g j)=0 := by
  classical
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [AdjoinRoot.aeval_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (g i)))

/-- The actual polynomial quotient maps to its primary field factors by evaluation. -/
noncomputable def quotientEvaluation :
    AdjoinRoot (∏ i,g i) →ₐ[K] (∀ i,AdjoinRoot (g i)) :=
  AlgHom.pi fun i => AdjoinRoot.liftAlgHom (∏ i,g i)
    (Algebra.ofId K (AdjoinRoot (g i))) (AdjoinRoot.root (g i)) (by
      change Polynomial.aeval (AdjoinRoot.root (g i)) (∏ j,g j)=0
      exact product_aeval_root g i)

theorem quotientEvaluation_mk (p : K[X]) (i : ι) :
    quotientEvaluation g (AdjoinRoot.mk (∏ j,g j) p) i=AdjoinRoot.mk (g i) p := by
  change Polynomial.aeval (AdjoinRoot.root (g i)) p=AdjoinRoot.mk (g i) p
  rw [AdjoinRoot.aeval_eq]

/-- Surjectivity is proved by the actual Chinese remainder theorem. -/
theorem quotientEvaluation_surjective
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    Function.Surjective (quotientEvaluation g) := by
  intro x
  have hc : Pairwise (fun i j => IsCoprime
      (Ideal.span ({g i} : Set K[X])) (Ideal.span ({g j} : Set K[X]))) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij)
  obtain ⟨p,hp⟩ := Ideal.pi_quotient_surjective hc x
  refine ⟨AdjoinRoot.mk (∏ j,g j) p,?_⟩
  funext i
  rw [quotientEvaluation_mk]
  exact hp i

/-- A genuine algebra equivalence from the squarefree quotient to its primary fields. -/
noncomputable def quotientPrimaryEquiv (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    AdjoinRoot (∏ i,g i) ≃ₐ[K] (∀ i,AdjoinRoot (g i)) := by
  have hfm : (∏ i,g i).Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hm i)
  letI : FiniteDimensional K (AdjoinRoot (∏ i,g i)) := (AdjoinRoot.powerBasis hfm.ne_zero).finite
  have hd : Module.finrank K (AdjoinRoot (∏ i,g i))=
      Module.finrank K (∀ i,AdjoinRoot (g i)) := by
    have hr : Module.finrank K (AdjoinRoot (∏ i,g i))=(∏ i,g i).natDegree := finrank_quotient_span_eq_natDegree
    rw [hr,Module.finrank_pi_fintype]
    have hgi (i : ι) : Module.finrank K (AdjoinRoot (g i))=(g i).natDegree := finrank_quotient_span_eq_natDegree
    simp_rw [hgi]
    exact Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hm i)
  exact AlgEquiv.ofBijective (quotientEvaluation g)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (quotientEvaluation g).toLinearMap) hd).mpr
      (quotientEvaluation_surjective g hcop),quotientEvaluation_surjective g hcop⟩

/-- The equivalence sends the original quotient generator to the actual tuple of primary roots. -/
theorem quotientPrimaryEquiv_root (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    quotientPrimaryEquiv g hm hcop (AdjoinRoot.root (∏ i,g i))=
      fun i => AdjoinRoot.root (g i) := by
  funext i
  change quotientEvaluation g (AdjoinRoot.mk (∏ i,g i) Polynomial.X) i=AdjoinRoot.root (g i)
  rw [quotientEvaluation_mk]
  rfl
end
end Mathproof.Problem18SquarefreeQuotientAlgebra20260930
end

-- Module 158/1686: Mathproof.Meta.Problem18DependentProductDeterminant20260930
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
Adapted from registered source Vilin97_MazurTheorem/EllipticCurves/Mathlib/Basic.lean.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18DependentProductDeterminant20260930
noncomputable section
open Matrix
open scoped BigOperators

/-- Determinants factor for actual dependent block diagonal matrices. -/
theorem det_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ι → Type*}
    [(i : ι) → Fintype (η i)] [(i : ι) → DecidableEq (η i)] {R : Type*} [CommRing R]
    (M : (i : ι) → Matrix (η i) (η i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hbt : (blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro x y h
    obtain ⟨k, i⟩ := x
    obtain ⟨k', j⟩ := y
    exact blockDiagonal'_apply_ne _ _ _ h.ne'
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : {x : Σ i, η i // x.fst = k} ≃ η k :=
    { toFun := fun x ↦ x.2 ▸ x.1.2
      invFun := fun j ↦ ⟨⟨k, j⟩, rfl⟩
      left_inv := fun ⟨⟨k', j⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun j ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext j j'
  simp [e, Matrix.toSquareBlock_def]

/-- Determinants factor for actual coordinatewise endomorphisms of a dependent product. -/
theorem det_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → AddCommGroup (S i)] [(i : ι) → Module R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (f : (i : ι) → S i →ₗ[R] S i) :
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (S i)
  rw [← LinearMap.det_toMatrix (Pi.basis b)]
  have h : LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
        (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i))
      = Matrix.blockDiagonal' fun i ↦ LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases eq_or_ne i₁ j₁ with rfl | hne
    · simp [LinearMap.toMatrix_apply']
    · simp [LinearMap.toMatrix_apply', Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Pi.single_eq_of_ne hne]
  rw [h, det_blockDiagonal]
  simp [LinearMap.det_toMatrix]

/-- The actual algebra norm on a finite product is the product of the field/algebra norms. -/
theorem norm_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → CommRing (S i)] [(i : ι) → Algebra R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (g : (i : ι) → S i) :
    Algebra.norm R g = ∏ i, Algebra.norm R (g i) := by
  have h : Algebra.lmul R ((i : ι) → S i) g
      = LinearMap.pi fun i ↦ (Algebra.lmul R (S i) (g i)).comp (LinearMap.proj i) := by
    ext x j
    simp [Algebra.lmul]
  rw [Algebra.norm_apply, h, det_pi]
  simp_rw [← Algebra.norm_apply]

/-- Traces of coordinatewise endomorphisms sum over the actual primary factors. -/
theorem linearTrace_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → AddCommGroup (S i)] [(i : ι) → Module R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (f : (i : ι) → S i →ₗ[R] S i) :
    LinearMap.trace R _ (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)) =
      ∑ i, LinearMap.trace R (S i) (f i) := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (S i)
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basis b)]
  have h : LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
        (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i))
      = Matrix.blockDiagonal' fun i ↦ LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases eq_or_ne i₁ j₁ with rfl | hne
    · simp [LinearMap.toMatrix_apply']
    · simp [LinearMap.toMatrix_apply', Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Pi.single_eq_of_ne hne]
  rw [h,Matrix.trace_blockDiagonal']
  apply Finset.sum_congr rfl
  intro i _
  exact (LinearMap.trace_eq_matrix_trace R (b i) (f i)).symm

/-- The actual algebra trace of a finite product is the sum of the primary traces. -/
theorem trace_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → CommRing (S i)] [(i : ι) → Algebra R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (g : (i : ι) → S i) :
    Algebra.trace R (∀ i,S i) g = ∑ i, Algebra.trace R (S i) (g i) := by
  have h : Algebra.lmul R ((i : ι) → S i) g
      = LinearMap.pi fun i ↦ (Algebra.lmul R (S i) (g i)).comp (LinearMap.proj i) := by
    apply LinearMap.ext
    intro x
    funext i
    rfl
  rw [Algebra.trace_apply,h,linearTrace_pi]
  simp_rw [← Algebra.trace_apply]

/-- No field assumption on the product: its actual trace pairing is nonsingular. -/
theorem traceForm_pi_nondegenerate {K ι : Type*} [Field K] [Fintype ι] (E : ι → Type*)
    [∀ i,Field (E i)] [∀ i,Algebra K (E i)] [∀ i,FiniteDimensional K (E i)]
    [∀ i,Algebra.IsSeparable K (E i)] :
    (Algebra.traceForm K (∀ i,E i)).Nondegenerate := by
  classical
  have hsingle (x : ∀ i,E i) (i : ι) (y : E i) :
      Algebra.traceForm K (∀ i,E i) x (Pi.single i y)=Algebra.traceForm K (E i) (x i) y := by
    rw [Algebra.traceForm_apply,trace_pi,Finset.sum_eq_single i,Algebra.traceForm_apply]
    · simp only [Pi.mul_apply,Pi.single_eq_same]
    · intro j hj hji
      simp only [Pi.mul_apply,Pi.single_eq_of_ne hji,mul_zero,map_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hl : (Algebra.traceForm K (∀ i,E i)).SeparatingLeft := by
    intro x hx
    funext i
    apply (traceForm_nondegenerate K (E i)).1
    intro y
    rw [← hsingle]
    exact hx _
  refine ⟨hl,?_⟩
  intro y hy
  apply hl
  intro x
  simpa only [Algebra.traceForm_apply,mul_comm] using hy x
end
end Mathproof.Problem18DependentProductDeterminant20260930
end

-- Module 159/1686: Mathproof.Meta.Problem18SquarefreeHermitianModel20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeHermitianModel20260930
noncomputable section
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeQuotientAlgebra20260930
open Mathproof.Problem18DependentProductDeterminant20260930
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18HermitianFixedPrimaryBoundary20260930
set_option backward.isDefEq.respectTransparency false

/-- The actual trace pairing of a squarefree polynomial quotient is nonsingular. -/
theorem squarefree_quotient_trace_nondegenerate {K : Type*} [Field K] [Fintype K]
    (f : K[X]) (hm : f.Monic) (hs : Squarefree f) :
    (Algebra.traceForm K (AdjoinRoot f)).Nondegenerate := by
  classical
  let g : FactorIndex f → K[X] := fun i => i.val
  letI (i : FactorIndex f) : Fact (Irreducible (g i)) := ⟨factor_irreducible f i⟩
  letI (i : FactorIndex f) : FiniteDimensional K (AdjoinRoot (g i)) :=
    (AdjoinRoot.powerBasis (factor_irreducible f i).ne_zero).finite
  have hcop : Pairwise (fun i j : FactorIndex f => IsCoprime (g i) (g j)) := by
    intro i j hij
    apply (factor_irreducible f i).coprime_iff_not_dvd.mpr
    intro hd
    have ha := ((factor_irreducible f i).dvd_irreducible_iff_associated (factor_irreducible f j)).mp hd
    exact hij (Subtype.ext (Polynomial.eq_of_monic_of_associated (factor_monic f i) (factor_monic f j) ha))
  have hf : f=∏ i,g i := factor_product f hm hs
  rw [hf]
  let e := quotientPrimaryEquiv g (factor_monic f) hcop
  have hnd := traceForm_pi_nondegenerate (K := K) (fun i => AdjoinRoot (g i))
  have hl : (Algebra.traceForm K (AdjoinRoot (∏ i,g i))).SeparatingLeft := by
    intro x hx
    apply e.injective
    rw [map_zero]
    apply hnd.1
    intro z
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [Algebra.traceForm_apply,← map_mul,Algebra.trace_eq_of_algEquiv]
    exact hx y
  refine ⟨hl,?_⟩
  intro y hy
  apply hl
  intro x
  simpa only [Algebra.traceForm_apply,mul_comm] using hy x

section TraceForm
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E]

noncomputable def quotientConjugation (σ : K ≃+* K) (φ : E ≃+* E)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a)) : E →ₛₗ[σ.toRingHom] E where
  toFun := φ
  map_add' := φ.map_add
  map_smul' a x := by
    change φ (a • x)=(σ a) • φ x
    simp only [Algebra.smul_def,φ.map_mul,hc]

noncomputable def quotientHermitianForm (σ : K ≃+* K) (φ : E ≃+* E)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a)) :
    E →ₛₗ[σ.toRingHom] E →ₗ[K] K :=
  LinearMap.comp (Algebra.traceForm K E) (quotientConjugation σ φ hc)

@[simp] theorem quotientHermitianForm_apply (σ : K ≃+* K) (φ : E ≃+* E)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a)) (x y : E) :
    quotientHermitianForm σ φ hc x y=Algebra.trace K E (φ x*y) := rfl

end TraceForm

end
end Mathproof.Problem18SquarefreeHermitianModel20260930
end

-- Module 160/1686: Mathproof.Meta.Problem18EtaleHermitianCoefficient20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleHermitianCoefficient20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Mathproof.Problem18EtaleTraceCoefficient20260930
open Mathproof.Problem18SquarefreeHermitianModel20260930
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [FiniteDimensional K E]
variable (σ : K ≃+* K) (φ : E ≃+* E) (hσ : Function.Involutive σ)
  (hφ : Function.Involutive φ)
  (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a))

/-- Untwisting the first variable turns the actual Hermitian form into a bilinear form. -/
noncomputable def untwist (B : E →ₛₗ[σ.toRingHom] E →ₗ[K] K) :
    LinearMap.BilinForm K E where
  toFun x := B (φ x)
  map_add' x y := by rw [φ.map_add,B.map_add]
  map_smul' a x := by
    have hax : φ (a • x)=σ a • φ x := by
      simp only [Algebra.smul_def,φ.map_mul,hc]
    rw [hax,B.map_smulₛₗ]
    change σ (σ a) • B (φ x)=a • B (φ x)
    rw [hσ]

@[simp] theorem untwist_apply (B : E →ₛₗ[σ.toRingHom] E →ₗ[K] K) (x y : E) :
    untwist σ φ hσ hc B x y=B (φ x) y := rfl

include hφ in
/-- Actual twisted balance yields balance over the entire algebra after untwisting. -/
theorem untwist_balanced (B : E →ₛₗ[σ.toRingHom] E →ₗ[K] K)
    (hb : ∀ t x y,B (t*x) y=B x (φ t*y)) :
    ∀ t x y,untwist σ φ hσ hc B (t*x) y=untwist σ φ hσ hc B x (t*y) := by
  intro t x y
  simp only [untwist_apply,φ.map_mul,hb]
  rw [hφ t]

include hσ hφ hc in
/-- Every actual nonsingular balanced Hermitian form has a unique fixed unit trace coefficient. -/
theorem balanced_hermitian_coefficient_units
    (htr : (Algebra.traceForm K E).Nondegenerate)
    (B : E →ₛₗ[σ.toRingHom] E →ₗ[K] K)
    (hb : ∀ t x y,B (t*x) y=B x (φ t*y))
    (hs : B.IsSymm) (hn : B.SeparatingLeft) :
    ∃! c : Eˣ,φ (c:E)=(c:E) ∧ ∀ x y,B x y=Algebra.trace K E ((c:E)*φ x*y) := by
  let C := untwist σ φ hσ hc B
  have hleft : C.SeparatingLeft := by
    intro x hx
    have hz : φ x=0 := hn _ hx
    exact φ.injective (hz.trans φ.map_zero.symm)
  have hbal := untwist_balanced σ φ hσ hφ hc B hb
  have hsym (x y : E) : C x y=C y x := by
    calc C x y=C 1 (x*y) := by simpa only [mul_one] using hbal x 1 y
         _ = C y x := by simpa only [mul_one,mul_comm] using (hbal y 1 x).symm
  have hnd : C.Nondegenerate := ⟨hleft,by
    intro y hy
    apply hleft
    intro x
    rw [hsym]
    exact hy x⟩
  obtain ⟨c,hcval,hunique⟩ := balanced_trace_coefficient_units htr C hbal hnd
  have hval (x y : E) : B x y=Algebra.trace K E ((c:E)*φ x*y) := by
    have h := hcval (φ x) y
    simpa only [C,untwist_apply,hφ x] using h
  have he : (algebraMap K E).comp σ.toRingHom=φ.toRingHom.comp (algebraMap K E) := by
    ext a
    exact (hc a).symm
  have htrace (x : E) : σ (Algebra.trace K E x)=Algebra.trace K E (φ x) := by
    have h := congrArg σ (Algebra.trace_eq_of_equiv_equiv σ φ he x)
    simpa only [RingEquiv.apply_symm_apply] using h
  have hfix : φ (c:E)=(c:E) := by
    apply trace_coefficient_ext htr
    intro y
    calc Algebra.trace K E (φ (c:E)*y)=σ (Algebra.trace K E ((c:E)*φ y)) := by
           rw [htrace,φ.map_mul,hφ]
         _ = σ (B y 1) := by rw [hval,mul_one]
         _ = B 1 y := hs.eq y 1
         _ = Algebra.trace K E ((c:E)*y) := by rw [hval,map_one,mul_one]
  refine ⟨c,⟨hfix,hval⟩,?_⟩
  intro d hd
  apply hunique d
  intro x y
  simpa only [C,untwist_apply,hφ x] using hd.2 (φ x) y
/-- The actual Hermitian trace form for a unit coefficient in the finite etale algebra. -/
noncomputable def unitTraceForm (c : Eˣ) : E →ₛₗ[σ.toRingHom] E →ₗ[K] K :=
  LinearMap.comp (Algebra.traceForm K E)
    ((LinearMap.mulLeft K (c:E)).comp (quotientConjugation σ φ hc))

@[simp] theorem unitTraceForm_apply (c : Eˣ) (x y : E) :
    unitTraceForm σ φ hc c x y=Algebra.trace K E ((c:E)*φ x*y) := rfl

include hφ in
/-- Fixed unit coefficients give actual Hermitian symmetry. -/
theorem unitTraceForm_symmetric (c : Eˣ) (hfix : φ (c:E)=(c:E)) :
    (unitTraceForm σ φ hc c).IsSymm := by
  have he : (algebraMap K E).comp σ.toRingHom=φ.toRingHom.comp (algebraMap K E) := by
    ext a
    exact (hc a).symm
  have htrace (x : E) : σ (Algebra.trace K E x)=Algebra.trace K E (φ x) := by
    have h := congrArg σ (Algebra.trace_eq_of_equiv_equiv σ φ he x)
    simpa only [RingEquiv.apply_symm_apply] using h
  constructor
  intro x y
  change σ (Algebra.trace K E ((c:E)*φ x*y))=Algebra.trace K E ((c:E)*φ y*x)
  rw [htrace,φ.map_mul,φ.map_mul,hfix,hφ]
  congr 1
  ring

theorem unitTraceForm_separating (htr : (Algebra.traceForm K E).Nondegenerate) (c : Eˣ) :
    (unitTraceForm σ φ hc c).SeparatingLeft := by
  intro x hx
  have hz : (c:E)*φ x=0 := htr.1 _ hx
  have hz' := congrArg (fun z : E => (↑c⁻¹:E)*z) hz
  have hφx : φ x=0 := by simpa only [← mul_assoc,Units.inv_mul,mul_zero,one_mul] using hz'
  exact φ.injective (hφx.trans φ.map_zero.symm)

theorem unitTraceForm_injective (htr : (Algebra.traceForm K E).Nondegenerate) :
    Function.Injective (unitTraceForm σ φ hc) := by
  intro c d h
  apply Units.ext
  apply trace_coefficient_ext htr
  intro y
  have hh := congrArg (fun C : E →ₛₗ[σ.toRingHom] E →ₗ[K] K => C 1 y) h
  simpa only [unitTraceForm_apply,map_one,mul_one] using hh

theorem unitTraceForm_selfAdjoint (c : Eˣ) (t : E) (ht : φ t=t) (x y : E) :
    unitTraceForm σ φ hc c (t*x) y=unitTraceForm σ φ hc c x (t*y) := by
  simp only [unitTraceForm_apply,φ.map_mul,ht]
  congr 1
  ring
end
end Mathproof.Problem18EtaleHermitianCoefficient20260930
end

-- Module 161/1686: Mathproof.Meta.Problem18EtaleCyclicFrames20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleCyclicFrames20260930
noncomputable section
variable {K E V : Type*} [Field K] [CommRing E] [Algebra K E]
  [AddCommGroup V] [Module K V]

/-- Commutation with an actual algebra generator forces scalar multiplication. -/
theorem generator_commutant_scalar (t : E) (ht : Algebra.adjoin K ({t}:Set E)=⊤)
    (T : Module.End K E) (hT : ∀ x,T (t*x)=t*T x) (x : E) : T x=T 1*x := by
  have hm (z : E) : ∀ y,T (z*y)=z*T y := by
    have hz : z∈Algebra.adjoin K ({t}:Set E) := by rw [ht]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem z hz => simpa only [Set.mem_singleton_iff.mp hz] using hT
    | algebraMap r => intro y; simp only [← Algebra.smul_def,map_smul]
    | add a b ha hb iha ihb => intro y; simp only [add_mul,map_add,iha,ihb]
    | mul a b ha hb iha ihb => intro y; rw [mul_assoc,iha,ihb,mul_assoc]
  simpa only [mul_one,mul_comm] using hm x 1

abbrev Frames (t : E) (S : Module.End K V) :=
  {e : E ≃ₗ[K] V // ∀ x,e (t*x)=S (e x)}

/-- A cyclic frame is determined by the image of the actual unit generator. -/
theorem frame_eval_one_injective (t : E) (ht : Algebra.adjoin K ({t}:Set E)=⊤)
    (S : Module.End K V) : Function.Injective (fun e : Frames t S => e.val 1) := by
  intro e f he
  change e.val 1=f.val 1 at he
  let T := (f.val.trans e.val.symm).toLinearMap
  have hT : ∀ x,T (t*x)=t*T x := by
    intro x
    apply e.val.injective
    change e.val (e.val.symm (f.val (t*x)))=e.val (t*e.val.symm (f.val x))
    rw [e.val.apply_symm_apply,f.property,e.property,e.val.apply_symm_apply]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have h := generator_commutant_scalar t ht T hT x
  have ht1 : T 1=1 := by
    change e.val.symm (f.val 1)=1
    rw [← he,e.val.symm_apply_apply]
  rw [ht1,one_mul] at h
  have hh := congrArg e.val h
  change e.val (e.val.symm (f.val x))=e.val x at hh
  rw [e.val.apply_symm_apply] at hh
  exact hh.symm

/-- A sufficient finite bound for the actual frame fiber, with no chosen cyclic vector premise. -/
theorem frames_card_le [Finite V] (t : E) (ht : Algebra.adjoin K ({t}:Set E)=⊤)
    (S : Module.End K V) : Nat.card (Frames t S)≤Nat.card V :=
  Nat.card_le_card_of_injective (fun e : Frames t S => e.val 1)
    (frame_eval_one_injective t ht S)
end
end Mathproof.Problem18EtaleCyclicFrames20260930
end

-- Module 162/1686: Mathproof.Meta.Problem18EtaleHermitianOperatorLower20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleHermitianOperatorLower20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Mathproof.Problem18EtaleHermitianCoefficient20260930
open Mathproof.Problem18EtaleCyclicFrames20260930
open Mathproof.Problem18PrimaryOperatorOrbit20260930
variable {F K E V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [CommRing E] [Algebra K E] [FiniteDimensional K E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (φ : E ≃+* E)
  (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (star a))

abbrev FixedUnits := {c : Eˣ // φ (c:E)=(c:E)}
abbrev TraceIsometries (B : V →ₗ⋆[K] V →ₗ[K] K) (c : FixedUnits φ) :=
  {e : E ≃ₗ[K] V // ∀ x y,B (e x) (e y)=unitTraceForm starRingAut φ hc c.val x y}
abbrev Operators (t : E) (B : V →ₗ⋆[K] V →ₗ[K] K) :=
  {S : Module.End K V // S.charpoly=(LinearMap.mulLeft K t).charpoly ∧
    ∀ x y,B (S x) y=B x (S y)}

noncomputable def traceOperator (t : E) (ht : φ t=t)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (c : FixedUnits φ) (e : TraceIsometries φ hc B c) :
    Operators t B :=
  ⟨e.val.conj (LinearMap.mulLeft K t),by
    constructor
    · exact LinearEquiv.charpoly_conj _ _
    · intro x y
      obtain ⟨x,rfl⟩ := e.val.surjective x
      obtain ⟨y,rfl⟩ := e.val.surjective y
      simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
      rw [e.property,e.property]
      exact unitTraceForm_selfAdjoint starRingAut φ hc c.val t ht x y⟩

noncomputable def traceFrame (t : E) (ht : φ t=t)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (c : FixedUnits φ) (e : TraceIsometries φ hc B c) :
    Frames t (traceOperator φ hc t ht B c e).val :=
  ⟨e.val,by intro x; simp [traceOperator]⟩

/-- Actual coefficient/isometry incidences inject into actual operator/cyclic-frame incidences. -/
noncomputable def incidenceMap (t : E) (ht : φ t=t) (B : V →ₗ⋆[K] V →ₗ[K] K) :
    (Σ c : FixedUnits φ,TraceIsometries φ hc B c) →
      (Σ S : Operators t B,Frames t S.val) := fun ce =>
  ⟨traceOperator φ hc t ht B ce.1 ce.2,traceFrame φ hc t ht B ce.1 ce.2⟩

theorem incidenceMap_injective (htr : (Algebra.traceForm K E).Nondegenerate)
    (t : E) (ht : φ t=t) (B : V →ₗ⋆[K] V →ₗ[K] K) :
    Function.Injective (incidenceMap φ hc t ht B) := by
  intro a b hab
  have he : a.2.val=b.2.val := congrArg (fun z : Σ S : Operators t B,Frames t S.val => z.2.val) hab
  have hform : unitTraceForm starRingAut φ hc a.1.val=unitTraceForm starRingAut φ hc b.1.val := by
    ext x y
    rw [← a.2.property,← b.2.property,he]
  have hu := unitTraceForm_injective starRingAut φ hc htr hform
  have hc' : a.1=b.1 := Subtype.ext hu
  apply Sigma.ext hc'
  exact (Subtype.heq_iff_coe_eq (by intro e; simp only [hc'])).mpr he

noncomputable def traceIsometriesEquiv (B : V →ₗ⋆[K] V →ₗ[K] K)
    (c : FixedUnits φ) (e : TraceIsometries φ hc B c) :
    TraceIsometries φ hc B c ≃ isometrySubgroup (fun x y => B x y) where
  toFun f := ⟨e.val.symm.trans f.val,by
    intro x y
    change B (f.val (e.val.symm x)) (f.val (e.val.symm y))=B x y
    rw [f.property]
    simpa only [LinearEquiv.apply_symm_apply] using
      (e.property (e.val.symm x) (e.val.symm y)).symm⟩
  invFun Q := ⟨e.val.trans Q.val,by
    intro x y
    exact (Q.property (e.val x) (e.val y)).trans (e.property x y)⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg f.val (e.val.symm_apply_apply x)
  right_inv Q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg Q.val (e.val.apply_symm_apply x)

include hc in
/-- Sufficient actual operator mass from fixed units: every isometry fiber is counted,
and each operator has at most |V| cyclic frames. -/
theorem operator_card_lower
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (hφ : Function.Involutive φ) (htr : (Algebra.traceForm K E).Nondegenerate)
    (t : E) (ht : φ t=t) (hgen : Algebra.adjoin K ({t}:Set E)=⊤)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (hd : Module.finrank K E=Module.finrank K V) :
    Nat.card (FixedUnits φ)*Nat.card (isometrySubgroup (fun x y => B x y)) ≤
      Nat.card (Operators t B)*Nat.card V := by
  letI : Finite E := Finite.of_injective (Module.finBasis K E).equivFun
    (Module.finBasis K E).equivFun.injective
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective
    (fun S : Module.End K V => (S : V→V)) DFunLike.coe_injective
  letI : Finite (E ≃ₗ[K] V) := Finite.of_injective
    (fun e : E ≃ₗ[K] V => (e : E→V)) DFunLike.coe_injective
  letI : Fintype (FixedUnits φ) := Fintype.ofFinite _
  letI : Fintype (Operators t B) := Fintype.ofFinite _
  have hf (c : FixedUnits φ) : Nat.card (TraceIsometries φ hc B c)=
      Nat.card (isometrySubgroup (fun x y => B x y)) := by
    obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
      hcard hstar (unitTraceForm starRingAut φ hc c.val) B
      (unitTraceForm_symmetric starRingAut φ hφ hc c.val c.property) hB
      (unitTraceForm_separating starRingAut φ hc htr c.val) hnB hd
    exact Nat.card_congr (traceIsometriesEquiv φ hc B c ⟨e,he⟩)
  have hi := Nat.card_le_card_of_injective (incidenceMap φ hc t ht B)
    (incidenceMap_injective φ hc htr t ht B)
  rw [Nat.card_sigma,Nat.card_sigma] at hi
  simp_rw [hf] at hi
  have hj : (∑ S : Operators t B,Nat.card (Frames t S.val))≤
      Nat.card (Operators t B)*Nat.card V := by
    calc _ ≤ ∑ _S : Operators t B,Nat.card V :=
           Finset.sum_le_sum (fun S _ => frames_card_le t hgen S.val)
         _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
  apply le_trans _ hj
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card] using hi
end
end Mathproof.Problem18EtaleHermitianOperatorLower20260930
end

