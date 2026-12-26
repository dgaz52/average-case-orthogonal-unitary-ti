/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0164
public import TI.M0222

import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs

@[expose] public section
set_option linter.all false

-- Module 213/1686: Mathproof.Meta.Problem18OrthogonalGramDensity20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18OrthogonalGramDensity20260930
open Matrix Polynomial
open Mathproof.Problem18GramEmbeddingCard20260930
open Mathproof.Problem18BoundaryOperatorDensity20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FinalFactor20260930
open Mathproof.Problem18DimensionOneBoundary20260930
variable {K : Type} [Field K] [Fintype K] {n m : ℕ}

local instance {a b : ℕ} : Finite ((Fin a→K) →ₗ[K] (Fin b→K)) :=
  Finite.of_injective (fun S : (Fin a→K) →ₗ[K] (Fin b→K) => (S : (Fin a→K) → (Fin b→K))) DFunLike.coe_injective

@[simp] theorem operatorForm_standard_matrix (S : Module.End K (Fin n→K)) :
    (operatorForm (standardForm (K:=K) n) S).toMatrix'=S.toMatrix'.transpose := by
  dsimp only [operatorForm]
  rw [LinearMap.BilinForm.toMatrix'_comp]
  simp [standardForm]

theorem det_ne_zero_of_constant (S : Module.End K (Fin n→K)) (hS : S.charpoly.coeff 0≠0) :
    S.det≠0 := by
  rw [LinearMap.det_eq_sign_charpoly_coeff]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hS

theorem operatorForm_standard_regular (S : Module.End K (Fin n→K))
    (hS : S.charpoly.coeff 0≠0) : (operatorForm (standardForm (K:=K) n) S).Nondegenerate :=
  operatorForm_nondegenerate _ (standardForm_nondegenerate n) S
    ((Module.End.isUnit_iff S).mp ((LinearMap.isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr (det_ne_zero_of_constant S hS))))

/-- Exact passage from actual regular operator families to actual rectangular input counts. -/
theorem selected_operator_gram_count {ι : Type*} [Fintype ι]
    (S : ι → Module.End K (Fin n→K)) (hinj : Function.Injective S)
    (hself : ∀ i,(standardForm (K:=K) n).IsSelfAdjoint (S i))
    (hs : ∀ i,Squarefree (S i).charpoly) (hz : ∀ i,(S i).charpoly.coeff 0≠0)
    (e : ∀ i,(Fin n→K) ≃ₗ[K] (Fin n→K))
    (he : ∀ i x y,standardForm n (e i x) (e i y)=operatorForm (standardForm (K:=K) n) (S i) x y) :
    Nat.card ι*Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
      Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}*
        Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by
  classical
  let P (j : (Fin n→K) →ₗ[K] (Fin (n+m)→K)) := OrthogonalGood j.toMatrix'
  have hc := standard_gram_family_count_lower (K:=K) (n:=n) (m:=m)
    (fun i => operatorForm (standardForm (K:=K) n) (S i))
    (fun i => operatorForm_standard_regular (S i) (hz i))
    (by intro i j h; exact hinj (operatorForm_injective (standardForm (K:=K) n) (standardForm_nondegenerate n) h))
    e he P
  have hh : Nat.card ι*Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
      Nat.card {j : (Fin n→K) →ₗ[K] (Fin (n+m)→K) // P j}*
        Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by
    apply hc
    intro i j hj
    have hf : (standardForm (n+m)).comp j j=operatorForm (standardForm (K:=K) n) (S i) := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact hj x y
    have hg : j.toMatrix'.transpose*j.toMatrix'=(S i).toMatrix'.transpose := by
      have h := congrArg LinearMap.BilinForm.toMatrix' hf
      rw [operatorForm_standard_matrix] at h
      simpa only [LinearMap.BilinForm.toMatrix'_comp,standardForm,LinearMap.BilinForm.toMatrix'_toBilin',
        Matrix.mul_one,operatorForm_standard_matrix] using h
    change OrthogonalGood j.toMatrix'
    constructor
    · rw [hg,Matrix.det_transpose,LinearMap.det_toMatrix']
      exact det_ne_zero_of_constant (S i) (hz i)
    · rw [hg,Matrix.charpoly_transpose,← Matrix.charpoly_toLin',Matrix.toLin'_toMatrix']
      exact hs i
  have E : {j : (Fin n→K) →ₗ[K] (Fin (n+m)→K) // P j} ≃
      {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F} :=
    { toFun := fun j => ⟨j.val.toMatrix',j.property⟩
      invFun := fun F => ⟨F.val.toLin',by simpa only [P,LinearMap.toMatrix'_toLin'] using F.property⟩
      left_inv := by intro j; apply Subtype.ext; exact Matrix.toLin'_toMatrix' j.val
      right_inv := by intro F; apply Subtype.ext; exact LinearMap.toMatrix'_toLin' F.val }
  rwa [Nat.card_congr E] at hh

/-- Prescribing constant coefficient (-1)^n gives determinant one, so every selected Gram
form is actually representable in the standard odd orthogonal space. -/
theorem odd_fixed_gram_count (hodd : ringChar K≠2) :
    Nat.card (FixedGoodOperators (standardForm (K:=K) n) ((-1:K)^n))*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
      Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}*
        Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by
  classical
  let I := FixedGoodOperators (standardForm (K:=K) n) ((-1:K)^n)
  letI : Fintype I := Fintype.ofFinite I
  have hz (i : I) : i.val.charpoly.coeff 0≠0 := by rw [i.property.2.2]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hex (i : I) : ∃ e : (Fin n→K) ≃ₗ[K] (Fin n→K),∀ x y,
      standardForm n (e x) (e y)=operatorForm (standardForm (K:=K) n) i.val x y := by
    apply odd_standard_representation hodd _
      (operatorForm_symmetric _ (standardForm_symm n) _ i.property.1)
      (operatorForm_standard_regular i.val (hz i))
    have hd : i.val.det=1 := by
      rw [LinearMap.det_eq_sign_charpoly_coeff,i.property.2.2]
      simp only [Module.finrank_pi,Fintype.card_fin,Module.finrank_self,mul_one]
      rw [← mul_pow]
      simp
    rw [LinearMap.BilinForm.toMatrix_basisFun,operatorForm_standard_matrix,Matrix.det_transpose,
      LinearMap.det_toMatrix',hd]
    exact ⟨1,by simp⟩
  choose e he using hex
  exact selected_operator_gram_count (fun i : I => i.val) Subtype.val_injective
    (fun i => i.property.1) (fun i => i.property.2.1) hz e he

/-- Every selected characteristic-two squarefree Gram form is actually nonalternating,
so the same literal standard-complement orbit supplies genuine input mass. -/
theorem charTwo_good_gram_count [CharP K 2] (hn : 0<n) :
    Nat.card (GoodOperators (standardForm (K:=K) n))*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
      Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}*
        Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by
  classical
  let I := GoodOperators (standardForm (K:=K) n)
  letI : Fintype I := Fintype.ofFinite I
  have hex (i : I) : ∃ e : (Fin n→K) ≃ₗ[K] (Fin n→K),∀ x y,
      standardForm n (e x) (e y)=operatorForm (standardForm (K:=K) n) i.val x y :=
    charTwo_standard_representation hn _
      (operatorForm_symmetric _ (standardForm_symm n) _ i.property.1)
      (operatorForm_standard_regular i.val i.property.2.2) i.val
      (operatorForm_selfAdjoint _ _ i.property.1) i.property.2.1
  choose e he using hex
  exact selected_operator_gram_count (fun i : I => i.val) Subtype.val_injective
    (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2) e he

/-- All polynomial and operator fibers have been summed; only the already-defined actual
classical group orders remain in the rectangular density inequality. -/
theorem odd_gram_mass_before_orders (hodd : ringChar K≠2) (hn : 4≤n) :
    (Nat.card K:ℝ)^(n-1)*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) n))*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
    12*(Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}:ℝ)*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by
  have hp := fixed_operator_mass_lower hodd n hn ((-1:K)^n)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (standardForm (K:=K) n)
    (standardForm_symm n) (standardForm_nondegenerate n) (by simp)
  have hg := odd_fixed_gram_count (m:=m) hodd (n:=n)
  have hgR : (Nat.card (FixedGoodOperators (standardForm (K:=K) n) ((-1:K)^n)):ℝ)*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
      (Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}:ℝ)*
        Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by exact_mod_cast hg
  have hh := mul_le_mul_of_nonneg_right hp
    (show (0:ℝ)≤Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) by positivity)
  change (Nat.card K:ℝ)^(n-1)*
    Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) n))/12*
    Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤ _ at hh
  nlinarith

theorem charTwo_gram_mass_before_orders [CharP K 2] (hn : 2≤n) :
    (Nat.card K:ℝ)^n*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) n))*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
    24*(Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}:ℝ)*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by
  have ha : ¬(standardForm (K:=K) n).IsAlt := by
    intro h
    have hh := h.self_eq_zero (Pi.single (⟨0,by omega⟩:Fin n) 1)
    simpa [standardForm,Matrix.toBilin'_apply'] using hh
  have hp := charTwo_operator_mass_lower n hn (standardForm (K:=K) n)
    (standardForm_symm n) (standardForm_nondegenerate n) ha (by simp)
  have hg := charTwo_good_gram_count (K:=K) (m:=m) (show 0<n by omega)
  have hgR : (Nat.card (GoodOperators (standardForm (K:=K) n)):ℝ)*
      Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤
      (Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}:ℝ)*
        Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) m)) := by exact_mod_cast hg
  have hh := mul_le_mul_of_nonneg_right hp
    (show (0:ℝ)≤Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) by positivity)
  change (Nat.card K:ℝ)^n*
    Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) n))/24*
    Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+m))) ≤ _ at hh
  nlinarith

end Mathproof.Problem18OrthogonalGramDensity20260930
end
end

-- Module 214/1686: Mathproof.Meta.Problem18BoundaryDensityExponents20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BoundaryDensityExponents20260930

theorem successor_leaf (n m a b c : ℕ) (h : n+a+b=n*(n+m)+c) :
    (n+1)+(n+a)+((n+m)+b)=(n+1)*(n+1+m)+c := by
  nlinarith

/-- Exact cancellation of all orthogonal group-order exponents in rectangular Gram counting. -/
theorem gram_exponent (n m : ℕ) :
    n+n.choose 2+(n+m).choose 2=n*(n+m)+m.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := successor_leaf n m (n.choose 2) ((n+m).choose 2) (m.choose 2) ih
    simpa only [Nat.succ_eq_add_one,Nat.add_right_comm n 1 m,
      Nat.choose_succ_succ',Nat.choose_one_right] using h

end Mathproof.Problem18BoundaryDensityExponents20260930
end

-- Module 215/1686: Mathproof.Meta.Problem18OrthogonalColumnCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18OrthogonalColumnCount20260930
open Matrix
open Problem18UnitaryColumnCount20260930 Problem18FinalFactor20260930
open Problem18FiniteSymmetricRecovery20260929 Problem18MarkedRecovery20260929
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] starRingOfComm

/-- The fiber over any realized column is exactly the lower-dimensional orthogonal group. -/
noncomputable def orthogonalColumnFiberEquiv {n : ℕ}
    (v : UnitSphere (K := K) (n+1))
    (P : Matrix.orthogonalGroup (Fin (n+1)) K) (hP : unitaryColumn P=v) :
    {U : Matrix.orthogonalGroup (Fin (n+1)) K // unitaryColumn U=v} ≃
      Matrix.orthogonalGroup (Fin n) K := by
  let e : {U : Matrix.orthogonalGroup (Fin (n+1)) K // unitaryColumn U=firstVector n} ≃
      {U : Matrix.orthogonalGroup (Fin (n+1)) K // unitaryColumn U=v} :=
    (Equiv.mulLeft P).subtypeEquiv (fun U => by
      change unitaryColumn U=firstVector n ↔ unitaryColumn (P*U)=v
      rw [← hP,unitaryColumn_mul_eq_iff])
  exact e.symm.trans (firstColumnFiberEquiv n)

end Mathproof.Problem18OrthogonalColumnCount20260930
end
end

-- Module 216/1686: Mathproof.Meta.Problem18CharTwoSphereCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CharTwoSphereCard20260930
noncomputable section
open Classical
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

abbrev UnitSphere (n : ℕ) := {v : Fin n → K // ∑ i,(v i)^2=1}

theorem unit_iff_sum_eq_one {n : ℕ} (v : Fin n → K) :
    (∑ i,(v i)^2=1) ↔ ∑ i,v i=1 := by
  rw [← CharTwo.sum_sq]
  constructor
  · intro h
    have hs : (∑ i,v i)^2=(1:K)^2 := by simpa using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact he
    · simpa only [CharTwo.neg_eq] using he
  · intro h; simp [h]

/-- The head coordinate is uniquely determined by the free tail. -/
noncomputable def unitSphereEquiv (n : ℕ) : UnitSphere (K := K) (n+1) ≃ (Fin n → K) where
  toFun v := Fin.tail v.val
  invFun w := ⟨Fin.cons (1-∑ i,w i) w,by
    apply (unit_iff_sum_eq_one _).mpr
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact sub_add_cancel _ _⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (unit_iff_sum_eq_one v.val).mp v.property
      rw [Fin.sum_univ_succ] at h
      exact (eq_sub_iff_add_eq.mpr h).symm
    · rfl
  right_inv w := rfl

/-- Exact characteristic-two nonalternating unit-sphere count. -/
theorem unit_sphere_card (n : ℕ) : Nat.card (UnitSphere (K := K) (n+1))=Nat.card K^n := by
  rw [Nat.card_congr (unitSphereEquiv (K := K) n)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

/-- The canonical all-ones vector has norm one precisely in odd dimension. -/
theorem canonical_mem_iff (n : ℕ) : (∑ _i : Fin n,(1:K)^2=1) ↔ Odd n := by
  simp only [one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rcases Nat.even_or_odd n with he | ho
  · simp [CharTwo.natCast_eq_ite,he,Nat.not_odd_iff_even.mpr he]
  · simp [CharTwo.natCast_eq_ite,Nat.not_even_iff_odd.mpr ho,ho]

/-- Removing the canonical vector gives the exact orbit size for marked Witt extension. -/
theorem noncanonical_unit_sphere_card (n : ℕ) :
    Nat.card {v : Fin (n+1) → K // (∑ i,(v i)^2=1) ∧ v ≠ fun _ => 1} =
      Nat.card K^n - (if Odd (n+1) then 1 else 0) := by
  let S := Finset.univ.filter (fun v : Fin (n+1) → K => ∑ i,(v i)^2=1)
  have hcard : S.card=Nat.card K^n := by
    simpa only [UnitSphere,Nat.card_eq_fintype_card,Fintype.card_subtype,S] using unit_sphere_card (K := K) n
  have he : (Finset.univ.filter (fun v : Fin (n+1) → K =>
      (∑ i,(v i)^2=1) ∧ v ≠ fun _ => 1))=S.erase (fun _ => 1) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,S]
    tauto
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,he]
  by_cases ho : Odd (n+1)
  · have hm : (fun _ : Fin (n+1) => (1:K)) ∈ S := by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (canonical_mem_iff (K := K) (n+1)).mpr ho
    rw [Finset.card_erase_of_mem hm,hcard,if_pos ho]
  · have hm : (fun _ : Fin (n+1) => (1:K)) ∉ S := by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact fun h => ho ((canonical_mem_iff (K := K) (n+1)).mp h)
    rw [Finset.erase_eq_of_notMem hm,hcard,if_neg ho,Nat.sub_zero]

end
end Mathproof.Problem18CharTwoSphereCard20260930
end

-- Module 217/1686: Mathproof.Meta.Problem18CharTwoOrthogonalColumn20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18CharTwoOrthogonalColumn20260930
open Matrix
open Problem18UnitaryColumnCount20260930 Problem18OrthogonalColumnCount20260930
open Problem18FinalFactor20260930 Problem18FiniteSymmetricRecovery20260929
open Problem18MarkedRecovery20260929 Problem18CharTwoMarkedWitt20260929
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] starRingOfComm

/-- In standard coordinates the characteristic-two canonical marker is the all-ones vector. -/
theorem standardMarker_eq_one (n : ℕ) : standardMarker (K := K) n=fun _ => 1 := by
  funext i
  have ht : (2:K)=0 := CharP.cast_eq_zero K 2
  simp only [standardMarker,recoveryMarker,dif_pos ht]
  apply CharTwo.sq_injective
  have h := canonicalVector_diagonal (standardForm (K := K) n)
    (standardForm_nondegenerate n) (standardForm_symm n) (Pi.single i 1)
  simpa [standardForm,Matrix.toBilin'_apply'] using h.symm

/-- A noncanonical unit vector is independent of the canonical marker. -/
theorem augmented_unit_column_kernel {n : ℕ}
    (v : UnitSphere (K := K) (n+1)) (hv : v.val≠fun _ => 1) :
    LinearMap.ker (augment (Matrix.toLin' (fun i (_ : Fin 1) => v.val i))
      (fun _ => (1:K)))=⊥ := by
  have hnorm : (∑ i,v.val i*v.val i)=1 := by
    exact v.property
  have hsum : (∑ i,v.val i)=1 :=
    (Problem18CharTwoSphereCard20260930.unit_iff_sum_eq_one v.val).mp
      (by simpa only [pow_two] using hnorm)
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hi (i : Fin (n+1)) : v.val i*z.1 0+z.2=0 := by
    have h := congrFun hz i
    change (∑ j : Fin 1,v.val i*z.1 j)+z.2*1=0 at h
    simpa only [Fin.sum_univ_one,mul_one] using h
  have ha : z.1 0=0 := by
    by_contra ha
    have hvconst (i : Fin (n+1)) : v.val i= -z.2/z.1 0 :=
      (eq_div_iff ha).mpr (eq_neg_of_add_eq_zero_left (hi i))
    have he : (∑ i,v.val i*v.val i)=(-z.2/z.1 0)*(∑ i,v.val i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hvconst i]
    rw [hsum,mul_one] at he
    have hscalar : -z.2/z.1 0=1 := he.symm.trans hnorm
    apply hv
    funext i
    exact (hvconst i).trans hscalar
  have hb : z.2=0 := by simpa only [ha,mul_zero,zero_add] using hi 0
  apply Prod.ext
  · funext j
    have hj : j=0 := Subsingleton.elim _ _
    change z.1 j=0
    rw [hj]
    exact ha
  · exact hb

theorem firstVector_ne_one (n : ℕ) :
    (firstVector (K := K) (n+1)).val≠fun _ => 1 := by
  intro h
  have hh := congrFun h (Fin.succ (0 : Fin (n+1)))
  simpa [firstVector] using hh

/-- Marked Witt extension realizes every noncanonical unit vector as a first column. -/
theorem orthogonalColumn_surjective_charTwo (n : ℕ)
    (v : UnitSphere (K := K) (n+2)) (hv : v.val≠fun _ => 1) :
    ∃ U : Matrix.orthogonalGroup (Fin (n+2)) K,unitaryColumn U=v := by
  let C : Matrix (Fin (n+2)) (Fin 1) K := fun i _ => (firstVector (K := K) (n+1)).val i
  let D : Matrix (Fin (n+2)) (Fin 1) K := fun i _ => v.val i
  have hk : LinearMap.ker (augment C.toLin' (standardMarker (n+2)))=
      LinearMap.ker (augment D.toLin' (standardMarker (n+2))) := by
    rw [standardMarker_eq_one,augmented_unit_column_kernel _ (firstVector_ne_one n),
      augmented_unit_column_kernel _ hv]
  have hg : C.transpose*C=D.transpose*D := by
    ext i j
    change (firstVector (K := K) (n+1)).val ⬝ᵥ (firstVector (n+1)).val=v.val ⬝ᵥ v.val
    have hc := (firstVector (K := K) (n+1)).property
    have hd := v.property
    exact hc.trans hd.symm
  obtain ⟨U,hU,hUD⟩ := (final_orthogonal_factor_iff C D).mpr ⟨hk,hg⟩
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff'.mpr hU⟩,?_⟩
  apply Subtype.ext
  funext i
  have h := congrFun (congrFun hUD i) 0
  change (∑ k,U i k*(firstVector (K := K) (n+1)).val k)=v.val i at h
  simpa [unitaryColumn,firstVector,Fin.sum_univ_succ] using h

/-- Actual orthogonal matrices fix the canonical all-ones vector. -/
theorem orthogonal_fixes_one {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) K) :
    U.val *ᵥ (fun _ => 1)=fun _ => 1 := by
  let Q := orthogonalEquiv U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
  refine isometry_fixes_marker (standardForm n) (standardForm_nondegenerate n)
    (fun _ => (1:K)) ?_ Q ?_
  · intro x
    have h := canonicalVector_diagonal (standardForm (K := K) n)
      (standardForm_nondegenerate n) (standardForm_symm n) x
    have ht : (2:K)=0 := CharP.cast_eq_zero K 2
    have hm := standardMarker_eq_one (K := K) n
    simp only [standardMarker,recoveryMarker,dif_pos ht] at hm
    rwa [hm] at h
  · exact orthogonalEquiv_preserves U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)

/-- The canonical vector is never a first column in dimension at least two. -/
theorem orthogonalColumn_ne_one (n : ℕ)
    (U : Matrix.orthogonalGroup (Fin (n+2)) K) :
    (unitaryColumn U).val≠fun _ => 1 := by
  intro h
  have he : U.val *ᵥ (firstVector (K := K) (n+1)).val=U.val *ᵥ (fun _ => 1) := by
    rw [orthogonal_fixes_one]
    have hcol : U.val *ᵥ (firstVector (K := K) (n+1)).val=(unitaryColumn U).val := by
      funext i
      simp [mulVec,dotProduct,firstVector,unitaryColumn,Fin.sum_univ_succ]
    exact hcol.trans h
  exact firstVector_ne_one n
    ((orthogonalEquiv U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)).injective he)

abbrev NoncanonicalSphere (n : ℕ) :=
  {v : UnitSphere (K := K) n // v.val≠fun _ => 1}

noncomputable def noncanonicalColumn {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin (n+2)) K) : NoncanonicalSphere (K := K) (n+2) :=
  ⟨unitaryColumn U,orthogonalColumn_ne_one n U⟩

noncomputable def noncanonicalColumnFiberEquiv (n : ℕ)
    (v : NoncanonicalSphere (K := K) (n+2)) :
    {U : Matrix.orthogonalGroup (Fin (n+2)) K // noncanonicalColumn U=v} ≃
      Matrix.orthogonalGroup (Fin (n+1)) K := by
  let P := Classical.choose (orthogonalColumn_surjective_charTwo n v.val v.property)
  have hP : unitaryColumn P=v.val :=
    Classical.choose_spec (orthogonalColumn_surjective_charTwo n v.val v.property)
  let e : {U : Matrix.orthogonalGroup (Fin (n+2)) K // noncanonicalColumn U=v} ≃
      {U : Matrix.orthogonalGroup (Fin (n+2)) K // unitaryColumn U=v.val} :=
    Equiv.subtypeEquivRight (fun U => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)
  exact e.trans (orthogonalColumnFiberEquiv v.val P hP)

/-- Exact first-column recurrence for the characteristic-two nonalternating orthogonal group. -/
theorem orthogonal_card_recurrence_charTwo (n : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin (n+2)) K)=
      (Nat.card K^(n+1)-(if Odd (n+2) then 1 else 0))*
        Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K) := by
  classical
  letI : Fintype (NoncanonicalSphere (K := K) (n+2)) := Fintype.ofFinite _
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (noncanonicalColumn (K := K) (n := n)))
  rw [Nat.card_sigma] at h
  have hc (v : NoncanonicalSphere (K := K) (n+2)) :
      Nat.card {U : Matrix.orthogonalGroup (Fin (n+2)) K // noncanonicalColumn U=v}=
        Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K) :=
    Nat.card_congr (noncanonicalColumnFiberEquiv n v)
  simp_rw [hc] at h
  have he : NoncanonicalSphere (K := K) (n+2) ≃
      {v : Fin (n+2) → K // (∑ i,(v i)^2=1) ∧ v≠fun _ => 1} :=
    { toFun := fun v => ⟨v.val.val,by
        constructor
        · have h : (∑ i,v.val.val i*v.val.val i)=1 := v.val.property
          simpa only [pow_two] using h
        · exact v.property⟩
      invFun := fun v => ⟨⟨v.val,by
        change (∑ i,v.val i*v.val i)=1
        simpa only [pow_two] using v.property.1⟩,v.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs := Nat.card_congr he
  rw [Problem18CharTwoSphereCard20260930.noncanonical_unit_sphere_card (n+1)] at hs
  have h' : Nat.card (Matrix.orthogonalGroup (Fin (n+2)) K)=
      Nat.card (NoncanonicalSphere (K := K) (n+2))*
        Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K) := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using h.symm
  rwa [hs] at h'

/-- The one-dimensional characteristic-two orthogonal group is trivial. -/
theorem orthogonal_card_one : Nat.card (Matrix.orthogonalGroup (Fin 1) K)=1 := by
  have hU (U : Matrix.orthogonalGroup (Fin 1) K) : U=1 := by
    apply Subtype.ext
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.property) 0) 0
    change (∑ k : Fin 1,U.val k 0*U.val k 0)=1 at h
    have hs : U.val 0 0 ^ 2=(1:K)^2 := by
      simpa only [Fin.sum_univ_one,pow_two,one_mul] using h
    change U.val i j=(1 : Matrix (Fin 1) (Fin 1) K) i j
    rw [hi,hj,Matrix.one_apply,if_pos rfl]
    exact CharTwo.sq_injective hs
  letI : Subsingleton (Matrix.orthogonalGroup (Fin 1) K) :=
    ⟨fun U V => (hU U).trans (hU V).symm⟩
  exact Nat.card_unique

/-- Exact standard nonalternating orthogonal group order in every finite field of characteristic two. -/
theorem orthogonal_order_product_charTwo (n : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K)=
      ∏ k ∈ Finset.range n,(Nat.card K^(k+1)-(if Odd (k+2) then 1 else 0)) := by
  induction n with
  | zero => simp [orthogonal_card_one]
  | succ n ih =>
      rw [orthogonal_card_recurrence_charTwo,ih,Finset.prod_range_succ,mul_comm]

end Mathproof.Problem18CharTwoOrthogonalColumn20260930
end
end

-- Module 218/1686: Mathproof.Meta.Problem18CharTwoOrderBounds20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18CharTwoOrderBounds20260930
noncomputable section
open scoped BigOperators
open Mathproof.Problem18EulerProductBounds20260930

/-- The geometric error budget is at most one uniformly over all finite-field sizes. -/
theorem geometric_error_sum (r : ℝ) (hr : 0≤ r) (hh : r≤1/2) (n : ℕ) :
    ∑ k∈Finset.range n,r^(k+1)≤1 := by
  have hs : 0≤∑ k∈Finset.range n,r^k := Finset.sum_nonneg fun k _ => pow_nonneg hr k
  have he := geom_sum_mul_neg r n
  have hm : r*(∑ k∈Finset.range n,r^k)≤(1-r)*(∑ k∈Finset.range n,r^k) :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  have hb : r*(∑ k∈Finset.range n,r^k)≤1 := by nlinarith [pow_nonneg hr n]
  simpa only [pow_succ,Finset.mul_sum,mul_comm] using hb

/-- Any selected subset of the inverse-power factors has uniform positive product. -/
theorem selected_product_bounds (r : ℝ) (hr : 0≤ r) (hh : r≤1/2)
    (n : ℕ) (x : ℕ → ℝ) (hx : ∀ k∈Finset.range n,0≤x k)
    (hu : ∀ k∈Finset.range n,x k≤ r^(k+1)) :
    Real.exp (-2)≤∏ k∈Finset.range n,(1-x k) ∧
      (∏ k∈Finset.range n,(1-x k))≤1 := by
  have hhalf (k : ℕ) (hk : k∈Finset.range n) : x k≤1/2 := by
    calc x k≤ r^(k+1) := hu k hk
         _ ≤ r^1 := pow_le_pow_of_le_one hr (by linarith) (by omega)
         _ ≤1/2 := by simpa using hh
  constructor
  · simpa using finite_product_lower_of_sum (Finset.range n) x hx hhalf 1
      ((Finset.sum_le_sum hu).trans (geometric_error_sum r hr hh n))
  · apply Finset.prod_le_one₀
    · intro k hk; have h:=hhalf k hk; linarith
    · intro k hk; have h:=hx k hk; linarith

def orderFactor (q : ℝ) (k : ℕ) : ℝ :=
  1-(if Odd (k+2) then (q^(k+1))⁻¹ else 0)

/-- Exact normalization of the audited characteristic-two order product. -/
theorem product_normalization (q : ℝ) (hq : q≠0) (n : ℕ) :
    (∏ k∈Finset.range n,(q^(k+1)-(if Odd (k+2) then 1 else 0)))=
      q^((n+1).choose 2)*∏ k∈Finset.range n,orderFactor q k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    have he : q^(n+1)-(if Odd (n+2) then 1 else 0)=q^(n+1)*orderFactor q n := by
      unfold orderFactor
      split_ifs <;> field_simp <;> ring
    have hp : (n+1+1).choose 2=(n+1).choose 2+(n+1) := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      change (n+1)+(n+1).choose 2=(n+1).choose 2+(n+1)
      omega
    rw [he,hp,pow_add]
    ring

/-- Uniform normalized bounds for the actual standard orthogonal group in characteristic two. -/
theorem orthogonal_order_bounds {K : Type*} [Field K] [Fintype K] [CharP K 2] (n : ℕ) :
    Real.exp (-2)*(Nat.card K:ℝ)^((n+1).choose 2)≤
      (Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ) ∧
    (Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ)≤
      (Nat.card K:ℝ)^((n+1).choose 2) := by
  classical
  let q : ℝ := Nat.card K
  have hq : 2≤q := by
    change (2:ℝ)≤(Nat.card K:ℝ)
    exact_mod_cast (show 2≤Nat.card K from Finite.one_lt_card)
  have hq0 : 0<q := by linarith
  have hnat : 1≤Nat.card K := (Nat.card_pos (α:=K))
  have hn := Mathproof.Problem18CharTwoOrthogonalColumn20260930.orthogonal_order_product_charTwo (K:=K) n
  have hc : (Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ)=
      ∏ k∈Finset.range n,(q^(k+1)-(if Odd (k+2) then 1 else 0)) := by
    rw [hn,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro k hk
    by_cases ho : Odd (k+2)
    · rw [if_pos ho,if_pos ho,Nat.cast_sub (Nat.one_le_pow (k+1) _ hnat)]
      simp [q]
    · simp [ho,q]
  rw [hc,product_normalization q hq0.ne']
  have hr : q⁻¹≤(1/2:ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hq0).mpr
    linarith
  have hx (k : ℕ) : 0≤(if Odd (k+2) then (q^(k+1))⁻¹ else 0) := by
    split_ifs <;> positivity
  have hu (k : ℕ) : (if Odd (k+2) then (q^(k+1))⁻¹ else 0)≤(q⁻¹)^(k+1) := by
    split_ifs <;> simp only [inv_pow,le_refl] <;> positivity
  have hb := selected_product_bounds q⁻¹ (inv_nonneg.mpr hq0.le) hr n
    (fun k => if Odd (k+2) then (q^(k+1))⁻¹ else 0) (fun k _ => hx k) (fun k _ => hu k)
  constructor
  · simpa only [orderFactor,mul_comm] using mul_le_mul_of_nonneg_left hb.1 (pow_nonneg hq0.le _)
  · simpa only [orderFactor,mul_one] using mul_le_mul_of_nonneg_left hb.2 (pow_nonneg hq0.le _)
end
end Mathproof.Problem18CharTwoOrderBounds20260930
end

-- Module 219/1686: Mathproof.Meta.Problem18OddOrderBounds20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OddOrderBounds20260930
noncomputable section
open Classical
open scoped BigOperators
open Mathproof.Problem18CharTwoOrderBounds20260930
open Mathproof.Problem18OddFormOrderProduct20260930
open Mathproof.Problem18DiagonalFormOrder20260930
open Mathproof.Problem18FormEmbeddingFiber20260930

def evenPowerProduct (q : ℝ) (m : ℕ) :=
  ∏ k∈Finset.range m,(1-(q^(2*(k+1)))⁻¹)

theorem even_power_product_bounds (q : ℝ) (hq : 2≤q) (m : ℕ) :
    Real.exp (-2)≤evenPowerProduct q m ∧ evenPowerProduct q m≤1 := by
  have hq0 : 0<q := by linarith
  have hr : q⁻¹≤(1/2:ℝ) := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hq0).mpr (by linarith)
  apply selected_product_bounds q⁻¹ (inv_nonneg.mpr hq0.le) hr m
  · intro k hk; positivity
  · intro k hk
    rw [← inv_pow]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr hq0.le) (by linarith) (by omega)

theorem even_power_normalization (q : ℝ) (hq : q≠0) (m : ℕ) :
    (∏ k∈Finset.range m,(q^(2*(k+1))-1))=
      q^(m*(m+1))*evenPowerProduct q m := by
  induction m with
  | zero => simp [evenPowerProduct]
  | succ m ih =>
    rw [Finset.prod_range_succ,ih]
    simp only [evenPowerProduct]
    rw [Finset.prod_range_succ]
    have hfac : q^(2*(m+1))-1=q^(2*(m+1))*(1-(q^(2*(m+1)))⁻¹) := by field_simp
    rw [hfac,show (m+1)*(m+1+1)=m*(m+1)+2*(m+1) by ring,pow_add]
    ring

private theorem odd_choose (m : ℕ) : (2*m+1).choose 2=m*m+m*(m+1) := by
  rw [Nat.choose_two_right,show 2*m+1-1=2*m by omega]
  rw [show (2*m+1)*(2*m)=2*(m*m+m*(m+1)) by ring,Nat.mul_div_right _ (by decide)]
private theorem even_choose (m : ℕ) : (2*m+2).choose 2=m*(m+1)+(m+1)+m*(m+1) := by
  rw [Nat.choose_two_right,show 2*m+2-1=2*m+1 by omega]
  rw [show (2*m+2)*(2*m+1)=2*(m*(m+1)+(m+1)+m*(m+1)) by ring,Nat.mul_div_right _ (by decide)]

variable {K : Type*} [Field K] [Fintype K]

theorem odd_order_normalized (hodd : ringChar K≠2) (m : ℕ)
    (a : Fin (2*m+1) → K) (ha : ∀ i,a i≠0) :
    (order a:ℝ)=2*(Nat.card K:ℝ)^((2*m+1).choose 2)*evenPowerProduct (Nat.card K) m := by
  have h := odd_order hodd m a ha
  simp only [orderProduct] at h
  have hr : (order a:ℝ)=2*(Nat.card K:ℝ)^(m*m)*
      ∏ k∈Finset.range m,((Nat.card K:ℝ)^(2*(k+1))-1) := by
    exact_mod_cast h
  rw [hr,even_power_normalization _ (by exact_mod_cast (Nat.card_pos (α:=K)).ne'),odd_choose,pow_add]
  ring

theorem even_order_normalized (hodd : ringChar K≠2) (m : ℕ)
    (a : Fin (2*m+2) → K) (ha : ∀ i,a i≠0) :
    (order a:ℝ)=2*(1-(quadraticChar K (Mathproof.Problem18WeightedOddSphereCard20260930.discriminant a):ℝ)/
      (Nat.card K:ℝ)^(m+1))*(Nat.card K:ℝ)^((2*m+2).choose 2)*evenPowerProduct (Nat.card K) m := by
  have h := even_order hodd m a ha
  simp only [orderProduct] at h
  have hr : (order a:ℝ)=2*(Nat.card K:ℝ)^(m*(m+1))*
      ((Nat.card K:ℝ)^(m+1)-(quadraticChar K (Mathproof.Problem18WeightedOddSphereCard20260930.discriminant a):ℝ))*
      ∏ k∈Finset.range m,((Nat.card K:ℝ)^(2*(k+1))-1) := by exact_mod_cast h
  have hq : (Nat.card K:ℝ)≠0 := by exact_mod_cast (Nat.card_pos (α:=K)).ne'
  rw [hr,even_power_normalization _ hq,even_choose,pow_add,pow_add]
  field_simp
  <;> ring

/-- Uniform absolute bounds for every actual nondegenerate diagonal form in odd characteristic. -/
theorem diagonal_order_bounds (hodd : ringChar K≠2) {n : ℕ}
    (a : Fin n → K) (ha : ∀ i,a i≠0) :
    Real.exp (-2)*(Nat.card K:ℝ)^(n.choose 2)≤(order a:ℝ) ∧
      (order a:ℝ)≤3*(Nat.card K:ℝ)^(n.choose 2) := by
  have hq : 2≤(Nat.card K:ℝ) := by exact_mod_cast (Finite.one_lt_card (α:=K))
  have hq0 : 0<(Nat.card K:ℝ) := by linarith
  by_cases hn : n=0
  · subst n
    rw [order_zero]
    norm_num
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨m,hm⟩ : ∃ m,n=2*m+2 := ⟨(n-2)/2,by omega⟩
    subst n
    rw [even_order_normalized hodd m a ha]
    have hp := even_power_product_bounds (Nat.card K) hq m
    have heps : |(quadraticChar K (Mathproof.Problem18WeightedOddSphereCard20260930.discriminant a):ℝ)|=1 := by
      rcases quadraticChar_dichotomy (discriminant_nonzero a ha) with h | h <;> rw [h] <;> norm_num
    have hpow : 2≤(Nat.card K:ℝ)^(m+1) := hq.trans
      (by simpa using pow_le_pow_right₀ (by linarith : 1≤(Nat.card K:ℝ)) (show 1≤ m+1 by omega))
    have hd : |(quadraticChar K (Mathproof.Problem18WeightedOddSphereCard20260930.discriminant a):ℝ)/
        (Nat.card K:ℝ)^(m+1)|≤1/2 := by
      rw [abs_div,heps,abs_of_pos (pow_pos hq0 _)]
      exact (div_le_iff₀ (pow_pos hq0 _)).mpr (by linarith)
    have hf0 : 1≤2*(1-(quadraticChar K (Mathproof.Problem18WeightedOddSphereCard20260930.discriminant a):ℝ)/
        (Nat.card K:ℝ)^(m+1)) := by have h:=abs_le.mp hd; linarith
    have hf1 : 2*(1-(quadraticChar K (Mathproof.Problem18WeightedOddSphereCard20260930.discriminant a):ℝ)/
        (Nat.card K:ℝ)^(m+1))≤3 := by have h:=abs_le.mp hd; linarith
    have hx := pow_pos hq0 ((2*m+2).choose 2)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hp.1 hx.le,
        mul_le_mul_of_nonneg_right hf0 (mul_nonneg hx.le (le_trans (Real.exp_pos _).le hp.1))]
    · nlinarith [mul_le_mul_of_nonneg_left hp.2 hx.le,
        mul_le_mul_of_nonneg_right hf1 (mul_nonneg hx.le (le_trans (Real.exp_pos _).le hp.1))]
  · obtain ⟨m,hm⟩ : ∃ m,n=2*m+1 := ⟨n/2,by omega⟩
    subst n
    rw [odd_order_normalized hodd m a ha]
    have hp := even_power_product_bounds (Nat.card K) hq m
    have hx := pow_pos hq0 ((2*m+1).choose 2)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.1 hx.le,
      mul_le_mul_of_nonneg_left hp.2 hx.le,Real.exp_pos (-2)]

/-- The same universal bounds hold for every actual nondegenerate symmetric form. -/
theorem symmetric_isometry_bounds {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hodd : ringChar K≠2) (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) :
    Real.exp (-2)*(Nat.card K:ℝ)^((Module.finrank K V).choose 2)≤
      (Nat.card (Isometries (RingEquiv.refl K) B):ℝ) ∧
    (Nat.card (Isometries (RingEquiv.refl K) B):ℝ)≤
      3*(Nat.card K:ℝ)^((Module.finrank K V).choose 2) := by
  obtain ⟨a,ha,hc⟩ := Mathproof.Problem18OddFormCoordinates20260930.exists_diagonal_order
    B hB hnB (Ring.two_ne_zero hodd)
  rw [hc]
  simpa only [order,Int.cast_natCast] using diagonal_order_bounds hodd a ha
open Mathproof.Problem18FinalFactor20260930
attribute [local instance] starRingOfComm
noncomputable def standardIsometryEquiv (n : ℕ) :
    Isometries (RingEquiv.refl K) (standardForm (K:=K) n) ≃ Matrix.orthogonalGroup (Fin n) K where
  toFun Q := ⟨LinearMap.toMatrix' Q.val.toLinearMap,by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    let M := LinearMap.toMatrix' Q.val.toLinearMap
    have hm : (standardForm n).comp M.toLin' M.toLin'=standardForm n := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change standardForm n (M.toLin' x) (M.toLin' y)=standardForm n x y
      dsimp only [M]
      rw [Matrix.toLin'_toMatrix']
      exact Q.property x y
    have hh := congrArg LinearMap.BilinForm.toMatrix' hm
    rw [standardForm_pullback_matrix] at hh
    change M.transpose*M=1
    simpa [standardForm] using hh⟩
  invFun Q := ⟨orthogonalEquiv Q.val (Matrix.mem_unitaryGroup_iff'.mp Q.property),
    orthogonalEquiv_preserves Q.val (Matrix.mem_unitaryGroup_iff'.mp Q.property)⟩
  left_inv Q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (LinearMap.toMatrix' Q.val.toLinearMap).toLin' x=Q.val x
    rw [Matrix.toLin'_toMatrix']
    rfl
  right_inv Q := by
    apply Subtype.ext
    change LinearMap.toMatrix' Q.val.toLin'=Q.val
    exact LinearMap.toMatrix'_toLin' Q.val

/-- Actual standard orthogonal matrices satisfy the same uniform bounds in odd characteristic. -/
theorem orthogonal_order_bounds (hodd : ringChar K≠2) (n : ℕ) :
    Real.exp (-2)*(Nat.card K:ℝ)^(n.choose 2)≤
      (Nat.card (Matrix.orthogonalGroup (Fin n) K):ℝ) ∧
    (Nat.card (Matrix.orthogonalGroup (Fin n) K):ℝ)≤3*(Nat.card K:ℝ)^(n.choose 2) := by
  have h := symmetric_isometry_bounds hodd (standardForm (K:=K) n)
    (standardForm_symm n) (standardForm_nondegenerate n)
  rw [Nat.card_congr (standardIsometryEquiv (K:=K) n)] at h
  simpa using h
end
end Mathproof.Problem18OddOrderBounds20260930
end

-- Module 220/1686: Mathproof.Meta.Problem18OrthogonalOrderRatios20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrthogonalOrderRatios20260930
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] starRingOfComm

/-- The zero-dimensional group has exactly its identity element. -/
theorem orthogonal_card_zero : Nat.card (Matrix.orthogonalGroup (Fin 0) K)=1 := by
  letI : Unique (Matrix.orthogonalGroup (Fin 0) K) :=
    { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

/-- Actual standard orthogonal orders have uniform positive bounds in every finite characteristic. -/
theorem orthogonal_order_bounds (n : ℕ) :
    Real.exp (-2)*(Nat.card K:ℝ)^(n.choose 2)≤
      (Nat.card (Matrix.orthogonalGroup (Fin n) K):ℝ) ∧
    (Nat.card (Matrix.orthogonalGroup (Fin n) K):ℝ)≤3*(Nat.card K:ℝ)^(n.choose 2) := by
  by_cases hodd : ringChar K≠2
  · exact Mathproof.Problem18OddOrderBounds20260930.orthogonal_order_bounds hodd n
  · have he : ringChar K=2 := not_ne_iff.mp hodd
    letI : CharP K 2 := by rw [← he]; infer_instance
    cases n with
    | zero =>
      rw [orthogonal_card_zero]
      norm_num
    | succ n =>
      have h := Mathproof.Problem18CharTwoOrderBounds20260930.orthogonal_order_bounds (K:=K) n
      exact ⟨h.1,h.2.trans (by nlinarith [pow_nonneg (show (0:ℝ)≤Nat.card K by positivity) ((n+1).choose 2)])⟩
/-- The all-characteristic bound on the literal standard-form isometry carrier. -/
theorem standard_isometry_bounds (n : ℕ) :
    Real.exp (-2)*(Nat.card K:ℝ)^(n.choose 2)≤
      (Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K)
        (Mathproof.Problem18FinalFactor20260930.standardForm (K:=K) n)):ℝ) ∧
    (Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K)
        (Mathproof.Problem18FinalFactor20260930.standardForm (K:=K) n)):ℝ)≤
      3*(Nat.card K:ℝ)^(n.choose 2) := by
  rw [Nat.card_congr (Mathproof.Problem18OddOrderBounds20260930.standardIsometryEquiv (K:=K) n)]
  exact orthogonal_order_bounds n
end
end Mathproof.Problem18OrthogonalOrderRatios20260930
end

-- Module 221/1686: Mathproof.Meta.Problem18OrthogonalBoundaryDensity20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OrthogonalBoundaryDensity20260930
open Mathproof.Problem18OrthogonalGramDensity20260930
open Mathproof.Problem18BoundaryDensityExponents20260930
open Mathproof.Problem18OrthogonalOrderRatios20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FinalFactor20260930
open Mathproof.Problem18DimensionOneBoundary20260930
variable {K : Type} [Field K] [Fintype K]

def order (n : ℕ) : ℝ := Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) n))
def goodCount (n m : ℕ) : ℝ := Nat.card
  {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}

theorem uniform_gram_mass (n m : ℕ) (hn : 4≤n) :
    (Nat.card K:ℝ)^n*order (K:=K) n*order (K:=K) (n+m) ≤
      24*(Nat.card K:ℝ)*goodCount (K:=K) n m*order (K:=K) m := by
  have hq : (1:ℝ)≤Nat.card K := by exact_mod_cast (Finite.one_lt_card (α:=K)).le
  have hg : 0≤goodCount (K:=K) n m := by unfold goodCount; positivity
  have ho : 0≤order (K:=K) m := by unfold order; positivity
  by_cases hc : ringChar K=2
  · letI : CharP K 2 := hc ▸ inferInstanceAs (CharP K (ringChar K))
    have h := charTwo_gram_mass_before_orders (K:=K) (m:=m) (show 2≤n by omega)
    change (Nat.card K:ℝ)^n*order (K:=K) n*order (K:=K) (n+m) ≤
      24*goodCount (K:=K) n m*order (K:=K) m at h
    exact h.trans (by nlinarith [mul_nonneg hg ho])
  · have h := odd_gram_mass_before_orders (K:=K) (m:=m) hc hn
    have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤Nat.card K by positivity)
    have he : (Nat.card K:ℝ)*(Nat.card K:ℝ)^(n-1)=(Nat.card K:ℝ)^n := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
    change (Nat.card K:ℝ)*((Nat.card K:ℝ)^(n-1)*order (K:=K) n*order (K:=K) (n+m)) ≤
      (Nat.card K:ℝ)*(12*goodCount (K:=K) n m*order (K:=K) m) at hh
    have hleft : (Nat.card K:ℝ)*((Nat.card K:ℝ)^(n-1)*order (K:=K) n*order (K:=K) (n+m))=
        (Nat.card K:ℝ)^n*order (K:=K) n*order (K:=K) (n+m) := by rw [← mul_assoc,← mul_assoc,he]
    rw [hleft] at hh
    nlinarith [mul_nonneg hg ho]

/-- Actual invariant regular-squarefree matrix inputs have uniform c/q density in every
finite characteristic. All characteristic-polynomial and Gram-fiber weights are included. -/
theorem orthogonal_good_density (n m : ℕ) (hn : 4≤n) :
    Real.exp (-4)/(72*(Nat.card K:ℝ)) ≤
      goodCount (K:=K) n m/(Nat.card K:ℝ)^(n*(n+m)) := by
  let q : ℝ := Nat.card K
  have hq : 0<q := by dsimp [q]; exact_mod_cast Nat.card_pos (α:=K)
  have hnO := standard_isometry_bounds (K:=K) n
  have haO := standard_isometry_bounds (K:=K) (n+m)
  have hmO := standard_isometry_bounds (K:=K) m
  change Real.exp (-2)*q^(n.choose 2)≤order (K:=K) n ∧ _ at hnO
  change Real.exp (-2)*q^((n+m).choose 2)≤order (K:=K) (n+m) ∧ _ at haO
  change _ ∧ order (K:=K) m≤3*q^(m.choose 2) at hmO
  have hlo : q^n*(Real.exp (-2)*q^(n.choose 2))*(Real.exp (-2)*q^((n+m).choose 2)) ≤
      q^n*order (K:=K) n*order (K:=K) (n+m) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hnO.1 (pow_nonneg hq.le _)) haO.1
    · positivity
    · unfold order; positivity
  have hhi := mul_le_mul_of_nonneg_left hmO.2
    (show 0≤24*q*goodCount (K:=K) n m by unfold goodCount; positivity)
  have hm := uniform_gram_mass (K:=K) n m hn
  change q^n*order (K:=K) n*order (K:=K) (n+m) ≤
    24*q*goodCount (K:=K) n m*order (K:=K) m at hm
  have h := hlo.trans (hm.trans hhi)
  have hp : q^n*q^(n.choose 2)*q^((n+m).choose 2)=q^(n*(n+m))*q^(m.choose 2) := by
    rw [← pow_add,← pow_add,gram_exponent,pow_add]
  have he : Real.exp (-2)*Real.exp (-2)=Real.exp (-4) := by
    rw [← Real.exp_add]; norm_num
  have hh : (Real.exp (-4)*q^(n*(n+m)))*q^(m.choose 2) ≤
      (72*q*goodCount (K:=K) n m)*q^(m.choose 2) := by
    calc
      _=(Real.exp (-2)*Real.exp (-2))*(q^n*q^(n.choose 2)*q^((n+m).choose 2)) := by rw [he,hp]; ring
      _=q^n*(Real.exp (-2)*q^(n.choose 2))*(Real.exp (-2)*q^((n+m).choose 2)) := by ring
      _≤24*q*goodCount (K:=K) n m*(3*q^(m.choose 2)) := h
      _=_ := by ring
  have hc := (mul_le_mul_iff_left₀ (pow_pos hq (m.choose 2))).mp hh
  apply (div_le_div_iff₀ (by positivity : 0<72*q) (pow_pos hq _)).mpr
  nlinarith

theorem orthogonal_good_density_card (n m : ℕ) (hn : 4≤n) :
    Real.exp (-4)/(72*(Nat.card K:ℝ)) ≤
      (Nat.card {F : Matrix (Fin (n+m)) (Fin n) K // OrthogonalGood F}:ℝ)/
        Nat.card (Matrix (Fin (n+m)) (Fin n) K) := by
  have hc : Nat.card (Matrix (Fin (n+m)) (Fin n) K)=Nat.card K^(n*(n+m)) := by
    simp only [Matrix,Nat.card_fun,Nat.card_fin,← pow_mul]
  rw [hc,Nat.cast_pow]
  exact orthogonal_good_density n m hn

end Mathproof.Problem18OrthogonalBoundaryDensity20260930
end
end

-- Module 222/1686: Mathproof.Meta.Problem18OrthogonalTensorBoundaryDensity20260930
section
noncomputable section
namespace Mathproof.Problem18OrthogonalTensorBoundaryDensity20260930
open Matrix Problem18OrthogonalAssembly
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18DimensionOnePermutation20260930
open Mathproof.Problem18OrthogonalBoundaryDensity20260930
variable {K : Type} [Field K] [Fintype K] {a b c : ℕ}

def density {X : Type*} [Finite X] (P : X→Prop) : ℝ :=
  (Nat.card {x // P x}:ℝ)/Nat.card X

theorem density_pullback {X Y : Type*} [Finite X] [Finite Y] (e : X≃Y) (P : Y→Prop) :
    density (fun x => P (e x))=density P := by
  have E : {x // P (e x)}≃{y // P y} :=
    { toFun := fun x => ⟨e x.val,x.property⟩
      invFun := fun y => ⟨e.symm y.val,by simpa using y.property⟩
      left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply x.val
      right_inv := by intro y; apply Subtype.ext; exact e.apply_symm_apply y.val }
  unfold density
  rw [Nat.card_congr E,Nat.card_congr e]

def transposeEquiv : Matrix (Fin c) (Fin b) K ≃ Matrix (Fin b) (Fin c) K where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose

def matrixEquiv : RectTensor 1 b c K ≃ Matrix (Fin c) (Fin b) K where
  toFun := matrixOf
  invFun F := fun i j => F i j.2
  left_inv A := by
    apply matrixOf_injective
    rfl
  right_inv F := rfl

def swapABEquiv : RectTensor a b c K ≃ RectTensor b a c K where
  toFun := swapAB
  invFun := swapAB
  left_inv := swapAB_involutive
  right_inv := swapAB_involutive

def swapACEquiv : RectTensor a b c K ≃ RectTensor c b a K where
  toFun := swapAC
  invFun := swapAC
  left_inv := swapAC_involutive
  right_inv := swapAC_involutive

/-- Always take the Gram operator on the smaller of the two matrix spaces. -/
def OrientedGood (F : Matrix (Fin c) (Fin b) K) : Prop :=
  if b≤ c then OrthogonalGood F else OrthogonalGood F.transpose

theorem equivalent_transpose (F G : Matrix (Fin c) (Fin b) K)
    (h : MatrixOrthogonalEquivalent F G) : MatrixOrthogonalEquivalent F.transpose G.transpose := by
  rcases h with ⟨R,Q,hR,hQ,he⟩
  refine ⟨Q.transpose,R.transpose,orthogonal_transpose _ hQ,orthogonal_transpose _ hR,?_⟩
  rw [← he,Matrix.transpose_mul,Matrix.transpose_mul]
  exact Matrix.mul_assoc _ _ _

theorem oriented_good_invariant (F G : Matrix (Fin c) (Fin b) K)
    (h : MatrixOrthogonalEquivalent F G) : OrientedGood F ↔ OrientedGood G := by
  unfold OrientedGood
  split_ifs
  · exact orthogonal_good_invariant F G h
  · exact orthogonal_good_invariant _ _ (equivalent_transpose F G h)

theorem good_density_of_le (hbc : b≤ c) (hb : 4≤b) :
    Real.exp (-4)/(72*(Nat.card K:ℝ)) ≤
      density (OrthogonalGood (K:=K) (b:=b) (c:=c)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hbc
  exact orthogonal_good_density_card (K:=K) b m hb

theorem oriented_good_density (hb : 4≤b) (hc : 4≤ c) :
    Real.exp (-4)/(72*(Nat.card K:ℝ)) ≤
      density (OrientedGood (K:=K) (b:=b) (c:=c)) := by
  by_cases hbc : b≤ c
  · have he : OrientedGood (K:=K) (b:=b) (c:=c)=OrthogonalGood := by
      funext F
      exact if_pos hbc
    rw [he]
    exact good_density_of_le (K:=K) hbc hb
  · have hh := good_density_of_le (K:=K) (le_of_not_ge hbc) hc
    have hd := density_pullback (transposeEquiv (K:=K) (b:=b) (c:=c))
      (OrthogonalGood (K:=K) (b:=c) (c:=b))
    have he : OrientedGood (K:=K) (b:=b) (c:=c)=
        (fun F => OrthogonalGood (transposeEquiv (K:=K) (b:=b) (c:=c) F)) := by
      funext F
      exact if_neg hbc
    rw [he,hd]
    exact hh

def FirstGood (A : RectTensor 1 b c K) : Prop := OrientedGood (matrixOf A)

theorem first_good_invariant (q : ℕ) (A B : RectTensor 1 b c K)
    (h : Mathproof.Problem18AllFormatRoot20260930.equivalent false q A B) :
    FirstGood A ↔ FirstGood B :=
  oriented_good_invariant _ _ ((root_orthogonal_dimension_one_iff q A B).mp h)

theorem first_good_density (hb : 4≤b) (hc : 4≤ c) :
    Real.exp (-4)/(72*(Nat.card K:ℝ)) ≤ density (FirstGood (K:=K) (b:=b) (c:=c)) := by
  have h := density_pullback (matrixEquiv (K:=K) (b:=b) (c:=c)) OrientedGood
  change density (FirstGood (K:=K) (b:=b) (c:=c))=density OrientedGood at h
  rw [h]
  exact oriented_good_density hb hc

end Mathproof.Problem18OrthogonalTensorBoundaryDensity20260930
end
end

-- Module 223/1686: Mathproof.Meta.Problem18UnitaryTensorBoundaryDensity20260930
section
noncomputable section
namespace Mathproof.Problem18UnitaryTensorBoundaryDensity20260930
open Matrix Problem18OrthogonalAssembly
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18DimensionOnePermutation20260930
open Mathproof.Problem18OrthogonalTensorBoundaryDensity20260930
open Mathproof.Problem18UnitaryBoundaryDensity20260930
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] {a b c : ℕ}

def OrientedGood (A : Matrix (Fin c) (Fin b) K) : Prop :=
  if b≤ c then UnitaryGood A else UnitaryGood A.transpose

theorem equivalent_transpose (A B : Matrix (Fin c) (Fin b) K)
    (h : MatrixUnitaryEquivalent A B) : MatrixUnitaryEquivalent A.transpose B.transpose := by
  obtain ⟨R,Q,hR,hQ,he⟩ := h
  refine ⟨Q.transpose,R.transpose,unitary_transpose _ hQ,unitary_transpose _ hR,?_⟩
  rw [← he,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc]

theorem oriented_good_invariant (A B : Matrix (Fin c) (Fin b) K)
    (h : MatrixUnitaryEquivalent A B) : OrientedGood A ↔ OrientedGood B := by
  unfold OrientedGood
  split_ifs
  · exact unitary_good_invariant A B h
  · exact unitary_good_invariant _ _ (equivalent_transpose A B h)

theorem good_density_of_le (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (hbc : b≤ c) (hb : 2≤b) :
    Real.exp (-72)/324≤density (UnitaryGood (K:=K) (b:=b) (c:=c)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hbc
  exact unitary_good_density_card hcard hstar b m hb

theorem oriented_good_density (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (hb : 2≤b) (hc : 2≤ c) :
    Real.exp (-72)/324≤density (OrientedGood (K:=K) (b:=b) (c:=c)) := by
  by_cases hbc : b≤ c
  · have he : OrientedGood (K:=K) (b:=b) (c:=c)=UnitaryGood := by
      funext A
      exact if_pos hbc
    rw [he]
    exact good_density_of_le hcard hstar hbc hb
  · have he : OrientedGood (K:=K) (b:=b) (c:=c)=
        (fun A => UnitaryGood (transposeEquiv (K:=K) (b:=b) (c:=c) A)) := by
      funext A
      exact if_neg hbc
    rw [he,density_pullback]
    exact good_density_of_le hcard hstar (le_of_not_ge hbc) hc

def FirstGood (A : RectTensor 1 b c K) : Prop := OrientedGood (matrixOf A)

theorem first_good_invariant (q : ℕ) (hstar : ∀ x : K,star x=x^q)
    (A B : RectTensor 1 b c K)
    (h : Mathproof.Problem18AllFormatRoot20260930.equivalent true q A B) :
    FirstGood A ↔ FirstGood B :=
  oriented_good_invariant _ _ ((root_unitary_dimension_one_iff q hstar A B).mp h)

theorem first_good_density (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (hb : 2≤b) (hc : 2≤ c) :
    Real.exp (-72)/324≤density (FirstGood (K:=K) (b:=b) (c:=c)) := by
  have h := density_pullback (matrixEquiv (K:=K) (b:=b) (c:=c)) OrientedGood
  change density (FirstGood (K:=K) (b:=b) (c:=c))=density OrientedGood at h
  rw [h]
  exact oriented_good_density hcard hstar hb hc

end Mathproof.Problem18UnitaryTensorBoundaryDensity20260930
end
end

-- Module 224/1686: Mathproof.Meta.Problem18UnitaryRootField20260930
section
noncomputable section
namespace Mathproof.Problem18UnitaryRootField20260930
open Polynomial
open Mathproof.Problem18InvolutionNorm20260930
variable {K : Type} [Field K] [Fintype K]

/-- Actual Frobenius and fixed-field data derived from the frozen root's size condition. -/
structure UnitaryFieldData (q : ℕ) where
  automorphism : K ≃+* K
  involutive : Function.Involutive automorphism
  nontrivial : automorphism≠1
  frobenius : ∀ x,automorphism x=x^q
  fixed_card : Nat.card (fixedField automorphism)=q
  ambient_card : Nat.card K=q^2

/-- The root's unitary size hypothesis supplies the actual quadratic base field and involution. -/
theorem exists_unitaryFieldData (q : ℕ)
    (hv : Mathproof.Problem18AllFormatRoot20260930.validSize K true q) :
    Nonempty (UnitaryFieldData (K:=K) q) := by
  classical
  change (∃ p k : ℕ,p.Prime ∧ 0<k ∧ q=p^k) ∧ Fintype.card K=q*q at hv
  rcases hv with ⟨⟨p,k,hp,hk,rfl⟩,hc⟩
  have hpc : (p:K)=0 := by
    have hh := FiniteField.cast_card_eq_zero K
    simp only [hc,Nat.cast_mul,Nat.cast_pow] at hh
    exact eq_zero_of_pow_eq_zero (show (p:K)^k=0 from mul_self_eq_zero.mp hh)
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := (CharP.charP_iff_prime_eq_zero (R:=K) hp).mpr hpc
  let σ : K ≃+* K := iterateFrobeniusEquiv K p k
  have hσ (x : K) : σ x=x^(p^k) := by rfl
  have hinv : Function.Involutive σ := by
    intro x
    rw [hσ,hσ,← pow_mul,← hc]
    exact FiniteField.pow_card x
  have hq : 1<p^k := Nat.one_lt_pow hk.ne' hp.one_lt
  have hne : σ≠1 := by
    intro h
    have he (x : K) : x^(p^k)=x := by
      have hh := congrArg (fun τ : K ≃+* K => τ x) h
      change σ x=x at hh
      exact (hσ x).symm.trans hh
    have hz : (X^(p^k)-X : K[X])=0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
        (fun x => by simp only [eval_sub,eval_pow,eval_X,he,sub_self]) (by
          rw [FiniteField.X_pow_card_sub_X_natDegree_eq hq,hc]
          nlinarith)
    exact FiniteField.X_pow_card_sub_X_ne_zero hq hz
  have hfixed : Nat.card (fixedField σ)=p^k := by
    apply Nat.pow_left_injective (show (2:ℕ)≠0 by decide)
    change Nat.card (fixedField σ)^2=(p^k)^2
    rw [← card_fixedField σ hinv hne]
    simpa only [Nat.card_eq_fintype_card,pow_two] using hc
  exact ⟨⟨σ,hinv,hne,hσ,hfixed,by simpa only [Nat.card_eq_fintype_card,pow_two] using hc⟩⟩

/-- The constructed star is the literal q-th power used in the unchanged root action. -/
def UnitaryFieldData.starRing {q : ℕ} (d : UnitaryFieldData (K:=K) q) : StarRing K where
  star := d.automorphism
  star_involutive := d.involutive
  star_mul x y := (d.automorphism.map_mul x y).trans (mul_comm _ _)
  star_add := d.automorphism.map_add

theorem UnitaryFieldData.star_eq_power {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    letI : StarRing K := d.starRing
    ∀ x : K,star x=x^q := d.frobenius

theorem UnitaryFieldData.quadratic_card {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    Nat.card K=Nat.card (fixedField d.automorphism)^2 := by
  rw [d.fixed_card,d.ambient_card]

theorem UnitaryFieldData.star_eq_fixed_card {q : ℕ} (d : UnitaryFieldData (K:=K) q) :
    letI : StarRing K := d.starRing
    ∀ x : K,star x=x^Nat.card (fixedField d.automorphism) := by
  rw [d.fixed_card]
  exact d.frobenius

end Mathproof.Problem18UnitaryRootField20260930
end
end

-- Module 225/1686: Mathproof.Meta.Problem18BoundaryUniformDensity20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18BoundaryUniformDensity20261001
noncomputable section
open Matrix Problem18OrthogonalAssembly
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18DimensionOnePermutation20260930
open Mathproof.Problem18OrthogonalTensorBoundaryDensity20260930
open Mathproof.Problem18UnitaryRootField20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18AllFormatRoot20260930
variable {K : Type} [Field K] [Fintype K] {a b c : ℕ}

/-- Literal root q-Frobenius Gram; no star structure is an input to the source predicate. -/
def rawGram (unitary : Bool) (q : ℕ) (F : Matrix (Fin c) (Fin b) K) :
    Matrix (Fin b) (Fin b) K :=
  if unitary then (F.map (fun x => x^q)).transpose*F else F.transpose*F

def RawGood (unitary : Bool) (q : ℕ) (F : Matrix (Fin c) (Fin b) K) : Prop :=
  (rawGram unitary q F).det≠0 ∧ Squarefree (rawGram unitary q F).charpoly

def OrientedRawGood (unitary : Bool) (q : ℕ) (F : Matrix (Fin c) (Fin b) K) : Prop :=
  if b≤ c then RawGood unitary q F else RawGood unitary q F.transpose

def FirstRawGood (unitary : Bool) (q : ℕ) (A : RectTensor 1 b c K) : Prop :=
  OrientedRawGood unitary q (matrixOf A)

/-- One constant, selected before the field, group, placement and dimensions. -/
def boundaryConstant : ℝ := min (Real.exp (-4)/72) (Real.exp (-72)/324)

theorem boundaryConstant_pos : 0<boundaryConstant := lt_min (by positivity) (by positivity)

theorem first_orthogonal_iff (q : ℕ) (A : RectTensor 1 b c K) :
    FirstRawGood false q A ↔ FirstGood A := Iff.rfl

theorem raw_unitary_iff [StarRing K] (q : ℕ) (hstar : ∀ x : K,star x=x^q)
    (F : Matrix (Fin c) (Fin b) K) : RawGood true q F ↔ UnitaryGood F := by
  have he : (F.map (fun x => x^q)).transpose=Fᴴ := by
    ext i j
    exact (hstar (F j i)).symm
  change ((F.map (fun x => x^q)).transpose*F).det≠0 ∧
    Squarefree ((F.map (fun x => x^q)).transpose*F).charpoly ↔ _
  rw [he]
  rfl

theorem first_unitary_iff [StarRing K] (q : ℕ) (hstar : ∀ x : K,star x=x^q)
    (A : RectTensor 1 b c K) : FirstRawGood true q A ↔
      Mathproof.Problem18UnitaryTensorBoundaryDensity20260930.FirstGood A := by
  unfold FirstRawGood Mathproof.Problem18UnitaryTensorBoundaryDensity20260930.FirstGood
    OrientedRawGood Mathproof.Problem18UnitaryTensorBoundaryDensity20260930.OrientedGood
  split_ifs <;> exact raw_unitary_iff q hstar _

/-- Roadmap25, first placement: actual source density with only the frozen root size hypothesis. -/
theorem first_good_density (unitary : Bool) (q : ℕ) (hv : validSize K unitary q)
    (hb : 4≤b) (hc : 4≤ c) :
    boundaryConstant/(q:ℝ)≤density (FirstRawGood (K:=K) (b:=b) (c:=c) unitary q) := by
  cases unitary with
  | false =>
    have he : FirstRawGood (K:=K) (b:=b) (c:=c) false q=FirstGood :=
      funext (fun A => propext (first_orthogonal_iff q A))
    rw [he]
    change q=Fintype.card K at hv
    rw [hv,← Nat.card_eq_fintype_card]
    apply le_trans _ (Mathproof.Problem18OrthogonalTensorBoundaryDensity20260930.first_good_density hb hc)
    calc
      _ ≤ (Real.exp (-4)/72)/(Nat.card K:ℝ) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ = _ := by rw [div_div]
  | true =>
    let d := Classical.choice (exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    letI : Fintype (fixedField d.automorphism) := Fintype.ofFinite _
    have he : FirstRawGood (K:=K) (b:=b) (c:=c) true q=
        Mathproof.Problem18UnitaryTensorBoundaryDensity20260930.FirstGood :=
      funext (fun A => propext (first_unitary_iff q d.star_eq_power A))
    rw [he]
    have hq : (1:ℝ)≤q := by
      have hh : 1≤Nat.card (fixedField d.automorphism) := Nat.card_pos
      rw [d.fixed_card] at hh
      exact_mod_cast hh
    calc
      _ ≤ boundaryConstant := div_le_self boundaryConstant_pos.le hq
      _ ≤ Real.exp (-72)/324 := min_le_right _ _
      _ ≤ _ := Mathproof.Problem18UnitaryTensorBoundaryDensity20260930.first_good_density
        d.quadratic_card d.star_eq_fixed_card (by omega) (by omega)

end
end Mathproof.Problem18BoundaryUniformDensity20261001
end

-- Module 226/1686: Mathproof.Meta.Problem18BoundaryRawChecks20261001
section
namespace Mathproof.Problem18BoundaryRawChecks20261001
open Matrix Problem18OrthogonalAssembly
open Mathproof.Problem18BoundaryBooleanChecks20260930
open Mathproof.Problem18BoundaryUniformDensity20261001
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18DimensionOnePermutation20260930
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {a b c : ℕ}

/-- Literal executable recognizer for the source predicate counted in roadmap 25. -/
def rawCheck (unitary : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) : Bool :=
  regularCheck (if unitary then (A.map (fun x => (Mathproof.Problem18BinaryPower20260930.binaryPower x q).1)).transpose*A else A.transpose*A)

theorem rawCheck_correct (unitary : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) :
    rawCheck unitary q A=true ↔ RawGood unitary q A := by
  rw [rawCheck,regularCheck_correct]
  cases unitary <;> simp only [RawGood,rawGram,Bool.false_eq_true,Bool.true_eq,↓reduceIte,
    Mathproof.Problem18BinaryPower20260930.binaryPower_correct]

def orientedCheck (unitary : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) : Bool :=
  if b≤ c then rawCheck unitary q A else rawCheck unitary q A.transpose

theorem orientedCheck_correct (unitary : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) :
    orientedCheck unitary q A=true ↔ OrientedRawGood unitary q A := by
  unfold orientedCheck OrientedRawGood
  split_ifs <;> exact rawCheck_correct _ _ _

def firstCheck (unitary : Bool) (q : ℕ) (A : RectTensor 1 b c K) : Bool :=
  orientedCheck unitary q (matrixOf A)

theorem firstCheck_correct (unitary : Bool) (q : ℕ) (A : RectTensor 1 b c K) :
    firstCheck unitary q A=true ↔ FirstRawGood unitary q A := orientedCheck_correct _ _ _

end Mathproof.Problem18BoundaryRawChecks20261001
end

-- Module 227/1686: Mathproof.Meta.Problem18UnitaryRawQuery20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UnitaryRawQuery20261001
open Matrix
open Mathproof.Problem18BoundaryBooleanChecks20260930
open Mathproof.Problem18BoundaryRawChecks20261001
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18BinaryPower20260930
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {b c : ℕ}

/-- Frobenius is executed by binary powering of represented field elements. -/
def gram (q : ℕ) (A : Matrix (Fin c) (Fin b) K) : Matrix (Fin b) (Fin b) K :=
  (A.map (fun x => (binaryPower x q).1)).transpose*A

def queryCheck (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) : Bool :=
  rawCheck true q B && (matrixCharacteristic (gram q A)==matrixCharacteristic (gram q B))

section Star
variable [StarRing K]

theorem gram_eq (q : ℕ) (hstar : ∀ x : K,star x=x^q) (A : Matrix (Fin c) (Fin b) K) :
    gram q A=A.conjTranspose*A := by
  apply congrArg (·*A)
  apply Matrix.ext
  intro i j
  exact (binaryPower_correct (A j i) q).trans (hstar (A j i)).symm

theorem rawCheck_eq (q : ℕ) (hstar : ∀ x : K,star x=x^q) (A : Matrix (Fin c) (Fin b) K) :
    rawCheck true q A=unitarySourceCheck A := by
  change regularCheck (gram q A)=regularCheck (A.conjTranspose*A)
  rw [gram_eq q hstar]

theorem queryCheck_eq (q : ℕ) (hstar : ∀ x : K,star x=x^q) (A B : Matrix (Fin c) (Fin b) K) :
    queryCheck q A B=unitaryQueryCheck A B := by
  rw [queryCheck,rawCheck_eq q hstar,gram_eq q hstar,gram_eq q hstar]
  rfl

theorem queryCheck_correct {F : Type} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (q : ℕ) (hq : Nat.card F=q)
    (hstar : ∀ x : K,star x=x^q) (A B : Matrix (Fin c) (Fin b) K)
    (hA : rawCheck true q A=true) :
    queryCheck q A B=true ↔ MatrixUnitaryEquivalent A B := by
  rw [queryCheck_eq q hstar]
  apply unitaryQueryCheck_correct hcard
  · simpa only [hq] using hstar
  · rwa [rawCheck_eq q hstar] at hA
end Star

end Mathproof.Problem18UnitaryRawQuery20261001
end

-- Module 228/1686: Mathproof.Meta.Problem18ArrayPolynomialEval20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ArrayPolynomialEval20260930
open Matrix Polynomial CompPoly
open Mathproof.Problem18ArrayBirdCharpoly20260930
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def matrix (n : ℕ) (A : Array K) : Matrix (Fin n) (Fin n) K :=
  fun i j => BirdDet.get n A i.val j.val

@[simp] theorem matrix_arrayOf {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    matrix n (arrayOf M)=M := by
  apply Matrix.ext
  intro i j
  exact get_arrayOf M i j

/-- Store the entire Horner accumulator after each coefficient. -/
def evalList (n : ℕ) (A : Array K) : List K→Array K
  | [] => arrayOf (0 : Matrix (Fin n) (Fin n) K)
  | a::as =>
    let B := evalList n A as
    arrayOf (matrix n B * matrix n A + algebraMap K (Matrix (Fin n) (Fin n) K) a)

theorem evalList_correct (n : ℕ) (A : Array K) (xs : List K) :
    matrix n (evalList n A xs)=
      xs.foldr (fun a acc => acc*matrix n A+algebraMap K (Matrix (Fin n) (Fin n) K) a) 0 := by
  induction xs with
  | nil => simp only [evalList,matrix_arrayOf,List.foldr_nil]
  | cons a as ih => simp only [evalList,matrix_arrayOf,List.foldr_cons,ih]

/-- Concrete dense polynomial evaluation with one materialized matrix multiplication per
coefficient, in the stored array order. -/
def evaluate (n : ℕ) (A : Array K) (p : CPolynomial K) : Array K :=
  evalList n A p.val.toList

theorem evaluate_correct (n : ℕ) (A : Array K) (p : CPolynomial K) :
    matrix n (evaluate n A p)=aeval (matrix n A) p.toPoly := by
  rw [evaluate,evalList_correct,Array.foldr_toList]
  change CPolynomial.eval₂Horner (algebraMap K (Matrix (Fin n) (Fin n) K))
    (matrix n A) p=aeval (matrix n A) p.toPoly
  rw [CPolynomial.eval₂_horner_eq_eval₂,CPolynomial.eval₂_toPoly]
  rfl

end Mathproof.Problem18ArrayPolynomialEval20260930
end

-- Module 229/1686: Mathproof.Meta.Problem18ArrayMatrixPower20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ArrayMatrixPower20260930
open Matrix
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18BinaryPower20260930
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Binary matrix powering, materializing every square and optional product. -/
def powerBits (n : ℕ) (A : Array K) : List Bool→Array K×ℕ
  | [] => (arrayOf (1 : Matrix (Fin n) (Fin n) K),0)
  | b::bs =>
    let r := powerBits n A bs
    let s := arrayOf (matrix n r.1 * matrix n r.1)
    if b then (arrayOf (matrix n s * matrix n A),r.2+2) else (s,r.2+1)

def power (n : ℕ) (A : Array K) (e : ℕ) : Array K×ℕ := powerBits n A e.bits

theorem powerBits_correct (n : ℕ) (A : Array K) (bs : List Bool) :
    matrix n (powerBits n A bs).1=(matrix n A)^bitsValue bs := by
  induction bs with
  | nil => simp only [powerBits,matrix_arrayOf,bitsValue,pow_zero]
  | cons b bs ih =>
    cases b <;> simp [powerBits,matrix_arrayOf,ih,bitsValue,Nat.bit_val,
      Nat.mul_comm 2,pow_add,pow_mul,pow_two]

theorem power_correct (n : ℕ) (A : Array K) (e : ℕ) :
    matrix n (power n A e).1=(matrix n A)^e := by
  simpa only [power,bitsValue_bits] using powerBits_correct n A e.bits

end Mathproof.Problem18ArrayMatrixPower20260930
end

-- Module 230/1686: Mathproof.Meta.Problem18KrylovCandidate20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18KrylovCandidate20260930
open Polynomial Matrix
open Mathproof.Problem18PfaffianSimplePrimary20260930
open Mathproof.Problem18KrylovBoundary20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18BoundaryIsometryAssembly20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- The concrete n-column Krylov matrix in the ordinary coordinate basis. -/
def krylovMatrix (S : Module.End K (Fin n→K)) (v : Fin n→K) : Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix (Polynomial.degreeLT.basis K n) (Pi.basisFun K (Fin n)) (cyclicEvalMap S v n)

/-- The abstract evaluation-map definition is exactly the finite power-column algorithm. -/
theorem krylovMatrix_apply (S : Module.End K (Fin n→K)) (v : Fin n→K) (i j : Fin n) :
    krylovMatrix S v i j=((S^j.val) v) i := by
  simp only [krylovMatrix,LinearMap.toMatrix_apply,Pi.basisFun_repr]
  change ((aeval S ((Polynomial.degreeLT.basis K n j):K[X])) v) i=((S^j.val) v) i
  rw [Polynomial.degreeLT.basis_val,aeval_X_pow]

theorem krylovMatrix_isUnit_det (S : Module.End K (Fin n→K)) (v : Fin n→K)
    (hv : PolynomiallyCyclic S v) : IsUnit (krylovMatrix S v).det := by
  have hb := (polynomiallyCyclic_iff_cyclicEvalMap_bijective S v).mp hv
  have hd : Module.finrank K (Fin n→K)=n := by simp
  rw [hd] at hb
  let E := LinearEquiv.ofBijective (cyclicEvalMap S v n) hb
  exact E.isUnit_det (Polynomial.degreeLT.basis K n) (Pi.basisFun K (Fin n))

/-- A specified cyclic-vector image forces the intertwiner to equal one explicit matrix product. -/
theorem intertwiner_eq_krylov_candidate (S R : Module.End K (Fin n→K))
    (v w : Fin n→K) (hv : PolynomiallyCyclic S v)
    (T : (Fin n→K) ≃ₗ[K] (Fin n→K))
    (hT : ∀ x,T (S x)=R (T x)) (htv : T v=w) :
    LinearMap.toMatrix' T.toLinearMap=krylovMatrix R w*(krylovMatrix S v)⁻¹ := by
  have he : T.toLinearMap.comp (cyclicEvalMap S v n)=cyclicEvalMap R w n := by
    apply LinearMap.ext
    intro p
    change T ((aeval S p.val) v)=(aeval R p.val) w
    rw [intertwiner_aeval T S R hT,htv]
  have hm := LinearMap.toMatrix_comp (Polynomial.degreeLT.basis K n)
    (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) T.toLinearMap (cyclicEvalMap S v n)
  rw [he] at hm
  have hmat : LinearMap.toMatrix' T.toLinearMap*krylovMatrix S v=krylovMatrix R w := by
    simpa only [krylovMatrix,LinearMap.toMatrix_eq_toMatrix'] using hm.symm
  rw [← hmat,Matrix.mul_nonsing_inv_cancel_right _ _ (krylovMatrix_isUnit_det S v hv)]

end Mathproof.Problem18KrylovCandidate20260930
end
end

-- Module 231/1686: Mathproof.Meta.Problem18ArrayKrylov20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ArrayKrylov20261001
open Matrix
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18ArrayMatrixPower20260930
open Mathproof.Problem18KrylovCandidate20260930
variable {K : Type*} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Every requested column uses bounded binary powering on materialized arrays. -/
def krylov (n : ℕ) (A : Array K) (v : Fin n→K) : Array K :=
  arrayOf (fun i j : Fin n => (matrix n (power n A j.val).1 *ᵥ v) i)

theorem krylov_size (n : ℕ) (A : Array K) (v : Fin n→K) :
    (krylov n A v).size=n*n := arrayOf_size _

theorem krylov_correct (n : ℕ) (A : Array K) (v : Fin n→K) :
    matrix n (krylov n A v)=krylovMatrix (matrix n A).toLin' v := by
  rw [krylov,matrix_arrayOf]
  apply Matrix.ext
  intro i j
  rw [power_correct,krylovMatrix_apply,← Matrix.toLin'_pow]
  rfl

theorem determinant_matrix (n : ℕ) (A : Array K) (hA : A.size=n*n) :
    determinant n A=(matrix n A).det := by
  rw [determinant_correct A hA,Matrix.ofArray_eq_of_getD]
  rfl

def cyclicCheck {n : ℕ} (S : Matrix (Fin n) (Fin n) K) (v : Fin n→K) : Bool :=
  decide (determinant n (krylov n (arrayOf S) v)≠0)

theorem cyclicCheck_correct {n : ℕ} (S : Matrix (Fin n) (Fin n) K) (v : Fin n→K) :
    cyclicCheck S v=true ↔ (krylovMatrix S.toLin' v).det≠0 := by
  rw [cyclicCheck,decide_eq_true_eq,determinant_matrix _ _ (krylov_size _ _ _),
    krylov_correct,matrix_arrayOf]

/-- Concrete inverse-based candidate, used after the Krylov determinant trial succeeds. -/
def candidate (n : ℕ) (A B : Array K) (v w : Fin n→K) : Array K :=
  let X := krylov n A v
  let Y := krylov n B w
  arrayOf (matrix n Y * matrix n (inverse n X))

theorem matrix_inverse (n : ℕ) (A : Array K) (hA : A.size=n*n) :
    matrix n (inverse n A)=(matrix n A)⁻¹ := by
  have h := inverse_correct A hA
  have hg (B : Array K) (hB : B.size=n*n) : Matrix.ofArray B hB=matrix n B := by
    rw [Matrix.ofArray_eq_of_getD]
    rfl
  rw [hg,hg] at h
  exact h

theorem candidate_correct (n : ℕ) (A B : Array K) (v w : Fin n→K) :
    matrix n (candidate n A B v w)=
      krylovMatrix (matrix n B).toLin' w*(krylovMatrix (matrix n A).toLin' v)⁻¹ := by
  rw [candidate,matrix_arrayOf,matrix_inverse n _ (krylov_size _ _ _),
    krylov_correct,krylov_correct]

end Mathproof.Problem18ArrayKrylov20261001
end

-- Module 232/1686: Mathproof.Meta.Problem18BoundaryMarkerChecks20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BoundaryMarkerChecks20260930
open Matrix Problem18MarkedRecovery20260929
variable {K M V : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V]

/-- Left inverses give explicit coordinates and residuals for the marked column. -/
theorem augment_kernel_coordinates (C : M→ₗ[K] V) (L : V→ₗ[K] M)
    (hL : ∀ x,L (C x)=x) (e : V) (x : M×K) :
    x∈LinearMap.ker (augment C e) ↔
      x.1=-(x.2 • L e) ∧ x.2 • (e-C (L e))=0 := by
  constructor
  · intro hx
    have hh := congrArg L (LinearMap.mem_ker.mp hx)
    change L (C x.1+x.2 • e)=L 0 at hh
    simp only [map_add,map_smul,map_zero,hL] at hh
    have hc : x.1=-(x.2 • L e) := eq_neg_of_add_eq_zero_left hh
    refine ⟨hc,?_⟩
    have hh := LinearMap.mem_ker.mp hx
    change C x.1+x.2 • e=0 at hh
    simpa only [hc,map_neg,map_smul,smul_sub,sub_eq_add_neg,smul_add,smul_neg,add_comm] using hh
  · rintro ⟨hc,hr⟩
    change C x.1+x.2 • e=0
    simpa only [hc,map_neg,map_smul,smul_sub,sub_eq_add_neg,smul_add,smul_neg,add_comm] using hr

/-- A marker outside the image makes the augmented map injective. -/
theorem augment_kernel_trivial (C : M→ₗ[K] V) (L : V→ₗ[K] M)
    (hL : ∀ x,L (C x)=x) (e : V) (hr : e-C (L e)≠0) (x : M×K) :
    x∈LinearMap.ker (augment C e) ↔ x=0 := by
  rw [augment_kernel_coordinates C L hL]
  constructor
  · rintro ⟨hc,hh⟩
    have ht : x.2=0 := (smul_eq_zero.mp hh).resolve_right hr
    apply Prod.ext
    · change x.1=0
      simpa only [ht,zero_smul,neg_zero] using hc
    · exact ht
  · rintro rfl
    simp

/-- Exact augmented-kernel equality is a finite collection of coordinate and residual
zero tests. It retains the characteristic-two canonical marker without Gaussian elimination. -/
theorem augment_kernel_eq_iff (C D : M→ₗ[K] V) (L R : V→ₗ[K] M)
    (hL : ∀ x,L (C x)=x) (hR : ∀ x,R (D x)=x) (e : V) :
    LinearMap.ker (augment C e)=LinearMap.ker (augment D e) ↔
      ((e-C (L e)=0) ↔ (e-D (R e)=0)) ∧
      (e-C (L e)=0 → L e=R e) := by
  have hC : (-L e,1)∈LinearMap.ker (augment C e) ↔ e-C (L e)=0 := by
    rw [augment_kernel_coordinates C L hL]
    simp
  have hD : (-R e,1)∈LinearMap.ker (augment D e) ↔ e-D (R e)=0 := by
    rw [augment_kernel_coordinates D R hR]
    simp
  constructor
  · intro hk
    have hf (hc : e-C (L e)=0) : e-D (R e)=0 ∧ L e=R e := by
      have hm := hC.mpr hc
      rw [hk,augment_kernel_coordinates D R hR] at hm
      simpa only [one_smul,neg_inj] using And.intro hm.2 hm.1
    refine ⟨⟨fun h => (hf h).1,?_⟩,fun h => (hf h).2⟩
    intro hd
    have hm := hD.mpr hd
    rw [← hk,augment_kernel_coordinates C L hL] at hm
    simpa only [one_smul] using hm.2
  · rintro ⟨hr,hu⟩
    ext x
    by_cases hc : e-C (L e)=0
    · rw [augment_kernel_coordinates C L hL,augment_kernel_coordinates D R hR,
        hc,hr.mp hc,hu hc]
    · rw [augment_kernel_trivial C L hL e hc,
        augment_kernel_trivial D R hR e (mt hr.mpr hc)]

section Matrix
variable {b c : ℕ}

def gramLeftInverse (C : Matrix (Fin c) (Fin b) K) :
    (Fin c→K)→ₗ[K](Fin b→K) := ((C.transpose*C)⁻¹*C.transpose).toLin'

theorem gramLeftInverse_apply (C : Matrix (Fin c) (Fin b) K)
    (hC : (C.transpose*C).det≠0) (x : Fin b→K) :
    gramLeftInverse C (C.toLin' x)=x := by
  change ((C.transpose*C)⁻¹*C.transpose)*ᵥ(C*ᵥx)=x
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC),Matrix.one_mulVec]

/-- The actual rectangular marker clause uses only matrix multiplication, inverse,
and equality. Inverse is implemented by the audited materialized Bird routine. -/
theorem matrix_augment_kernel_eq_iff (C D : Matrix (Fin c) (Fin b) K)
    (hC : (C.transpose*C).det≠0) (hD : (D.transpose*D).det≠0) (e : Fin c→K) :
    LinearMap.ker (augment C.toLin' e)=LinearMap.ker (augment D.toLin' e) ↔
      ((e-C*ᵥgramLeftInverse C e=0) ↔ (e-D*ᵥgramLeftInverse D e=0)) ∧
      (e-C*ᵥgramLeftInverse C e=0 → gramLeftInverse C e=gramLeftInverse D e) :=
  augment_kernel_eq_iff C.toLin' D.toLin' (gramLeftInverse C) (gramLeftInverse D)
    (gramLeftInverse_apply C hC) (gramLeftInverse_apply D hD) e
end Matrix

end Mathproof.Problem18BoundaryMarkerChecks20260930
end
end

-- Module 233/1686: Mathproof.Meta.Problem18CharTwoBoundaryDecision20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CharTwoBoundaryDecision20260930
open Matrix
open Mathproof.Problem18KrylovCandidate20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18CharTwoCanonicalCyclic20260930
open Mathproof.Problem18CharTwoOrthogonalColumn20260930
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18FinalFactor20260930
open Problem18OrthogonalAssembly
variable {K : Type} [Field K] [Fintype K] [CharP K 2] {b c : ℕ}
attribute [local instance] starRingOfComm

/-- In characteristic two the deterministic all-ones vector is cyclic for every actual
symmetric matrix with squarefree characteristic polynomial. -/
theorem symmetric_ones_cyclic (M : Matrix (Fin b) (Fin b) K)
    (hm : M.IsSymm) (hs : Squarefree M.charpoly) :
    PolynomiallyCyclic M.toLin' (fun _ => 1) := by
  have hself : Mathproof.Meta.Problem18SpectralBlocks20260930.IsSelfAdjointFor
      (standardForm b) M.toLin' := by
    intro x y
    simp only [standardForm,Matrix.toBilin'_apply',Matrix.one_mulVec]
    change (M*ᵥx) ⬝ᵥ y=x ⬝ᵥ (M*ᵥy)
    have hh := Matrix.dotProduct_transpose_mulVec M y x
    rw [hm] at hh
    exact (dotProduct_comm _ _).trans hh
  have he : Problem18CharTwoMarkedWitt20260929.canonicalVector (standardForm (K:=K) b)
      (standardForm_nondegenerate b) (standardForm_symm b)=(fun _ => 1) := by
    have ht : (2:K)=0 := CharP.cast_eq_zero K 2
    have hh := standardMarker_eq_one (K:=K) b
    simpa only [standardMarker,Problem18FiniteSymmetricRecovery20260929.recoveryMarker,dif_pos ht] using hh
  rw [← he]
  apply canonicalMarker_polynomiallyCyclic M.toLin' (standardForm b)
    (standardForm_symm b) (standardForm_nondegenerate b) hself
  simpa only [Matrix.charpoly_toLin'] using hs

def boundaryCandidate (F G : Matrix (Fin c) (Fin b) K) : Matrix (Fin b) (Fin b) K :=
  krylovMatrix (F.transpose*F).toLin' (fun _ => 1)*
    (krylovMatrix (G.transpose*G).toLin' (fun _ => 1))⁻¹

/-- Exact matrix equivalence is a finite list of checks on a single explicit candidate.
The augmented-kernel clause retains the characteristic-two rectangular marker. -/
theorem charTwo_boundary_iff_candidate_checks (F G : Matrix (Fin c) (Fin b) K)
    (hF : OrthogonalGood F) :
    MatrixOrthogonalEquivalent F G ↔
      (krylovMatrix (G.transpose*G).toLin' (fun _ => 1)).det≠0 ∧
      IsOrthogonal (boundaryCandidate F G) ∧
      LinearMap.ker (Problem18MarkedRecovery20260929.augment (F*boundaryCandidate F G).toLin'
        (standardMarker c))=
      LinearMap.ker (Problem18MarkedRecovery20260929.augment G.toLin' (standardMarker c)) ∧
      (boundaryCandidate F G).transpose*(F.transpose*F)*boundaryCandidate F G=G.transpose*G := by
  constructor
  · intro h
    have hG := (orthogonal_good_invariant F G h).mp hF
    have hcyc : PolynomiallyCyclic (G.transpose*G).toLin' (fun _ => 1) :=
      symmetric_ones_cyclic _ (by simp [Matrix.IsSymm,Matrix.transpose_mul]) hG.2
    obtain ⟨Q,hQ,hker,hgram⟩ := (orthogonal_boundary_recovery F G).mp h
    let T := orthogonalEquiv Q hQ
    have hcomm : Q*(G.transpose*G)=(F.transpose*F)*Q := by
      rw [← hgram,← Matrix.mul_assoc,← Matrix.mul_assoc,
        show Q*Q.transpose=1 from mul_eq_one_comm.mp hQ,Matrix.one_mul]
    have hT : ∀ x,T ((G.transpose*G).toLin' x)=(F.transpose*F).toLin' (T x) := by
      intro x
      change Q*ᵥ((G.transpose*G)*ᵥx)=(F.transpose*F)*ᵥ(Q*ᵥx)
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hcomm]
    have hTv : T (fun _ => 1)=fun _ => 1 :=
      orthogonal_fixes_one ⟨Q,Matrix.mem_unitaryGroup_iff'.mpr hQ⟩
    have he := intertwiner_eq_krylov_candidate (G.transpose*G).toLin' (F.transpose*F).toLin'
      (fun _ => 1) (fun _ => 1) hcyc T hT hTv
    have heq : Q=boundaryCandidate F G := by
      simpa only [T,orthogonalEquiv,LinearMap.toMatrix'_toLin',boundaryCandidate] using he
    rw [← heq]
    exact ⟨(isUnit_iff_ne_zero.mp (krylovMatrix_isUnit_det _ _ hcyc)),hQ,hker,hgram⟩
  · rintro ⟨_,hQ,hker,hgram⟩
    exact (orthogonal_boundary_recovery F G).mpr ⟨boundaryCandidate F G,hQ,hker,hgram⟩

end Mathproof.Problem18CharTwoBoundaryDecision20260930
end
end

-- Module 234/1686: Mathproof.Meta.Problem18CharTwoBooleanQuery20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CharTwoBooleanQuery20261001
open Matrix
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18ArrayKrylov20261001
open Mathproof.Problem18BoundaryMarkerChecks20260930
open Mathproof.Problem18BoundaryBooleanChecks20260930
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18CharTwoBoundaryDecision20260930
open Mathproof.Problem18FinalFactor20260930
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {b c : ℕ}

def leftInverseMatrix (C : Matrix (Fin c) (Fin b) K) : Matrix (Fin b) (Fin c) K :=
  matrix b (inverse b (arrayOf (C.transpose*C)))*C.transpose

theorem leftInverseMatrix_correct (C : Matrix (Fin c) (Fin b) K) :
    (leftInverseMatrix C).toLin'=gramLeftInverse C := by
  rw [leftInverseMatrix,matrix_inverse _ _ (arrayOf_size _),matrix_arrayOf]
  rfl

/-- The marked-column condition is implemented by residual and coordinate comparisons. -/
def markerCheck (C D : Matrix (Fin c) (Fin b) K) (e : Fin c→K) : Bool :=
  let x := leftInverseMatrix C*ᵥe
  let y := leftInverseMatrix D*ᵥe
  decide (((e-C*ᵥx=0) ↔ (e-D*ᵥy=0)) ∧ (e-C*ᵥx=0 → x=y))

theorem markerCheck_correct (C D : Matrix (Fin c) (Fin b) K)
    (hC : (C.transpose*C).det≠0) (hD : (D.transpose*D).det≠0) (e : Fin c→K) :
    markerCheck C D e=true ↔
      LinearMap.ker (Problem18MarkedRecovery20260929.augment C.toLin' e)=
      LinearMap.ker (Problem18MarkedRecovery20260929.augment D.toLin' e) := by
  rw [markerCheck,decide_eq_true_eq,matrix_augment_kernel_eq_iff C D hC hD e]
  have h (M : Matrix (Fin c) (Fin b) K) : leftInverseMatrix M*ᵥe=gramLeftInverse M e := by
    exact congrArg (fun L : (Fin c→K)→ₗ[K](Fin b→K) => L e) (leftInverseMatrix_correct M)
  rw [h,h]

def explicitCandidate (A B : Matrix (Fin c) (Fin b) K) : Matrix (Fin b) (Fin b) K :=
  matrix b (candidate b (arrayOf (B.transpose*B)) (arrayOf (A.transpose*A))
    (fun _ => 1) (fun _ => 1))

theorem explicitCandidate_correct (A B : Matrix (Fin c) (Fin b) K) :
    explicitCandidate A B=boundaryCandidate A B := by
  rw [explicitCandidate,candidate_correct,matrix_arrayOf,matrix_arrayOf]
  rfl

/-- A deterministic query in characteristic two, including the rectangular canonical marker. -/
def queryCheck (A B : Matrix (Fin c) (Fin b) K) : Bool :=
  let Q := explicitCandidate A B
  orthogonalSourceCheck B && decide (Q.transpose*Q=1) &&
    markerCheck (A*Q) B (fun _ => 1) &&
    decide (Q.transpose*(A.transpose*A)*Q=B.transpose*B)

theorem queryCheck_correct [CharP K 2] (A B : Matrix (Fin c) (Fin b) K)
    (hA : orthogonalSourceCheck A=true) :
    queryCheck A B=true ↔ MatrixOrthogonalEquivalent A B := by
  have hAg := (orthogonalSourceCheck_correct A).mp hA
  have hmark : standardMarker (K:=K) c=(fun _ => 1) :=
    Mathproof.Problem18CharTwoOrthogonalColumn20260930.standardMarker_eq_one c
  constructor
  · intro h
    simp only [queryCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hB,hQ⟩,hM⟩,hG⟩ := h
    have hBg := (orthogonalSourceCheck_correct B).mp hB
    have hC : ((A*explicitCandidate A B).transpose*(A*explicitCandidate A B)).det≠0 := by
      have he : (A*explicitCandidate A B).transpose*(A*explicitCandidate A B)=B.transpose*B := by
        simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hG
      rw [he]
      exact hBg.1
    have hm := (markerCheck_correct _ _ hC hBg.1 _).mp hM
    apply (orthogonal_boundary_recovery A B).mpr
    exact ⟨explicitCandidate A B,hQ,by simpa only [hmark] using hm,hG⟩
  · intro h
    have hBg := (orthogonal_good_invariant A B h).mp hAg
    obtain ⟨_,hQ,hM,hG⟩ := (charTwo_boundary_iff_candidate_checks A B hAg).mp h
    have hC : ((A*explicitCandidate A B).transpose*(A*explicitCandidate A B)).det≠0 := by
      rw [explicitCandidate_correct]
      have he : (A*boundaryCandidate A B).transpose*(A*boundaryCandidate A B)=B.transpose*B := by
        simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hG
      rw [he]
      exact hBg.1
    have hm : markerCheck (A*explicitCandidate A B) B (fun _ => 1)=true :=
      (markerCheck_correct _ _ hC hBg.1 _).mpr (by
        simpa only [explicitCandidate_correct,hmark] using hM)
    simp only [queryCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨(orthogonalSourceCheck_correct B).mpr hBg,
      by simpa only [explicitCandidate_correct,Problem18OrthogonalAssembly.IsOrthogonal] using hQ⟩,hm⟩,
      by simpa only [explicitCandidate_correct] using hG⟩

end Mathproof.Problem18CharTwoBooleanQuery20261001
end

-- Module 235/1686: Mathproof.Meta.Problem18OddCyclicFormDecision20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18OddCyclicFormDecision20260930
open Polynomial
open Mathproof.Problem18KrylovCandidate20260930
open Mathproof.Problem18KrylovBoundary20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18PfaffianSimplePrimary20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- Equal characteristic polynomials and two actual cyclic vectors construct an intertwiner
whose coordinate matrix is the explicit Krylov product. -/
theorem krylov_candidate_intertwines (S R : Module.End K (Fin n→K))
    (v w : Fin n→K) (hv : PolynomiallyCyclic S v) (hw : PolynomiallyCyclic R w)
    (hχ : S.charpoly=R.charpoly) :
    ∃ T : (Fin n→K) ≃ₗ[K] (Fin n→K),
      (∀ x,T (S x)=R (T x)) ∧ T v=w ∧
      LinearMap.toMatrix' T.toLinearMap=krylovMatrix R w*(krylovMatrix S v)⁻¹ := by
  have hd : Module.finrank K (Fin n→K)=n := by simp
  have hvs := (polynomiallyCyclic_iff_cyclicEvalMap_bijective S v).mp hv
  have hws := (polynomiallyCyclic_iff_cyclicEvalMap_bijective R w).mp hw
  rw [hd] at hvs hws
  let E := LinearEquiv.ofBijective (cyclicEvalMap S v n) hvs
  let F := LinearEquiv.ofBijective (cyclicEvalMap R w n) hws
  let T := E.symm.trans F
  have hcommon (p : K[X]) : T ((aeval S p) v)=(aeval R p) w := by
    have hdeg : p %ₘ S.charpoly∈Polynomial.degreeLT K n := by
      rw [Polynomial.mem_degreeLT]
      have hh := degree_modByMonic_lt p S.charpoly_monic
      simpa only [degree_eq_natDegree S.charpoly_monic.ne_zero,S.charpoly_natDegree,hd] using hh
    let q : Polynomial.degreeLT K n := ⟨p %ₘ S.charpoly,hdeg⟩
    have hEq : E q=(aeval S p) v := by
      change (aeval S (p %ₘ S.charpoly)) v=(aeval S p) v
      rw [aeval_modByMonic_eq_self_of_root S.aeval_self_charpoly]
    have hFq : F q=(aeval R p) w := by
      change (aeval R (p %ₘ S.charpoly)) w=(aeval R p) w
      rw [hχ,aeval_modByMonic_eq_self_of_root R.aeval_self_charpoly]
    change F (E.symm ((aeval S p) v))=(aeval R p) w
    rw [← hEq,E.symm_apply_apply,hFq]
  have hT : ∀ x,T (S x)=R (T x) := by
    intro x
    obtain ⟨p,rfl⟩ := hv x
    have he : S ((aeval S p) v)=(aeval S (X*p)) v := by
      simp only [aeval_mul,aeval_X,Module.End.mul_apply]
    rw [he,hcommon,hcommon]
    simp only [aeval_mul,aeval_X,Module.End.mul_apply]
  have hTv : T v=w := by simpa only [map_one,Module.End.one_apply] using hcommon 1
  exact ⟨T,hT,hTv,intertwiner_eq_krylov_candidate S R v w hv T hT hTv⟩

section Commutant
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A commuting linear map commutes with every polynomial evaluation. -/
theorem commuting_aeval (S D : Module.End K V) (hD : ∀ x,D (S x)=S (D x))
    (p : K[X]) (x : V) : D ((aeval S p) x)=(aeval S p) (D x) := by
  have hp (n : ℕ) (v : V) : D ((S^n) v)=(S^n) (D v) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ',Module.End.mul_apply,hD,ih]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [aeval_add,LinearMap.add_apply,map_add,ihp,ihq]
  | monomial n a =>
    simp only [aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,map_smul,hp]

/-- An actual cyclic vector determines the whole commutant by a unique degree-bounded polynomial.
The coefficients are recovered by the same finite Krylov linear system. -/
theorem cyclic_commutant_polynomial (S D : Module.End K V) (v : V)
    (hv : PolynomiallyCyclic S v) (hD : ∀ x,D (S x)=S (D x)) :
    ∃! p : Polynomial.degreeLT K (Module.finrank K V),aeval S p.val=D := by
  have hbij := (polynomiallyCyclic_iff_cyclicEvalMap_bijective S v).mp hv
  obtain ⟨p,hp⟩ := hbij.surjective (D v)
  have he : aeval S p.val=D := by
    apply LinearMap.ext
    intro x
    obtain ⟨q,rfl⟩ := hv x
    have hc : (aeval S p.val)*(aeval S q)=(aeval S q)*(aeval S p.val) := by
      rw [← map_mul,← map_mul,mul_comm]
    change ((aeval S p.val)*(aeval S q)) v=D ((aeval S q) v)
    rw [hc]
    change (aeval S q) ((aeval S p.val) v)=D ((aeval S q) v)
    rw [show (aeval S p.val) v=D v from hp,commuting_aeval S D hD]
  refine ⟨p,he,?_⟩
  intro q hq
  apply hbij.injective
  change (aeval S q.val) v=(aeval S p.val) v
  rw [hq,he]

/-- A cyclic operator has precisely its characteristic polynomial as annihilator generator. -/
theorem cyclic_aeval_zero_iff (S : Module.End K V) (v : V)
    (hv : PolynomiallyCyclic S v) (p : K[X]) :
    aeval S p=0 ↔ S.charpoly ∣ p := by
  constructor
  · intro hp
    have hd : p %ₘ S.charpoly∈Polynomial.degreeLT K (Module.finrank K V) := by
      rw [Polynomial.mem_degreeLT]
      have hh := degree_modByMonic_lt p S.charpoly_monic
      simpa only [degree_eq_natDegree S.charpoly_monic.ne_zero,S.charpoly_natDegree] using hh
    let r : Polynomial.degreeLT K (Module.finrank K V) := ⟨p %ₘ S.charpoly,hd⟩
    have hr : cyclicEvalMap S v (Module.finrank K V) r=
        cyclicEvalMap S v (Module.finrank K V) 0 := by
      change (aeval S (p %ₘ S.charpoly)) v=(aeval S 0) v
      rw [aeval_modByMonic_eq_self_of_root S.aeval_self_charpoly,hp,map_zero]
    have he := ((polynomiallyCyclic_iff_cyclicEvalMap_bijective S v).mp hv).injective hr
    apply (modByMonic_eq_zero_iff_dvd S.charpoly_monic).mp
    exact congrArg Subtype.val he
  · intro hp
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hp S.aeval_self_charpoly

/-- Divisibility by a squarefree characteristic divisor is exactly an actual kernel-containment test. -/
theorem cyclic_divisor_kernel_iff (S : Module.End K V) (v : V)
    (hv : PolynomiallyCyclic S v) (hs : Squarefree S.charpoly)
    (g p : K[X]) (hg : g ∣ S.charpoly) :
    LinearMap.ker (aeval S g) ≤ LinearMap.ker (aeval S p) ↔ g ∣ p := by
  constructor
  · intro hk
    obtain ⟨q,hq⟩ := hg
    have hc : IsCoprime g q := isRelPrime_iff_isCoprime.mp
      (squarefree_mul_iff.mp (hq ▸ hs)).1
    have hpq : aeval S (p*q)=0 := by
      apply LinearMap.ext
      intro x
      change (aeval S (p*q)) x=0
      rw [aeval_mul,Module.End.mul_apply]
      apply hk
      change (aeval S g) ((aeval S q) x)=0
      rw [← Module.End.mul_apply,← aeval_mul,← hq,S.aeval_self_charpoly]
      rfl
    have hd := (cyclic_aeval_zero_iff S v hv (p*q)).mp hpq
    exact hc.dvd_of_dvd_mul_right ((show g ∣ S.charpoly from ⟨q,hq⟩).trans hd)
  · rintro ⟨q,hq⟩ x hx
    change (aeval S p) x=0
    rw [hq,mul_comm,aeval_mul,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]

end Commutant

end Mathproof.Problem18OddCyclicFormDecision20260930

noncomputable section
namespace Mathproof.Problem18OddCyclicFormDecision20260930
open Polynomial UniqueFactorizationMonoid
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18DistinctDegreeSquare20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Primary square conditions lift to a single polynomial square by actual CRT.
This is a correctness theorem; the decision procedure uses only Frobenius/gcd tests. -/
theorem primarySquares_iff_square_mod (f a : K[X]) (hm : f.Monic) (hs : Squarefree f) :
    PrimarySquares f a ↔ ∃ r : K[X],f ∣ a-r^2 := by
  classical
  constructor
  · intro h
    let I := FactorIndex f
    let g (i : I) := i.val
    letI (i : I) : Fact (Irreducible (g i)) := ⟨factor_irreducible f i⟩
    have hc : Pairwise (fun i j : I => IsCoprime (g i) (g j)) := by
      intro i j hij
      apply (factor_irreducible f i).coprime_iff_not_dvd.mpr
      intro hd
      have he := Polynomial.eq_of_monic_of_associated (factor_monic f i) (factor_monic f j)
        (((factor_irreducible f i).dvd_irreducible_iff_associated (factor_irreducible f j)).mp hd)
      exact hij (Subtype.ext he)
    have hz (i : I) : ∃ z : AdjoinRoot (g i),aeval (AdjoinRoot.root (g i)) a=z*z :=
      h (g i) (factor_irreducible f i)
        (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp i.property))
    choose z hz using hz
    have hcI : Pairwise (fun i j : I => IsCoprime
        (Ideal.span ({g i}:Set K[X])) (Ideal.span ({g j}:Set K[X]))) := by
      intro i j hij
      exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hij)
    obtain ⟨r,hr⟩ := Ideal.pi_quotient_surjective hcI z
    refine ⟨r,?_⟩
    rw [factor_product f hm hs]
    apply Fintype.prod_dvd_of_coprime hc
    intro i
    apply (aeval_root_zero_iff (g i) _).mp
    have hri : aeval (AdjoinRoot.root (g i)) r=z i := by
      rw [AdjoinRoot.aeval_eq]
      exact hr i
    simp only [map_sub,map_pow,map_mul,hri,hz,pow_two,sub_self]
  · rintro ⟨r,hr⟩ p hp hpf
    have hh := (aeval_root_zero_iff p (a-r^2)).mpr (hpf.trans hr)
    refine ⟨aeval (AdjoinRoot.root p) r,?_⟩
    simpa only [map_sub,map_pow,map_mul,sub_eq_zero,pow_two] using hh

/-- Factor-free bounded Frobenius tests are exactly a square in the polynomial quotient. -/
theorem frobeniusTests_iff_square_mod (f a : K[X]) (hm : f.Monic) (hs : Squarefree f)
    (hcop : IsCoprime f a) (hchar : ringChar K≠2) :
    FrobeniusSquareTests f a ↔ ∃ r : K[X],f ∣ a-r^2 :=
  (primarySquares_iff_frobeniusSquareTests f a hs hm.ne_zero hcop hchar).symm.trans
    (primarySquares_iff_square_mod f a hm hs)

/-- Injectivity of the actual polynomial operator supplies the coprimality needed by the tests. -/
theorem injective_aeval_coprime {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Module.End K V) (a : K[X])
    (hs : Squarefree S.charpoly) (ha : Function.Injective (aeval S a)) :
    IsCoprime S.charpoly a := by
  classical
  rw [factor_product S.charpoly S.charpoly_monic hs]
  apply IsCoprime.prod_left
  intro i _
  apply (factor_irreducible S.charpoly i).coprime_iff_not_dvd.mpr
  intro hd
  apply Mathproof.Problem18PrimaryNonzeroBoundary20260930.primary_kernel_ne_bot S i.val
    (factor_irreducible S.charpoly i)
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp i.property))
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply ha
  rw [map_zero]
  obtain ⟨p,hp⟩ := hd
  rw [hp,mul_comm,aeval_mul,Module.End.mul_apply,hv,map_zero]

end Mathproof.Problem18OddCyclicFormDecision20260930

noncomputable section
namespace Mathproof.Problem18OddCyclicFormDecision20260930
open Polynomial
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18DistinctDegreeSquare20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem selfAdjoint_aeval (B : LinearMap.BilinForm K V) (S : Module.End K V)
    (hS : B.IsSelfAdjoint S) (p : K[X]) : B.IsSelfAdjoint (aeval S p) := by
  intro x y
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [aeval_add,LinearMap.add_apply,map_add,hp,hq]
  | monomial n c =>
    simp only [aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,map_smul,
      Mathproof.Problem18CyclicIsotropy20260930.selfAdjoint_pow_move B S hS]

/-- A finite list of gcd/modular-power checks decides actual commuting isometry of two
regular forms balanced by the same cyclic operator. No polynomial factorization or root extraction
is executed or assumed by this criterion. -/
theorem commuting_form_isometry_iff_tests
    (B C : LinearMap.BilinForm K V) (hnB : B.Nondegenerate) (hnC : C.Nondegenerate)
    (S : Module.End K V) (hS : B.IsSelfAdjoint S) (v : V) (hv : PolynomiallyCyclic S v)
    (hs : Squarefree S.charpoly) (hchar : ringChar K≠2) (a : K[X])
    (hC : ∀ x y,C x y=B ((aeval S a) x) y) :
    (∃ T : V ≃ₗ[K] V,(∀ x,T (S x)=S (T x)) ∧ ∀ x y,B (T x) (T y)=C x y) ↔
      FrobeniusSquareTests S.charpoly a := by
  have hiD : Function.Injective (aeval S a) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hnC.1
    intro y
    rw [hC,hx,map_zero,LinearMap.zero_apply]
  have hcop := injective_aeval_coprime S a hs hiD
  rw [frobeniusTests_iff_square_mod S.charpoly a S.charpoly_monic hs hcop hchar]
  constructor
  · rintro ⟨T,hT,hform⟩
    obtain ⟨r,hr,_⟩ := cyclic_commutant_polynomial S T.toLinearMap v hv hT
    have he : aeval S a=(aeval S r.val)^2 := by
      apply LinearMap.ext
      intro x
      apply sub_eq_zero.mp
      apply hnB.1
      intro y
      rw [map_sub,LinearMap.sub_apply]
      apply sub_eq_zero.mpr
      rw [← hC]
      change C x y=B ((aeval S r.val) ((aeval S r.val) x)) y
      rw [selfAdjoint_aeval B S hS r.val,hr]
      exact (hform x y).symm
    refine ⟨r.val,(cyclic_aeval_zero_iff S v hv _).mp ?_⟩
    simp only [map_sub,map_pow,he,sub_self]
  · rintro ⟨r,hr⟩
    have he : aeval S a=(aeval S r)^2 := by
      have hh := aeval_eq_zero_of_dvd_aeval_eq_zero hr S.aeval_self_charpoly
      simpa only [map_sub,map_pow,sub_eq_zero] using hh
    have hir : Function.Injective (aeval S r) := by
      intro x y hxy
      apply hiD
      rw [he]
      change (aeval S r) ((aeval S r) x)=(aeval S r) ((aeval S r) y)
      rw [hxy]
    let T := LinearEquiv.ofBijective (aeval S r) ⟨hir,LinearMap.injective_iff_surjective.mp hir⟩
    refine ⟨T,?_,?_⟩
    · intro x
      exact (commuting_aeval S S (fun _ => rfl) r x).symm
    · intro x y
      change B ((aeval S r) x) ((aeval S r) y)=C x y
      rw [hC,he]
      exact (selfAdjoint_aeval B S hS r ((aeval S r) x) y).symm

/-- An executable alternative to recovering commutant coefficients: only polynomial gcds,
endomorphism powers, and containment of two linear kernels occur. -/
def KernelSquareTests (S D : Module.End K V) : Prop := by
  classical
  exact ∀ d : ℕ,1≤d → d≤S.charpoly.natDegree →
    LinearMap.ker (aeval S (gcd S.charpoly (X^(Nat.card K^d)-X))) ≤
      LinearMap.ker (D^((Nat.card K^d)/2)-1)

theorem kernelTests_iff_frobeniusTests (S : Module.End K V) (v : V)
    (hv : PolynomiallyCyclic S v) (hs : Squarefree S.charpoly) (a : K[X]) :
    KernelSquareTests S (aeval S a) ↔ FrobeniusSquareTests S.charpoly a := by
  classical
  constructor
  · intro ht d hd hn
    apply (cyclic_divisor_kernel_iff S v hv hs _ _ (gcd_dvd_left _ _)).mp
    simpa only [map_sub,map_pow,map_one] using ht d hd hn
  · intro ht d hd hn
    have hh := (cyclic_divisor_kernel_iff S v hv hs _ _ (gcd_dvd_left _ _)).mpr (ht d hd hn)
    simpa only [map_sub,map_pow,map_one] using hh

/-- Actual nonsingular form comparison needs no computed trace coefficients or polynomial
factorization: the displayed finite matrix-kernel tests are necessary and sufficient. -/
theorem commuting_form_isometry_iff_kernel_tests
    (B C : LinearMap.BilinForm K V) (hnB : B.Nondegenerate) (hnC : C.Nondegenerate)
    (S D : Module.End K V) (hS : B.IsSelfAdjoint S) (v : V) (hv : PolynomiallyCyclic S v)
    (hs : Squarefree S.charpoly) (hchar : ringChar K≠2)
    (hD : ∀ x,D (S x)=S (D x)) (hC : ∀ x y,C x y=B (D x) y) :
    (∃ T : V ≃ₗ[K] V,(∀ x,T (S x)=S (T x)) ∧ ∀ x y,B (T x) (T y)=C x y) ↔
      KernelSquareTests S D := by
  obtain ⟨a,ha,_⟩ := cyclic_commutant_polynomial S D v hv hD
  rw [← ha,kernelTests_iff_frobeniusTests S v hv hs a.val]
  exact commuting_form_isometry_iff_tests B C hnB hnC S hS v hv hs hchar a.val
    (by intro x y; rw [ha]; exact hC x y)

section BetweenSpaces
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- One actual ordinary intertwiner reduces isometric operator comparison to the finite
kernel tests; the proof constructs the correcting isometry rather than assuming one. -/
theorem intertwining_isometry_iff_kernel_tests
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hnB : B.Nondegenerate) (hnC : C.Nondegenerate)
    (S D : Module.End K V) (R : Module.End K W) (hS : B.IsSelfAdjoint S)
    (v : V) (hv : PolynomiallyCyclic S v) (hs : Squarefree S.charpoly) (hchar : ringChar K≠2)
    (H : V ≃ₗ[K] W) (hH : ∀ x,H (S x)=R (H x))
    (hD : ∀ x,D (S x)=S (D x)) (hpair : ∀ x y,C (H x) (H y)=B (D x) y) :
    (∃ Q : V ≃ₗ[K] W,(∀ x,Q (S x)=R (Q x)) ∧ ∀ x y,C (Q x) (Q y)=B x y) ↔
      KernelSquareTests S D := by
  let C' := C.comp H.toLinearMap H.toLinearMap
  have hnC' : C'.Nondegenerate := by
    constructor
    · intro x hx
      apply H.injective
      rw [map_zero]
      apply hnC.1
      intro y
      obtain ⟨y,rfl⟩ := H.surjective y
      exact hx y
    · intro y hy
      apply H.injective
      rw [map_zero]
      apply hnC.2
      intro x
      obtain ⟨x,rfl⟩ := H.surjective x
      exact hy x
  rw [← commuting_form_isometry_iff_kernel_tests B C' hnB hnC' S D hS v hv hs hchar hD hpair]
  constructor
  · rintro ⟨Q,hQ,hform⟩
    let Z := H.trans Q.symm
    have hZ (x : V) : Q (Z x)=H x := Q.apply_symm_apply _
    refine ⟨Z,?_,?_⟩
    · intro x
      apply Q.injective
      rw [hZ,hQ,hZ,hH]
    · intro x y
      rw [← hform,hZ,hZ]
      rfl
  · rintro ⟨Z,hZ,hform⟩
    let Q := Z.symm.trans H
    have hQ (x : V) : Q (Z x)=H x := by
      change H (Z.symm (Z x))=H x
      rw [Z.symm_apply_apply]
    refine ⟨Q,?_,?_⟩
    · intro x
      obtain ⟨x,rfl⟩ := Z.surjective x
      rw [← hZ,hQ,hQ,hH]
    · intro x y
      obtain ⟨x,rfl⟩ := Z.surjective x
      obtain ⟨y,rfl⟩ := Z.surjective y
      rw [hQ,hQ]
      exact (hform x y).symm

end BetweenSpaces

end Mathproof.Problem18OddCyclicFormDecision20260930
end
end
end
end

-- Module 236/1686: Mathproof.Meta.Problem18CompPolyBoundaryTests20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CompPolyBoundaryTests20260930
open CompPoly Polynomial
open scoped BigOperators
open Mathproof.Problem18CompPolySolver20260930
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Executed polynomial input to the degree-d test. Binary modular powering keeps every
intermediate polynomial bounded by the characteristic-polynomial degree. -/
def frobeniusGcd (f : CPolynomial K) (q d : ℕ) : CPolynomial K :=
  (CPolynomial.xgcd f ((modularPower f CPolynomial.X (q^d)).1-CPolynomial.X)).1

theorem frobeniusGcd_dvd_iff (f : CPolynomial K) (q d : ℕ) (p : K[X]) :
    p ∣ (frobeniusGcd f q d).toPoly ↔ p ∣ f.toPoly ∧ p ∣ X^(q^d)-X := by
  unfold frobeniusGcd
  rw [CPolynomial.xgcd_toPoly_eq_gcd]
  have hg (a b : K[X]) : p ∣ EuclideanDomain.gcd a b ↔ p ∣ a ∧ p ∣ b :=
    ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
      fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩
  rw [hg]
  rw [CPolynomial.toPoly_sub,CPolynomial.X_toPoly,modularPower_toPoly,CPolynomial.X_toPoly]
  let r := (Mathproof.Problem18UnivariateSolver20260930.modularPower f.toPoly X (q^d)).1
  have hm : f.toPoly ∣ r-X^(q^d) :=
    Mathproof.Problem18UnivariateSolver20260930.modularPower_dvd_difference f.toPoly X (q^d)
  constructor
  · rintro ⟨hf,hp⟩
    refine ⟨hf,?_⟩
    have hh := dvd_sub hp (hf.trans hm)
    convert hh using 1 <;> ring
  · rintro ⟨hf,hp⟩
    refine ⟨hf,?_⟩
    have hh := dvd_add (hf.trans hm) hp
    convert hh using 1 <;> ring

section Kernels
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem aeval_kernel_le_of_dvd (S : Module.End K V) {p r : K[X]} (h : p ∣ r) :
    LinearMap.ker (aeval S p) ≤ LinearMap.ker (aeval S r) := by
  rintro x hx
  obtain ⟨s,rfl⟩ := h
  change (aeval S (p*s)) x=0
  rw [mul_comm,aeval_mul,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]

end Kernels

section ActualTests
variable [Fintype K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Index conversion is proved independently of the spectral predicate. -/
theorem finite_test_index_iff (P : ℕ→Prop) (m : ℕ) :
    (∀ i : Fin m,P (i.val+1)) ↔ ∀ d,1≤d→d≤ m→P d := by
  constructor
  · intro h d hd hm
    have hh := h ⟨d-1,by omega⟩
    have he : d-1+1=d := by omega
    exact he ▸ hh
  · intro h i
    exact h (i.val+1) (by omega) (by omega)

/-- The finite executable polynomial list refines the complete audited odd boundary test. -/
theorem finite_computed_tests_iff (S D : Module.End K V) (f : CPolynomial K)
    (hf : f.toPoly=S.charpoly) :
    (∀ i : Fin S.charpoly.natDegree,
      LinearMap.ker (aeval S (frobeniusGcd f (Nat.card K) (i.val+1)).toPoly) ≤
        LinearMap.ker (D^((Nat.card K^(i.val+1))/2)-1)) ↔
      Mathproof.Problem18OddCyclicFormDecision20260930.KernelSquareTests S D := by
  let G : ℕ→K[X] := fun d => (frobeniusGcd f (Nat.card K) d).toPoly
  have hspec (d : ℕ) (p : K[X]) : p ∣ G d ↔ p ∣ S.charpoly ∧ p ∣ X^(Nat.card K^d)-X := by
    simpa only [G,hf] using frobeniusGcd_dvd_iff f (Nat.card K) d p
  have hi := finite_test_index_iff (fun d =>
    LinearMap.ker (aeval S (G d)) ≤ LinearMap.ker (D^(Nat.card K^d/2)-1))
    S.charpoly.natDegree
  apply hi.trans
  classical
  letI : DecidableEq K := Classical.decEq K
  unfold Mathproof.Problem18OddCyclicFormDecision20260930.KernelSquareTests
  have hk (d : ℕ) : LinearMap.ker (aeval S (G d))=
      LinearMap.ker (aeval S (gcd S.charpoly (X^(Nat.card K^d)-X))) := by
    apply le_antisymm
    · apply aeval_kernel_le_of_dvd
      exact dvd_gcd ((hspec d _).mp dvd_rfl).1 ((hspec d _).mp dvd_rfl).2
    · apply aeval_kernel_le_of_dvd
      exact (hspec d _).mpr ⟨gcd_dvd_left _ _,gcd_dvd_right _ _⟩
  simp only [hk]

end ActualTests

end Mathproof.Problem18CompPolyBoundaryTests20260930
end

-- Module 237/1686: Mathproof.Meta.Problem18BoundaryKernelProducts20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18BoundaryKernelProducts20260930
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A squarefree spectral kernel is the image of the complementary polynomial.
This removes kernel computation from the boundary decision. -/
theorem ker_eq_range_complement (S : Module.End K V)
    (hs : Squarefree S.charpoly) (g q : K[X]) (hq : S.charpoly=g*q) :
    LinearMap.ker (aeval S g)=LinearMap.range (aeval S q) := by
  have hc : IsCoprime g q := isRelPrime_iff_isCoprime.mp
    (squarefree_mul_iff.mp (hq ▸ hs)).1
  obtain ⟨u,v,huv⟩ := hc
  apply le_antisymm
  · intro x hx
    refine ⟨(aeval S v) x,?_⟩
    have hh := congrArg (fun p : K[X] => (aeval S p) x) huv
    simp only [aeval_add,aeval_mul,map_one,LinearMap.add_apply,
      Module.End.mul_apply,Module.End.one_apply,LinearMap.mem_ker.mp hx,map_zero,
      zero_add] at hh
    have hm : aeval S q * aeval S v=aeval S v * aeval S q := by
      rw [← map_mul,← map_mul,mul_comm]
    change (aeval S q * aeval S v) x=x
    rw [hm]
    exact hh
  · rintro x ⟨y,rfl⟩
    change (aeval S g) ((aeval S q) y)=0
    rw [← Module.End.mul_apply,← aeval_mul,← hq,S.aeval_self_charpoly]
    rfl

end Mathproof.Problem18BoundaryKernelProducts20260930
end
end

-- Module 238/1686: Mathproof.Meta.Problem18ArrayBoundaryProducts20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ArrayBoundaryProducts20260930
open Matrix Polynomial CompPoly
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18ArrayMatrixPower20260930
open Mathproof.Problem18CompPolyBoundaryTests20260930
open Mathproof.Problem18BoundaryKernelProducts20260930
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- One actual degree test: binary power, bounded-degree Frobenius gcd, exact quotient,
materialized Horner evaluation, then a literal zero-matrix comparison. -/
def degreeCheck (n : ℕ) (A D : Array K) (f : CPolynomial K) (q d : ℕ) : Bool :=
  let g := frobeniusGcd f q d
  let H := evaluate n A (CPolynomial.div f g)
  let P := (power n D (q^d/2)).1
  decide ((matrix n P-1)*matrix n H=0)

theorem toLin_product_zero_iff {n : ℕ} (S D : Matrix (Fin n) (Fin n) K)
    (p : K[X]) (e : ℕ) :
    (D^e-1)*aeval S p=0 ↔ (D.toLin'^e-1)*aeval S.toLin' p=0 := by
  let E := Matrix.toLinAlgEquiv' (n:=Fin n) (R:=K)
  have hh : E ((D^e-1)*aeval S p)=(D.toLin'^e-1)*aeval S.toLin' p := by
    rw [map_mul,map_sub,map_pow,map_one,← aeval_algHom_apply]
    rfl
  rw [← hh,← map_zero E]
  exact E.injective.eq_iff.symm

theorem degreeCheck_correct (n : ℕ) (A D : Array K) (f : CPolynomial K)
    (hf : f.toPoly=(matrix n A).charpoly) (hs : Squarefree (matrix n A).charpoly)
    (q d : ℕ) :
    degreeCheck n A D f q d=true ↔
      LinearMap.ker (aeval (matrix n A).toLin' (frobeniusGcd f q d).toPoly) ≤
        LinearMap.ker ((matrix n D).toLin'^(q^d/2)-1) := by
  rw [degreeCheck,decide_eq_true_eq,power_correct,evaluate_correct,CPolynomial.div_toPoly_eq_div,
    toLin_product_zero_iff]
  have hg : (frobeniusGcd f q d).toPoly ∣ (matrix n A).toLin'.charpoly := by
    rw [Matrix.charpoly_toLin',← hf]
    exact ((frobeniusGcd_dvd_iff f q d _).mp dvd_rfl).1
  rw [hf,← Matrix.charpoly_toLin']
  have hk := ker_eq_range_complement (matrix n A).toLin'
    (by simpa only [Matrix.charpoly_toLin'] using hs)
    (frobeniusGcd f q d).toPoly
    ((matrix n A).toLin'.charpoly/(frobeniusGcd f q d).toPoly)
    (EuclideanDomain.mul_div_cancel'
      (ne_zero_of_dvd_ne_zero (matrix n A).toLin'.charpoly_monic.ne_zero hg) hg).symm
  rw [hk]
  exact LinearMap.range_le_ker_iff.symm

/-- The complete finite list has exactly n tests, even though q^d is large. -/
def allChecks (n : ℕ) (A D : Array K) (f : CPolynomial K) (q : ℕ) : Bool :=
  (List.range n).all (fun i => degreeCheck n A D f q (i+1))

theorem allChecks_correct [Fintype K] (n : ℕ) (A D : Array K) (f : CPolynomial K)
    (hf : f.toPoly=(matrix n A).charpoly) (hs : Squarefree (matrix n A).charpoly) :
    allChecks n A D f (Nat.card K)=true ↔
      Mathproof.Problem18OddCyclicFormDecision20260930.KernelSquareTests
        (matrix n A).toLin' (matrix n D).toLin' := by
  rw [allChecks,List.all_eq_true]
  simp only [List.mem_range,degreeCheck_correct n A D f hf hs]
  have hh := finite_computed_tests_iff (matrix n A).toLin' (matrix n D).toLin' f
    (by simpa only [Matrix.charpoly_toLin'] using hf)
  refine Iff.trans ?_ hh
  constructor
  · intro h i
    exact h i.val (by simpa using i.isLt)
  · intro h i hi
    exact h ⟨i,by simpa using hi⟩

end Mathproof.Problem18ArrayBoundaryProducts20260930
end

-- Module 239/1686: Mathproof.Meta.Problem18OddBoundaryDecision20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OddBoundaryDecision20260930
open Matrix Polynomial
open Mathproof.Problem18OddCyclicFormDecision20260930
open Mathproof.Problem18KrylovCandidate20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18FinalFactor20260930
open Problem18OrthogonalAssembly
variable {K : Type} [Field K] [Fintype K] {b c : ℕ}

theorem symmetric_standard_selfAdjoint (M : Matrix (Fin b) (Fin b) K) (hM : M.IsSymm) :
    (standardForm b).IsSelfAdjoint M.toLin' := by
  intro x y
  simp only [standardForm,Matrix.toBilin'_apply',Matrix.one_mulVec]
  change (M*ᵥx) ⬝ᵥ y=x ⬝ᵥ (M*ᵥy)
  have hh := Matrix.dotProduct_transpose_mulVec M y x
  rw [hM] at hh
  exact (dotProduct_comm _ _).trans hh

theorem gram_det_ne_zero_ker (A : Matrix (Fin c) (Fin b) K)
    (hA : (A.transpose*A).det≠0) : LinearMap.ker A.toLin'=⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro x y hxy
  have hi : Function.Injective (fun v => (A.transpose*A)*ᵥv) :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
  apply hi
  change (A.transpose*A)*ᵥx=(A.transpose*A)*ᵥy
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact congrArg (fun z => A.transpose*ᵥz) hxy

/-- Actual odd rectangular recovery is exactly isometric conjugacy of its regular Gram operators. -/
theorem regular_orthogonal_iff_operator_isometry (hodd : (2:K)≠0)
    (F G : Matrix (Fin c) (Fin b) K) (hG : OrthogonalGood G) :
    MatrixOrthogonalEquivalent F G ↔
      ∃ T : (Fin b→K) ≃ₗ[K] (Fin b→K),
        (∀ x,T ((G.transpose*G).toLin' x)=(F.transpose*F).toLin' (T x)) ∧
        ∀ x y,standardForm b (T x) (T y)=standardForm b x y := by
  constructor
  · intro h
    obtain ⟨Q,hQ,_,hgram⟩ := (orthogonal_boundary_recovery F G).mp h
    refine ⟨orthogonalEquiv Q hQ,?_,orthogonalEquiv_preserves Q hQ⟩
    have hc : Q*(G.transpose*G)=(F.transpose*F)*Q := by
      rw [← hgram,← Matrix.mul_assoc,← Matrix.mul_assoc,
        show Q*Q.transpose=1 from mul_eq_one_comm.mp hQ,Matrix.one_mul]
    intro x
    change Q*ᵥ((G.transpose*G)*ᵥx)=(F.transpose*F)*ᵥ(Q*ᵥx)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hc]
  · rintro ⟨T,hT,hform⟩
    let Q : Matrix (Fin b) (Fin b) K := T.toLinearMap.toMatrix'
    have hQx (x : Fin b→K) : Q*ᵥx=T x := by
      change (Matrix.toLin' T.toLinearMap.toMatrix') x=T x
      rw [Matrix.toLin'_toMatrix']; rfl
    have hp : (standardForm b).comp Q.toLin' Q.toLin'=standardForm b := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (show standardForm b (Q*ᵥx) (Q*ᵥy)=standardForm b x y by rw [hQx,hQx]; exact hform x y)
    have hQ : IsOrthogonal Q := by
      have hh := congrArg LinearMap.BilinForm.toMatrix' hp
      rw [standardForm_pullback_matrix] at hh
      simpa [standardForm,IsOrthogonal] using hh
    have hc : Q*(G.transpose*G)=(F.transpose*F)*Q := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      change (Q*(G.transpose*G))*ᵥx=((F.transpose*F)*Q)*ᵥx
      calc
        _=Q*ᵥ((G.transpose*G)*ᵥx) := (Matrix.mulVec_mulVec _ _ _).symm
        _=T ((G.transpose*G)*ᵥx) := hQx _
        _=(F.transpose*F)*ᵥ(T x) := hT x
        _=((F.transpose*F)*Q)*ᵥx := by rw [← hQx,Matrix.mulVec_mulVec]
    have hg : Q.transpose*(F.transpose*F)*Q=G.transpose*G := by
      rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,show Q.transpose*Q=1 from hQ,Matrix.one_mul]
    have hfg : (F*Q).transpose*(F*Q)=G.transpose*G := by
      simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hg
    apply (orthogonal_boundary_recovery F G).mpr
    refine ⟨Q,hQ,?_,hg⟩
    simp only [standardMarker,Problem18FiniteSymmetricRecovery20260929.recoveryMarker,dif_neg hodd,
      Problem18FiniteSymmetricRecovery20260929.augment_zero_ker_iff]
    rw [gram_det_ne_zero_ker (F*Q) (by rw [hfg]; exact hG.1),gram_det_ne_zero_ker G hG.1]

def boundaryCandidate (F G : Matrix (Fin c) (Fin b) K) (v w : Fin b→K) :
    Matrix (Fin b) (Fin b) K :=
  krylovMatrix (F.transpose*F).toLin' w*(krylovMatrix (G.transpose*G).toLin' v)⁻¹

/-- Once two Krylov trials pass, bounded gcd/matrix-kernel tests decide actual standard
orthogonal equivalence. The candidate is an explicit matrix product, not an assumed intertwiner. -/
theorem odd_boundary_iff_kernel_checks (hodd : ringChar K≠2)
    (F G : Matrix (Fin c) (Fin b) K) (hG : OrthogonalGood G)
    (hχ : (G.transpose*G).charpoly=(F.transpose*F).charpoly)
    (v w : Fin b→K) (hv : PolynomiallyCyclic (G.transpose*G).toLin' v)
    (hw : PolynomiallyCyclic (F.transpose*F).toLin' w) :
    MatrixOrthogonalEquivalent F G ↔ KernelSquareTests (G.transpose*G).toLin'
      ((boundaryCandidate F G v w).transpose*boundaryCandidate F G v w).toLin' := by
  have htwo : (2:K)≠0 := by
    intro h
    letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero (R:=K) Nat.prime_two).mpr h
    exact hodd (ringChar.eq K 2)
  obtain ⟨H,hH,_,hm⟩ := krylov_candidate_intertwines
    (G.transpose*G).toLin' (F.transpose*F).toLin' v w hv hw
    (by simpa only [Matrix.charpoly_toLin'] using hχ)
  let M := boundaryCandidate F G v w
  have hMx (x : Fin b→K) : M*ᵥx=H x := by
    rw [show M=H.toLinearMap.toMatrix' from hm.symm]
    change (Matrix.toLin' H.toLinearMap.toMatrix') x=H x
    rw [Matrix.toLin'_toMatrix']; rfl
  have hc : M*(G.transpose*G)=(F.transpose*F)*M := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (M*(G.transpose*G))*ᵥx=((F.transpose*F)*M)*ᵥx
    calc
      _=M*ᵥ((G.transpose*G)*ᵥx) := (Matrix.mulVec_mulVec _ _ _).symm
      _=H ((G.transpose*G)*ᵥx) := hMx _
      _=(F.transpose*F)*ᵥ(H x) := hH x
      _=((F.transpose*F)*M)*ᵥx := by rw [← hMx,Matrix.mulVec_mulVec]
  have hct : (G.transpose*G)*M.transpose=M.transpose*(F.transpose*F) := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using congrArg Matrix.transpose hc
  have hD : ∀ x,(M.transpose*M).toLin' ((G.transpose*G).toLin' x)=
      (G.transpose*G).toLin' ((M.transpose*M).toLin' x) := by
    intro x
    change (M.transpose*M)*ᵥ((G.transpose*G)*ᵥx)=(G.transpose*G)*ᵥ((M.transpose*M)*ᵥx)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,← hct,Matrix.mul_assoc]
  have hp (x y : Fin b→K) : standardForm b (H x) (H y)=standardForm b ((M.transpose*M).toLin' x) y := by
    rw [← hMx,← hMx]
    simp only [standardForm,Matrix.toBilin'_apply',Matrix.one_mulVec]
    change (M*ᵥx) ⬝ᵥ (M*ᵥy)=((M.transpose*M)*ᵥx) ⬝ᵥ y
    rw [← Matrix.mulVec_mulVec]
    exact (Matrix.dotProduct_transpose_mulVec M y (M*ᵥx)).symm.trans (dotProduct_comm _ _)
  rw [regular_orthogonal_iff_operator_isometry htwo F G hG]
  exact intertwining_isometry_iff_kernel_tests (standardForm b) (standardForm b)
    (standardForm_nondegenerate b) (standardForm_nondegenerate b)
    (G.transpose*G).toLin' (M.transpose*M).toLin' (F.transpose*F).toLin'
    (symmetric_standard_selfAdjoint _ (by simp [Matrix.IsSymm,Matrix.transpose_mul])) v hv
    (by simpa only [Matrix.charpoly_toLin'] using hG.2) hodd H hH hD hp

end Mathproof.Problem18OddBoundaryDecision20260930
end
end

-- Module 240/1686: Mathproof.Meta.Problem18UniversalCyclicDensity20260930
section
noncomputable section
set_option maxHeartbeats 600000
namespace Mathproof.Problem18UniversalCyclicDensity20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18PolynomialWeightBoundary20260930
open Mathproof.Problem18PrimaryWeightCoordinates20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] Classical.propDecidable

theorem degree_weight_le_reciprocal {n : ℕ} (f : MonicDegree (K:=K) n)
    (d : ℕ) (hd : 0<d) :
    (∑ g : IrreducibleDegree (K:=K) d,
      if g.val.val ∣ f.val then ((Nat.card K:ℝ)⁻¹)^d else 0)≤(d:ℝ)⁻¹ := by
  classical
  have hq : (0:ℝ)<Nat.card K := by exact_mod_cast Nat.card_pos (α:=K)
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun (g : IrreducibleDegree (K:=K) d) _ =>
      show (if g.val.val ∣ f.val then ((Nat.card K:ℝ)⁻¹)^d else 0)≤((Nat.card K:ℝ)⁻¹)^d by
        split_ifs
        · exact le_rfl
        · positivity)
  have hs : (∑ g : IrreducibleDegree (K:=K) d,
      if g.val.val ∣ f.val then ((Nat.card K:ℝ)⁻¹)^d else 0)≤
      (Nat.card (IrreducibleDegree (K:=K) d):ℝ)*((Nat.card K:ℝ)⁻¹)^d := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] using hsum
  have hc : (Nat.card (IrreducibleDegree (K:=K) d):ℝ)*d≤(Nat.card K:ℝ)^d := by
    exact_mod_cast irreducible_card_mul_degree_le (K:=K) d hd
  apply hs.trans
  rw [inv_pow,← div_eq_mul_inv,inv_eq_one_div]
  apply (div_le_div_iff₀ (pow_pos hq _) hdR).mpr
  simpa only [one_mul] using hc

/-- Every individual polynomial, without a distributional or bounded-weight premise,
has irreducible reciprocal weight at most the harmonic number. -/
theorem weight_le_harmonic {n : ℕ} (f : MonicDegree (K:=K) n) :
    weight f≤(harmonic n:ℝ) := by
  classical
  have hz : (∑ g : IrreducibleDegree (K:=K) 0,
      if g.val.val ∣ f.val then ((Nat.card K:ℝ)⁻¹)^0 else 0)=0 := by
    apply Finset.sum_eq_zero
    intro g _
    have hh := g.property.natDegree_pos
    rw [g.val.property.2] at hh
    omega
  unfold weight
  rw [Fin.sum_univ_succ]
  change (∑ g : IrreducibleDegree (K:=K) 0, if g.val.val ∣ f.val then ((Nat.card K:ℝ)⁻¹)^0 else 0) +
    (∑ d : Fin n, ∑ g : IrreducibleDegree (K:=K) (d.val+1),
      if g.val.val ∣ f.val then ((Nat.card K:ℝ)⁻¹)^(d.val+1) else 0) ≤ (harmonic n:ℝ)
  rw [hz,zero_add]
  have hb := Finset.sum_le_sum (s:=Finset.univ)
    (fun (d : Fin n) _ => degree_weight_le_reciprocal f (d.val+1) (by omega))
  have he : (∑ d : Fin n,((d.val+1:ℕ):ℝ)⁻¹)=(harmonic n:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => ((d+1:ℕ):ℝ)⁻¹) n]
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  simpa only [he] using hb

theorem weight_le_log {n : ℕ} (f : MonicDegree (K:=K) n) :
    weight f≤1+Real.log ((n:ℝ)+1) := by
  have hh : (harmonic n:ℝ)≤harmonic (n+1) := by
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    have hpos : (0:ℝ)≤((n+1:ℕ):ℝ)⁻¹ := by positivity
    linarith
  have hl := harmonic_le_one_add_log (n+1)
  push_cast at hl
  exact (weight_le_harmonic f).trans (hh.trans hl)

/-- Uniform polynomial expected-trial bound for cyclic-vector sampling for every squarefree
operator, with no factoring oracle, supplied decomposition, or bounded-weight subfamily. -/
theorem squarefree_cyclic_fraction_polynomial {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Module.End K V) (hs : Squarefree S.charpoly) :
    Real.exp (-2)/((Module.finrank K V:ℝ)+1)^2≤
      (Nat.card {x : V // PolynomiallyCyclic S x}:ℝ)/(Nat.card V:ℝ) := by
  classical
  let g : FactorIndex S.charpoly → K[X] := fun p => p.val
  have hf : S.charpoly=∏ p : FactorIndex S.charpoly,g p := factor_product S.charpoly S.charpoly_monic hs
  letI : ∀ p : FactorIndex S.charpoly,Fact (Irreducible (g p)) := fun p => ⟨factor_irreducible S.charpoly p⟩
  have hcop : Pairwise (fun i j => IsCoprime (g i) (g j)) := by
    intro i j hij
    exact (Mathproof.Problem18PrimaryAssemblyBoundary20260930.factor_coprime_complement S g hf hs i).of_prod_right
      j (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  obtain ⟨e,E,he,hE⟩ := Mathproof.Problem18PrimaryAssemblyBoundary20260930.exists_simultaneous_primary_coordinates
    S g (factor_monic S.charpoly) (factor_irreducible S.charpoly) hf hs
  rw [Mathproof.Problem18CyclicPrimaryDensity20260930.cyclic_vector_fraction S g hcop E hE]
  have hlog := weight_le_log (⟨S.charpoly,S.charpoly_monic,S.charpoly_natDegree⟩ :
    MonicDegree (K:=K) (Module.finrank K V))
  rw [weight_eq_primary_sum] at hlog
  have hb := Mathproof.Problem18EulerProductBounds20260930.finite_product_lower_of_sum
    Finset.univ (fun p : FactorIndex S.charpoly => ((Nat.card K:ℝ)^p.val.natDegree)⁻¹)
    (by intro p _; positivity) (by
      intro p _
      have hq : (2:ℝ)≤Nat.card K := by
        exact_mod_cast (show 2≤Nat.card K from Finite.one_lt_card)
      have hd : 1≤p.val.natDegree := (factor_irreducible S.charpoly p).natDegree_pos
      have hp : (2:ℝ)≤(Nat.card K:ℝ)^p.val.natDegree :=
        hq.trans (le_self_pow₀ (by linarith) (by omega))
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp)
    (1+Real.log ((Module.finrank K V:ℝ)+1)) hlog
  have hp : 0<(Module.finrank K V:ℝ)+1 := by positivity
  have he : Real.exp (-2*(1+Real.log ((Module.finrank K V:ℝ)+1)))=
      Real.exp (-2)/((Module.finrank K V:ℝ)+1)^2 := by
    rw [show -2*(1+Real.log ((Module.finrank K V:ℝ)+1))=
      -2-(Real.log ((Module.finrank K V:ℝ)+1)+Real.log ((Module.finrank K V:ℝ)+1)) by ring]
    rw [Real.exp_sub,Real.exp_add]
    simp only [Real.exp_log hp,pow_two]
  simpa only [he] using hb

end Mathproof.Problem18UniversalCyclicDensity20260930
end
end

-- Module 241/1686: Mathproof.Meta.Problem18BoundaryTrialChecks20260930
section
noncomputable section
namespace Mathproof.Problem18BoundaryTrialChecks20260930
open Matrix Polynomial
open Mathproof.Problem18KrylovCandidate20260930
open Mathproof.Problem18KrylovBoundary20260930
open Mathproof.Problem18PfaffianSimplePrimary20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18OddBoundaryDecision20260930
open Mathproof.Problem18OddCyclicFormDecision20260930
open Mathproof.Problem18DimensionOneBoundary20260930
variable {K : Type} [Field K] [Fintype K] {n b c : ℕ}

/-- The finite determinant check is exactly polynomial cyclicity, in both directions. -/
theorem krylov_det_ne_zero_iff (S : Module.End K (Fin n→K)) (v : Fin n→K) :
    (krylovMatrix S v).det≠0 ↔ PolynomiallyCyclic S v := by
  constructor
  · intro h
    have hm : Function.Injective (fun x => krylovMatrix S v*ᵥx) :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    have hi : Function.Injective (cyclicEvalMap S v n) := by
      intro x y hxy
      apply (Polynomial.degreeLT.basis K n).repr.injective
      have he : krylovMatrix S v*ᵥ(Polynomial.degreeLT.basis K n).repr x=
          krylovMatrix S v*ᵥ(Polynomial.degreeLT.basis K n).repr y := by
        dsimp only [krylovMatrix]
        rw [LinearMap.toMatrix_mulVec_repr,LinearMap.toMatrix_mulVec_repr,hxy]
      have hh := hm he
      ext i
      exact congrFun hh i
    have hd : Module.finrank K (Polynomial.degreeLT K n)=Module.finrank K (Fin n→K) := by
      rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K n)]
      simp
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    apply (polynomiallyCyclic_iff_cyclicEvalMap_bijective S v).mpr
    have hdn : Module.finrank K (Fin n→K)=n := by simp
    rw [hdn]
    exact ⟨hi,hs⟩
  · intro hv
    exact isUnit_iff_ne_zero.mp (krylovMatrix_isUnit_det S v hv)

/-- Actual passed determinant checks, characteristic equality and the source recognizer are
sufficient inputs to the concrete odd decision criterion. -/
theorem odd_trial_correct (hodd : ringChar K≠2)
    (F G : Matrix (Fin c) (Fin b) K) (hG : OrthogonalGood G)
    (hχ : (G.transpose*G).charpoly=(F.transpose*F).charpoly)
    (v w : Fin b→K)
    (hv : (krylovMatrix (G.transpose*G).toLin' v).det≠0)
    (hw : (krylovMatrix (F.transpose*F).toLin' w).det≠0) :
    MatrixOrthogonalEquivalent F G ↔ KernelSquareTests (G.transpose*G).toLin'
      ((boundaryCandidate F G v w).transpose*boundaryCandidate F G v w).toLin' :=
  odd_boundary_iff_kernel_checks hodd F G hG hχ v w
    ((krylov_det_ne_zero_iff _ _).mp hv) ((krylov_det_ne_zero_iff _ _).mp hw)

theorem matrix_orthogonal_reverse (F G : Matrix (Fin c) (Fin b) K)
    (h : MatrixOrthogonalEquivalent F G) : MatrixOrthogonalEquivalent G F := by
  obtain ⟨R,Q,hR,hQ,he⟩ := h
  refine ⟨R.transpose,Q.transpose,orthogonal_transpose _ hR,orthogonal_transpose _ hQ,?_⟩
  rw [← he]
  calc
    _=(R.transpose*R)*F*(Q*Q.transpose) := by simp only [Matrix.mul_assoc]
    _=F := by rw [show R.transpose*R=1 from hR,show Q*Q.transpose=1 from mul_eq_one_comm.mp hQ]; simp

theorem matrix_orthogonal_symm (F G : Matrix (Fin c) (Fin b) K) :
    MatrixOrthogonalEquivalent F G ↔ MatrixOrthogonalEquivalent G F :=
  ⟨matrix_orthogonal_reverse F G,matrix_orthogonal_reverse G F⟩

/-- Source-first version, matching the root query convention after both concrete trials pass. -/
theorem odd_source_trial_correct (hodd : ringChar K≠2)
    (A B : Matrix (Fin c) (Fin b) K) (hA : OrthogonalGood A)
    (hχ : (A.transpose*A).charpoly=(B.transpose*B).charpoly)
    (v w : Fin b→K)
    (hv : (krylovMatrix (A.transpose*A).toLin' v).det≠0)
    (hw : (krylovMatrix (B.transpose*B).toLin' w).det≠0) :
    MatrixOrthogonalEquivalent A B ↔ KernelSquareTests (A.transpose*A).toLin'
      ((boundaryCandidate B A v w).transpose*boundaryCandidate B A v w).toLin' :=
  (matrix_orthogonal_symm A B).trans (odd_trial_correct hodd B A hA hχ v w hv hw)

end Mathproof.Problem18BoundaryTrialChecks20260930
end
end

-- Module 242/1686: Mathproof.Meta.Problem18OddBooleanTrial20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OddBooleanTrial20261001
open Matrix CompPoly
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18ArrayKrylov20261001
open Mathproof.Problem18ArrayBoundaryProducts20260930
open Mathproof.Problem18BoundaryTrialChecks20260930
open Mathproof.Problem18BoundaryBooleanChecks20260930
open Mathproof.Problem18DimensionOneBoundary20260930
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {b c : ℕ}

def characteristicCheck (A B : Matrix (Fin c) (Fin b) K) : Bool :=
  matrixCharacteristic (A.transpose*A)==matrixCharacteristic (B.transpose*B)

theorem characteristicCheck_correct (A B : Matrix (Fin c) (Fin b) K) :
    characteristicCheck A B=true ↔ (A.transpose*A).charpoly=(B.transpose*B).charpoly := by
  rw [characteristicCheck,beq_iff_eq,← matrixCharacteristic_correct,← matrixCharacteristic_correct]
  exact CPolynomial.ringEquiv.injective.eq_iff.symm

theorem equivalent_charpoly (A B : Matrix (Fin c) (Fin b) K)
    (h : MatrixOrthogonalEquivalent A B) :
    (A.transpose*A).charpoly=(B.transpose*B).charpoly := by
  obtain ⟨Q,hQ,_,hG⟩ := (orthogonal_boundary_recovery A B).mp h
  rw [← hG,Matrix.mul_assoc,Matrix.charpoly_mul_comm]
  rw [Matrix.mul_assoc,show Q*Q.transpose=1 from mul_eq_one_comm.mp hQ,Matrix.mul_one]

def explicitCandidate (A B : Matrix (Fin c) (Fin b) K) (v w : Fin b→K) :
    Matrix (Fin b) (Fin b) K :=
  matrix b (candidate b (arrayOf (A.transpose*A)) (arrayOf (B.transpose*B)) v w)

theorem explicitCandidate_correct (A B : Matrix (Fin c) (Fin b) K) (v w : Fin b→K) :
    explicitCandidate A B v w=Mathproof.Problem18OddBoundaryDecision20260930.boundaryCandidate B A v w := by
  rw [explicitCandidate,candidate_correct,matrix_arrayOf,matrix_arrayOf]
  rfl

def passedCheck (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) (v w : Fin b→K) : Bool :=
  let Q := explicitCandidate A B v w
  allChecks b (arrayOf (A.transpose*A)) (arrayOf (Q.transpose*Q))
    (matrixCharacteristic (A.transpose*A)) q

theorem passedCheck_correct (q : ℕ) (hq : q=Nat.card K) (hodd : ringChar K≠2) (A B : Matrix (Fin c) (Fin b) K)
    (hA : orthogonalSourceCheck A=true) (hχ : characteristicCheck A B=true)
    (v w : Fin b→K) (hv : cyclicCheck (A.transpose*A) v=true)
    (hw : cyclicCheck (B.transpose*B) w=true) :
    passedCheck q A B v w=true ↔ MatrixOrthogonalEquivalent A B := by
  have hAg := (orthogonalSourceCheck_correct A).mp hA
  rw [passedCheck,hq,allChecks_correct]
  · simp only [matrix_arrayOf,explicitCandidate_correct]
    exact (odd_source_trial_correct hodd A B hAg ((characteristicCheck_correct A B).mp hχ)
      v w ((cyclicCheck_correct _ _).mp hv) ((cyclicCheck_correct _ _).mp hw)).symm
  · simpa only [matrix_arrayOf] using matrixCharacteristic_correct (A.transpose*A)
  · simpa only [matrix_arrayOf] using hAg.2

/-- `none` means retry after a failed cyclic-vector trial; a Boolean answer is final. -/
def trial (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) (v w : Fin b→K) : Option Bool :=
  if orthogonalSourceCheck B && characteristicCheck A B then
    if cyclicCheck (A.transpose*A) v && cyclicCheck (B.transpose*B) w then
      some (passedCheck q A B v w)
    else none
  else some false

/-- Every returned answer is correct, for every target tensor and every pair of sampled vectors. -/
theorem trial_zero_error (q : ℕ) (hq : q=Nat.card K) (hodd : ringChar K≠2) (A B : Matrix (Fin c) (Fin b) K)
    (hA : orthogonalSourceCheck A=true) (v w : Fin b→K) (answer : Bool)
    (h : trial q A B v w=some answer) :
    answer=true ↔ MatrixOrthogonalEquivalent A B := by
  unfold trial at h
  split_ifs at h with hg hc
  · have hg' : orthogonalSourceCheck B=true ∧ characteristicCheck A B=true := by
      simpa only [Bool.and_eq_true] using hg
    have hc' : cyclicCheck (A.transpose*A) v=true ∧ cyclicCheck (B.transpose*B) w=true := by
      simpa only [Bool.and_eq_true] using hc
    have ha := Option.some.inj h
    rw [← ha]
    exact passedCheck_correct q hq hodd A B hA hg'.2 v w hc'.1 hc'.2
  · have ha : answer=false := (Option.some.inj h).symm
    rw [ha]
    simp only [Bool.false_eq_true,false_iff]
    intro he
    apply hg
    simp only [Bool.and_eq_true]
    exact ⟨(orthogonalSourceCheck_correct B).mpr
      ((orthogonal_good_invariant A B he).mp ((orthogonalSourceCheck_correct A).mp hA)),
      (characteristicCheck_correct A B).mpr (equivalent_charpoly A B he)⟩

end Mathproof.Problem18OddBooleanTrial20261001
end

-- Module 243/1686: Mathproof.Meta.Problem18BoundaryQueryAssembly20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BoundaryQueryAssembly20261001
open Matrix Problem18OrthogonalAssembly
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18BoundaryRawChecks20261001
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18DimensionOnePermutation20260930
open Mathproof.Problem18UnitaryRootField20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18ArrayKrylov20261001
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {a b c : ℕ}

/-- The executed source recognizer is invariant under the exact frozen action. -/
theorem firstCheck_invariant (u : Bool) (q : ℕ) (hv : validSize K u q)
    (A B : RectTensor 1 b c K) (h : equivalent u q A B) : firstCheck u q A=firstCheck u q B := by
  apply Bool.eq_iff_iff.mpr
  rw [firstCheck_correct,firstCheck_correct]
  cases u with
  | false =>
    exact Mathproof.Problem18OrthogonalTensorBoundaryDensity20260930.first_good_invariant q A B h
  | true =>
    let d := Classical.choice (exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    rw [Mathproof.Problem18BoundaryUniformDensity20261001.first_unitary_iff q d.star_eq_power,
      Mathproof.Problem18BoundaryUniformDensity20261001.first_unitary_iff q d.star_eq_power]
    exact Mathproof.Problem18UnitaryTensorBoundaryDensity20260930.first_good_invariant q d.star_eq_power A B h

/-- Literal standard-classical rectangular action, using the root's q-power isometry. -/
def MatrixEquivalent (unitary : Bool) (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) : Prop :=
  ∃ R : Matrix (Fin c) (Fin c) K, ∃ Q : Matrix (Fin b) (Fin b) K,
    isometry unitary q R ∧ isometry unitary q Q ∧ R*A*Q=B

theorem orthogonal_iff (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) :
    MatrixEquivalent false q A B ↔ MatrixOrthogonalEquivalent A B := Iff.rfl

theorem unitary_iff [StarRing K] (q : ℕ) (hstar : ∀ x : K,star x=x^q)
    (A B : Matrix (Fin c) (Fin b) K) :
    MatrixEquivalent true q A B ↔ MatrixUnitaryEquivalent A B := by
  simp only [MatrixEquivalent,MatrixUnitaryEquivalent,isometry_unitary hstar]

theorem isometry_transpose (u : Bool) (q : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : isometry u q M) : isometry u q M.transpose := by
  cases u
  · exact orthogonal_transpose _ h
  · have hh := congrArg Matrix.transpose (mul_eq_one_comm.mp h)
    simpa only [isometry,Bool.true_eq,↓reduceIte,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.transpose_one,Matrix.transpose_map] using hh

theorem equivalent_transpose (u : Bool) (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) :
    MatrixEquivalent u q A.transpose B.transpose ↔ MatrixEquivalent u q A B := by
  have H {b c : ℕ} (A B : Matrix (Fin c) (Fin b) K)
      (h : MatrixEquivalent u q A B) : MatrixEquivalent u q A.transpose B.transpose := by
    obtain ⟨R,Q,hR,hQ,he⟩ := h
    refine ⟨Q.transpose,R.transpose,isometry_transpose u q _ hQ,isometry_transpose u q _ hR,?_⟩
    rw [← he,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc]
  exact ⟨fun h => by simpa only [Matrix.transpose_transpose] using H _ _ h,H A B⟩

/-- The returned `none` is exclusively an unsuccessful odd-characteristic cyclic trial. -/
def trial (unitary : Bool) (q p : ℕ) (A B : Matrix (Fin c) (Fin b) K)
    (v w : Fin b→K) : Option Bool :=
  if unitary then some (Mathproof.Problem18UnitaryRawQuery20261001.queryCheck q A B)
  else if p=2 then some (Mathproof.Problem18CharTwoBooleanQuery20261001.queryCheck A B)
  else Mathproof.Problem18OddBooleanTrial20261001.trial q A B v w

/-- Soundness and completeness of every actual terminal answer, including early negatives. -/
theorem trial_zero_error (unitary : Bool) (q p : ℕ) [CharP K p]
    (hv : validSize K unitary q) (A B : Matrix (Fin c) (Fin b) K)
    (hA : rawCheck unitary q A=true) (v w : Fin b→K) (answer : Bool)
    (h : trial unitary q p A B v w=some answer) :
    answer=true ↔ MatrixEquivalent unitary q A B := by
  cases unitary with
  | false =>
    change Mathproof.Problem18BoundaryBooleanChecks20260930.orthogonalSourceCheck A=true at hA
    have hq : q=Nat.card K := by simpa only [validSize,Bool.false_eq_true,↓reduceIte,
      Nat.card_eq_fintype_card] using hv
    rw [orthogonal_iff]
    by_cases hp : p=2
    · subst p
      simp only [trial,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at h
      rw [← h]
      exact Mathproof.Problem18CharTwoBooleanQuery20261001.queryCheck_correct A B hA
    · simp only [trial,Bool.false_eq_true,↓reduceIte,hp] at h
      exact Mathproof.Problem18OddBooleanTrial20261001.trial_zero_error q hq
        (by simpa only [ringChar.eq K p] using hp) A B hA v w answer h
  | true =>
    let d := Classical.choice (exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    letI : Fintype (fixedField d.automorphism) := Fintype.ofFinite _
    simp only [trial,Bool.true_eq,↓reduceIte,Option.some.injEq] at h
    rw [← h,unitary_iff q d.star_eq_power]
    exact Mathproof.Problem18UnitaryRawQuery20261001.queryCheck_correct
      d.quadratic_card q d.fixed_card d.star_eq_power A B hA

def orientedTrial (u : Bool) (q p : ℕ) (A B : Matrix (Fin c) (Fin b) K)
    (v w : Fin b→K) (v' w' : Fin c→K) : Option Bool :=
  if b≤ c then trial u q p A B v w else trial u q p A.transpose B.transpose v' w'

theorem orientedTrial_zero_error (u : Bool) (q p : ℕ) [CharP K p]
    (hv : validSize K u q) (A B : Matrix (Fin c) (Fin b) K)
    (hA : orientedCheck u q A=true) (v w : Fin b→K) (v' w' : Fin c→K)
    (answer : Bool) (h : orientedTrial u q p A B v w v' w'=some answer) :
    answer=true ↔ MatrixEquivalent u q A B := by
  unfold orientedTrial at h
  unfold orientedCheck at hA
  split_ifs at h hA with hbc
  · exact trial_zero_error u q p hv A B hA v w answer h
  · exact (trial_zero_error u q p hv A.transpose B.transpose hA v' w' answer h).trans
      (equivalent_transpose u q A B)

/-- Literal readiness condition: deterministic mode or the two relevant Krylov checks. -/
def Ready (u : Bool) (p : ℕ) (A B : Matrix (Fin c) (Fin b) K)
    (v w : Fin b→K) (v' w' : Fin c→K) : Prop :=
  u=true ∨ p=2 ∨ if b≤ c then
    cyclicCheck (A.transpose*A) v=true ∧ cyclicCheck (B.transpose*B) w=true
  else cyclicCheck (A*A.transpose) v'=true ∧ cyclicCheck (B*B.transpose) w'=true

def firstTrial (u : Bool) (q p : ℕ) (A B : RectTensor 1 b c K)
    (v w : Fin b→K) (v' w' : Fin c→K) : Option Bool :=
  orientedTrial u q p (matrixOf A) (matrixOf B) v w v' w'

theorem first_root_iff (u : Bool) (q : ℕ) (hv : validSize K u q) (A B : RectTensor 1 b c K) :
    equivalent u q A B ↔ MatrixEquivalent u q (matrixOf A) (matrixOf B) := by
  cases u with
  | false => exact root_orthogonal_dimension_one_iff q A B
  | true =>
    let d := Classical.choice (exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    rw [unitary_iff q d.star_eq_power]
    exact root_unitary_dimension_one_iff q d.star_eq_power A B

/-- Roadmap26, first placement: every terminal answer decides the exact unchanged root action. -/
theorem firstTrial_zero_error (u : Bool) (q p : ℕ) [CharP K p]
    (hv : validSize K u q) (A B : RectTensor 1 b c K) (hA : firstCheck u q A=true)
    (v w : Fin b→K) (v' w' : Fin c→K) (answer : Bool)
    (h : firstTrial u q p A B v w v' w'=some answer) :
    answer=true ↔ equivalent u q A B :=
  (orientedTrial_zero_error u q p hv _ _ hA v w v' w' answer h).trans (first_root_iff u q hv A B).symm

end Mathproof.Problem18BoundaryQueryAssembly20261001
end

-- Module 244/1686: Mathproof.Meta.Problem18PolynomialCovariantSpan20261001
section
namespace Mathproof.Problem18PolynomialCovariantSpan20261001
open scoped BigOperators Polynomial Matrix
open Matrix FiniteFieldOrthogonalUnitaryTI
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Cayley–Hamilton bounds the powers needed after any actual linear contraction. -/
theorem linear_aeval_mem_span {c : ℕ} (hc : 0<c)
    (S : Matrix (Fin c) (Fin c) K) (L : Matrix (Fin c) (Fin c) K →ₗ[K] W)
    (p : K[X]) : L (Polynomial.aeval S p)∈
      Submodule.span K (Set.range (fun t : Fin c => L (S^t.val))) := by
  classical
  have hχ : S.charpoly≠1 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Polynomial.natDegree_one] at hh
    omega
  have hd : (p%ₘS.charpoly).natDegree<c := by
    simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
      Polynomial.natDegree_modByMonic_lt p S.charpoly_monic hχ
  rw [Matrix.aeval_eq_aeval_mod_charpoly,Polynomial.aeval_eq_sum_range' hd,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩

variable [StarRing K]

/-- The actual rectangular tensor contraction used by the spectral algorithm. -/
def weightedContraction {a b c : ℕ} (A : Matrix (Fin c) (Fin a×Fin b) K) :
    Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin b) (Fin b) K where
  toFun X := partialTraceRight ((Aᴴ*X*A).transpose)
  map_add' X Y := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.transpose_add,map_add]
  map_smul' k X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_smul,map_smul,RingHom.id_apply]

def rightMoment {a b c : ℕ} (A : Matrix (Fin c) (Fin a×Fin b) K) (t : ℕ) :=
  weightedContraction A ((A*Aᴴ)^t)

/-- This is exactly the previously formalized power/partial-trace covariant. -/
theorem rightMoment_eq_partialTrace {a b c : ℕ}
    (A : Matrix (Fin c) (Fin a×Fin b) K) (t : ℕ) :
    rightMoment A t=partialTraceRight ((columnGramRecord A)^(t+1)) := by
  rw [columnGramRecord_power]
  rfl

/-- The contribution from any polynomial projector belongs to the genuine
finite covariant algebra, with no assumed spanning gadget. -/
theorem polynomial_contraction_mem_adjoin {a b c : ℕ} (hc : 0<c)
    (A : Matrix (Fin c) (Fin a×Fin b) K) (p : K[X]) :
    weightedContraction A (Polynomial.aeval (A*Aᴴ) p) ∈
      Algebra.adjoin K (Set.range (fun t : Fin c => rightMoment A t.val)) := by
  have h := linear_aeval_mem_span hc (A*Aᴴ) (weightedContraction A) p
  apply (show Submodule.span K (Set.range (fun t : Fin c => rightMoment A t.val)) ≤
      (Algebra.adjoin K (Set.range (fun t : Fin c => rightMoment A t.val))).toSubmodule from
    Submodule.span_le.mpr (fun _ hx => Algebra.subset_adjoin hx))
  exact h

/-- Actual generation by the projector contribution and R₀ suffices for
full generation by the finite recognizable covariant list. -/
theorem projector_pair_generation_suffices {a b c : ℕ} (hc : 0<c)
    (A : Matrix (Fin c) (Fin a×Fin b) K) (p : K[X])
    (hgen : Algebra.adjoin K
      ({weightedContraction A (Polynomial.aeval (A*Aᴴ) p),rightMoment A 0} :
        Set (Matrix (Fin b) (Fin b) K))=⊤) :
    Algebra.adjoin K (Set.range (fun t : Fin c => rightMoment A t.val))=⊤ := by
  apply top_unique
  rw [←hgen]
  apply Algebra.adjoin_le
  intro X hX
  rcases hX with rfl | hX
  · exact polynomial_contraction_mem_adjoin hc A p
  · have he : X=rightMoment A 0 := Set.mem_singleton_iff.mp hX
    rw [he]
    exact Algebra.subset_adjoin ⟨⟨0,hc⟩,rfl⟩

end Mathproof.Problem18PolynomialCovariantSpan20261001
end

-- Module 245/1686: Mathproof.Meta.Problem18IntertwinerLine20260930
section
/-! Ordered intertwiners of generating families: no determinant assumption,
and the adjoint-mate criterion needed for cross-Gram families. -/
namespace Problem18IntertwinerLine20260930
open Matrix
open Problem18MatrixAlgebraClassification20260929

section Endomorphisms
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V]

theorem intertwiner_isUnit (S T : ι → Module.End K V) (X : Module.End K V)
    (hX0 : X ≠ 0) (hgen : Algebra.adjoin K (Set.range S) = ⊤)
    (hX : ∀ i, X * S i = T i * X) : IsUnit X := by
  apply (LinearMap.isUnit_iff_ker_eq_bot X).2
  by_contra hk
  have hkt : LinearMap.ker X ≠ ⊤ := by
    intro h
    apply hX0
    exact LinearMap.ker_eq_top.mp h
  apply stabilizerAlgebra_ne_top (LinearMap.ker X) hk hkt
  apply top_unique
  rw [← hgen]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩ x hx
  change X (S i x) = 0
  have he := LinearMap.congr_fun (hX i) x
  change X (S i x) = T i (X x) at he
  rw [show X x = 0 from hx, map_zero] at he
  exact he
end Endomorphisms

section Matrices
variable {K i ι : Type*} [Field K] [StarRing K] [Fintype i] [DecidableEq i]

theorem matched_adjoint_gram (S T : ι → Matrix i i K) (mate : ι → ι)
    (hS : ∀ j, (S (mate j))ᴴ = S j) (hT : ∀ j, (T (mate j))ᴴ = T j)
    (X : Matrix i i K) (hX : ∀ j, X * S j = T j * X) (j : ι) :
    (Xᴴ * X) * S j = S j * (Xᴴ * X) := by
  have ht : S j * Xᴴ = Xᴴ * T j := by
    simpa only [Matrix.conjTranspose_mul, hS j, hT j] using
      congrArg Matrix.conjTranspose (hX (mate j))
  rw [Matrix.mul_assoc, hX j, ← Matrix.mul_assoc, ← ht, Matrix.mul_assoc]

theorem matched_adjoint_scalar_gram (S T : ι → Matrix i i K) (mate : ι → ι)
    (hS : ∀ j, (S (mate j))ᴴ = S j) (hT : ∀ j, (T (mate j))ᴴ = T j)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤)
    (X : Matrix i i K) (hX : ∀ j, X * S j = T j * X) :
    FiniteFieldOrthogonalUnitaryTI.IsScalar (Xᴴ * X) := by
  apply FiniteFieldOrthogonalUnitaryTI.scalar_of_generates _ _ hgen
  rintro _ ⟨j, rfl⟩
  exact matched_adjoint_gram S T mate hS hT X hX j

end Matrices
end Problem18IntertwinerLine20260930
end

-- Module 246/1686: Mathproof.Meta.Problem18CorrectedCrossGram20260930
section
/-! The scalar correction and adjoint mates for the second ordered family. -/
namespace Problem18CorrectedCrossGram20260930
open Matrix
variable {K a b t : Type*} [Field K] [StarRing K]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

def crossGram (A : t → Matrix a b K) (kl : t × t) : Matrix a a K :=
  A kl.1 * (A kl.2)ᴴ

theorem crossGram_mate (A : t → Matrix a b K) (kl : t × t) :
    (crossGram A kl.swap)ᴴ = crossGram A kl := by
  simp [crossGram, Matrix.conjTranspose_mul]

/-- Scaling the target slices changes their cross-Grams by the scalar norm. -/
theorem crossGram_smul (A : t → Matrix a b K) (z : K) (kl : t × t) :
    crossGram (fun k => z • A k) kl = (star z * z) • crossGram A kl := by
  simp only [crossGram, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm z (star z)]

end Problem18CorrectedCrossGram20260930
end

-- Module 247/1686: Mathproof.Meta.Problem18LargeSourcePredicate20261001
section
/-! Frozen common predicate for probability, algebra recognition, and recovery.
Canonical root action: P acts on a, Q on b, and R on c. -/
namespace Mathproof.Problem18LargeSourcePredicate20261001
open scoped BigOperators Matrix
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18PolynomialCovariantSpan20261001
variable {K : Type*} [Field K] [StarRing K] {a b c : ℕ}

def firstFamily (A : RectTensor a b c K) (t : Fin c) : Matrix (Fin b) (Fin b) K :=
  rightMoment A t.val

def middleSlice (A : RectTensor a b c K) (k : Fin b) : Matrix (Fin a) (Fin c) K :=
  fun i j => A j (i,k)

def secondFamily (A : RectTensor a b c K) (kl : Fin b×Fin b) : Matrix (Fin a) (Fin a) K :=
  Problem18CorrectedCrossGram20260930.crossGram (middleSlice A) kl

def Good (A : RectTensor a b c K) : Prop :=
  Algebra.adjoin K (Set.range (firstFamily A))=⊤ ∧
  Algebra.adjoin K (Set.range (secondFamily A))=⊤

theorem secondFamily_mate (A : RectTensor a b c K) (kl : Fin b×Fin b) :
    (secondFamily A kl.swap)ᴴ=secondFamily A kl :=
  Problem18CorrectedCrossGram20260930.crossGram_mate _ _

theorem rectangular_columnGram_hermitian (A : RectTensor a b c K) :
    (columnGramRecord A)ᴴ=columnGramRecord A := by
  simp only [columnGramRecord,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem firstFamily_mate (A : RectTensor a b c K) (t : Fin c) :
    (firstFamily A t)ᴴ=firstFamily A t := by
  unfold firstFamily
  rw [rightMoment_eq_partialTrace,←partialTraceRight_conjTranspose,
    Matrix.conjTranspose_pow,rectangular_columnGram_hermitian]

theorem secondFamily_eq_block (A : RectTensor a b c K) (k l : Fin b) (i j : Fin a) :
    secondFamily A (k,l) i j=columnGramRecord A (i,k) (j,l) := by
  simp [secondFamily,middleSlice,Problem18CorrectedCrossGram20260930.crossGram,
    columnGramRecord,Matrix.mul_apply,mul_comm]

theorem rectangular_columnGram_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hR : IsUnitary R) :
    columnGramRecord (rectAction P Q R A)=
      Matrix.kronecker P Q*columnGramRecord A*(Matrix.kronecker P Q)ᴴ := by
  have hg : ∀ X : RectTensor a b c K,columnGramRecord (R*X)=columnGramRecord X := by
    intro X
    unfold columnGramRecord
    congr 1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Rᴴ R,
      hR,Matrix.one_mul]
  rw [rectAction,Matrix.mul_assoc,hg,columnGramRecord_right]

theorem firstFamily_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) (t : Fin c) :
    firstFamily (rectAction P Q R A) t=Q*firstFamily A t*Qᴴ := by
  simp only [firstFamily,rightMoment_eq_partialTrace]
  rw [rectangular_columnGram_action A P Q R hR,
    unitary_conjugate_pow _ _ (unitary_kronecker P Q hP hQ),
    partialTraceRight_covariant _ P Q hP]

theorem first_generation_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) (hgen : Algebra.adjoin K (Set.range (firstFamily A))=⊤) :
    Algebra.adjoin K (Set.range (firstFamily (rectAction P Q R A)))=⊤ := by
  have he : firstFamily (rectAction P Q R A)=fun t=>Q*firstFamily A t*Qᴴ := by
    funext t
    exact firstFamily_action A P Q R hP hQ hR t
  rw [he]
  exact generating_family_unitary_conjugate _ Q hQ hgen

end Mathproof.Problem18LargeSourcePredicate20261001
end

-- Module 248/1686: Mathproof.Meta.Problem18Elimination20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
Gaussian elimination with arbitrary linear observations. No enumeration of field
coefficients is used. The observations can be the identity (span membership) or
the first projection of an augmented system (coordinate recovery).
-/
namespace Problem18Elimination20260929
variable {K M ι : Type*} [Field K] [DecidableEq K]
  [AddCommGroup M] [Module K M]

def pivot (coords : List ι) (p : M →ₗ[K] (ι → K)) (v : M) : Option ι :=
  coords.find? (fun i => decide (p v i ≠ 0))

def eliminate (p : M →ₗ[K] (ι → K)) (i : ι) (v : M) : M →ₗ[K] M :=
  LinearMap.id - (p v i)⁻¹ • (((LinearMap.proj i).comp p).smulRight v)

@[simp] theorem eliminate_apply (p : M →ₗ[K] (ι → K)) (i : ι) (v x : M) :
    eliminate p i v x = x - (p x i / p v i) • v := by
  simp [eliminate, div_eq_mul_inv, smul_smul, mul_comm]

def reduce (coords : List ι) (p : M →ₗ[K] (ι → K)) : List M → M →ₗ[K] M
  | [] => LinearMap.id
  | v :: vs => match pivot coords p v with
    | none => reduce coords p vs
    | some i => (reduce coords p (vs.map (eliminate p i v))).comp (eliminate p i v)
termination_by vs => vs.length

def rowSpan (vs : List M) : Submodule K M := Submodule.span K {v | v ∈ vs}

lemma mem_rowSpan (vs : List M) (v : M) (h : v ∈ vs) : v ∈ rowSpan (K := K) vs :=
  Submodule.subset_span h

lemma rowSpan_cons (v : M) (vs : List M) : rowSpan (K := K) vs ≤ rowSpan (K := K) (v :: vs) :=
  Submodule.span_mono (by intro x hx; exact List.mem_cons_of_mem v hx)

lemma pivot_none (coords : List ι) (hc : ∀ i, i ∈ coords)
    (p : M →ₗ[K] (ι → K)) (v : M) (h : pivot coords p v = none) : p v = 0 := by
  funext i
  have h' := List.find?_eq_none.mp h i (hc i)
  simpa using h'

lemma pivot_some (coords : List ι) (p : M →ₗ[K] (ι → K)) (v : M) (i : ι)
    (h : pivot coords p v = some i) : p v i ≠ 0 := by
  have h' := List.find?_some h
  simpa using h'

/-- The residual differs from the input by a row combination, preserves the
kernel of the observation map, and annihilates the observations of every row. -/
theorem reduce_spec (coords : List ι) (hc : ∀ i, i ∈ coords)
    (p : M →ₗ[K] (ι → K)) (vs : List M) :
    (∀ x, x - reduce coords p vs x ∈ rowSpan (K := K) vs) ∧
    (∀ x, p x = 0 → p (reduce coords p vs x) = 0) ∧
    (∀ v ∈ vs, p (reduce coords p vs v) = 0) := by
  cases vs with
  | nil => simp [reduce, rowSpan]
  | cons v vs =>
    cases hp : pivot coords p v with
    | none =>
      obtain ⟨hd, hk, hr⟩ := reduce_spec coords hc p vs
      have hv := pivot_none coords hc p v hp
      simp only [reduce, hp]
      refine ⟨fun x => rowSpan_cons v vs (hd x), hk, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        exact hk v hv
      · exact hr w hw
    | some i =>
      let E := eliminate p i v
      obtain ⟨hd, hk, hr⟩ := reduce_spec coords hc p (vs.map E)
      have hv := pivot_some coords p v i hp
      have hsub : rowSpan (K := K) (vs.map E) ≤ rowSpan (K := K) (v :: vs) := by
        apply Submodule.span_le.mpr
        intro w hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        simp only [E, eliminate_apply]
        exact Submodule.sub_mem _ (mem_rowSpan _ _ (List.mem_cons_of_mem _ hz))
          (Submodule.smul_mem _ _ (mem_rowSpan _ _ (List.mem_cons_self)))
      simp only [reduce, hp, LinearMap.comp_apply]
      refine ⟨?_, ?_, ?_⟩
      · intro x
        have hfirst : x - E x ∈ rowSpan (K := K) (v :: vs) := by
          simpa [E] using (Submodule.smul_mem (rowSpan (K := K) (v :: vs)) (p x i / p v i)
            (mem_rowSpan (v :: vs) v (List.mem_cons_self)))
        have hsum := Submodule.add_mem _ hfirst (hsub (hd (E x)))
        simpa only [sub_add_sub_cancel] using hsum
      · intro x hx
        have hEx : E x = x := by simp [E, hx]
        exact hk (E x) (by rw [hEx]; exact hx)
      · intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · subst w
          have hEv : E v = 0 := by simp [E, hv]
          change p (reduce coords p (vs.map E) (E v)) = 0
          rw [hEv, map_zero, map_zero]
        · exact hr (E w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
termination_by vs.length

/-- Exact observed-span criterion, valid even for dependent or zero rows. -/
theorem reduce_eq_zero_iff (coords : List ι) (hc : ∀ i, i ∈ coords)
    (p : M →ₗ[K] (ι → K)) (vs : List M) (x : M) :
    p (reduce coords p vs x) = 0 ↔ p x ∈ (rowSpan (K := K) vs).map p := by
  obtain ⟨hd, hk, hr⟩ := reduce_spec coords hc p vs
  let R := reduce coords p vs
  have hkill : rowSpan (K := K) vs ≤ LinearMap.ker (p.comp R) := by
    apply Submodule.span_le.mpr
    intro v hv
    exact hr v hv
  constructor
  · intro h
    refine Submodule.mem_map.mpr ⟨x - R x, hd x, ?_⟩
    simp only [map_sub, R, h, sub_zero]
  · intro h
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp h
    have hRy : p (R y) = 0 := hkill hy
    have hdiff : p (x - y) = 0 := by simp [map_sub, hxy]
    have hz := hk (x - y) hdiff
    change p (R (x - y)) = 0 at hz
    simpa only [map_sub, hRy, sub_zero] using hz

end Problem18Elimination20260929
end

-- Module 249/1686: Mathproof.Meta.Problem18ArrayElimination20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18ArrayElimination20260929
open Problem18Elimination20260929
variable {K : Type*} [Field K] [DecidableEq K] {n N : ℕ}

def read (v : Vector K N) : Fin N → K := fun i => v[i.val]
@[simp] theorem read_ofFn (f : Fin N → K) : read (Vector.ofFn f) = f := by
  funext i
  simp [read]

def observe (e : Fin n → Fin N) : (Fin N → K) →ₗ[K] (Fin n → K) :=
  LinearMap.pi (fun i => LinearMap.proj (e i))
@[simp] theorem observe_apply (e : Fin n → Fin N) (x : Fin N → K) (i : Fin n) :
    observe e x i = x (e i) := rfl

/-- Pivot lookup with its exact number of field equality comparisons. -/
def findPivot (e : Fin n → Fin N) (v : Vector K N) :
    List (Fin n) → Option (Fin n) × ℕ
  | [] => (none, 0)
  | i :: is => if read v (e i) = 0 then
      let r := findPivot e v is
      (r.1, r.2 + 1)
    else (some i, 1)

theorem findPivot_fst (e : Fin n → Fin N) (v : Vector K N) (cs : List (Fin n)) :
    (findPivot e v cs).1 = pivot cs (observe e) (read v) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    simp only [findPivot, pivot, List.find?_cons, observe_apply]
    by_cases h : read v (e i) = 0 <;> simp [h, ih, pivot]

theorem findPivot_cost_le (e : Fin n → Fin N) (v : Vector K N) (cs : List (Fin n)) :
    (findPivot e v cs).2 ≤ cs.length := by
  induction cs with
  | nil => simp [findPivot]
  | cons i cs ih =>
    simp only [findPivot, List.length_cons]
    split <;> simp_all <;> omega

/-- Eager row update: one division, N multiplications and N subtractions. -/
def eliminateArray (e : Fin n → Fin N) (i : Fin n) (v x : Vector K N) : Vector K N :=
  let a := read x (e i) / read v (e i)
  Vector.ofFn (fun j => read x j - a * read v j)

@[simp] theorem eliminateArray_read (e : Fin n → Fin N) (i : Fin n) (v x : Vector K N) :
    read (eliminateArray e i v x) = eliminate (observe e) i (read v) (read x) := by
  ext j
  simp [eliminateArray, eliminate_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Executable elimination on stored arrays. The second component counts field
comparisons and field arithmetic; array/list and bit costs are separate. -/
def reduceArray (cs : List (Fin n)) (e : Fin n → Fin N) :
    List (Vector K N) → Vector K N → Vector K N × ℕ
  | [], x => (x, 0)
  | v :: vs, x =>
    let fp := findPivot e v cs
    match fp.1 with
    | none => let r := reduceArray cs e vs x
              (r.1, r.2 + fp.2)
    | some i => let E := eliminateArray e i v
                let r := reduceArray cs e (vs.map E) (E x)
                (r.1, r.2 + fp.2 + (vs.length + 1) * (2 * N + 1))
termination_by vs => vs.length

/-- The array implementation computes the exact linear residual specification. -/
theorem reduceArray_read (cs : List (Fin n)) (e : Fin n → Fin N)
    (vs : List (Vector K N)) (x : Vector K N) :
    read (reduceArray cs e vs x).1 =
      reduce cs (observe e) (vs.map read) (read x) := by
  cases vs with
  | nil => simp [reduceArray, reduce]
  | cons v vs =>
    have hp := findPivot_fst e v cs
    cases h : (findPivot e v cs).1 with
    | none =>
      have h' : pivot cs (observe e) (read v) = none := hp.symm.trans h
      simp only [reduceArray, h, List.map_cons, reduce, h']
      exact reduceArray_read cs e vs x
    | some i =>
      have h' : pivot cs (observe e) (read v) = some i := hp.symm.trans h
      simp only [reduceArray, h, List.map_cons, reduce, h', LinearMap.comp_apply]
      rw [reduceArray_read]
      simp only [List.map_map, Function.comp_def, eliminateArray_read]
termination_by vs.length

/-- Uniform quadratic-in-row-count field-operation bound, independent of |K|.
This is a count of the operations explicitly charged by reduceArray, not a
Turing-machine bit-time theorem. -/
theorem reduceArray_cost_le (cs : List (Fin n)) (e : Fin n → Fin N)
    (vs : List (Vector K N)) (x : Vector K N) :
    (reduceArray cs e vs x).2 ≤
      vs.length * cs.length + (2 * N + 1) * vs.length ^ 2 := by
  cases vs with
  | nil => simp [reduceArray]
  | cons v vs =>
    have hp := findPivot_cost_le e v cs
    cases h : (findPivot e v cs).1 with
    | none =>
      have ih := reduceArray_cost_le cs e vs x
      simp only [reduceArray, h, List.length_cons]
      nlinarith
    | some i =>
      have ih := reduceArray_cost_le cs e
        (vs.map (eliminateArray e i v)) (eliminateArray e i v x)
      simp only [List.length_map] at ih
      simp only [reduceArray, h, List.length_cons]
      nlinarith [sq_nonneg (vs.length : ℤ)]
termination_by vs.length

/-- Decide row-span membership with elimination, never enumerating scalars. -/
def spanCheck (vs : List (Vector K N)) (x : Vector K N) : Bool × ℕ :=
  let r := reduceArray (List.finRange N) id vs x
  (decide (read r.1 = 0), r.2 + N)

theorem spanCheck_iff (vs : List (Vector K N)) (x : Vector K N) :
    (spanCheck vs x).1 = true ↔ read x ∈ rowSpan (K := K) (vs.map read) := by
  have ho : (observe (K := K) (id : Fin N → Fin N)) = LinearMap.id := by ext; rfl
  have h := reduce_eq_zero_iff (List.finRange N) (by simp) (observe id)
    (vs.map read) (read x)
  simpa only [spanCheck, decide_eq_true_eq, reduceArray_read, ho,
    LinearMap.id_apply, Submodule.map_id] using h

theorem spanCheck_cost_le (vs : List (Vector K N)) (x : Vector K N) :
    (spanCheck vs x).2 ≤ vs.length * N + (2 * N + 1) * vs.length ^ 2 + N := by
  have h := reduceArray_cost_le (List.finRange N) id vs x
  simp only [List.length_finRange] at h
  exact Nat.add_le_add_right h N

end Problem18ArrayElimination20260929
end

-- Module 250/1686: Mathproof.Meta.Problem18MatrixSpanCheck20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18MatrixSpanCheck20261001
open Matrix
open Problem18ArrayElimination20260929 Problem18Elimination20260929
variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

def flattenLinear : Matrix (Fin n) (Fin n) K→ₗ[K](Fin (n*n)→K) where
  toFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatten (M : Matrix (Fin n) (Fin n) K) : Vector K (n*n) :=
  Vector.ofFn (flattenLinear M)

@[simp] theorem read_flatten (M : Matrix (Fin n) (Fin n) K) :
    read (flatten M)=flattenLinear M := read_ofFn _

theorem flattenLinear_injective : Function.Injective (flattenLinear (K:=K) (n:=n)) := by
  intro M N h
  apply Matrix.ext
  intro i j
  have hh := congrFun h (finProdFinEquiv (i,j))
  change M (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2=
    N (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 at hh
  simpa only [Equiv.symm_apply_apply] using hh

/-- Actual deterministic list-of-matrices span membership. -/
def matrixSpanCheck (ms : List (Matrix (Fin n) (Fin n) K))
    (M : Matrix (Fin n) (Fin n) K) : Bool×ℕ :=
  spanCheck (ms.map flatten) (flatten M)

theorem matrixSpanCheck_correct (ms : List (Matrix (Fin n) (Fin n) K))
    (M : Matrix (Fin n) (Fin n) K) :
    (matrixSpanCheck ms M).1=true ↔ M∈Submodule.span K {A | A∈ms} := by
  rw [matrixSpanCheck,spanCheck_iff,read_flatten]
  have hm : (ms.map flatten).map read=ms.map flattenLinear := by
    simp only [List.map_map,Function.comp_def,read_flatten]
  rw [hm]
  have hs : rowSpan (K:=K) (ms.map flattenLinear)=
      (rowSpan (K:=K) ms).map flattenLinear := by
    rw [rowSpan,rowSpan,Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_setOf_eq,List.mem_map,Set.mem_image]
  rw [hs]
  constructor
  · intro h
    obtain ⟨A,hA,hAM⟩ := Submodule.mem_map.mp h
    exact flattenLinear_injective hAM ▸ hA
  · intro h
    exact Submodule.mem_map.mpr ⟨M,h,rfl⟩

end Mathproof.Problem18MatrixSpanCheck20261001
end

-- Module 251/1686: Mathproof.Meta.Problem18ExecutableAlgebra20261001
section
namespace Mathproof.Problem18ExecutableAlgebra20261001
open scoped BigOperators Matrix
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18MatrixSpanCheck20261001
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

def selectWordsExec (S : Fin m → Matrix (Fin n) (Fin n) K)
    (chosen candidates : List (List (Fin m))) : List (List (Fin m)) :=
  candidates.foldl (fun ws w=>
    if (matrixSpanCheck (ws.map (matrixWord S)) (matrixWord S w)).1 then ws else w::ws) chosen

theorem checkedWordSpan (S : Fin m → Matrix (Fin n) (Fin n) K)
    (ws : List (List (Fin m))) (M : Matrix (Fin n) (Fin n) K) :
    (matrixSpanCheck (ws.map (matrixWord S)) M).1=true ↔ M∈selectedWordSpan S ws := by
  rw [matrixSpanCheck_correct,selectedWordSpan]
  have he : {A | A ∈ ws.map (matrixWord S)}=matrixWord S '' {w | w∈ws} := by
    ext X
    simp only [Set.mem_setOf_eq,List.mem_map,Set.mem_image]
  rw [he]

theorem selectWordsExec_eq (S : Fin m → Matrix (Fin n) (Fin n) K)
    (chosen candidates : List (List (Fin m))) :
    selectWordsExec S chosen candidates=selectWords S chosen candidates := by
  classical
  unfold selectWordsExec selectWords
  apply congrArg (fun f=>candidates.foldl f chosen)
  funext ws w
  by_cases h : matrixWord S w∈selectedWordSpan S ws
  · have hh := (checkedWordSpan S ws (matrixWord S w)).mpr h
    simp only [hh,if_pos h,ite_true]
  · have hh : (matrixSpanCheck (ws.map (matrixWord S)) (matrixWord S w)).1=false := by
      cases he : (matrixSpanCheck (ws.map (matrixWord S)) (matrixWord S w)).1
      · rfl
      · exact False.elim (h ((checkedWordSpan S ws _).mp he))
    simp only [hh,if_neg h,Bool.false_eq_true,ite_false]

def wordSearch (S : Fin m → Matrix (Fin n) (Fin n) K) : ℕ → List (List (Fin m))
  | 0 => selectWordsExec S [] [[]]
  | k+1 => selectWordsExec S (wordSearch S k) (generatorWordCandidates (wordSearch S k))

theorem wordSearch_eq (S : Fin m → Matrix (Fin n) (Fin n) K) (k : ℕ) :
    wordSearch S k=wordBasisSearch S k := by
  induction k with
  | zero => exact selectWordsExec_eq S [] [[]]
  | succ k ih => simp only [wordSearch,selectWordsExec_eq,ih,wordBasisSearch]

def generationCheck (S : Fin m → Matrix (Fin n) (Fin n) K) : Bool :=
  let ms:=(wordSearch S (n^2+1)).map (matrixWord S)
  (List.finRange n).all fun i=>(List.finRange n).all fun j=>
    (matrixSpanCheck ms (Matrix.single i j 1)).1

theorem generationCheck_correct (S : Fin m → Matrix (Fin n) (Fin n) K) :
    generationCheck S=true ↔ Algebra.adjoin K (Set.range S)=⊤ := by
  have ht : generationCheck S=true ↔ ∀ i j : Fin n,
      Matrix.single i j 1∈selectedWordSpan S (wordSearch S (n^2+1)) := by
    simp only [generationCheck,List.all_eq_true,List.mem_finRange,forall_true_left,
      checkedWordSpan]
  rw [ht,wordSearch_eq]
  constructor
  · intro h
    have hs : selectedWordSpan S (wordBasisSearch S (n^2+1))=⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro M
      rw [Matrix.matrix_eq_sum_single M]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.sum_mem
      intro j _
      have hh := (selectedWordSpan S (wordBasisSearch S (n^2+1))).smul_mem (M i j) (h i j)
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using hh
    have hh := algebraWordSpace_le_adjoin (K := K) S (n^2+1)
    rw [←wordBasisSearch_span,hs] at hh
    apply top_unique
    intro M _
    exact hh (Submodule.mem_top)
  · intro h i j
    have hs := wordBasisSearch_full S h
    simp only [Fintype.card_fin] at hs
    rw [hs]
    exact Submodule.mem_top

section Tensor
open Problem18LargeSourcePredicate20261001
open Problem18OrthogonalAssembly (RectTensor)
variable [StarRing K] {a b c : ℕ}

def secondIndexed (A : RectTensor a b c K) (t : Fin (b*b)) : Matrix (Fin a) (Fin a) K :=
  secondFamily A (finProdFinEquiv.symm t)

end Tensor
end Mathproof.Problem18ExecutableAlgebra20261001
end

-- Module 252/1686: Mathproof.Meta.Problem18LargeSourceCovariance20261001
section
namespace Mathproof.Problem18LargeSourceCovariance20261001
open scoped BigOperators Matrix
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18LargeSourcePredicate20261001
variable {K : Type*} [Field K] [StarRing K] {a b c : ℕ}

def blockFamily (X : Matrix (Fin a×Fin b) (Fin a×Fin b) K)
    (kl : Fin b×Fin b) : Matrix (Fin a) (Fin a) K := fun i j=>X (i,kl.1) (j,kl.2)

theorem blockFamily_conjugate (X : Matrix (Fin a×Fin b) (Fin a×Fin b) K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (kl : Fin b×Fin b) :
    blockFamily (Matrix.kronecker P Q*X*(Matrix.kronecker P Q)ᴴ) kl=
      ∑ k : Fin b,∑ l : Fin b,(Q kl.1 k*star (Q kl.2 l)) • (P*blockFamily X (k,l)*Pᴴ) := by
  ext i j
  simp only [blockFamily,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_mul,
    Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext j'
    arg 2; ext l
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j' _
  apply Finset.sum_congr rfl
  intro i' _
  ring

theorem secondFamily_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hR : IsUnitary R) (kl : Fin b×Fin b) :
    secondFamily (rectAction P Q R A) kl=
      ∑ k : Fin b,∑ l : Fin b,(Q kl.1 k*star (Q kl.2 l)) • (P*secondFamily A (k,l)*Pᴴ) := by
  have he (Y : RectTensor a b c K) : secondFamily Y=blockFamily (columnGramRecord Y) := by
    funext kl i j
    exact secondFamily_eq_block Y kl.1 kl.2 i j
  rw [he,rectangular_columnGram_action A P Q R hR,blockFamily_conjugate,he]

theorem adjoint_unitary {n : ℕ} (P : Matrix (Fin n) (Fin n) K) (hP : IsUnitary P) :
    IsUnitary Pᴴ := by
  simpa only [IsUnitary,Matrix.conjTranspose_conjTranspose] using unitary_mul_conjTranspose hP

theorem action_adjoint_inverse (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) : rectAction Pᴴ Qᴴ Rᴴ (rectAction P Q R A)=A := by
  have hW := unitary_kronecker P Q hP hQ
  unfold rectAction
  unfold Matrix.kronecker
  rw [←Matrix.conjTranspose_kronecker]
  calc Rᴴ*(R*A*(Matrix.kronecker P Q).transpose)*((Matrix.kronecker P Q)ᴴ).transpose
      =(Rᴴ*R)*A*((Matrix.kronecker P Q)ᴴ*Matrix.kronecker P Q).transpose := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
       _=A := by rw [hR,hW]; simp

theorem conjugate_adjoint_cancel {n : ℕ} (P Z : Matrix (Fin n) (Fin n) K)
    (hP : IsUnitary P) : P*(Pᴴ*Z*P)*Pᴴ=Z := by
  calc P*(Pᴴ*Z*P)*Pᴴ=(P*Pᴴ)*Z*(P*Pᴴ) := by simp only [Matrix.mul_assoc]
       _=Z := by rw [unitary_mul_conjTranspose hP]; simp

theorem second_generation_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) (hgen : Algebra.adjoin K (Set.range (secondFamily A))=⊤) :
    Algebra.adjoin K (Set.range (secondFamily (rectAction P Q R A)))=⊤ := by
  let J := Algebra.adjoin K (Set.range (secondFamily (rectAction P Q R A)))
  have hfull := generating_family_unitary_conjugate (secondFamily A) P hP hgen
  apply top_unique
  rw [←hfull]
  apply Algebra.adjoin_le
  rintro X ⟨kl,rfl⟩
  have he := secondFamily_action (rectAction P Q R A) Pᴴ Qᴴ Rᴴ
    (adjoint_unitary R hR) kl
  rw [action_adjoint_inverse A P Q R hP hQ hR] at he
  change P*secondFamily A kl*Pᴴ∈J
  rw [he]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.conjTranspose_conjTranspose,conjugate_adjoint_cancel P _ hP]
  apply J.sum_mem
  intro k _
  apply J.sum_mem
  intro l _
  exact J.smul_mem (Algebra.subset_adjoin ⟨(k,l),rfl⟩) _

theorem good_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) (hA : Good A) : Good (rectAction P Q R A) :=
  ⟨first_generation_action A P Q R hP hQ hR hA.1,
    second_generation_action A P Q R hP hQ hR hA.2⟩

theorem good_action_iff (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) : Good (rectAction P Q R A) ↔ Good A := by
  refine ⟨?_,good_action A P Q R hP hQ hR⟩
  intro h
  have hh := good_action _ Pᴴ Qᴴ Rᴴ (adjoint_unitary P hP)
    (adjoint_unitary Q hQ) (adjoint_unitary R hR) h
  simpa only [action_adjoint_inverse A P Q R hP hQ hR] using hh

end Mathproof.Problem18LargeSourceCovariance20261001
end

-- Module 253/1686: Mathproof.Meta.Problem18LargeRootPredicate20261001
section
namespace Mathproof.Problem18LargeRootPredicate20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18AllFormatRoot20260930 Problem18LargeSourcePredicate20261001
open Problem18LargeSourceCovariance20261001 Problem18ExecutableAlgebra20261001
open Problem18PolynomialCovariantSpan20261001
variable {K : Type} [Field K] {a b c : ℕ}

/-- Literal root involution; executable even on malformed field parameters. -/
def rawAdjoint {i j : Type*} (u : Bool) (q : ℕ) (A : Matrix i j K) : Matrix j i K :=
  if u then (A.map (fun x=>x^q)).transpose else A.transpose

def rawFirst (u : Bool) (q : ℕ) (A : RectTensor a b c K) (t : Fin c) :
    Matrix (Fin b) (Fin b) K :=
  partialTraceRight ((rawAdjoint u q A*(A*rawAdjoint u q A)^t.val*A).transpose)

def rawSecond (u : Bool) (q : ℕ) (A : RectTensor a b c K) (kl : Fin b×Fin b) :
    Matrix (Fin a) (Fin a) K :=
  middleSlice A kl.1*rawAdjoint u q (middleSlice A kl.2)

def RawGood (u : Bool) (q : ℕ) (A : RectTensor a b c K) : Prop :=
  Algebra.adjoin K (Set.range (rawFirst u q A))=⊤ ∧
  Algebra.adjoin K (Set.range (rawSecond u q A))=⊤

def rawCheck [DecidableEq K] (u : Bool) (q : ℕ) (A : RectTensor a b c K) : Bool :=
  generationCheck (rawFirst u q A) &&
  generationCheck (fun t : Fin (b*b)=>rawSecond u q A (finProdFinEquiv.symm t))

theorem rawCheck_correct [DecidableEq K] (u : Bool) (q : ℕ) (A : RectTensor a b c K) :
    rawCheck u q A=true ↔ RawGood u q A := by
  have he : Set.range (fun t : Fin (b*b)=>rawSecond u q A (finProdFinEquiv.symm t))=
      Set.range (rawSecond u q A) := by
    ext X
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨finProdFinEquiv.symm t,rfl⟩
    · rintro ⟨kl,rfl⟩; exact ⟨finProdFinEquiv kl,by simp⟩
  simp only [rawCheck,Bool.and_eq_true,generationCheck_correct,he,RawGood]

section Compatible
variable [StarRing K] (u : Bool) (q : ℕ)
  (hs : ∀x : K,(if u then x^q else x)=star x)
include hs

theorem rawAdjoint_eq {i j : Type*} (A : Matrix i j K) : rawAdjoint u q A=Aᴴ := by
  ext i j
  cases u <;> simpa [rawAdjoint,Matrix.conjTranspose_apply] using hs (A j i)

theorem rawFirst_eq (A : RectTensor a b c K) : rawFirst u q A=firstFamily A := by
  funext t
  simp only [rawFirst,rawAdjoint_eq u q hs,firstFamily,rightMoment,weightedContraction,
    LinearMap.coe_mk,AddHom.coe_mk]

theorem rawSecond_eq (A : RectTensor a b c K) : rawSecond u q A=secondFamily A := by
  funext kl
  simp only [rawSecond,rawAdjoint_eq u q hs,secondFamily,
    Problem18CorrectedCrossGram20260930.crossGram]

theorem rawGood_iff (A : RectTensor a b c K) : RawGood u q A ↔ Good A := by
  simp only [RawGood,Good,rawFirst_eq u q hs,rawSecond_eq u q hs]

theorem root_isometry_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) K) :
    isometry u q P ↔ IsUnitary P := by
  have he := rawAdjoint_eq u q hs P
  change (if u then _ else _) ↔ _
  cases u <;> simp only [rawAdjoint,Bool.false_eq_true,ite_false,ite_true] at he ⊢
  all_goals change _*P=1 ↔ Pᴴ*P=1; rw [he]

theorem rawGood_equivalent (A B : RectTensor a b c K) (h : equivalent u q A B) :
    RawGood u q A ↔ RawGood u q B := by
  obtain ⟨P,Q,R,hP,hQ,hR,rfl⟩:=h
  rw [rawGood_iff u q hs,rawGood_iff u q hs]
  exact (good_action_iff A P Q R ((root_isometry_iff u q hs P).mp hP)
    ((root_isometry_iff u q hs Q).mp hQ) ((root_isometry_iff u q hs R).mp hR)).symm
end Compatible

def identityStar : StarRing K where
  star := id
  star_involutive := fun _=>rfl
  star_mul := fun x y=>mul_comm x y
  star_add := fun _ _=>rfl

/-- Invariance for the root's literal two group actions, with no supplied involution. -/
theorem rawGood_invariant [Fintype K] (u : Bool) (q : ℕ) (hv : validSize K u q)
    (A B : RectTensor a b c K) (h : equivalent u q A B) :
    RawGood u q A ↔ RawGood u q B := by
  cases u with
  | false =>
    letI : StarRing K:=identityStar
    exact rawGood_equivalent false q (fun _=>rfl) A B h
  | true =>
    let d:=Classical.choice (Problem18UnitaryRootField20260930.exists_unitaryFieldData q hv)
    letI : StarRing K:=d.starRing
    exact rawGood_equivalent true q (fun x=>(d.star_eq_power x).symm) A B h

theorem rawCheck_invariant [Fintype K] [DecidableEq K] (u : Bool) (q : ℕ)
    (hv : validSize K u q) (A B : RectTensor a b c K) (h : equivalent u q A B) :
    rawCheck u q A=rawCheck u q B := by
  apply Bool.eq_iff_iff.mpr
  rw [rawCheck_correct,rawCheck_correct]
  exact rawGood_invariant u q hv A B h
end Mathproof.Problem18LargeRootPredicate20261001
end

-- Module 254/1686: Mathproof.Meta.Problem18TypedSourceCheck20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18TypedSourceCheck20261001
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
open Problem18OrthogonalAssembly (RectTensor)
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {a b c : Nat}

/-- The literal three branches on a sorted tensor. Casts only reindex a singleton
axis; no existence test, probabilistic routine, or bounded solver is called. -/
def sortedCheck (B : Nat) (u : Bool) (q : Nat) (A : RectTensor a b c K) : Bool :=
  if b<B then true else
    if h:a=1 then Problem18BoundaryRawChecks20261001.firstCheck u q (h ▸ A)
    else Problem18LargeRootPredicate20261001.rawCheck u q A

/-- One typed source predicate for every orientation. -/
def sourceCheck (B : Nat) (u : Bool) (q : Nat) (A : RectTensor a b c K) : Bool :=
  sortedCheck B u q (tensorEquiv (sortOrder a b c) A)

theorem sortedCheck_invariant (B : Nat) (u : Bool) (q : Nat) (hv : validSize K u q)
    (A A' : RectTensor a b c K) (h : equivalent u q A A') :
    sortedCheck B u q A=sortedCheck B u q A' := by
  unfold sortedCheck
  split_ifs with hb ha
  · rfl
  · subst a
    exact Problem18BoundaryQueryAssembly20261001.firstCheck_invariant u q hv A A' h
  · exact Problem18LargeRootPredicate20261001.rawCheck_invariant u q hv A A' h

theorem sourceCheck_invariant (B : Nat) (u : Bool) (q : Nat) (hv : validSize K u q)
    (A A' : RectTensor a b c K) (h : equivalent u q A A') :
    sourceCheck B u q A=sourceCheck B u q A' :=
  sortedCheck_invariant B u q hv _ _ ((tensorEquiv_equivalent (sortOrder a b c) u q A A').mp h)

theorem sourceCheck_small (B : Nat) (u : Bool) (q : Nat) (hm : median a b c<B)
    (A : RectTensor a b c K) : sourceCheck B u q A=true := by
  have hs : (shape (sortOrder a b c) a b c).2.1<B := by
    rw [sorted_middle_median]
    exact hm
  simp only [sourceCheck,sortedCheck,if_pos hs]

end Mathproof.Problem18TypedSourceCheck20261001
end

-- Module 255/1686: Mathproof.Meta.Problem18IMPWordBounds20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18IMPWordBounds20261001
open Lax13Proofs.Compile Lax13Proofs.Imp

theorem layoutFitsWords (L : Layout) (s : ℕ) :
    L.FitsWords (2^(s+1))
      (s+1+(L.temps+2+L.scalars.length+L.arrays.length+1)) := by
  let C := L.temps+2+L.scalars.length+L.arrays.length+1
  have hb : 1 ≤ 2^(s+1) := Nat.one_le_pow _ _ (by omega)
  have hc : C ≤ 2^C := (Nat.lt_two_pow_self (n := C)).le
  have hpow : 2^(s+1) ≤ 2^(s+1+C) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, hpow, ?_⟩
  · have h := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ s+1 by omega)
    norm_num at h ⊢
  · calc
      L.span (2^(s+1)) ≤ C * 2^(s+1) := by
        dsimp [Layout.span, C]
        have h := Nat.mul_le_mul_left (L.temps+2+L.scalars.length) hb
        nlinarith
      _ ≤ 2^C * 2^(s+1) := Nat.mul_le_mul_right _ hc
      _ = 2^(s+1+C) := by rw [←pow_add]; congr 1; omega

theorem output_bounded {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) (hσ : ∀v ∈ σ.out, v < B) :
    ∀v ∈ σ'.out, v < B := by
  induction h with
  | skip => exact hσ
  | assign _ => exact hσ
  | store _ _ _ => exact hσ
  | seq _ _ ih ih' => exact ih' (ih hσ)
  | ite_true _ _ ih => exact ih hσ
  | ite_false _ _ ih => exact ih hσ
  | while_true _ _ _ ih ih' => exact ih' (ih hσ)
  | while_false _ => exact hσ
  | read _ => exact hσ
  | write he =>
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hσ v hv
      · have hv' : v = _ := List.mem_singleton.mp hv
        subst v
        exact Expr.lt_of_evalB he

end Mathproof.Problem18IMPWordBounds20261001
end

-- Module 256/1686: Mathproof.Meta.Problem18RAMLax13ProofsTransfer20261001
-- Third-party (see NOTICE B5): Adapted from Lax archive submission 13, "The Word RAM" (https://github.com/lax-archive/lax-submissions@92ae2d6275d09b856c02d6f851755590fdcb30ed, word-ram/), by Jan Dreier and Claude Fable 5 (Anthropic), Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

/-!
The boundary: from an IMP+ run to a statement about the machine.

This is the one theorem an algorithm proof ends with, and the only
place where the word length appears. Everything below it — the value
bound, the compiler, the layout invariant, the machine — has been
discharged once and for all; what a user brings is a single predicate
about their own program.

`Solves L c D f B K` is that predicate: the command `c` compiles under
the layout `L`, every entry of an admissible input is below the bound,
and on every admissible input the command runs to an environment whose
output tape is the value of `f`, at a cost of at most `K`, every value
it produces staying below the bound. Nothing in it mentions `w`, the
machine, or the compiler.

The bound `B` and the cost `K` are functions of the input, and that is
what makes the word-length hypothesis of the conclusion sayable in the
style of the concept: an algorithm's values are bounded in terms of what
it read — `c * (n + 1)` for a graph on `n` vertices — so the hypothesis
that comes out is `∀ x ∈ D, L.span (B x) ≤ 2 ^ w`, an explicit
inequality against `2 ^ w` with the constant written in. A program whose
values are bounded outright uses a constant function and loses nothing.

The cost is separated from the conclusion's time bound by one
inequality, `L.const * K x ≤ T x`, so that a statement may be made at a
round constant instead of at whatever the cost model happens to add up
to; `Solves.computesInTime` is the version that takes the product as it
comes.
-/

namespace Lax13Proofs.Transfer

open Lax13.Ram Lax13Proofs.Imp Lax13Proofs.Compile
open Lax13Proofs.Simulation Lax13Proofs.Reasoning

/-- The obligation the pipeline asks of one program: `c` compiles under
`L`, admissible inputs have entries below `B`, and on an admissible
input `c` runs to output `f x` at cost at most `K x` with every value
below `B x`. This is stated entirely in IMP+; the word length, the
machine and the compiler do not occur. -/
structure Solves (L : Layout) (c : Com) (D : Set (List ℕ)) (f : List ℕ → List ℕ)
    (B K : List ℕ → ℕ) : Prop where
  /-- Every name the command mentions is in the layout. -/
  ok : Com.Ok L c
  /-- Admissible inputs fit under the bound. -/
  inp : ∀ x ∈ D, ∀ v ∈ x, v < B x
  /-- On an admissible input the command computes `f`, within the cost
  and under the bound. The declared array lengths are chosen per input:
  an algorithm sizes its arrays by what it reads, and the compiled
  program does not represent them at all. -/
  run : ∀ x ∈ D, ∃ (ext : String → ℕ) (σ' : Env),
    Run (B x) c (initEnv ext x) σ' (K x) ∧ σ'.out = f x

end Lax13Proofs.Transfer
end

-- Module 260/1686: Mathproof.Meta.Problem18IMPPolynomialCompiler20261001
-- End of third-party portion.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18IMPPolynomialCompiler20261001
open Lax13Proofs.Compile Lax13Proofs.Imp Lax13Proofs.Reasoning
open Lax13Proofs.Simulation Lax51.RamPolytime Lax51.BinaryWordEncoding
open Mathproof.Problem18IMPWordBounds20261001

/-- An actual uniformly bounded IMP execution compiles to the actual word-RAM
polynomial-time definition. This compiler does not supply an algorithm's run. -/
theorem ramPolytime_of_bounded_imp
    (L : Layout) (c : Com) (f : List ℕ → List ℕ) (P T : Polynomial ℕ)
    (hok : Com.Ok L c)
    (hrun : ∀ x : List ℕ, ∃ (ext : String → ℕ) (σ : Env),
      Run (2^(P.eval (bitSize x)+bitSize x+1)) c
        (initEnv ext (x.length::x)) σ (T.eval (bitSize x)) ∧ σ.out=f x) :
    RamPolytime f := by
  let C := L.temps+2+L.scalars.length+L.arrays.length+1
  let W : Polynomial ℕ := P+Polynomial.X+Polynomial.C (1+C)
  let U : Polynomial ℕ := Polynomial.C L.const*T
  refine ⟨compileProgram L c,W,U,?_⟩
  intro x
  let n := bitSize x
  let s := P.eval n+n
  let B := 2^(s+1)
  have hW : W.eval n=s+1+C := by simp [W,s]; omega
  have hT : U.eval n=L.const*T.eval n := by simp [U]
  have hinput : ∀v ∈ x.length::x,v<B := by
    intro v hv
    have hp : 2^(bitSize x+1) ≤ B := Nat.pow_le_pow_right (by omega) (by dsimp [s,n]; omega)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one x).trans_le hp
    · exact (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hv).trans_le hp
  obtain ⟨ext,σ,⟨k,hk,hbs⟩,hout⟩ := hrun x
  have hfit : L.FitsWords B (W.eval n) := by
    rw [hW]
    exact layoutFitsWords L s
  have houtput : ∀v ∈ f x,v<B := by
    rw [←hout]
    exact output_bounded hbs (by simp [initEnv])
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (hinput v hv).trans_le hfit.bound
    · exact (houtput v hv).trans_le hfit.bound
  · intro w hw
    have hfitw : L.FitsWords B w :=
      ⟨hfit.one_lt,hfit.bound.trans (Nat.pow_le_pow_right (by omega) hw),
        hfit.span.trans (Nat.pow_le_pow_right (by omega) hw)⟩
    obtain ⟨t,ht,htRun⟩ := compileProgram_runsTo hfitw hok hinput hbs
    refine ⟨t,?_,?_⟩
    · change t ≤ U.eval n
      rw [hT]
      exact ht.trans (Nat.mul_le_mul_left _ hk)
    · simpa only [hout] using htRun

end Mathproof.Problem18IMPPolynomialCompiler20261001
end

-- Module 261/1686: Mathproof.Meta.Problem18PresentationSize20260930
-- Third-party (see NOTICE B7): Contains portions adapted from ten-proofs (https://github.com/openai/ten-proofs), Copyright (c) OpenAI, Apache-2.0; modified 2026 by David Ganz.
section
/-! Bounds for the actual field presentation and serialized root inputs. -/
namespace Mathproof.Problem18PresentationSize20260930
open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly
variable {K : Type} [Field K] [Fintype K]

theorem presentation_card (F : FieldPresentation K) : Fintype.card K = F.p ^ F.e := by
  simpa using Fintype.card_congr F.coordinate

theorem presentation_degree_lt_size (F : FieldPresentation K) :
    F.e < (Fintype.card K).size := by
  apply Nat.lt_size.mpr
  rw [presentation_card F]
  exact Nat.pow_le_pow_left F.prime.two_le F.e

theorem presentation_prime_le_card (F : FieldPresentation K) : F.p ≤ Fintype.card K := by
  rw [presentation_card F]
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt F.degree_pos)
  rw [he, pow_succ]
  have hh : 1 ≤ F.p ^ e := one_le_pow₀ F.prime.one_le
  nlinarith

theorem validSize_card_le_square (unitary : Bool) (q : ℕ)
    (hv : validSize K unitary q) : Fintype.card K ≤ q*q := by
  cases unitary with
  | false =>
    change q = Fintype.card K at hv
    subst q
    have hp := Fintype.card_pos (α := K)
    nlinarith
  | true => exact hv.2.le

theorem validSize_size_le (unitary : Bool) (q : ℕ)
    (hv : validSize K unitary q) : (Fintype.card K).size ≤ 2*q.size := by
  apply Nat.size_le.mpr
  have hq := Nat.lt_size_self q
  have hh := validSize_card_le_square unitary q hv
  rw [two_mul, pow_add]
  nlinarith

theorem presentation_degree_le_qsize (F : FieldPresentation K) (unitary : Bool) (q : ℕ)
    (hv : validSize K unitary q) : F.e ≤ 2*q.size :=
  (presentation_degree_lt_size F).le.trans (validSize_size_le unitary q hv)

theorem presentation_prime_size_le_qsize (F : FieldPresentation K) (unitary : Bool) (q : ℕ)
    (hv : validSize K unitary q) : F.p.size ≤ 2*q.size :=
  (Nat.size_le_size (presentation_prime_le_card F)).trans (validSize_size_le unitary q hv)

/- The following two elementary encoding lemmas are reused from registered
TenProofsLean433/GapCVP.lean, lines 2905–2924. -/
theorem encodePosNum_length_eq_natSize (n : PosNum) :
    (Computability.encodePosNum n).length = n.natSize := by
  induction n with
  | one => rfl
  | bit0 n ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
  | bit1 n ih => simp [Computability.encodePosNum, PosNum.natSize, ih]

theorem encodeNat_length_eq_size (n : ℕ) :
    (Computability.encodeNat n).length = Nat.size n := by
  change (Computability.encodeNum (n : Num)).length = Nat.size n
  have hnum : ∀ m : Num, (Computability.encodeNum m).length = m.natSize := by
    intro m
    cases m with
    | zero => rfl
    | pos m => exact encodePosNum_length_eq_natSize m
  rw [hnum, Num.natSize_to_nat]
  simp

theorem encoded_list_length_le (l : List ℕ) (s : ℕ)
    (hs : ∀ x ∈ l, x.size ≤ s) :
    (BitstringEncoding.bitEncode l).length ≤ l.length * (2*s+1) := by
  induction l with
  | nil => simp [BitstringEncoding.bitEncode] <;> rfl
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs := ih (fun y hy => hs y (by simp [hy]))
    change (BitstringEncoding.delimit (Computability.encodeNat x) ++
      BitstringEncoding.bitEncode xs).length ≤ (x :: xs).length * (2*s+1)
    rw [List.length_append, BitstringEncoding.length_delimit, encodeNat_length_eq_size]
    simp only [List.length_cons]
    nlinarith

theorem tensorCoordinates_length (F : FieldPresentation K) {a b c : ℕ}
    (A : RectTensor a b c K) : (tensorCoordinates F A).length = a*b*c*F.e := by
  simp [tensorCoordinates, List.length_flatMap, List.sum_const_nat, mul_assoc, mul_comm,
    mul_left_comm]

theorem tensorCoordinates_entry_lt (F : FieldPresentation K) {a b c : ℕ}
    (A : RectTensor a b c K) (x : ℕ) (hx : x ∈ tensorCoordinates F A) : x < F.p := by
  simp only [tensorCoordinates, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨k, _, i, _, j, _, t, _, rfl⟩
  exact (F.coordinate (A k (i,j)) t).isLt

end Mathproof.Problem18PresentationSize20260930
end

-- Module 262/1686: Mathproof.Meta.Problem18SerializedInputBound20260930
-- End of third-party portion.
section
namespace Mathproof.Problem18SerializedInputBound20260930
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18PresentationSize20260930
open Problem18OrthogonalAssembly
variable {K : Type} [Field K] [Fintype K]

/-- Polynomial control of the exact query serialization, including the entire
supplied field presentation. No unary field-size encoding is smuggled in. -/
theorem queryBits_length_le (F : FieldPresentation K) (unitary : Bool) (q a b c : ℕ)
    (hv : validSize K unitary q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A B : RectTensor a b c K) :
    (queryBits F unitary q A B).length ≤ 128 * ((a*b*c+1)*(q.size+1))^2 := by
  let m := a*b*c
  let s := q.size
  let S := (m+1)*(s+1)
  let w := m+2*s+1
  let l := 1 :: (header F unitary q a b c ++ tensorCoordinates F A ++ tensorCoordinates F B)
  have hn (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have he : F.e ≤ 2*s := presentation_degree_le_qsize F unitary q hv
  have hp : F.p.size ≤ 2*s := presentation_prime_size_le_qsize F unitary q hv
  have ham : a ≤ m := (Nat.le_mul_of_pos_right a hb).trans (Nat.le_mul_of_pos_right (a*b) hc)
  have hbm : b ≤ m := (Nat.le_mul_of_pos_left b ha).trans (Nat.le_mul_of_pos_right (a*b) hc)
  have hcm : c ≤ m := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
  have hres (x : ℕ) (hx : x < F.p) : x.size ≤ w := by
    have h := (Nat.size_le_size hx.le).trans hp
    dsimp [w]
    omega
  have hhead : ∀ x ∈ header F unitary q a b c, x.size ≤ w := by
    intro x hx
    change x ∈ [unitary.toNat, q, F.p, F.e, a, b, c] ++ _ at hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx | hx | hx | hx | hx <;> subst x
      · cases unitary <;> simp [w, Bool.toNat]
      · dsimp [w, s]; omega
      · dsimp [w]; omega
      · have := hn F.e; dsimp [w]; omega
      · have := hn a; dsimp [w]; omega
      · have := hn b; dsimp [w]; omega
      · have := hn c; dsimp [w]; omega
    · rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hres _ (F.modulus i).isLt
  have hw : ∀ x ∈ l, x.size ≤ w := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [w]
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hhead x hx
        · exact hres x (tensorCoordinates_entry_lt F A x hx)
      · exact hres x (tensorCoordinates_entry_lt F B x hx)
  have hlen : l.length = 8 + F.e + 2*m*F.e := by
    simp [l, header, tensorCoordinates_length, m]
    ring
  have hlenS : l.length ≤ 14*S := by
    rw [hlen]
    have hmul := Nat.mul_le_mul_left (2*m) he
    dsimp [S]
    nlinarith
  have hwS : 2*w+1 ≤ 7*S := by
    dsimp [w, S]
    nlinarith
  change (BitstringEncoding.bitEncode l).length ≤ 128*S^2
  calc
    _ ≤ l.length * (2*w+1) := encoded_list_length_le l w hw
    _ ≤ (14*S) * (7*S) := Nat.mul_le_mul hlenS hwS
    _ ≤ 128*S^2 := by nlinarith [sq_nonneg (S : ℤ)]

end Mathproof.Problem18SerializedInputBound20260930
end

-- Module 263/1686: Mathproof.Meta.Problem18RootParser20261001
section
namespace Mathproof.Problem18RootParser20261001
open Problem18AllFormatRoot20260930 Problem18PresentationSize20260930
open Problem18OrthogonalAssembly (RectTensor)

structure ParsedInput where
  tag : ℕ
  unitary : ℕ
  q : ℕ
  p : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  data : List ℕ
  deriving DecidableEq

def ParsedInput.Valid (d : ParsedInput) : Prop :=
  d.tag≤1 ∧ d.unitary≤1 ∧ 2≤d.p ∧ 0<d.e ∧ 0<d.a ∧ 0<d.b ∧ 0<d.c ∧
  d.data.length=d.e+(d.tag+1)*(d.a*d.b*d.c*d.e) ∧ ∀x∈d.data,x<d.p

instance (d : ParsedInput) : Decidable d.Valid := by unfold ParsedInput.Valid; infer_instance

/-- Only existing input lists are inspected before the exact payload size is validated. -/
def parseNumbers : List ℕ → Option ParsedInput
  | tag::u::q::p::e::a::b::c::data =>
    let d : ParsedInput:=⟨tag,u,q,p,e,a,b,c,data⟩
    if d.Valid then some d else none
  | _ => none

def parseBits (bits : List Bool) : Option ParsedInput :=
  (BitstringEncoding.bitDecode bits : Option (List ℕ)).bind parseNumbers

def ParsedInput.modulus (d : ParsedInput) : List ℕ := d.data.take d.e
def ParsedInput.coordinates (d : ParsedInput) : List ℕ := d.data.drop d.e

variable {K : Type} [Field K] [Fintype K]

def represented (F : FieldPresentation K) (tag : ℕ) (u : Bool) (q a b c : ℕ)
    (payload : List ℕ) : ParsedInput :=
  ⟨tag,u.toNat,q,F.p,F.e,a,b,c,
    (List.finRange F.e).map (fun i=>(F.modulus i).val)++payload⟩

theorem represented_valid (F : FieldPresentation K) (tag : ℕ) (u : Bool) (q a b c : ℕ)
    (payload : List ℕ) (htag : tag≤1) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hlen : payload.length=(tag+1)*(a*b*c*F.e)) (hdigits : ∀x∈payload,x<F.p) :
    (represented F tag u q a b c payload).Valid := by
  refine ⟨htag,?_,F.prime.two_le,F.degree_pos,ha,hb,hc,?_,?_⟩
  · cases u <;> simp [represented]
  · simp [represented,hlen]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
      exact (F.modulus i).isLt
    · exact hdigits x hx

theorem parseNumbers_represented (F : FieldPresentation K) (tag : ℕ) (u : Bool)
    (q a b c : ℕ) (payload : List ℕ) (htag : tag≤1) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hlen : payload.length=(tag+1)*(a*b*c*F.e)) (hdigits : ∀x∈payload,x<F.p) :
    parseNumbers (tag::(header F u q a b c++payload))=
      some (represented F tag u q a b c payload) := by
  have hv:=represented_valid F tag u q a b c payload htag ha hb hc hlen hdigits
  change (if (represented F tag u q a b c payload).Valid then
    some (represented F tag u q a b c payload) else none)=_
  exact if_pos hv

theorem parse_sourceBits (F : FieldPresentation K) (u : Bool) (q : ℕ)
    {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K) :
    parseBits (sourceBits F u q A)=some (represented F 0 u q a b c (tensorCoordinates F A)) := by
  rw [parseBits,sourceBits,BitstringEncoding.bitDecode_bitEncode,Option.bind_some]
  exact parseNumbers_represented F 0 u q a b c _ (by decide) ha hb hc
    (by simp [tensorCoordinates_length]) (tensorCoordinates_entry_lt F A)

theorem parseNumbers_valid (xs : List ℕ) (d : ParsedInput) (h : parseNumbers xs=some d) : d.Valid := by
  unfold parseNumbers at h
  split at h
  · dsimp only at h
    split_ifs at h with hv
    · cases h
      exact hv
  · contradiction

theorem valid_allocation_bound (d : ParsedInput) (h : d.Valid) :
    d.e≤d.data.length ∧ d.a*d.b*d.c*d.e≤d.data.length := by
  have he:=h.2.2.2.2.2.2.2.1
  have hm : d.a*d.b*d.c*d.e≤(d.tag+1)*(d.a*d.b*d.c*d.e) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end Mathproof.Problem18RootParser20261001
end

-- Module 264/1686: Mathproof.Meta.Problem18RootParserBounds20261001
section
namespace Mathproof.Problem18RootParserBounds20261001
open BitstringEncoding Problem18RootParser20261001

theorem decoded_blocks_le_fuel (fuel : ℕ) (input : List Bool) (blocks : List (List Bool))
    (h : undelimitBlocksAux fuel input=some blocks) : blocks.length≤fuel := by
  induction fuel generalizing input blocks with
  | zero =>
    cases input with
    | nil => simp only [undelimitBlocksAux,Option.some.injEq] at h; subst blocks; simp
    | cons b bs => simp only [undelimitBlocksAux] at h; contradiction
  | succ fuel ih =>
    cases input with
    | nil => simp only [undelimitBlocksAux,Option.some.injEq] at h; subst blocks; simp
    | cons b bs =>
      change ((undelimit (b::bs)).bind fun p=>(undelimitBlocksAux fuel p.2).map (p.1::·))=some blocks at h
      obtain ⟨⟨p,r⟩,_,hr⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨rest,hrest,he⟩:=Option.map_eq_some_iff.mp hr
      subst blocks
      have hh:=ih r rest hrest
      simpa only [List.length_cons] using Nat.succ_le_succ hh

theorem natural_blocks_decode (blocks : List (List Bool)) :
    blocks.mapM (bitDecode : List Bool→Option ℕ)=some (blocks.map Computability.decodeNat) := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mapM_cons,ih,List.map_cons]
    rfl

theorem decoded_numbers_length (input : List Bool) (xs : List ℕ)
    (h : bitDecode input=some xs) : xs.length ≤ input.length := by
  change ((undelimitBlocks input).bind fun blocks=>blocks.mapM (bitDecode : List Bool→Option ℕ))=some xs at h
  obtain ⟨blocks,hb,hx⟩:=Option.bind_eq_some_iff.mp h
  rw [natural_blocks_decode,Option.some.injEq] at hx
  subst xs
  simpa only [List.length_map] using decoded_blocks_le_fuel input.length input blocks hb

theorem parsed_payload_length (xs : List ℕ) (d : ParsedInput) (h : parseNumbers xs=some d) :
    d.data.length≤xs.length := by
  unfold parseNumbers at h
  split at h
  · dsimp only at h
    split_ifs at h with hv
    · cases h
      simp only [List.length_cons]
      omega
  · contradiction

/-- Even a malformed bitstring that passes parsing cannot request enormous arrays. -/
theorem parsed_allocation_bound (input : List Bool) (d : ParsedInput) (h : parseBits input=some d) :
    d.e ≤ input.length ∧ d.a*d.b*d.c*d.e ≤ input.length := by
  obtain ⟨xs,hx,hd⟩:=Option.bind_eq_some_iff.mp h
  have hb:=(parsed_payload_length xs d hd).trans (decoded_numbers_length input xs hx)
  have hv:=valid_allocation_bound d (parseNumbers_valid xs d hd)
  exact ⟨hv.1.trans hb,hv.2.trans hb⟩
end Mathproof.Problem18RootParserBounds20261001
end

-- Module 265/1686: Mathproof.Meta.Problem18RootRetainedValidatorIMP20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootRetainedValidatorIMP20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18IMPPolynomialCompiler20261001 Problem18RootParser20261001
open Lax51.BinaryWordEncoding Lax51.RamPolytime

def echoRead (x : String) : Com := .seq (.read x) (.write (.var x))

def readFields : List String → Com
  | []=>.skip
  | x::xs=>.seq (echoRead x) (readFields xs)

def readEnv : List String → List Nat → Env → Env
  | x::xs,v::vs,σ=>readEnv xs vs {σ.setVar x v with inp:=vs}
  | _,_,σ=>σ

theorem readEnv_out (ns : List String) (ws : List Nat) (τ : Env) (o : List Nat) :
    readEnv ns ws {τ with out:=o}={readEnv ns ws τ with out:=o} := by
  induction ns generalizing ws τ with
  | nil=>rfl
  | cons n ns ih=>cases ws with
    | nil=>rfl
    | cons w ws=>exact ih ws {τ.setVar n w with inp:=ws}

theorem readFields_run (names : List String) (values : List Nat) (σ : Env)
    (h : names.length≤values.length) (hi : σ.inp=values) (B : Nat)
    (hv : ∀v∈values,v<B) :
    Run B (readFields names) σ
      {readEnv names values σ with out:=σ.out++values.take names.length}
      (3*names.length+1) := by
  induction names generalizing values σ with
  | nil=>simpa [readFields,readEnv] using (Run.skip (B:=B) (σ:=σ))
  | cons x xs ih=>
    cases values with
    | nil=>simp at h
    | cons v vs=>
      let σ₁ : Env:={σ.setVar x v with inp:=vs}
      let σ₂ : Env:={σ₁ with out:=σ.out++[v]}
      have hr : Run B (.read x) σ σ₁ 1:=Run.read hi
      have hw : Run B (.write (.var x)) σ₁ σ₂ 2:=by
        apply Run.write
        simpa [σ₁] using (evalB_var (σ:=σ₁) (x:=x) (by simpa [σ₁] using hv v (by simp)))
      have ht:=ih vs σ₂ (by simpa using h) rfl (fun w hw=>hv w (by simp [hw]))
      have hrun:=(hr.seq hw).seq ht
      have he : {readEnv xs vs σ₂ with out:=σ₂.out++vs.take xs.length} =
          {readEnv (x::xs) (v::vs) σ with out:=σ.out++(v::vs).take (x::xs).length} := by
        dsimp only [σ₂]
        rw [readEnv_out]
        simp only [readEnv,List.length_cons,List.take_succ_cons]
        simp [σ₁,List.append_assoc]
      rw [he] at hrun
      exact hrun.mono (by simp only [List.length_cons]; omega)

def scanBody : Com := .seq (echoRead "v")
  (.seq (.assign "left" (.sub (.var "left") (.lit 1)))
    (.ite (.lt (.var "v") (.var "p")) .skip (.assign "ok" (.lit 0))))
def scan : Com := .while (.lt (.lit 0) (.var "left")) scanBody

/-- Literal coordinate scan: each read is charged by the existing bounded IMP semantics. -/
theorem scan_run (B p : Nat) (xs : List Nat) (σ : Env)
    (hB : 1<B) (hp : p<B) (hi : σ.inp=xs) (hl : σ.vars "left"=xs.length)
    (hpp : σ.vars "p"=p) (hlen : xs.length<B) (hv : ∀v∈xs,v<B) :
    ∃τ,Run B scan σ τ (30*xs.length+10) ∧
      τ.vars "ok"=(if ∀v∈xs,v<p then σ.vars "ok" else 0) ∧
      τ.vars "p"=p ∧ τ.vars "left"=0 ∧ τ.out=σ.out++xs := by
  induction xs generalizing σ with
  | nil=>
    have hc : (Cond.lt (.lit 0) (.var "left")).evalB B σ=some false := by
      simp [evalB_condLt_iff,hl]; omega
    refine ⟨σ,(Run.while_false hc).mono ?_,?_,hpp,hl,(by simp)⟩
    · simp [Cond.size,Expr.size]
    · simp
  | cons v xs ih=>
    let σ₀ : Env:={σ.setVar "v" v with inp:=xs}
    let σ₁ : Env:={σ₀ with out:=σ.out++[v]}
    let σ₂ := σ₁.setVar "left" xs.length
    let σ₃ := if v<p then σ₂ else σ₂.setVar "ok" 0
    have hlen' : xs.length+1<B := by simpa using hlen
    have hread : Run B (.read "v") σ σ₀ 1:=Run.read hi
    have hwrite : Run B (.write (.var "v")) σ₀ σ₁ 2 :=
      Run.write (evalB_var (by simpa [σ₀] using hv v (by simp)))
    have hr : Run B (echoRead "v") σ σ₁ 3:=hread.seq hwrite
    have hd : (Expr.sub (.var "left") (.lit 1)).evalB B σ₁=some xs.length := by
      simp [evalB_bin_iff,σ₁,σ₀,hl,Bop.apply]; omega
    have hdec:=Run.assign (x:="left") hd
    have htest : (Cond.lt (.var "v") (.var "p")).evalB B σ₂=some (decide (v<p)) := by
      simp [evalB_condLt_iff,σ₂,σ₁,σ₀,hpp,hp,hv v (by simp)]
    have hb : Run B scanBody σ σ₃ 20 := by
      by_cases h : v<p
      · have hh:=(hr.seq (hdec.seq (Run.ite_true (b:=.lt (.var "v") (.var "p")) (d:=.assign "ok" (.lit 0))
          (by simpa only [h,decide_true] using htest) (Run.skip (B:=B) (σ:=σ₂)))))
        simpa only [scanBody,σ₃,if_pos h] using hh.mono (by simp [Expr.size,Cond.size] : _≤20)
      · have ha:=Run.assign (x:="ok") (σ:=σ₂) (evalB_lit (by omega : 0<B))
        have hh:=hr.seq (hdec.seq (Run.ite_false (b:=.lt (.var "v") (.var "p")) (c:=.skip) (by simpa only [h,decide_false] using htest) ha))
        simpa only [scanBody,σ₃,if_neg h] using hh.mono (by simp [Expr.size,Cond.size] : _≤20)
    have hleft : σ₃.vars "left"=xs.length := by by_cases h : v<p <;> simp [σ₃,σ₂,σ₁,σ₀,h]
    have hp₃ : σ₃.vars "p"=p := by by_cases h : v<p <;> simp [σ₃,σ₂,σ₁,σ₀,h,hpp]
    have hin : σ₃.inp=xs := by by_cases h : v<p <;> simp [σ₃,σ₂,σ₁,σ₀,h]
    obtain ⟨τ,ht,hok,hpt,hlt,hout⟩:=ih σ₃ hin hleft hp₃ (by simp at hlen; omega)
      (fun w hw=>hv w (by simp [hw]))
    have hc : (Cond.lt (.lit 0) (.var "left")).evalB B σ=some true := by
      simp [evalB_condLt_iff,hl,hlen]; omega
    have hw : Run B scan σ τ (1+(Cond.lt (.lit 0) (.var "left")).size+20+(30*xs.length+10)) := by
      obtain ⟨k,hk,hk'⟩:=hb
      obtain ⟨t,ht',ht''⟩:=ht
      exact ⟨_,by omega,BigStepB.while_true hc hk' ht''⟩
    refine ⟨τ,hw.mono (by simp [Cond.size,Expr.size]; omega),?_,hpt,hlt,?_⟩
    · rw [hok]
      by_cases h : v<p <;> by_cases hs : ∀w∈xs,w<p <;> simp [σ₃,σ₂,σ₁,σ₀,h,hs]
    · by_cases h : v<p <;> simpa [σ₃,σ₂,σ₁,σ₀,h,List.append_assoc] using hout

end Mathproof.Problem18RootRetainedValidatorIMP20261001
end

-- Module 266/1686: Mathproof.Meta.Problem18RootRetainedHeaderIMP20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootRetainedHeaderIMP20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18RootRetainedValidatorIMP20261001 Problem18RootParser20261001
open Problem18IMPPolynomialCompiler20261001 Lax51.BinaryWordEncoding Lax51.RamPolytime

def guards : List Cond → Com → Com
  | [],yes=>yes
  | c::cs,yes=>.ite c (guards cs yes) (.write (.lit 0))

def guardsCost (cs : List Cond) : Nat := (cs.map (fun c=>1+c.size)).sum

theorem guards_run (B : Nat) (σ : Env) (cs : List Cond) (bs : List Bool)
    (he : List.Forall₂ (fun c b=>c.evalB B σ=some b) cs bs) (hB : 0<B)
    (yes : Com) (T : Nat) (tail : List Nat)
    (hy : bs.all id=true → ∃τ,Run B yes σ τ T ∧ τ.out=σ.out++tail) :
    ∃τ,Run B (guards cs yes) σ τ (guardsCost cs+T+2) ∧
      τ.out=σ.out++(if bs.all id then tail else [0]) := by
  induction he with
  | nil=>
    obtain ⟨τ,hr,ho⟩:=hy rfl
    exact ⟨τ,hr.mono (by simp [guardsCost]),ho⟩
  | cons hc ht ih=>
    rename_i c b cs bs
    cases b with
    | false=>
      have hw:=Run.write (σ:=σ) (evalB_lit hB)
      refine ⟨_,(Run.ite_false hc hw).mono ?_,?_⟩
      · simp [guardsCost,Expr.size]; omega
      · simp
    | true=>
      obtain ⟨τ,hr,ho⟩:=ih (by simpa using hy)
      refine ⟨τ,(Run.ite_true hc hr).mono ?_,?_⟩
      · simp [guardsCost]; omega
      · simpa using ho

def headerNames : List String := ["tag","u","q","p","e","a","b","c"]
def expected : Expr := .add (.var "e")
  (.mul (.mul (.mul (.mul (.add (.var "tag") (.lit 1)) (.var "a")) (.var "b")) (.var "c")) (.var "e"))
def headerGuards : List Cond :=
  [.lt (.var "tag") (.lit 2),.lt (.var "u") (.lit 2),.lt (.lit 1) (.var "p"),
   .lt (.lit 0) (.var "e"),.lt (.lit 0) (.var "a"),.lt (.lit 0) (.var "b"),
   .lt (.lit 0) (.var "c"),.eq (.var "left") expected]
def acceptScan : Com := .seq (.assign "ok" (.lit 1)) (.seq scan (.write (.var "ok")))
def headerBody : Com := .seq (readFields headerNames)
  (.seq (.assign "left" (.sub (.var "len") (.lit 8))) (guards headerGuards acceptScan))
def validator : Com := .seq (.read "len")
  (.ite (.lt (.var "len") (.lit 8)) (.write (.lit 0)) headerBody)
def validatorLayout : Layout := ⟨["len","tag","u","q","p","e","a","b","c","left","ok","v"],[],64⟩
def validate : List Nat → List Nat
  | tag::u::q::p::e::a::b::c::data =>
    let head:=[tag,u,q,p,e,a,b,c]
    if tag≤1 ∧ u≤1 ∧ 2≤p ∧ 0<e ∧ 0<a ∧ 0<b ∧ 0<c ∧
        data.length=e+(tag+1)*(a*b*c*e) then
      head++data++[if ∀v∈data,v<p then 1 else 0]
    else head++[0]
  | _=>[0]

theorem validator_ok : Com.Ok validatorLayout validator := by
  simp [validatorLayout,validator,headerBody,headerNames,readFields,guards,headerGuards,
    expected,acceptScan,scan,scanBody,echoRead,Com.Ok,Cond.Ok,Expr.Ok,condExpr]

theorem acceptScan_run (B p : Nat) (xs : List Nat) (σ : Env)
    (hB : 1<B) (hp : p<B) (hi : σ.inp=xs) (hl : σ.vars "left"=xs.length)
    (hpp : σ.vars "p"=p) (hlen : xs.length<B) (hv : ∀v∈xs,v<B) :
    ∃τ,Run B acceptScan σ τ (30*xs.length+20) ∧
      τ.out=σ.out++xs++[if ∀v∈xs,v<p then 1 else 0] := by
  have hi' : (σ.setVar "ok" 1).inp=xs:=hi
  obtain ⟨τ,ht,ho,hp',hl',hout⟩:=scan_run B p xs (σ.setVar "ok" 1) hB hp hi'
    (by simpa using hl) (by simpa using hpp) hlen hv
  have hok : τ.vars "ok"<B := by rw [ho]; split_ifs <;> simp_all <;> omega
  have ha:=Run.assign (x:="ok") (σ:=σ) (evalB_lit hB)
  have hw:=Run.write (σ:=τ) (evalB_var hok)
  refine ⟨_,(ha.seq (ht.seq hw)).mono ?_,?_⟩
  · simp [Expr.size]; omega
  · simp [hout,ho]

/-- Header values and intermediate products are bounded before any allocation. -/
theorem expected_eval (B M : Nat) (σ : Env) (hM : 2≤M)
    (hB : M^6<B) (hv : ∀x∈["e","tag","a","b","c"],σ.vars x<M) :
    expected.evalB B σ=some (σ.vars "e"+(σ.vars "tag"+1)*σ.vars "a"*σ.vars "b"*σ.vars "c"*σ.vars "e") := by
  have hpow (j : Nat) (hj : j≤6) : M^j<B:=
    (Nat.pow_le_pow_right (by omega) hj).trans_lt hB
  have hm : M<B:=by simpa using hpow 1 (by omega)
  have he:=hv "e" (by simp)
  have ht:=hv "tag" (by simp)
  have ha:=hv "a" (by simp)
  have hb:=hv "b" (by simp)
  have hc:=hv "c" (by simp)
  have h1 : σ.vars "tag"+1≤M:=by omega
  have h2 : (σ.vars "tag"+1)*σ.vars "a"≤M^2:=by
    simpa [pow_two] using Nat.mul_le_mul h1 ha.le
  have h3 : (σ.vars "tag"+1)*σ.vars "a"*σ.vars "b"≤M^3:=by
    simpa [pow_succ] using Nat.mul_le_mul h2 hb.le
  have h4 : (σ.vars "tag"+1)*σ.vars "a"*σ.vars "b"*σ.vars "c"≤M^4:=by
    simpa [pow_succ] using Nat.mul_le_mul h3 hc.le
  have h5 : (σ.vars "tag"+1)*σ.vars "a"*σ.vars "b"*σ.vars "c"*σ.vars "e"≤M^5:=by
    simpa [pow_succ] using Nat.mul_le_mul h4 he.le
  have h6 : σ.vars "e"+(σ.vars "tag"+1)*σ.vars "a"*σ.vars "b"*σ.vars "c"*σ.vars "e"≤M^6:=by
    have hM5 : M≤M^5:=by simpa using Nat.pow_le_pow_right (by omega : 1≤M) (show 1≤5 by omega)
    have hsum:=Nat.add_le_add (he.le.trans hM5) h5
    have hh : M^5+M^5≤M^6:=by rw [pow_succ]; nlinarith
    exact hsum.trans hh
  simp only [expected,evalB_bin_iff,evalB_var_iff,evalB_lit_iff,Bop.apply_add,Bop.apply_mul]
  exact ⟨_,_,⟨rfl,he.trans hm⟩,⟨_,_,⟨_,_,⟨_,_,⟨_,_,⟨_,_,⟨rfl,ht.trans hm⟩,
    ⟨rfl,by omega⟩,rfl,h1.trans_lt hm⟩,⟨rfl,ha.trans hm⟩,rfl,h2.trans_lt (hpow 2 (by omega))⟩,
    ⟨rfl,hb.trans hm⟩,rfl,h3.trans_lt (hpow 3 (by omega))⟩,⟨rfl,hc.trans hm⟩,rfl,h4.trans_lt (hpow 4 (by omega))⟩,
    ⟨rfl,he.trans hm⟩,rfl,h5.trans_lt (hpow 5 (by omega))⟩,rfl,h6.trans_lt hB⟩

def headerBools (σ : Env) : List Bool :=
  [decide (σ.vars "tag"<2),decide (σ.vars "u"<2),decide (1<σ.vars "p"),
   decide (0<σ.vars "e"),decide (0<σ.vars "a"),decide (0<σ.vars "b"),decide (0<σ.vars "c"),
   σ.vars "left" == σ.vars "e"+(σ.vars "tag"+1)*σ.vars "a"*σ.vars "b"*σ.vars "c"*σ.vars "e"]

theorem header_eval (B M : Nat) (σ : Env) (hM : 2≤M) (hB : M^6<B)
    (hv : ∀x,σ.vars x<M) :
    List.Forall₂ (fun c b => c.evalB B σ=some b) headerGuards (headerBools σ) := by
  have hm : M<B := (show M≤M^6 by simpa using Nat.pow_le_pow_right (by omega : 1≤M) (show 1≤6 by omega)).trans_lt hB
  have htwo : 2<B := lt_of_le_of_lt hM hm
  have hvar (x : String) : σ.vars x<B := (hv x).trans hm
  have he:=expected_eval B M σ hM hB (fun x _=>hv x)
  simp only [headerGuards,headerBools,List.forall₂_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,List.Forall₂.nil⟩
  all_goals simp [evalB_condLt_iff,evalB_condEq_iff,hvar,he,htwo,show 1<B by omega,show 0<B by omega]

/-- This is the full checked coordinate scan guarded by the exact root header conditions. -/
theorem guarded_scan_run (B M : Nat) (σ : Env) (xs : List Nat)
    (hM : 2≤M) (hB : M^6<B) (hv : ∀x,σ.vars x<M)
    (hi : σ.inp=xs) (hl : σ.vars "left"=xs.length) (hxs : ∀v∈xs,v<M) :
    ∃τ,Run B (guards headerGuards acceptScan) σ τ (30*xs.length+200) ∧
      τ.out=σ.out++(if (headerBools σ).all id then xs++[if ∀v∈xs,v<σ.vars "p" then 1 else 0] else [0]) := by
  have hm : M<B := (show M≤M^6 by simpa using Nat.pow_le_pow_right (by omega : 1≤M) (show 1≤6 by omega)).trans_lt hB
  have hyes := acceptScan_run B (σ.vars "p") xs σ (by omega) ((hv "p").trans hm)
    hi hl rfl (by rw [←hl]; exact (hv "left").trans hm) (fun v h=>(hxs v h).trans hm)
  obtain ⟨τ,hr,ho⟩:=guards_run B σ headerGuards (headerBools σ) (header_eval B M σ hM hB hv)
    (by omega) acceptScan (30*xs.length+20) (xs++[if ∀v∈xs,v<σ.vars "p" then 1 else 0]) (fun _=>by simpa [List.append_assoc] using hyes)
  refine ⟨τ,hr.mono ?_,?_⟩
  · norm_num [guardsCost,headerGuards,expected,Expr.size,Cond.size]; omega
  · rw [ho]

theorem readEnv_bounded (names : List String) (values : List Nat) (σ : Env) (M : Nat)
    (hv : ∀v∈values,v<M) (hσ : ∀x,σ.vars x<M) :
    ∀x,(readEnv names values σ).vars x<M := by
  induction names generalizing values σ with
  | nil=>exact hσ
  | cons name names ih=>
    cases values with
    | nil=>exact hσ
    | cons v vs=>
      apply ih vs _ (fun v h=>hv v (by simp [h]))
      intro x
      simp only [Env.setVar]
      split_ifs <;> first | exact hv v (by simp) | exact hσ x

theorem header_exists (xs : List Nat) (h : 8≤xs.length) :
    ∃tag u q p e a b c data,xs=tag::u::q::p::e::a::b::c::data := by
  cases xs with
  | nil=>simp at h
  | cons tag xs=>
    cases xs with
    | nil=>simp at h
    | cons u xs=>
      cases xs with
      | nil=>simp at h
      | cons q xs=>
        cases xs with
        | nil=>simp at h
        | cons p xs=>
          cases xs with
          | nil=>simp at h
          | cons e xs=>
            cases xs with
            | nil=>simp at h
            | cons a xs=>
              cases xs with
              | nil=>simp at h
              | cons b xs=>
                cases xs with
                | nil=>simp at h
                | cons c xs=>
                  exact ⟨tag,u,q,p,e,a,b,c,xs,rfl⟩

theorem short_validate (xs : List Nat) (h : xs.length<8) : validate xs=[0] := by
  unfold validate
  split
  · simp only [List.length_cons] at h
    omega
  · rfl

/-- A complete numeric parser/validator execution, including every malformed word list. -/
theorem validator_run (B M : Nat) (xs : List Nat) (hM : 9≤M) (hB : M^6<B)
    (hlen : xs.length<M) (hv : ∀v∈xs,v<M) :
    ∃τ,Run B validator (initEnv (fun _=>0) (xs.length::xs)) τ (30*xs.length+400) ∧
      τ.out=validate xs := by
  let σ := initEnv (fun _=>0) (xs.length::xs)
  let σ₁ : Env:={σ.setVar "len" xs.length with inp:=xs}
  have hm : M<B := (show M≤M^6 by simpa using Nat.pow_le_pow_right (by omega : 1≤M) (show 1≤6 by omega)).trans_lt hB
  have hr : Run B (.read "len") σ σ₁ 1:=Run.read rfl
  have ht : (Cond.lt (.var "len") (.lit 8)).evalB B σ₁=some (decide (xs.length<8)) := by
    simp [evalB_condLt_iff,σ₁,hlen.trans hm]; omega
  by_cases hshort : xs.length<8
  · have hw:=Run.write (σ:=σ₁) (evalB_lit (by omega : 0<B))
    have hh:=hr.seq (Run.ite_true (b:=.lt (.var "len") (.lit 8)) (d:=headerBody)
      (by simpa only [hshort,decide_true] using ht) hw)
    refine ⟨_,hh.mono (by simp [Expr.size,Cond.size] <;> omega),?_⟩
    simp [σ₁,σ,initEnv,short_validate xs hshort]
  · obtain ⟨tag,u,q,p,e,a,b,c,data,rfl⟩:=header_exists xs (by omega)
    let σ₂ : Env:= {readEnv headerNames (tag::u::q::p::e::a::b::c::data) σ₁ with out:=[tag,u,q,p,e,a,b,c]}
    let σ₃ := σ₂.setVar "left" data.length
    have hrh:=readFields_run headerNames (tag::u::q::p::e::a::b::c::data) σ₁
      (by simp [headerNames]) rfl B (fun v h=>(hv v h).trans hm)
    have hσ₁ : ∀x,σ₁.vars x<M := by
      intro x
      simp only [σ₁,Env.setVar]
      split_ifs <;> first | exact hlen | exact (by dsimp [σ,initEnv]; omega)
    have hσ₂ : ∀x,σ₂.vars x<M:=readEnv_bounded headerNames _ _ _ hv hσ₁
    have hdata : data.length<M:=by simp only [List.length_cons] at hlen; omega
    have hσ₃ : ∀x,σ₃.vars x<M := by
      intro x
      simp only [σ₃,Env.setVar]
      split_ifs <;> first | exact hdata | exact hσ₂ x
    have hlength : data.length+8<M:=by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen
    have hd : (Expr.sub (.var "len") (.lit 8)).evalB B σ₂=some data.length := by
      simp [evalB_bin_iff,σ₂,readEnv,headerNames,σ₁,σ,initEnv,Bop.apply]
      constructor <;> omega
    have ha:=Run.assign (x:="left") hd
    have hinput : σ₃.inp=data:=rfl
    obtain ⟨τ,hg,hout⟩:=guarded_scan_run B M σ₃ data (by omega) hB hσ₃ hinput
      (by simp [σ₃]) (fun v h=>hv v (by simp [h]))
    have hbody:=hrh.seq (ha.seq hg)
    have hh:=hr.seq (Run.ite_false (b:=.lt (.var "len") (.lit 8)) (c:=.write (.lit 0))
      (by simpa only [hshort,decide_false] using ht) hbody)
    refine ⟨τ,hh.mono ?_,?_⟩
    · simp [headerNames,Expr.size,Cond.size]; omega
    · rw [hout]
      simp [σ₃,σ₂,σ₁,σ,readEnv,headerNames,initEnv,headerBools,validate,parseNumbers,
        ParsedInput.Valid,Nat.lt_succ_iff,Nat.succ_le_iff,mul_assoc,and_assoc] <;> split_ifs <;> simp_all

/-- One concrete compiled RAM validator, uniform over all word lists and numeric headers. -/
theorem validate_ramPolytime : RamPolytime validate := by
  apply ramPolytime_of_bounded_imp validatorLayout validator validate
    (7*Polynomial.X+60) (30*Polynomial.X+400) validator_ok
  intro xs
  let n:=bitSize xs
  let M:=2^(n+4)
  let B:=2^(8*n+61)
  have hM : 9≤M := by
    have hh : 2^4≤M:=Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at hh
    omega
  have hB : M^6<B := by
    dsimp [M,B]
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow : 2^(n+1)≤M:=Nat.pow_le_pow_right (by omega) (by omega)
  have hlen : xs.length<M:=
    (Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one xs).trans_le hpow
  have hv : ∀v∈xs,v<M:=fun v h=>
    (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one h).trans_le hpow
  obtain ⟨τ,hr,ho⟩:=validator_run B M xs hM hB hlen hv
  have hcost : 30*xs.length+400≤30*n+400:=by
    have hh:=Lax51Proofs.Encoding.length_le_bitSize xs
    dsimp [n]
    omega
  refine ⟨(fun _=>0),τ,?_,ho⟩
  convert hr.mono hcost using 1
  · dsimp [B]
    congr 1
    simp [n]
    omega
  · simp [n]

end Mathproof.Problem18RootRetainedHeaderIMP20261001
end

-- Module 267/1686: Mathproof.Meta.Problem18FiniteTransducer20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18FiniteTransducer20261001
open Turing StateTransition
variable {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [Inhabited A] [Inhabited B]

structure Transducer (A B Q : Type) where
  initial : Q
  next : Q→A→Q×List B
  finish : Q→List B
  next_bound : ∀q a,(next q a).2.length ≤ 2
  finish_bound : ∀q,(finish q).length ≤ 2

def run (T : Transducer A B Q) (q : Q) : List A→List B
  | []=>T.finish q
  | a::xs=>(T.next q a).2++run T (T.next q a).1 xs

theorem run_length (T : Transducer A B Q) (q : Q) (xs : List A) :
    (run T q xs).length ≤ 2*xs.length+2 := by
  induction xs generalizing q with
  | nil => exact T.finish_bound q
  | cons a xs ih =>
    simp only [run,List.length_append,List.length_cons]
    have h:=ih (T.next q a).1
    have hh:=T.next_bound q a
    omega

inductive Stack | input | buffer | output deriving DecidableEq,Fintype

abbrev Alphabet (A B : Type) : Stack→Type
  | .input=>A
  | _=>B
instance alphabetFinite (k : Stack) : Fintype (Alphabet A B k) := by
  cases k <;> dsimp [Alphabet] <;> infer_instance

abbrev State (A B Q : Type) := Q×Option A×Option B
abbrev Statement (A B Q : Type) := TM2.Stmt (Alphabet A B) Bool (State A B Q)

def emit (f : State A B Q→List B) (cont : Statement A B Q) : Statement A B Q :=
  .branch (fun v=>decide (0<(f v).length))
    (.push .buffer (fun v=>(f v).headD default)
      (.branch (fun v=>decide (1<(f v).length))
        (.push .buffer (fun v=>(f v).tail.headD default) cont) cont)) cont

theorem stepAux_emit (f : State A B Q→List B) (cont : Statement A B Q)
    (v : State A B Q) (S : ∀k,List (Alphabet A B k)) (h : (f v).length ≤ 2) :
    TM2.stepAux (emit f cont) v S=
      TM2.stepAux cont v (Function.update S .buffer ((f v).reverse++S .buffer)) := by
  cases hf : f v with
  | nil => simp [emit,TM2.stepAux,hf]
  | cons b xs =>
    cases xs with
    | nil => simp [emit,TM2.stepAux,hf]
    | cons c xs =>
      cases xs with
      | nil => simp [emit,TM2.stepAux,hf]
      | cons d xs => simp only [hf,List.length_cons] at h; omega

def scanStatement (T : Transducer A B Q) : Statement A B Q :=
  .pop .input (fun v x=>(v.1,x,none))
    (.branch (fun v=>v.2.1.isSome)
      (emit (fun v=>(T.next v.1 (v.2.1.getD default)).2)
        (.load (fun v=>((T.next v.1 (v.2.1.getD default)).1,none,none)) (.goto (fun _=>true))))
      (emit (fun v=>T.finish v.1)
        (.load (fun _=>(T.initial,none,none)) (.goto (fun _=>false)))))

def reverseStatement (T : Transducer A B Q) : Statement A B Q :=
  .pop .buffer (fun _ x=>(T.initial,none,x))
    (.branch (fun v=>v.2.2.isSome)
      (.push .output (fun v=>v.2.2.getD default)
        (.load (fun _=>(T.initial,none,none)) (.goto (fun _=>false))))
      (.load (fun _=>(T.initial,none,none)) .halt))

def machine (T : Transducer A B Q) : FinTM2 where
  K:=Stack
  k₀:=.input
  k₁:=.output
  Γ:=Alphabet A B
  Λ:=Bool
  main:=true
  σ:=State A B Q
  initialState:=(T.initial,none,none)
  m p:=if p then scanStatement T else reverseStatement T

def scanCfg (T : Transducer A B Q) (q : Q) (xs : List A) (ys out : List B) : (machine T).Cfg where
  l:=some true
  var:=(q,none,none)
  stk k:=match k with | .input=>xs | .buffer=>ys | .output=>out

def reverseCfg (T : Transducer A B Q) (ys out : List B) : (machine T).Cfg where
  l:=some false
  var:=(T.initial,none,none)
  stk k:=match k with | .input=>[] | .buffer=>ys | .output=>out

theorem initial_eq (T : Transducer A B Q) (xs : List A) :
    initList (machine T) xs=scanCfg T T.initial xs [] [] := by
  simp [initList,machine,scanCfg]
  congr 1
  funext k
  cases k <;> rfl

theorem scan_step (T : Transducer A B Q) (q : Q) (a : A) (xs : List A) (ys out : List B) :
    (machine T).step (scanCfg T q (a::xs) ys out)=
      some (scanCfg T (T.next q a).1 xs ((T.next q a).2.reverse++ys) out) := by
  simp only [machine,FinTM2.step,TM2.step,scanCfg,scanStatement,ite_true,TM2.stepAux,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some]
  rw [stepAux_emit _ _ _ _ (T.next_bound q a)]
  simp only [TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem scan_finish (T : Transducer A B Q) (q : Q) (ys out : List B) :
    (machine T).step (scanCfg T q [] ys out)=
      some (reverseCfg T ((T.finish q).reverse++ys) out) := by
  simp only [machine,FinTM2.step,TM2.step,scanCfg,reverseCfg,scanStatement,ite_true,TM2.stepAux,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [stepAux_emit _ _ _ _ (T.finish_bound q)]
  simp only [TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem reverse_step (T : Transducer A B Q) (b : B) (ys out : List B) :
    (machine T).step (reverseCfg T (b::ys) out)=some (reverseCfg T ys (b::out)) := by
  simp [machine,FinTM2.step,TM2.step,reverseCfg,reverseStatement,TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem reverse_finish (T : Transducer A B Q) (out : List B) :
    (machine T).step (reverseCfg T [] out)=some (haltList (machine T) out) := by
  simp [machine,FinTM2.step,TM2.step,reverseCfg,reverseStatement,TM2.stepAux,haltList]
  congr 2
  funext k
  cases k <;> simp [Function.update]

def oneStep {S : Type} (f : S→Option S) (x y : S) (h : f x=some y) :
    EvalsToInTime f x (some y) 1 where
  steps:=1
  evals_in_steps:=h
  steps_le_m:=le_rfl

def scanTrace (T : Transducer A B Q) (q : Q) (xs : List A) (ys out : List B) :
    EvalsToInTime (machine T).step (scanCfg T q xs ys out)
      (some (reverseCfg T ((run T q xs).reverse++ys) out)) (xs.length+1) := by
  induction xs generalizing q ys with
  | nil => exact oneStep _ _ _ (scan_finish T q ys out)
  | cons a xs ih =>
    have h1:=oneStep _ _ _ (scan_step T q a xs ys out)
    have h2:=ih (T.next q a).1 ((T.next q a).2.reverse++ys)
    have h:=EvalsToInTime.trans (machine T).step _ _ _ _ _ h1 h2
    simpa [run,List.reverse_append,List.append_assoc,Nat.add_assoc] using h

def reverseTrace (T : Transducer A B Q) (ys out : List B) :
    EvalsToInTime (machine T).step (reverseCfg T ys out)
      (some (haltList (machine T) (ys.reverse++out))) (ys.length+1) := by
  induction ys generalizing out with
  | nil => exact oneStep _ _ _ (reverse_finish T out)
  | cons b ys ih =>
    have h1:=oneStep _ _ _ (reverse_step T b ys out)
    have h2:=ih (b::out)
    have h:=EvalsToInTime.trans (machine T).step _ _ _ _ _ h1 h2
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using h

/-- Concrete finite TM2 compiler for the bounded-output transducers used by both
root/RAM codecs. The time bound holds on every input string. -/
noncomputable def computable (T : Transducer A B Q) :
    TM2ComputableInPolyTime id id (run T T.initial) where
  tm:=machine T
  inputAlphabet:=Equiv.refl A
  outputAlphabet:=Equiv.refl B
  time:=Polynomial.C 3*Polynomial.X+Polynomial.C 4
  outputsFun xs:=by
    have h1:=scanTrace T T.initial xs [] []
    have h2:=reverseTrace T (run T T.initial xs).reverse []
    simp only [List.append_nil] at h1
    have h:=EvalsToInTime.trans (machine T).step _ _ _ _ _ h1 h2
    have hh : EvalsToInTime (machine T).step (initList (machine T) xs)
        (some (haltList (machine T) (run T T.initial xs)))
        (xs.length+1+((run T T.initial xs).length+1)) := by
      simpa only [initial_eq,List.reverse_reverse,List.append_nil,List.length_reverse,Nat.add_comm] using h
    have hb:=run_length T T.initial xs
    have hbound := hh.steps_le_m.trans (show xs.length+1+((run T T.initial xs).length+1) ≤ 3*xs.length+4 by omega)
    simpa [TM2OutputsInTime,Equiv.refl,Equiv.symm] using (show EvalsToInTime (machine T).step (initList (machine T) xs) (some (haltList (machine T) (run T T.initial xs))) (3*xs.length+4) from {hh with steps_le_m := hbound})

end Mathproof.Problem18FiniteTransducer20261001
end

-- Module 268/1686: Mathproof.Meta.Problem18GuardedTransducer20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18GuardedTransducer20261001
open Turing StateTransition Problem18FiniteTransducer20261001
variable {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [Inhabited A] [Inhabited B]

def finalState (T : Transducer A B Q) : Q→List A→Q
  | q,[]=>q
  | q,a::xs=>finalState T (T.next q a).1 xs

def guardedRun (T : Transducer A B Q) (accept : Q→Bool) (xs : List A) : List B :=
  if accept (finalState T T.initial xs) then run T T.initial xs else []

/-- Reuses the certified finite transducer's emitter, retaining the actual EOF state. -/
def scanStatement (T : Transducer A B Q) : Statement A B Q :=
  .pop .input (fun v x=>(v.1,x,none))
    (.branch (fun v=>v.2.1.isSome)
      (emit (fun v=>(T.next v.1 (v.2.1.getD default)).2)
        (.load (fun v=>((T.next v.1 (v.2.1.getD default)).1,none,none)) (.goto (fun _=>true))))
      (emit (fun v=>T.finish v.1)
        (.load (fun v=>(v.1,none,none)) (.goto (fun _=>false)))))

def reverseStatement (T : Transducer A B Q) (accept : Q→Bool) : Statement A B Q :=
  .pop .buffer (fun v x=>(v.1,none,x))
    (.branch (fun v=>v.2.2.isSome)
      (.branch (fun v=>accept v.1)
        (.push .output (fun v=>v.2.2.getD default)
          (.load (fun v=>(v.1,none,none)) (.goto (fun _=>false))))
        (.load (fun v=>(v.1,none,none)) (.goto (fun _=>false))))
      (.load (fun _=>(T.initial,none,none)) .halt))

def machine (T : Transducer A B Q) (accept : Q→Bool) : FinTM2 where
  K:=Stack
  k₀:=.input
  k₁:=.output
  Γ:=Alphabet A B
  Λ:=Bool
  main:=true
  σ:=State A B Q
  initialState:=(T.initial,none,none)
  m p:=if p then scanStatement T else reverseStatement T accept

def scanCfg (T : Transducer A B Q) (accept : Q→Bool) (q : Q)
    (xs : List A) (ys out : List B) : (machine T accept).Cfg where
  l:=some true
  var:=(q,none,none)
  stk k:=match k with | .input=>xs | .buffer=>ys | .output=>out

def reverseCfg (T : Transducer A B Q) (accept : Q→Bool) (q : Q)
    (ys out : List B) : (machine T accept).Cfg where
  l:=some false
  var:=(q,none,none)
  stk k:=match k with | .input=>[] | .buffer=>ys | .output=>out

theorem initial_eq (T : Transducer A B Q) (accept : Q→Bool) (xs : List A) :
    initList (machine T accept) xs=scanCfg T accept T.initial xs [] [] := by
  simp [initList,machine,scanCfg]
  congr 1
  funext k
  cases k <;> rfl

theorem scan_step (T : Transducer A B Q) (accept : Q→Bool) (q : Q)
    (a : A) (xs : List A) (ys out : List B) :
    (machine T accept).step (scanCfg T accept q (a::xs) ys out)=
      some (scanCfg T accept (T.next q a).1 xs ((T.next q a).2.reverse++ys) out) := by
  simp only [machine,FinTM2.step,TM2.step,scanCfg,scanStatement,ite_true,TM2.stepAux,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some]
  rw [stepAux_emit _ _ _ _ (T.next_bound q a)]
  simp only [TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem scan_finish (T : Transducer A B Q) (accept : Q→Bool) (q : Q) (ys out : List B) :
    (machine T accept).step (scanCfg T accept q [] ys out)=
      some (reverseCfg T accept q ((T.finish q).reverse++ys) out) := by
  simp only [machine,FinTM2.step,TM2.step,scanCfg,reverseCfg,scanStatement,ite_true,TM2.stepAux,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [stepAux_emit _ _ _ _ (T.finish_bound q)]
  simp only [TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem reverse_step (T : Transducer A B Q) (accept : Q→Bool) (q : Q)
    (b : B) (ys out : List B) :
    (machine T accept).step (reverseCfg T accept q (b::ys) out)=
      some (reverseCfg T accept q ys (if accept q then b::out else out)) := by
  cases h : accept q <;>
    simp [machine,FinTM2.step,TM2.step,reverseCfg,reverseStatement,TM2.stepAux,h] <;>
    congr 2 <;> funext k <;> cases k <;> simp [Function.update]

theorem reverse_finish (T : Transducer A B Q) (accept : Q→Bool) (q : Q) (out : List B) :
    (machine T accept).step (reverseCfg T accept q [] out)=
      some (haltList (machine T accept) out) := by
  simp [machine,FinTM2.step,TM2.step,reverseCfg,reverseStatement,TM2.stepAux,haltList]
  congr 2
  funext k
  cases k <;> simp [Function.update]

def scanTrace (T : Transducer A B Q) (accept : Q→Bool) (q : Q)
    (xs : List A) (ys out : List B) :
    EvalsToInTime (machine T accept).step (scanCfg T accept q xs ys out)
      (some (reverseCfg T accept (finalState T q xs) ((run T q xs).reverse++ys) out))
      (xs.length+1) := by
  induction xs generalizing q ys with
  | nil=>exact oneStep _ _ _ (scan_finish T accept q ys out)
  | cons a xs ih=>
    have h1:=oneStep _ _ _ (scan_step T accept q a xs ys out)
    have h2:=ih (T.next q a).1 ((T.next q a).2.reverse++ys)
    have h:=EvalsToInTime.trans (machine T accept).step _ _ _ _ _ h1 h2
    simpa [run,finalState,List.reverse_append,List.append_assoc,Nat.add_assoc] using h

def reverseTrace (T : Transducer A B Q) (accept : Q→Bool) (q : Q) (ys out : List B) :
    EvalsToInTime (machine T accept).step (reverseCfg T accept q ys out)
      (some (haltList (machine T accept) ((if accept q then ys.reverse else [])++out)))
      (ys.length+1) := by
  induction ys generalizing out with
  | nil=>simpa using oneStep _ _ _ (reverse_finish T accept q out)
  | cons b ys ih=>
    have h1:=oneStep _ _ _ (reverse_step T accept q b ys out)
    have h2:=ih (if accept q then b::out else out)
    have h:=EvalsToInTime.trans (machine T accept).step _ _ _ _ _ h1 h2
    cases ha : accept q <;>
      simpa [ha,List.reverse_cons,List.append_assoc,Nat.add_assoc] using h

/-- Actual finite machine, linear on every raw input, discarding incomplete syntax. -/
noncomputable def computable (T : Transducer A B Q) (accept : Q→Bool) :
    TM2ComputableInPolyTime id id (guardedRun T accept) where
  tm:=machine T accept
  inputAlphabet:=Equiv.refl A
  outputAlphabet:=Equiv.refl B
  time:=Polynomial.C 3*Polynomial.X+Polynomial.C 4
  outputsFun xs:=by
    have h1:=scanTrace T accept T.initial xs [] []
    have h2:=reverseTrace T accept (finalState T T.initial xs) (run T T.initial xs).reverse []
    simp only [List.append_nil] at h1
    have h:=EvalsToInTime.trans (machine T accept).step _ _ _ _ _ h1 h2
    have hh : EvalsToInTime (machine T accept).step (initList (machine T accept) xs)
        (some (haltList (machine T accept) (guardedRun T accept xs)))
        (xs.length+1+((run T T.initial xs).length+1)) := by
      simpa only [initial_eq,guardedRun,List.reverse_reverse,List.append_nil,List.length_reverse,Nat.add_comm] using h
    have hb:=run_length T T.initial xs
    have hbound:=hh.steps_le_m.trans (show xs.length+1+((run T T.initial xs).length+1) ≤ 3*xs.length+4 by omega)
    simpa [TM2OutputsInTime,Equiv.refl,Equiv.symm] using
      (show EvalsToInTime (machine T accept).step (initList (machine T accept) xs)
        (some (haltList (machine T accept) (guardedRun T accept xs))) (3*xs.length+4)
        from {hh with steps_le_m:=hbound})

end Mathproof.Problem18GuardedTransducer20261001
end

