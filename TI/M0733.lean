/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0686

@[expose] public section
set_option linter.all false

-- Module 504/1686: Mathproof.Meta.Problem18UnitaryPolynomialCountIdentity20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18UnitaryPolynomialCountIdentity20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped BigOperators
open Mathproof.Problem18EtaleHermitianCoefficient20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18UnitaryPolynomialSplit20260930
open Mathproof.Problem18SquarefreeHermitianModel20260930
open Mathproof.Problem18HermitianFixedPrimaryBoundary20260930
open Mathproof.Problem18EtaleHermitianOperatorLower20260930
open Mathproof.Problem18EtaleHermitianCountIdentity20261001
open Mathproof.Problem18QuotientFixedUnits20261001
open Mathproof.Problem18PrimaryOperatorOrbit20260930
variable {K V : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Exact actual Hermitian operator count over the canonical fixed field.
Both quotient unit counts and all frames are actual finite objects. -/
theorem polynomial_operator_card_identity
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hs : Squarefree f)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (hd : Module.finrank K V=f.natDegree) :
    Nat.card {S : Module.End K V // S.charpoly=f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K) ∧
      ∀ x y,B (S x) y=B x (S y)} *
      Nat.card (AdjoinRoot (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)))ˣ =
    Nat.card (AdjoinRoot f)ˣ * Nat.card (isometrySubgroup (fun x y => B x y)) := by
  let σ : K ≃+* K := starRingAut
  let F := fixedField σ
  letI : Fintype F := Fintype.ofFinite _
  let i := algebraMap F K
  let p := f.map i
  have hpm : p.Monic := hm.map i
  have hps : Squarefree p := ((PerfectField.separable_iff_squarefree.mpr hs).map).squarefree
  have hpfix : p.map σ.toRingHom=p := mapped_fixedField_fixed σ f
  have hass : Associated (p.map σ.toRingHom) p := Associated.of_eq hpfix
  let φ := AdjoinRoot.mapRingEquiv σ p p hass
  have hφ : Function.Involutive φ := adjoinRoot_conjugation_involutive σ star_involutive p hass
  have hc (a : K) : φ (algebraMap K (AdjoinRoot p) a)=algebraMap K (AdjoinRoot p) (star a) :=
    AdjoinRoot.map_of σ.toRingHom p p hass.symm.dvd a
  have hr : φ (AdjoinRoot.root p)=AdjoinRoot.root p :=
    AdjoinRoot.map_root σ.toRingHom p p hass.symm.dvd
  let pb := AdjoinRoot.powerBasis hpm.ne_zero
  letI : FiniteDimensional K (AdjoinRoot p) := pb.finite
  have hdim : Module.finrank K (AdjoinRoot p)=Module.finrank K V := by
    calc
      Module.finrank K (AdjoinRoot p)=p.natDegree := finrank_quotient_span_eq_natDegree
      _ = f.natDegree := hm.natDegree_map i
      _ = Module.finrank K V := hd.symm
  have hchar : (LinearMap.mulLeft K (AdjoinRoot.root p)).charpoly=p := by
    rw [←LinearMap.charpoly_toMatrix _ pb.basis]
    change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly=p
    rw [charpoly_leftMulMatrix,AdjoinRoot.minpoly_powerBasis_gen_of_monic hpm]
  have h := operator_card_identity (F:=F) φ hc hcard hstar hφ
    (squarefree_quotient_trace_nondegenerate p hpm hps) (AdjoinRoot.root p) hr
    (AdjoinRoot.adjoinRoot_eq_top (f:=p)) (hchar.symm ▸ hps) B hB hnB hdim
  have hu : Nat.card (FixedUnits φ)=Nat.card (AdjoinRoot f)ˣ := fixed_units_card σ f φ hc hr hm
  rw [hu] at h
  simpa only [Operators,hchar] using h

/-- Actual Hermitian squarefree characteristic-polynomial fiber, with the complete
ordinary fixed/paired primary product q^d-(-1)^d over the canonical fixed field. -/
theorem polynomial_operator_card
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (hne : (starRingAut : K ≃+* K)≠1)
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hs : Squarefree f)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (hd : Module.finrank K V=f.natDegree) :
    Nat.card {S : Module.End K V // S.charpoly=f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K) ∧
      ∀ x y,B (S x) y=B x (S y)} *
      ∏ j : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f,
        (if Odd j.val.natDegree then Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree+1
         else Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree-1) =
    Nat.card (isometrySubgroup (fun x y => B x y)) := by
  classical
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  letI : FiniteDimensional F (AdjoinRoot f) := (AdjoinRoot.powerBasis hm.ne_zero).finite
  letI : Finite (AdjoinRoot f) := Finite.of_injective (Module.finBasis F (AdjoinRoot f)).equivFun
    (Module.finBasis F (AdjoinRoot f)).equivFun.injective
  have h := polynomial_operator_card_identity hcard hstar f hm hs B hB hnB hd
  rw [Mathproof.Problem18UnitaryQuotientWeights20261001.squarefree_base_unit_weights
    (starRingAut : K ≃+* K) star_involutive hne f hm hs] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (AdjoinRoot f)ˣ))
  calc
    _ = _ := by rw [←h]; ring
end
end Mathproof.Problem18UnitaryPolynomialCountIdentity20261001
end

-- Module 505/1686: Mathproof.Meta.Problem18IsometricEmbeddingRange20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18IsometricEmbeddingRange20260930
noncomputable section
open Classical
open Mathproof.Problem18FormEmbeddingFiber20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

abbrev IsometricEmbeddings (B : Form σ V) (C : Form σ W) :=
  {j : V →ₗ[K] W // ∀ x y,C (j x) (j y)=B x y}

theorem embedding_injective (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (j : IsometricEmbeddings σ B C) : Function.Injective j.val := by
  apply (injective_iff_map_eq_zero j.val).mpr
  intro x hx
  apply hB
  intro y
  rw [← j.property,hx,map_zero,LinearMap.zero_apply]

noncomputable def rangeCoordinateEquiv (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (j₀ j : IsometricEmbeddings σ B C) (hr : LinearMap.range j.val=LinearMap.range j₀.val) :
    V ≃ₗ[K] V :=
  (LinearEquiv.ofInjective j.val (embedding_injective σ B C hB j)).trans
    ((LinearEquiv.ofEq _ _ hr).trans
      (LinearEquiv.ofInjective j₀.val (embedding_injective σ B C hB j₀)).symm)

/-- Coordinates are compared through the actual common image. -/
theorem rangeCoordinateEquiv_apply (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (j₀ j : IsometricEmbeddings σ B C) (hr : LinearMap.range j.val=LinearMap.range j₀.val)
    (x : V) : j₀.val (rangeCoordinateEquiv σ B C hB j₀ j hr x)=j.val x := by
  let e₀ := LinearEquiv.ofInjective j₀.val (embedding_injective σ B C hB j₀)
  change (((e₀ (e₀.symm
    ((LinearEquiv.ofEq _ _ hr) ((LinearEquiv.ofInjective j.val
      (embedding_injective σ B C hB j)) x)))) : LinearMap.range j₀.val) : W)=j.val x
  rw [e₀.apply_symm_apply]
  rfl

noncomputable def sameRangeIsometry (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (j₀ j : IsometricEmbeddings σ B C) (hr : LinearMap.range j.val=LinearMap.range j₀.val) :
    Isometries σ B :=
  ⟨rangeCoordinateEquiv σ B C hB j₀ j hr,by
    intro x y
    rw [← j₀.property,rangeCoordinateEquiv_apply,rangeCoordinateEquiv_apply,j.property]⟩

/-- The actual embeddings with a fixed image form a torsor under the source isometry group. -/
noncomputable def sameRangeEmbeddingEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (j₀ : IsometricEmbeddings σ B C) :
    {j : IsometricEmbeddings σ B C // LinearMap.range j.val=LinearMap.range j₀.val} ≃
      Isometries σ B where
  toFun j := sameRangeIsometry σ B C hB j₀ j.val j.property
  invFun U := ⟨⟨j₀.val.comp U.val.toLinearMap,by
    intro x y
    change C (j₀.val (U.val x)) (j₀.val (U.val y))=B x y
    rw [j₀.property,U.property]⟩,by
      ext w
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨U.val x,rfl⟩
      · rintro ⟨x,rfl⟩
        refine ⟨U.val.symm x,?_⟩
        change j₀.val (U.val (U.val.symm x))=j₀.val x
        rw [U.val.apply_symm_apply]⟩
  left_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact rangeCoordinateEquiv_apply σ B C hB j₀ j.val j.property x
  right_inv U := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply embedding_injective σ B C hB j₀
    exact rangeCoordinateEquiv_apply σ B C hB j₀ _ _ x

/-- Exact forget-coordinate multiplicity; no orbit-size hypothesis is supplied. -/
theorem same_range_embedding_card (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (j₀ : IsometricEmbeddings σ B C) :
    Nat.card {j : IsometricEmbeddings σ B C // LinearMap.range j.val=LinearMap.range j₀.val}=
      Nat.card (Isometries σ B) :=
  Nat.card_congr (sameRangeEmbeddingEquiv σ B C hB j₀)
/-- Every actual restriction-orbit embedding preserves the source form. -/
theorem embeddingOrbit_isometric (B : Form σ V) (C : Form σ W)
    (j : EmbeddingOrbit σ B C) : ∀ x y,(sumForm σ B C) (j.val x) (j.val y)=B x y := by
  obtain ⟨Q,hQ⟩ := j.property
  rw [← hQ]
  intro x y
  have h := Q.property (x,0) (y,0)
  simpa only [restriction,LinearMap.comp_apply,LinearMap.inl_apply,LinearEquiv.coe_coe,
    sumForm_apply,map_zero,LinearMap.zero_apply,add_zero] using h

/-- Changing source coordinates extends to an actual ambient isometry. -/
theorem embeddingOrbit_of_same_range (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (j₀ : EmbeddingOrbit σ B C)
    (j : IsometricEmbeddings σ B (sumForm σ B C))
    (hr : LinearMap.range j.val=LinearMap.range j₀.val) :
    j.val ∈ Set.range (restriction σ B C) := by
  let i₀ : IsometricEmbeddings σ B (sumForm σ B C) :=
    ⟨j₀.val,embeddingOrbit_isometric σ B C j₀⟩
  let U := sameRangeIsometry σ B (sumForm σ B C) hB i₀ j hr
  obtain ⟨Q,hQ⟩ := j₀.property
  let L : Isometries σ (sumForm σ B C) :=
    ⟨U.val.prodCongr (LinearEquiv.refl K W),by
      rintro ⟨x,z⟩ ⟨y,w⟩
      change B (U.val x) (U.val y)+C z w=B x y+C z w
      rw [U.property]⟩
  let R : Isometries σ (sumForm σ B C) := ⟨L.val.trans Q.val,by
    intro x y
    exact (Q.property (L.val x) (L.val y)).trans (L.property x y)⟩
  refine ⟨R,?_⟩
  apply LinearMap.ext
  intro x
  change Q.val (U.val x,0)=j.val x
  have he := rangeCoordinateEquiv_apply σ B (sumForm σ B C) hB i₀ j hr x
  have hj₀ (x : V) : j₀.val x=Q.val (x,0) := congrArg (fun f : V →ₗ[K] V × W => f x) hQ.symm
  exact (hj₀ (U.val x)).symm.trans he

/-- The same-image fiber inside the actual ambient restriction orbit has the same exact multiplicity. -/
theorem same_range_embeddingOrbit_card (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (j₀ : EmbeddingOrbit σ B C) :
    Nat.card {j : EmbeddingOrbit σ B C // LinearMap.range j.val=LinearMap.range j₀.val}=
      Nat.card (Isometries σ B) := by
  let i₀ : IsometricEmbeddings σ B (sumForm σ B C) :=
    ⟨j₀.val,embeddingOrbit_isometric σ B C j₀⟩
  let e : {j : EmbeddingOrbit σ B C // LinearMap.range j.val=LinearMap.range j₀.val} ≃
      {j : IsometricEmbeddings σ B (sumForm σ B C) // LinearMap.range j.val=LinearMap.range i₀.val} := {
    toFun := fun j => ⟨⟨j.val.val,embeddingOrbit_isometric σ B C j.val⟩,j.property⟩
    invFun := fun j => ⟨⟨j.val.val,embeddingOrbit_of_same_range σ B C hB j₀ j.val j.property⟩,j.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact same_range_embedding_card σ B (sumForm σ B C) hB i₀
end
end Mathproof.Problem18IsometricEmbeddingRange20260930
end

-- Module 506/1686: Mathproof.Meta.Problem18MarkedPrimaryCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18MarkedPrimaryCount20260930
noncomputable section
open Classical
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

noncomputable def inverseIsometry (B : Form σ V) (Q : Isometries σ B) : Isometries σ B :=
  ⟨Q.val.symm,by
    intro x y
    simpa only [LinearEquiv.apply_symm_apply] using
      (Q.property (Q.val.symm x) (Q.val.symm y)).symm⟩

noncomputable def conjugateOperator (B : Form σ V) (Q : Isometries σ B)
    (S : SelfAdjointOperators σ B) : SelfAdjointOperators σ B :=
  ⟨Q.val.conj S.val,by
    intro x y
    change B (Q.val (S.val (Q.val.symm x))) y=B x (Q.val (S.val (Q.val.symm y)))
    have hQ (a b : V) : B (Q.val a) b=B a (Q.val.symm b) := by
      simpa only [LinearEquiv.apply_symm_apply] using Q.property a (Q.val.symm b)
    rw [hQ,S.property]
    simpa only [LinearEquiv.apply_symm_apply] using
      (Q.property (Q.val.symm x) (S.val (Q.val.symm y))).symm⟩

noncomputable def conjugateOperatorEquiv (B : Form σ V) (Q : Isometries σ B) :
    SelfAdjointOperators σ B ≃ SelfAdjointOperators σ B where
  toFun := conjugateOperator σ B Q
  invFun := conjugateOperator σ B (inverseIsometry σ B Q)
  left_inv S := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change Q.val.symm (Q.val (S.val (Q.val.symm (Q.val x))))=S.val x
    simp only [LinearEquiv.symm_apply_apply]
  right_inv S := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change Q.val (Q.val.symm (S.val (Q.val (Q.val.symm x))))=S.val x
    simp only [LinearEquiv.apply_symm_apply]

abbrev MarkedFiber (B : Form σ V) (C : Form σ W)
    (A : SelfAdjointOperators σ B) (j : V →ₗ[K] V × W) :=
  {T : SelfAdjointOperators σ (sumForm σ B C) // ∀ x,T.val (j x)=j (A.val x)}

noncomputable def baseFiberEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B) :
    MarkedFiber σ B C A (LinearMap.inl K V W) ≃ SelfAdjointOperators σ C := by
  let e : MarkedFiber σ B C A (LinearMap.inl K V W) ≃
      {T : PreservedFirst σ B C // firstOperator σ B C T=A} := {
    toFun := fun T => ⟨⟨T.val,fun x => congrArg Prod.snd (T.property x)⟩,by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact congrArg Prod.fst (T.property x)⟩
    invFun := fun T => ⟨T.val.val,by
      intro x
      change T.val.val.val (x,0)=(A.val x,0)
      rw [block_formula σ B C hB,T.property,map_zero]⟩
    left_inv := fun T => rfl
    right_inv := fun T => rfl }
  exact e.trans (fixedFirstEquiv σ B C hB A)

/-- Conjugation transports the actual operator restriction, not just its characteristic polynomial. -/
noncomputable def restrictionMarkedEquiv (B : Form σ V) (C : Form σ W)
    (A : SelfAdjointOperators σ B) (Q : Isometries σ (sumForm σ B C)) :
    MarkedFiber σ B C A (LinearMap.inl K V W) ≃
      MarkedFiber σ B C A (restriction σ B C Q) :=
  (conjugateOperatorEquiv σ (sumForm σ B C) Q).subtypeEquiv (fun T => by
    constructor
    · intro h x
      change Q.val (T.val (Q.val.symm (Q.val (x,0))))=Q.val (A.val x,0)
      rw [Q.val.symm_apply_apply]
      simpa only [LinearMap.inl_apply] using congrArg Q.val (h x)
    · intro h x
      apply Q.val.injective
      have hh := h x
      change Q.val (T.val (Q.val.symm (Q.val (x,0))))=Q.val (A.val x,0) at hh
      simpa only [LinearEquiv.symm_apply_apply,LinearMap.inl_apply] using hh)

/-- Every actual isometric-embedding fiber has exactly the full complement operator space. -/
noncomputable def markedFiberEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B) (j : EmbeddingOrbit σ B C) :
    MarkedFiber σ B C A j.val ≃ SelfAdjointOperators σ C := by
  let Q := Classical.choose j.property
  have hQ : restriction σ B C Q=j.val := Classical.choose_spec j.property
  let e : MarkedFiber σ B C A j.val ≃ MarkedFiber σ B C A (restriction σ B C Q) :=
    Equiv.subtypeEquivRight (fun T => by rw [hQ])
  exact e.trans ((restrictionMarkedEquiv σ B C A Q).symm.trans (baseFiberEquiv σ B C hB A))

abbrev MarkedOperators (B : Form σ V) (C : Form σ W) (A : SelfAdjointOperators σ B) :=
  (j : EmbeddingOrbit σ B C) × MarkedFiber σ B C A j.val

/-- Exact enumeration of actual primary-marked self-adjoint operators. -/
theorem marked_card [Finite V] [Finite W] (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B) :
    Nat.card (MarkedOperators σ B C A)=
      Nat.card (EmbeddingOrbit σ B C)*Nat.card (SelfAdjointOperators σ C) := by
  letI : Finite (Module.End K (V × W)) := Finite.of_injective
    (fun T : Module.End K (V × W) => (T : V × W → V × W)) DFunLike.coe_injective
  letI : Finite (V →ₗ[K] V × W) := Finite.of_injective
    (fun j : V →ₗ[K] V × W => (j : V → V × W)) DFunLike.coe_injective
  letI : Fintype (EmbeddingOrbit σ B C) := Fintype.ofFinite _
  rw [MarkedOperators,Nat.card_sigma]
  have hc (j : EmbeddingOrbit σ B C) : Nat.card (MarkedFiber σ B C A j.val)=
      Nat.card (SelfAdjointOperators σ C) := Nat.card_congr (markedFiberEquiv σ B C hB A j)
  simp_rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

/-- The exact ordinary marking identity includes arbitrary, including alternating, complement forms. -/
theorem marked_card_mul_complement_isometries [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.Nondegenerate) (A : SelfAdjointOperators σ B) :
    Nat.card (MarkedOperators σ B C A)*Nat.card (Isometries σ C)=
      Nat.card (Isometries σ (sumForm σ B C))*Nat.card (SelfAdjointOperators σ C) := by
  rw [marked_card σ B C hB.1 A]
  calc
    _ = (Nat.card (EmbeddingOrbit σ B C)*Nat.card (Isometries σ C))*
        Nat.card (SelfAdjointOperators σ C) := by ring
    _ = _ := by rw [embeddingOrbit_mul_complement_card σ B C hB.2]

end
end Mathproof.Problem18MarkedPrimaryCount20260930
end

-- Module 507/1686: Mathproof.Meta.Problem18MarkedSpectralFiber20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18MarkedSpectralFiber20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

/-- The actual inverse fiber map has the selected and complement characteristic factors. -/
theorem markedFiber_inverse_charpoly (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B)
    (j : EmbeddingOrbit σ B C) (D : SelfAdjointOperators σ C) :
    ((markedFiberEquiv σ B C hB A j).symm D).val.val.charpoly=
      A.val.charpoly*D.val.charpoly := by
  let Q : Isometries σ (sumForm σ B C) := Classical.choose j.property
  change (Q.val.conj (A.val.prodMap D.val)).charpoly=_
  rw [LinearEquiv.charpoly_conj,LinearMap.charpoly_prodMap]

/-- The actual residual characteristic polynomial is retained under marked-fiber enumeration. -/
theorem markedFiber_charpoly (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B)
    (j : EmbeddingOrbit σ B C) (T : MarkedFiber σ B C A j.val) :
    T.val.val.charpoly=A.val.charpoly*(markedFiberEquiv σ B C hB A j T).val.charpoly := by
  have h := markedFiber_inverse_charpoly σ B C hB A j (markedFiberEquiv σ B C hB A j T)
  simpa only [Equiv.symm_apply_apply] using h

/-- Any actual predicate on the characteristic quotient is transported without a distribution premise. -/
noncomputable def conditionedMarkedFiberEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B)
    (j : EmbeddingOrbit σ B C) (P : K[X] → Prop) :
    {T : MarkedFiber σ B C A j.val // P (T.val.val.charpoly/A.val.charpoly)} ≃
      {D : SelfAdjointOperators σ C // P D.val.charpoly} :=
  (markedFiberEquiv σ B C hB A j).subtypeEquiv (fun T => by
    rw [markedFiber_charpoly σ B C hB A j T,mul_div_cancel_left₀ _ A.val.charpoly_monic.ne_zero])

/-- Exact counts allow coprimality or any other residual spectral condition. -/
theorem conditioned_marked_fiber_card (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B)
    (j : EmbeddingOrbit σ B C) (P : K[X] → Prop) :
    Nat.card {T : MarkedFiber σ B C A j.val // P (T.val.val.charpoly/A.val.charpoly)}=
      Nat.card {D : SelfAdjointOperators σ C // P D.val.charpoly} :=
  Nat.card_congr (conditionedMarkedFiberEquiv σ B C hB A j P)

/-- Actual marked operators subject to an intrinsic characteristic-quotient condition. -/
abbrev ConditionedMarked (B : Form σ V) (C : Form σ W)
    (A : SelfAdjointOperators σ B) (P : K[X] → Prop) :=
  (j : EmbeddingOrbit σ B C) ×
    {T : MarkedFiber σ B C A j.val // P (T.val.val.charpoly/A.val.charpoly)}

theorem conditioned_marked_card [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (A : SelfAdjointOperators σ B) (P : K[X] → Prop) :
    Nat.card (ConditionedMarked σ B C A P)=Nat.card (EmbeddingOrbit σ B C)*
      Nat.card {D : SelfAdjointOperators σ C // P D.val.charpoly} := by
  letI : Finite (Module.End K (V × W)) := Finite.of_injective
    (fun T : Module.End K (V × W) => (T : V × W → V × W)) DFunLike.coe_injective
  letI : Finite (V →ₗ[K] V × W) := Finite.of_injective
    (fun j : V →ₗ[K] V × W => (j : V → V × W)) DFunLike.coe_injective
  letI : Fintype (EmbeddingOrbit σ B C) := Fintype.ofFinite _
  rw [ConditionedMarked,Nat.card_sigma]
  simp_rw [conditioned_marked_fiber_card σ B C hB A _ P]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end
end Mathproof.Problem18MarkedSpectralFiber20260930
end

-- Module 508/1686: Mathproof.Meta.Problem18SpectralMarkedRange20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralMarkedRange20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
open Mathproof.Problem18MarkedSpectralFiber20260930
variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
set_option backward.isDefEq.respectTransparency false

/-- Rectangular intertwiners commute with actual polynomial functional calculus. -/
theorem aeval_intertwines (A : Module.End K V) (D : Module.End K W) (j : V →ₗ[K] W)
    (hj : ∀ x,j (A x)=D (j x)) (p : K[X]) (x : V) :
    j ((Polynomial.aeval A p) x)=(Polynomial.aeval D p) (j x) := by
  have hpow (n : ℕ) (x : V) : j ((A^n) x)=(D^n) (j x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hj,ih]
  induction p using Polynomial.induction_on' with
  | add p q ih iq => simp only [map_add,LinearMap.add_apply,ih,iq]
  | monomial n a =>
      simp only [Polynomial.aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,j.map_smul,hpow]

/-- Coprimality with the actual characteristic polynomial makes a polynomial kernel trivial. -/
theorem eq_zero_of_coprime_charpoly [FiniteDimensional K W]
    (D : Module.End K W) (p : K[X]) (hc : IsCoprime p D.charpoly)
    (x : W) (hx : (Polynomial.aeval D p) x=0) : x=0 := by
  obtain ⟨u,v,h⟩ := hc
  have hh := congrArg (fun r : K[X] => (Polynomial.aeval D r) x) h
  simpa only [map_add,map_mul,map_one,LinearMap.add_apply,Module.End.mul_apply,hx,
    D.aeval_self_charpoly,LinearMap.zero_apply,map_zero,add_zero,Module.End.one_apply] using hh.symm

/-- The selected primary kernel of an actual block operator is exactly its first summand. -/
theorem block_primary_kernel [FiniteDimensional K V] [FiniteDimensional K W]
    (A : Module.End K V) (D : Module.End K W) (hc : IsCoprime A.charpoly D.charpoly) :
    LinearMap.ker (Polynomial.aeval (A.prodMap D) A.charpoly)=
      LinearMap.range (LinearMap.inl K V W) := by
  ext z
  constructor
  · intro hz
    rcases z with ⟨x,y⟩
    have hh := aeval_intertwines (A.prodMap D) D (LinearMap.snd K V W)
      (fun _ => rfl) A.charpoly (x,y)
    rw [LinearMap.mem_ker.mp hz,map_zero] at hh
    have hy : y=0 := eq_zero_of_coprime_charpoly D A.charpoly hc y hh.symm
    exact ⟨x,Prod.ext rfl hy.symm⟩
  · rintro ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hh := aeval_intertwines A (A.prodMap D) (LinearMap.inl K V W)
      (fun x => by simp only [LinearMap.inl_apply,LinearMap.prodMap_apply,map_zero]) A.charpoly x
    rw [A.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at hh
    exact hh.symm

/-- The actual primary image is invariant under an arbitrary change of coordinates. -/
theorem conjugate_primary_kernel [FiniteDimensional K V] [FiniteDimensional K W]
    (A : Module.End K V) (D : Module.End K W) (e : (V × W) ≃ₗ[K] Z)
    (hc : IsCoprime A.charpoly D.charpoly) :
    LinearMap.ker (Polynomial.aeval (e.conj (A.prodMap D)) A.charpoly)=
      LinearMap.range (e.toLinearMap.comp (LinearMap.inl K V W)) := by
  have he (x : V × W) : e ((A.prodMap D) x)=(e.conj (A.prodMap D)) (e x) := by
    simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  have hp := aeval_intertwines (A.prodMap D) (e.conj (A.prodMap D)) e.toLinearMap he A.charpoly
  ext z
  constructor
  · intro hz
    have hh := hp (e.symm z)
    simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,LinearMap.mem_ker.mp hz] at hh
    have hker : e.symm z ∈ LinearMap.ker (Polynomial.aeval (A.prodMap D) A.charpoly) := by
      apply LinearMap.mem_ker.mpr
      exact e.injective (hh.trans (map_zero e).symm)
    rw [block_primary_kernel A D hc] at hker
    obtain ⟨x,hx⟩ := hker
    refine ⟨x,?_⟩
    change e (LinearMap.inl K V W x)=z
    rw [hx,e.apply_symm_apply]
  · rintro ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hz : (Polynomial.aeval (A.prodMap D) A.charpoly) (LinearMap.inl K V W x)=0 := by
      apply LinearMap.mem_ker.mp
      rw [block_primary_kernel A D hc]
      exact ⟨x,rfl⟩
    have hh := hp (LinearMap.inl K V W x)
    rw [hz,map_zero] at hh
    exact hh.symm

/-- In actual marked spectral fibers, the marked image is uniquely the intrinsic primary kernel. -/
theorem marked_primary_range [FiniteDimensional K V] [FiniteDimensional K W]
    (σ : K ≃+* K) (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (A : SelfAdjointOperators σ B) (j : EmbeddingOrbit σ B C)
    (T : MarkedFiber σ B C A j.val)
    (hc : IsCoprime A.val.charpoly (T.val.val.charpoly/A.val.charpoly)) :
    LinearMap.ker (Polynomial.aeval T.val.val A.val.charpoly)=LinearMap.range j.val := by
  let Q : Isometries σ (sumForm σ B C) := Classical.choose j.property
  let D := markedFiberEquiv σ B C hB A j T
  have hT : T.val.val=Q.val.conj (A.val.prodMap D.val) := by
    have hh := congrArg (fun U : MarkedFiber σ B C A j.val => U.val.val)
      ((markedFiberEquiv σ B C hB A j).symm_apply_apply T)
    exact hh.symm
  have hD : IsCoprime A.val.charpoly D.val.charpoly := by
    rw [markedFiber_charpoly σ B C hB A j T,
      mul_div_cancel_left₀ _ A.val.charpoly_monic.ne_zero] at hc
    exact hc
  have hj : Q.val.toLinearMap.comp (LinearMap.inl K V W)=j.val := Classical.choose_spec j.property
  rw [hT,← hj]
  exact conjugate_primary_kernel A.val D.val Q.val hD
end
end Mathproof.Problem18SpectralMarkedRange20260930
end

-- Module 509/1686: Mathproof.Meta.Problem18SpectralForgetCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralForgetCoordinates20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
open Mathproof.Problem18IsometricEmbeddingRange20260930
open Mathproof.Problem18SpectralMarkedRange20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

abbrev SpectralMarkings (B : Form σ V) (C : Form σ W) (f : K[X])
    (T : SelfAdjointOperators σ (sumForm σ B C)) :=
  (j : EmbeddingOrbit σ B C) ×
    {A : SelfAdjointOperators σ B // A.val.charpoly=f ∧ ∀ x,T.val (j.val x)=j.val (A.val x)}

/-- Coprimality makes the marked image intrinsic to the actual operator. -/
theorem marking_range (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (f : K[X]) (T : SelfAdjointOperators σ (sumForm σ B C))
    (hc : IsCoprime f (T.val.charpoly/f)) (M : SpectralMarkings σ B C f T) :
    LinearMap.range M.1.val=LinearMap.ker (Polynomial.aeval T.val f) := by
  have hcA : IsCoprime M.2.val.val.charpoly (T.val.charpoly/M.2.val.val.charpoly) := by
    simpa only [M.2.property.1] using hc
  have h := marked_primary_range σ B C hB M.2.val M.1 ⟨T,M.2.property.2⟩ hcA
  change LinearMap.ker (Polynomial.aeval T.val M.2.val.val.charpoly)=LinearMap.range M.1.val at h
  rw [M.2.property.1] at h
  exact h.symm

/-- A source operator is uniquely determined by an injective intertwining embedding. -/
theorem marked_source_unique (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (T : SelfAdjointOperators σ (sumForm σ B C)) (j : EmbeddingOrbit σ B C)
    (A D : SelfAdjointOperators σ B)
    (hA : ∀ x,T.val (j.val x)=j.val (A.val x))
    (hD : ∀ x,T.val (j.val x)=j.val (D.val x)) : A=D := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply embedding_injective σ B (sumForm σ B C) hB
    ⟨j.val,embeddingOrbit_isometric σ B C j⟩
  exact (hA x).symm.trans (hD x)

/-- Every change of coordinates on an actual marked primary image gives a unique source operator. -/
theorem same_range_marking_exists (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (f : K[X]) (T : SelfAdjointOperators σ (sumForm σ B C))
    (M : SpectralMarkings σ B C f T) (j : EmbeddingOrbit σ B C)
    (hr : LinearMap.range j.val=LinearMap.range M.1.val) :
    ∃ A : SelfAdjointOperators σ B,A.val.charpoly=f ∧ ∀ x,T.val (j.val x)=j.val (A.val x) := by
  let j₀ : IsometricEmbeddings σ B (sumForm σ B C) :=
    ⟨M.1.val,embeddingOrbit_isometric σ B C M.1⟩
  let j₁ : IsometricEmbeddings σ B (sumForm σ B C) :=
    ⟨j.val,embeddingOrbit_isometric σ B C j⟩
  let U := sameRangeIsometry σ B (sumForm σ B C) hB j₀ j₁ hr
  let A := conjugateOperator σ B (inverseIsometry σ B U) M.2.val
  have he (x : V) : M.1.val (U.val x)=j.val x :=
    rangeCoordinateEquiv_apply σ B (sumForm σ B C) hB j₀ j₁ hr x
  refine ⟨A,?_,?_⟩
  · change (U.val.symm.conj M.2.val.val).charpoly=f
    rw [LinearEquiv.charpoly_conj,M.2.property.1]
  · intro x
    rw [← he x,M.2.property.2,← he (A.val x)]
    change M.1.val (M.2.val.val (U.val x))=
      M.1.val (U.val (U.val.symm (M.2.val.val (U.val x))))
    rw [U.val.apply_symm_apply]

/-- Forgetting the source operator identifies actual spectral markings with the same-image embedding torsor. -/
noncomputable def spectralMarkingsEquiv (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (f : K[X]) (T : SelfAdjointOperators σ (sumForm σ B C))
    (hc : IsCoprime f (T.val.charpoly/f)) (M : SpectralMarkings σ B C f T) :
    SpectralMarkings σ B C f T ≃
      {j : EmbeddingOrbit σ B C // LinearMap.range j.val=LinearMap.range M.1.val} := by
  let F : SpectralMarkings σ B C f T →
      {j : EmbeddingOrbit σ B C // LinearMap.range j.val=LinearMap.range M.1.val} :=
    fun N => ⟨N.1,(marking_range σ B C hB f T hc N).trans
      (marking_range σ B C hB f T hc M).symm⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨j,A⟩ ⟨k,D⟩ h
    have hj : j=k := congrArg Subtype.val h
    subst k
    have hA : A=D := Subtype.ext
      (marked_source_unique σ B C hB T j A.val D.val A.property.2 D.property.2)
    subst D
    rfl
  · intro j
    obtain ⟨A,hA⟩ := same_range_marking_exists σ B C hB f T M j.val j.property
    exact ⟨⟨j.val,⟨A,hA⟩⟩,Subtype.ext rfl⟩

/-- Exact unmarking multiplicity for actual operators; no orbit-cardinality premise is assumed. -/
theorem spectral_markings_card (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft)
    (f : K[X]) (T : SelfAdjointOperators σ (sumForm σ B C))
    (hc : IsCoprime f (T.val.charpoly/f)) (M : SpectralMarkings σ B C f T) :
    Nat.card (SpectralMarkings σ B C f T)=Nat.card (Isometries σ B) := by
  rw [Nat.card_congr (spectralMarkingsEquiv σ B C hB f T hc M)]
  exact same_range_embeddingOrbit_card σ B C hB M.1
end
end Mathproof.Problem18SpectralForgetCoordinates20260930
end

-- Module 510/1686: Mathproof.Meta.Problem18SpectralJointCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralJointCount20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
open Mathproof.Problem18MarkedSpectralFiber20260930
open Mathproof.Problem18SpectralForgetCoordinates20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false
local instance [Finite V] : Finite (Module.End K V) := Finite.of_injective
  (fun A : Module.End K V => (A : V → V)) DFunLike.coe_injective
local instance [Finite V] [Finite W] : Finite (Module.End K (V × W)) := Finite.of_injective
  (fun A : Module.End K (V × W) => (A : V × W → V × W)) DFunLike.coe_injective
local instance [Finite V] [Finite W] : Finite (V →ₗ[K] V × W) := Finite.of_injective
  (fun j : V →ₗ[K] V × W => (j : V → V × W)) DFunLike.coe_injective

abbrev SourceOperators (B : Form σ V) (f : K[X]) :=
  {A : SelfAdjointOperators σ B // A.val.charpoly=f}
abbrev JointOperators (B : Form σ V) (C : Form σ W) (f : K[X]) :=
  {T : SelfAdjointOperators σ (sumForm σ B C) //
    IsCoprime f (T.val.charpoly/f) ∧ Nonempty (SpectralMarkings σ B C f T)}
abbrev Incidences (B : Form σ V) (C : Form σ W) (f : K[X]) :=
  (A : SourceOperators σ B f) × ConditionedMarked σ B C A.val (IsCoprime f)

/-- The two enumerations concern the same actual operator/embedding incidences. -/
noncomputable def incidenceEquiv (B : Form σ V) (C : Form σ W) (f : K[X]) :
    Incidences σ B C f ≃
      ((T : JointOperators σ B C f) × SpectralMarkings σ B C f T.val) where
  toFun N :=
    let M : SpectralMarkings σ B C f N.2.2.val.val :=
      ⟨N.2.1,⟨N.1.val,N.1.property,N.2.2.val.property⟩⟩
    ⟨⟨N.2.2.val.val,by
      constructor
      · simpa only [N.1.property] using N.2.2.property
      · exact ⟨M⟩⟩,M⟩
  invFun N :=
    ⟨⟨N.2.2.val,N.2.2.property.1⟩,N.2.1,⟨⟨N.1.val,N.2.2.property.2⟩,by
      simpa only [N.2.2.property.1] using N.1.property.1⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Exact actual incidence count by first selecting the source operator. -/
theorem incidences_card [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft) (f : K[X]) :
    Nat.card (Incidences σ B C f)=Nat.card (SourceOperators σ B f)*
      (Nat.card (EmbeddingOrbit σ B C)*
        Nat.card {D : SelfAdjointOperators σ C // IsCoprime f D.val.charpoly}) := by
  letI : Finite (Module.End K V) := Finite.of_injective
    (fun A : Module.End K V => (A : V → V)) DFunLike.coe_injective
  letI : Fintype (SourceOperators σ B f) := Fintype.ofFinite _
  rw [Incidences,Nat.card_sigma]
  simp_rw [conditioned_marked_card σ B C hB _ (IsCoprime f)]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

/-- Exact actual incidence count after forgetting all primary coordinates. -/
theorem incidences_card_unmarked [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft) (f : K[X]) :
    Nat.card (Incidences σ B C f)=
      Nat.card (JointOperators σ B C f)*Nat.card (Isometries σ B) := by
  letI : Finite (Module.End K (V × W)) := Finite.of_injective
    (fun T : Module.End K (V × W) => (T : V × W → V × W)) DFunLike.coe_injective
  letI : Fintype (JointOperators σ B C f) := Fintype.ofFinite _
  rw [Nat.card_congr (incidenceEquiv σ B C f),Nat.card_sigma]
  have h (T : JointOperators σ B C f) :
      Nat.card (SpectralMarkings σ B C f T.val)=Nat.card (Isometries σ B) :=
    spectral_markings_card σ B C hB f T.val T.property.1 (Classical.choice T.property.2)
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

/-- The exact joint-primary count keeps the actual complement form, including alternating complements. -/
theorem joint_operator_card_identity [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.Nondegenerate) (f : K[X]) :
    Nat.card (JointOperators σ B C f)*Nat.card (Isometries σ B)*Nat.card (Isometries σ C)=
      Nat.card (SourceOperators σ B f)*Nat.card (Isometries σ (sumForm σ B C))*
        Nat.card {D : SelfAdjointOperators σ C // IsCoprime f D.val.charpoly} := by
  rw [← incidences_card_unmarked σ B C hB.1 f,incidences_card σ B C hB.1 f]
  calc
    _ = Nat.card (SourceOperators σ B f)*
        (Nat.card (EmbeddingOrbit σ B C)*Nat.card (Isometries σ C))*
        Nat.card {D : SelfAdjointOperators σ C // IsCoprime f D.val.charpoly} := by ring
    _ = _ := by rw [embeddingOrbit_mul_complement_card σ B C hB.2]
end
end Mathproof.Problem18SpectralJointCount20260930
end

-- Module 511/1686: Mathproof.Meta.Problem18HermitianJointCount20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianJointCount20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Polynomial
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18UnitaryPolynomialCountIdentity20261001
variable {K V W : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

noncomputable def sourceOperatorsEquiv (B : V →ₗ⋆[K] V →ₗ[K] K) (f : K[X]) :
    SourceOperators (starRingAut : K ≃+* K) B f ≃
      {S : Module.End K V // S.charpoly=f ∧ ∀ x y,B (S x) y=B x (S y)} where
  toFun S := ⟨S.val.val,S.property,S.val.property⟩
  invFun S := ⟨⟨S.val,S.property.2⟩,S.property.1⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Actual Hermitian joint-primary count with the exact fixed/paired local weights.
The residual complement is unconditioned except for the displayed coprimality event. -/
theorem joint_operator_card
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (hne : (starRingAut : K ≃+* K)≠1)
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hs : Squarefree f)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hd : Module.finrank K V=f.natDegree) :
    Nat.card (JointOperators (starRingAut : K ≃+* K) B C
      (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K))) *
      (∏ j : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f,
        if Odd j.val.natDegree then Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree+1
         else Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree-1) *
      Nat.card (Isometries (starRingAut : K ≃+* K) C) =
    Nat.card (Isometries (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)) *
      Nat.card {D : SelfAdjointOperators (starRingAut : K ≃+* K) C //
        IsCoprime (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) D.val.charpoly} := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  letI : Finite (V ≃ₗ[K] V) := Finite.of_injective
    (fun e : V ≃ₗ[K] V => (e : V→V)) DFunLike.coe_injective
  letI : Nonempty (Isometries (starRingAut : K ≃+* K) B) :=
    ⟨⟨LinearEquiv.refl K V,fun _ _ => rfl⟩⟩
  have hp : 0<Nat.card (Isometries (starRingAut : K ≃+* K) B) := Nat.card_pos
  have hc := polynomial_operator_card hcard hstar hne f hm hs B hB hnB.1 hd
  rw [←Nat.card_congr (sourceOperatorsEquiv B _)] at hc
  change Nat.card (SourceOperators (starRingAut : K ≃+* K) B
      (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K))) *
      (∏ j : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f,
        if Odd j.val.natDegree then Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree+1
         else Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree-1) =
      Nat.card (Isometries (starRingAut : K ≃+* K) B) at hc
  have he := joint_operator_card_identity (starRingAut : K ≃+* K) B C hnB
    (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K))
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    _ = (Nat.card (JointOperators (starRingAut : K ≃+* K) B C
      (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)))*
      Nat.card (Isometries (starRingAut : K ≃+* K) B)*
      Nat.card (Isometries (starRingAut : K ≃+* K) C))*
      (∏ j : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f,
        if Odd j.val.natDegree then Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree+1
         else Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree-1) := by ring
    _ = _ := by rw [he,←hc]; ring
end
end Mathproof.Problem18HermitianJointCount20261001
end

-- Module 512/1686: Mathproof.Meta.Problem18PrimaryKernelCharpoly20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18PrimaryKernelCharpoly20260930
noncomputable section
open Polynomial
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Meta.Problem18SpectralDecomposition20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An actual annihilator excludes every coprime factor from the characteristic polynomial. -/
theorem annihilator_coprime_charpoly (S : Module.End K V) (f g : K[X])
    (hz : Polynomial.aeval S f=0) (hc : IsCoprime f g) : IsCoprime S.charpoly g := by
  apply isCoprime_of_irreducible_dvd (fun h => S.charpoly_monic.ne_zero h.1)
  intro h hi hdχ hdg
  have hfh : IsCoprime f h := hc.of_isCoprime_of_dvd_right hdg
  have hj := Polynomial.disjoint_ker_aeval_of_isCoprime S hfh
  rw [hz,LinearMap.ker_zero] at hj
  exact primary_kernel_ne_bot S h hi hdχ (top_disjoint.mp hj)

/-- Round53 selected route: actual kernel splitting, annihilator exclusion, then monic divisibility.
The ambient characteristic polynomial may have arbitrary repeated factors in the complement. -/
theorem coprime_primary_charpoly (S : Module.End K V) (f g : K[X])
    (hf : f.Monic) (hg : g.Monic) (hcop : IsCoprime f g) (hχ : S.charpoly=f*g) :
    (S.restrict (primary_kernel_invariant S f)).charpoly=f := by
  let R := S.restrict (primary_kernel_invariant S f)
  let T := S.restrict (primary_kernel_invariant S g)
  have hc := isCompl_primarySpaces_of_charpoly_eq_mul hcop hχ
  have hprod : S.charpoly=R.charpoly*T.charpoly :=
    charpoly_eq_restrict_mul S _ _ hc (primary_kernel_invariant S f) (primary_kernel_invariant S g)
  have hr : IsCoprime R.charpoly g := annihilator_coprime_charpoly R f g
    (primary_restriction_annihilated S f) hcop
  have ht : IsCoprime T.charpoly f := annihilator_coprime_charpoly T g f
    (primary_restriction_annihilated S g) hcop.symm
  have hrd : R.charpoly∣f*g := by
    rw [← hχ,hprod]
    exact dvd_mul_right _ _
  have hfd : f∣R.charpoly*T.charpoly := by
    rw [← hprod,hχ]
    exact dvd_mul_right _ _
  exact Polynomial.eq_of_monic_of_associated R.charpoly_monic hf
    (associated_of_dvd_dvd (hr.dvd_of_dvd_mul_right hrd) (ht.symm.dvd_of_dvd_mul_right hfd))

end
end Mathproof.Problem18PrimaryKernelCharpoly20260930
end

-- Module 513/1686: Mathproof.Meta.Problem18HermitianIntrinsicJoint20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18HermitianIntrinsicJoint20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial Matrix
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralForgetCoordinates20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Problem18PrimaryKernelCharpoly20260930
open Mathproof.Meta.Problem18SpectralDecomposition20260930
open Mathproof.Meta.Problem18HermitianSpectral20260930
variable {F K V W : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- Actual self-adjoint operators have fixed-field characteristic coefficients. -/
theorem selfAdjoint_charpoly_fixed
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (S : Module.End K V) (hS : ∀ x y,B (S x) y=B x (S y)) :
    S.charpoly.map (starRingAut : K ≃+* K).toRingHom=S.charpoly := by
  classical
  let n := Module.finrank K V
  let I := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) n
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar B I hB (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_symm n)
    hnB (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_separating n)
    (by simp [n])
  let R := e.conj S
  let M := R.toMatrix'
  have hR (x y : Fin n→K) : I (R x) y=I x (R y) := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    change I (e (S (e.symm (e x)))) (e y)=I (e x) (e (S (e.symm (e y))))
    rw [e.symm_apply_apply,e.symm_apply_apply,he,he]
    exact hS x y
  have hMx (x : Fin n→K) : M*ᵥx=R x := by
    change Matrix.toLin' R.toMatrix' x=R x
    rw [Matrix.toLin'_toMatrix']
  have hM : M.IsHermitian := by
    ext i j
    have h := hR (Pi.single i 1) (Pi.single j 1)
    rw [←hMx,←hMx] at h
    simpa [I,Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_apply] using h
  have hχ : M.charpoly=S.charpoly := by
    rw [←Matrix.charpoly_toLin']
    change (Matrix.toLin' R.toMatrix').charpoly=S.charpoly
    rw [Matrix.toLin'_toMatrix',LinearEquiv.charpoly_conj]
  have hf := Mathproof.Problem18HermitianSquarefreeIsometry20260930.hermitian_charpoly_fixed M hM
  simpa only [hχ] using hf

private theorem sum_symmetric_m0512
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hC : C.IsSymm) :
    (sumForm (starRingAut : K ≃+* K) B C).IsSymm := by
  constructor
  intro x y
  change star (B x.1 y.1+C x.2 y.2)=B y.1 x.1+C y.2 x.2
  rw [star_add]
  exact congrArg₂ (·+·) (hB.eq x.1 y.1) (hC.eq x.2 y.2)

private theorem sum_nondegenerate_m0512
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hnB : B.Nondegenerate) (hnC : C.Nondegenerate) :
    (sumForm (starRingAut : K ≃+* K) B C).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply hnB.1
      intro y
      have hh := hx (y,0)
      change B x.1 y+C x.2 0=0 at hh
      simpa using hh
    · apply hnC.1
      intro y
      have hh := hx (0,y)
      change B x.1 0+C x.2 y=0 at hh
      simpa using hh
  · intro x hx
    apply Prod.ext
    · apply hnB.2
      intro y
      have hh := hx (y,0)
      change B y x.1+C 0 x.2=0 at hh
      simpa using hh
    · apply hnC.2
      intro y
      have hh := hx (0,y)
      change B 0 x.1+C y x.2=0 at hh
      simpa using hh

theorem intrinsic_marking_of_charpoly
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (f g : K[X]) (hf : f.Monic) (hg : g.Monic) (hc : IsCoprime f g)
    (hff : f.map (starRingAut : K ≃+* K).toRingHom=f)
    (hgf : g.map (starRingAut : K ≃+* K).toRingHom=g)
    (hd : Module.finrank K V=f.natDegree)
    (T : SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C))
    (hχ : T.val.charpoly=f*g) :
    Nonempty (SpectralMarkings (starRingAut : K ≃+* K) B C f T) := by
  classical
  let σ : K ≃+* K := starRingAut
  let A := sumForm σ B C
  have hsA : A.IsSymm := sum_symmetric_m0512 B C hB hC
  have hnA : A.Nondegenerate := sum_nondegenerate_m0512 B C hnB hnC
  let U := LinearMap.ker (aeval T.val f)
  let Z := LinearMap.ker (aeval T.val g)
  have hcomp : IsCompl U Z := isCompl_primarySpaces_of_charpoly_eq_mul hc hχ
  have hnd : (A.domRestrict₁₂ U U).Nondegenerate ∧ (A.domRestrict₁₂ Z Z).Nondegenerate := by
    have h := coprime_primarySpaces_nondegenerate hsA hnA T.property hff hgf hc 1 1
      (by simpa only [pow_one,Mathproof.Meta.Problem18SpectralBlocks20260930.primarySpace,
        Mathproof.Meta.Problem18SpectralBlocks20260930.polyEval] using hcomp.sup_eq_top)
    change (A.domRestrict₁₂ (LinearMap.ker (aeval T.val (f^1)))
      (LinearMap.ker (aeval T.val (f^1)))).Nondegenerate ∧
      (A.domRestrict₁₂ (LinearMap.ker (aeval T.val (g^1)))
      (LinearMap.ker (aeval T.val (g^1)))).Nondegenerate at h
    rw [pow_one,pow_one] at h
    exact h
  let R := T.val.restrict (primary_kernel_invariant T.val f)
  let D := T.val.restrict (primary_kernel_invariant T.val g)
  have hR : R.charpoly=f := coprime_primary_charpoly T.val f g hf hg hc hχ
  have hD : D.charpoly=g := coprime_primary_charpoly T.val g f hg hf hc.symm
    (hχ.trans (mul_comm f g))
  have hdU : Module.finrank K V=Module.finrank K U := by
    rw [hd,←hR,LinearMap.charpoly_natDegree]
  have hdZ : Module.finrank K W=Module.finrank K Z := by
    have hh := (Submodule.prodEquivOfIsCompl U Z hcomp).finrank_eq
    rw [Module.finrank_prod,Module.finrank_prod,←hdU] at hh
    omega
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar B (A.domRestrict₁₂ U U) hB (hsA.domRestrict U) hnB.1 hnd.1.1 hdU
  obtain ⟨k,hk⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar C (A.domRestrict₁₂ Z Z) hC (hsA.domRestrict Z) hnC.1 hnd.2.1 hdZ
  let E := Submodule.prodEquivOfIsCompl U Z hcomp
  have hE (x y : U×Z) : A (E x) (E y)=A x.1.val y.1.val+A x.2.val y.2.val := by
    change A (x.1.val+x.2.val) (y.1.val+y.2.val)=_
    have hfg : A x.1.val y.2.val=0 := coprime_kernels_pairing_eq_zero T.property hff hgf hc
      x.1.property y.2.property
    have hgf' : A x.2.val y.1.val=0 := coprime_kernels_pairing_eq_zero T.property hgf hff hc.symm
      x.2.property y.1.property
    simp only [map_add,LinearMap.add_apply,hfg,hgf',add_zero,zero_add]
  let Q : Isometries σ A := ⟨(e.prodCongr k).trans E,by
    intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hE]
    exact congrArg₂ (·+·) (he x.1 y.1) (hk x.2 y.2)⟩
  let S : SelfAdjointOperators σ B := ⟨e.symm.conj R,by
    intro x y
    rw [←he,←he]
    change A ((e (e.symm (R (e x)))):V×W) (e y) =
      A (e x) ((e (e.symm (R (e y)))):V×W)
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact T.property (e x) (e y)⟩
  let j := restrictionToOrbit σ B C Q
  refine ⟨⟨j,⟨S,?_,?_⟩⟩⟩
  · change (e.symm.conj R).charpoly=f
    rw [LinearEquiv.charpoly_conj,hR]
  · intro x
    have hj (z : V) : j.val z=(e z).val := by
      change E (e z,k 0)=(e z).val
      rw [map_zero]
      change (e z).val+0=(e z).val
      exact add_zero _
    rw [hj,hj]
    change T.val (e x).val=(e (e.symm (R (e x)))).val
    rw [e.apply_symm_apply]
    rfl
/-- Forgetting actual spectral coordinates retains actual polynomial divisibility. -/
theorem marking_charpoly_dvd
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K) (hnB : B.SeparatingLeft)
    (f : K[X])
    (T : SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C))
    (M : SpectralMarkings (starRingAut : K ≃+* K) B C f T) : f ∣ T.val.charpoly := by
  have h := Mathproof.Problem18MarkedSpectralFiber20260930.markedFiber_charpoly
    (starRingAut : K ≃+* K) B C hnB M.2.val M.1 ⟨T,M.2.property.2⟩
  have hd : M.2.val.val.charpoly ∣ T.val.charpoly := ⟨_,h⟩
  simpa only [M.2.property.1] using hd

/-- The actual joint-primary event has no supplied marking-existence condition. -/
theorem intrinsic_marking_iff
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (f : K[X]) (hf : f.Monic) (hff : f.map (starRingAut : K ≃+* K).toRingHom=f)
    (hd : Module.finrank K V=f.natDegree)
    (T : SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C))
    (hc : IsCoprime f (T.val.charpoly/f)) :
    Nonempty (SpectralMarkings (starRingAut : K ≃+* K) B C f T) ↔ f ∣ T.val.charpoly := by
  constructor
  · rintro ⟨M⟩
    exact marking_charpoly_dvd B C hnB.1 f T M
  · intro hdvd
    have hχ : T.val.charpoly=f*(T.val.charpoly/f) := (EuclideanDomain.mul_div_cancel' hf.ne_zero hdvd).symm
    have hg : (T.val.charpoly/f).Monic := hf.of_mul_monic_left (hχ ▸ T.val.charpoly_monic)
    have hfix := selfAdjoint_charpoly_fixed hcard hstar (sumForm (starRingAut : K ≃+* K) B C)
      (sum_symmetric_m0512 B C hB hC) (sum_nondegenerate_m0512 B C hnB hnC).1 T.val T.property
    have hgf : (T.val.charpoly/f).map (starRingAut : K ≃+* K).toRingHom=T.val.charpoly/f := by
      rw [Polynomial.map_div,hfix,hff]
    exact intrinsic_marking_of_charpoly hcard hstar B C hB hnB hC hnC f _ hf hg hc hff hgf hd T hχ

end
end Mathproof.Problem18HermitianIntrinsicJoint20261001
end

-- Module 514/1686: Mathproof.Meta.Problem18HermitianIrreducibleCount20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianIrreducibleCount20261001
noncomputable section
open Classical Polynomial
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18HermitianJointCount20261001
open Mathproof.Problem18UnitaryPolynomialCountIdentity20261001
open Mathproof.Problem18UnitaryPolynomialSplit20260930
open Mathproof.Problem18UnitaryQuotientWeights20261001
variable {K V : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

/-- Exact irreducible fixed-primary count, derived from actual quotient unit counts. -/
theorem fixed_irreducible_card
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hfix : h.map (starRingAut : K ≃+* K).toRingHom=h)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (hd : Module.finrank K V=h.natDegree) :
    Nat.card (SourceOperators (starRingAut : K ≃+* K) B h)*
      (Nat.card (fixedField (starRingAut : K ≃+* K))^h.natDegree+1)=
        Nat.card (Isometries (starRingAut : K ≃+* K) B) := by
  let σ : K ≃+* K := starRingAut
  let F := fixedField σ
  letI : Fintype F := Fintype.ofFinite _
  obtain ⟨f,hf⟩ := fixed_polynomial_descends σ h hfix
  have hfm : f.Monic := monic_map_iff.mp (hf.symm ▸ hm)
  have hfi : Irreducible f := Polynomial.Monic.irreducible_of_irreducible_map (algebraMap F K) f hfm (hf.symm ▸ hi)
  have hdeg : f.natDegree=h.natDegree := by rw [←hf,hfm.natDegree_map]
  have he := polynomial_operator_card_identity hcard hstar f hfm hfi.squarefree B hB hnB
    (hd.trans hdeg.symm)
  rw [hf,irreducible_quotient_units_card h hi,irreducible_quotient_units_card f hfi,hdeg] at he
  rw [←Nat.card_congr (sourceOperatorsEquiv B h)] at he
  change Nat.card (SourceOperators σ B h)*(Nat.card K^h.natDegree-1)=
    (Nat.card F^h.natDegree-1)*Nat.card (Isometries σ B) at he
  have hq : 1<Nat.card F := Finite.one_lt_card
  have hd0 : 0<h.natDegree := hi.natDegree_pos
  have hp : 1<Nat.card F^h.natDegree := one_lt_pow₀ hq hd0.ne'
  have hp0 : 0<Nat.card F^h.natDegree-1 := Nat.sub_pos_of_lt hp
  have hfac : Nat.card K^h.natDegree-1=
      (Nat.card F^h.natDegree-1)*(Nat.card F^h.natDegree+1) := by
    rw [hcard,pow_right_comm,pow_two]
    have hs := Nat.sub_add_cancel (Nat.le_of_lt hp)
    have hs2 := Nat.sub_add_cancel (show 1≤Nat.card F^h.natDegree*Nat.card F^h.natDegree by nlinarith)
    nlinarith
  rw [hfac] at he
  apply Nat.eq_of_mul_eq_mul_left hp0
  nlinarith [he]

/-- Every actual irreducible Hermitian fiber has the required q-to-degree decay;
a nonfixed factor has empty fiber. -/
theorem irreducible_card_mul_le
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hd : Module.finrank K V=h.natDegree) :
    Nat.card (SourceOperators (starRingAut : K ≃+* K) B h)*
      Nat.card (fixedField (starRingAut : K ≃+* K))^h.natDegree ≤
        Nat.card (Isometries (starRingAut : K ≃+* K) B) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  by_cases hfix : h.map (starRingAut : K ≃+* K).toRingHom=h
  · have he := fixed_irreducible_card hcard hstar h hm hi hfix B hB hnB.1 hd
    nlinarith
  · haveI : IsEmpty (SourceOperators (starRingAut : K ≃+* K) B h) := ⟨fun S => by
      apply hfix
      have he := Mathproof.Problem18HermitianIntrinsicJoint20261001.selfAdjoint_charpoly_fixed
        (F:=F) hcard hstar B hB hnB.1 S.val.val S.val.property
      simpa only [S.property] using he⟩
    rw [Nat.card_of_isEmpty]
    simp
end
end Mathproof.Problem18HermitianIrreducibleCount20261001
end

-- Module 515/1686: Mathproof.Meta.Problem18SpectralOccurrenceCount20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralOccurrenceCount20261001
noncomputable section
open Classical Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
open Mathproof.Problem18SpectralForgetCoordinates20260930
open Mathproof.Problem18IsometricEmbeddingRange20260930
open Mathproof.Problem18SpectralJointCount20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false
local instance [Finite V] : Finite (Module.End K V) := Finite.of_injective
  (fun A : Module.End K V => (A : V → V)) DFunLike.coe_injective
local instance [Finite V] [Finite W] : Finite (V →ₗ[K] V × W) := Finite.of_injective
  (fun j : V →ₗ[K] V × W => (j : V → V × W)) DFunLike.coe_injective

/-- A nonempty marking fiber contains a whole actual source isometry torsor,
even when the residual characteristic polynomial repeats the selected factor. -/
theorem markings_card_lower [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft) (f : K[X])
    (T : SelfAdjointOperators σ (sumForm σ B C)) (M : SpectralMarkings σ B C f T) :
    Nat.card (Isometries σ B) ≤ Nat.card (SpectralMarkings σ B C f T) := by
  let X := {j : EmbeddingOrbit σ B C // LinearMap.range j.val=LinearMap.range M.1.val}
  let F : X → SpectralMarkings σ B C f T := fun j =>
    ⟨j.val,⟨Classical.choose (same_range_marking_exists σ B C hB f T M j.val j.property),
      Classical.choose_spec (same_range_marking_exists σ B C hB f T M j.val j.property)⟩⟩
  have hi : Function.Injective F := by
    intro j k he
    apply Subtype.ext
    exact congrArg Sigma.fst he
  have hc := Nat.card_le_card_of_injective F hi
  change Nat.card {j : EmbeddingOrbit σ B C // LinearMap.range j.val=LinearMap.range M.1.val} ≤ _ at hc
  rw [same_range_embeddingOrbit_card σ B C hB M.1] at hc
  exact hc

abbrev OccurrenceOperators (B : Form σ V) (C : Form σ W) (f : K[X]) :=
  {T : SelfAdjointOperators σ (sumForm σ B C) // Nonempty (SpectralMarkings σ B C f T)}
abbrev AllIncidences (B : Form σ V) (C : Form σ W) (f : K[X]) :=
  (A : SourceOperators σ B f) × MarkedOperators σ B C A.val

noncomputable def allIncidenceEquiv (B : Form σ V) (C : Form σ W) (f : K[X]) :
    AllIncidences σ B C f ≃
      ((T : OccurrenceOperators σ B C f) × SpectralMarkings σ B C f T.val) where
  toFun N :=
    let M : SpectralMarkings σ B C f N.2.2.val :=
      ⟨N.2.1,⟨N.1.val,N.1.property,N.2.2.property⟩⟩
    ⟨⟨N.2.2.val,⟨M⟩⟩,M⟩
  invFun N := ⟨⟨N.2.2.val,N.2.2.property.1⟩,N.2.1,⟨N.1.val,N.2.2.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual regular-primary occurrence upper bound without residual coprimality. -/
theorem occurrence_card_mul_le [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.Nondegenerate) (f : K[X]) :
    Nat.card (OccurrenceOperators σ B C f)*Nat.card (Isometries σ B)*Nat.card (Isometries σ C) ≤
      Nat.card (SourceOperators σ B f)*Nat.card (Isometries σ (sumForm σ B C))*
        Nat.card (SelfAdjointOperators σ C) := by
  letI : Fintype (OccurrenceOperators σ B C f) := Fintype.ofFinite _
  letI : Fintype (SourceOperators σ B f) := Fintype.ofFinite _
  have hl : Nat.card (OccurrenceOperators σ B C f)*Nat.card (Isometries σ B) ≤
      Nat.card (AllIncidences σ B C f) := by
    rw [Nat.card_congr (allIncidenceEquiv σ B C f),Nat.card_sigma]
    calc
      _ = ∑ _T : OccurrenceOperators σ B C f,Nat.card (Isometries σ B) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
      _ ≤ _ := Finset.sum_le_sum (fun T _ =>
        markings_card_lower σ B C hB.1 f T.val (Classical.choice T.property))
  have he : Nat.card (AllIncidences σ B C f)*Nat.card (Isometries σ C)=
      Nat.card (SourceOperators σ B f)*Nat.card (Isometries σ (sumForm σ B C))*
        Nat.card (SelfAdjointOperators σ C) := by
    rw [AllIncidences,Nat.card_sigma,Finset.sum_mul]
    simp_rw [marked_card_mul_complement_isometries σ B C hB]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
    ring
  exact (Nat.mul_le_mul_right (Nat.card (Isometries σ C)) hl).trans_eq he
end
end Mathproof.Problem18SpectralOccurrenceCount20261001
end

-- Module 516/1686: Mathproof.Meta.Problem18HermitianOccurrenceScale20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianOccurrenceScale20261001
noncomputable section
open Classical Module Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18HermitianSampleNormalization20261001
open Mathproof.Problem18InvolutionNorm20260930
variable {F K V W : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

/-- The actual group-order/sample ratio is uniformly bounded when the residual space is nonzero. -/
theorem order_sample_ratio_le
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (A : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hA : A.IsSymm) (hnA : A.SeparatingLeft) (hC : C.IsSymm) (hnC : C.SeparatingLeft)
    (hd : Module.finrank K W≤Module.finrank K V) (hc : 1≤Module.finrank K W) :
    (Nat.card (Isometries (starRingAut : K ≃+* K) A) : ℝ)*
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) C) ≤
    3*Nat.card (Isometries (starRingAut : K ≃+* K) C)*
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) A) := by
  rw [isometry_card hcard hstar A hA hnA,isometry_card hcard hstar C hC hnC,
    sample_card hcard hstar A hA hnA,sample_card hcard hstar C hC hnC]
  push_cast
  let n := Module.finrank K W
  let m := Module.finrank K V-n
  have hdim : n+m=Module.finrank K V := Nat.add_sub_of_le hd
  have hq : (1:ℝ)≤Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α:=F)))
  have hg : (0:ℝ)<Nat.card (Matrix.unitaryGroup (Fin n) K) := by exact_mod_cast (Nat.card_pos (α:=Matrix.unitaryGroup (Fin n) K))
  have hp : (0:ℝ)<(Nat.card F : ℝ)^((n+m)^2-n^2) := pow_pos (lt_of_lt_of_le zero_lt_one hq) _
  have ht := Mathproof.Problem18ClassicalOrderRatios20260930.unitary_order_ratio_error hcard hstar n m hc
  have hi : ((Nat.card F : ℝ)^n)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq)
  have hu : (Nat.card (Matrix.unitaryGroup (Fin (n+m)) K) : ℝ) ≤
      3*((Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ)*(Nat.card F : ℝ)^((n+m)^2-n^2)) := by
    apply (div_le_iff₀ (mul_pos hg hp)).mp
    have hh := (abs_le.mp ht).2
    linarith
  have he : (Nat.card F : ℝ)^((n+m)^2-n^2)*(Nat.card F : ℝ)^(n^2)=
      (Nat.card F : ℝ)^((n+m)^2) := by
    rw [←pow_add,Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 2)]
  have hh := mul_le_mul_of_nonneg_right hu (show (0:ℝ)≤(Nat.card F : ℝ)^(n^2) by positivity)
  rw [mul_assoc (3:ℝ),mul_assoc,he,hdim] at hh
  simpa only [n,mul_assoc] using hh

/-- Actual regular-primary occurrence is at most three times the reciprocal q-degree scale. -/
theorem regular_occurrence_bound
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (hsA : (sumForm (starRingAut : K ≃+* K) B C).IsSymm)
    (hnA : (sumForm (starRingAut : K ≃+* K) B C).Nondegenerate)
    (hc : 1≤Module.finrank K W) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : Module.finrank K V=h.natDegree) :
    (Nat.card (Mathproof.Problem18SpectralOccurrenceCount20261001.OccurrenceOperators
      (starRingAut : K ≃+* K) B C h) : ℝ)*
      (Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^h.natDegree ≤
        3*Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)) := by
  let F₀ := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F₀ := Fintype.ofFinite _
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun (Module.finBasis K W).equivFun.injective
  letI : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun e : V ≃ₗ[K] V => (e : V→V)) DFunLike.coe_injective
  letI : Finite (W ≃ₗ[K] W) := Finite.of_injective (fun e : W ≃ₗ[K] W => (e : W→W)) DFunLike.coe_injective
  letI : Nonempty (Isometries (starRingAut : K ≃+* K) B) := ⟨⟨LinearEquiv.refl K V,fun _ _=>rfl⟩⟩
  letI : Nonempty (Isometries (starRingAut : K ≃+* K) C) := ⟨⟨LinearEquiv.refl K W,fun _ _=>rfl⟩⟩
  let gb : ℝ := Nat.card (Isometries (starRingAut : K ≃+* K) B)
  let gc : ℝ := Nat.card (Isometries (starRingAut : K ≃+* K) C)
  have hgb : 0<gb := by
    dsimp only [gb]
    exact_mod_cast (Nat.card_pos (α:=Isometries (starRingAut : K ≃+* K) B))
  have hgc : 0<gc := by
    dsimp only [gc]
    exact_mod_cast (Nat.card_pos (α:=Isometries (starRingAut : K ≃+* K) C))
  have hi' := Mathproof.Problem18SpectralOccurrenceCount20261001.occurrence_card_mul_le
    (starRingAut : K ≃+* K) B C hnB h
  have hs' := Mathproof.Problem18HermitianIrreducibleCount20261001.irreducible_card_mul_le
    hcard hstar h hm hi B hB hnB hd
  have hiR : (Nat.card (Mathproof.Problem18SpectralOccurrenceCount20261001.OccurrenceOperators
      (starRingAut : K ≃+* K) B C h) : ℝ)*gb*gc ≤
    (Nat.card (Mathproof.Problem18SpectralJointCount20260930.SourceOperators (starRingAut : K ≃+* K) B h) : ℝ)*
      Nat.card (Isometries (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C))*
        Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) C) := by
    dsimp only [gb,gc]
    exact_mod_cast hi'
  have hsR : (Nat.card (Mathproof.Problem18SpectralJointCount20260930.SourceOperators (starRingAut : K ≃+* K) B h) : ℝ)*
      (Nat.card F₀ : ℝ)^h.natDegree≤gb := by
    dsimp only [gb,F₀]
    exact_mod_cast hs'
  have hratio := order_sample_ratio_le (F:=F₀) hcard hstar (sumForm (starRingAut : K ≃+* K) B C) C
    hsA hnA.1 hC hnC.1 (by rw [Module.finrank_prod]; omega) hc
  have hmul := mul_le_mul_of_nonneg_right hiR (show (0:ℝ)≤(Nat.card F₀ : ℝ)^h.natDegree by positivity)
  have hsource := mul_le_mul_of_nonneg_right hsR
    (show (0:ℝ)≤(Nat.card (Isometries (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)):ℝ)*
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) C) by positivity)
  have hscale := mul_le_mul_of_nonneg_left hratio (le_of_lt hgb)
  apply le_of_mul_le_mul_left (a:=gb*gc) _ (mul_pos hgb hgc)
  nlinarith [hmul,hsource,hscale]

end
end Mathproof.Problem18HermitianOccurrenceScale20261001
end

-- Module 517/1686: Mathproof.Meta.Problem18AnchorOperatorForm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Self-adjoint operators as bilinear forms -/
namespace Mathproof.Problem18AnchorOperatorForm20260930

open Module LinearMap Submodule
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Nondegeneracy identifies all endomorphisms with all bilinear forms by
sending `T` to `(x,y) ↦ B(Tx,y)`. -/
noncomputable def operatorFormEquiv
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) :
    Module.End K V ≃ₗ[K] LinearMap.BilinForm K V where
  toFun T := (B.toDual hB).toLinearMap.comp T
  invFun C := (B.toDual hB).symm.toLinearMap.comp C
  left_inv T := by
    ext x y
    simp
  right_inv C := by
    ext x y
    simp
  map_add' T S := by
    ext x y
    simp
  map_smul' a T := by
    ext x y
    simp

@[simp] theorem operatorFormEquiv_apply
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (T : Module.End K V) (x y : V) :
    operatorFormEquiv B hB T x y = B (T x) y := rfl

end Mathproof.Problem18AnchorOperatorForm20260930
end

-- Module 518/1686: Mathproof.Meta.Problem18AnchorForcedCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Independent coordinate sets forced by subspace preservation -/
namespace Mathproof.Problem18AnchorForcedCoordinates20260930

/-- Independent alternating coordinates forced by vanishing on
`(R+A) × (R+C)`, with block dimensions `t,a,c`. -/
abbrev AlternatingForcedIndex (t a c : ℕ) :=
  {p : Fin t × Fin t // p.1 < p.2} ⊕
    ((Fin t × Fin a) ⊕ (Fin (t + a) × Fin c))

/-- Place the forced alternating coordinates into the strict upper triangle
of the full `(R,A,C)` block. -/
def alternatingForcedPair (t a c : ℕ) :
    AlternatingForcedIndex t a c →
      {p : Fin (t + a + c) × Fin (t + a + c) // p.1 < p.2}
  | Sum.inl p =>
      ⟨(⟨p.1.1.val, by omega⟩, ⟨p.1.2.val, by omega⟩), by
        exact_mod_cast p.2⟩
  | Sum.inr (Sum.inl p) =>
      ⟨(⟨p.1.val, by omega⟩, ⟨t + p.2.val, by omega⟩), by
        simp only [Fin.mk_lt_mk]
        omega⟩
  | Sum.inr (Sum.inr p) =>
      ⟨(⟨p.1.val, by omega⟩, ⟨t + a + p.2.val, by omega⟩), by
        simp only [Fin.mk_lt_mk]
        omega⟩

theorem alternatingForcedPair_injective (t a c : ℕ) :
    Function.Injective (alternatingForcedPair t a c) := by
  intro x y h
  rcases x with x | x
  · rcases y with y | y
    · have h1 : x.1.1 = y.1.1 := Fin.ext (congrArg (fun p => p.1.1.val) h)
      have h2 : x.1.2 = y.1.2 := Fin.ext (congrArg (fun p => p.1.2.val) h)
      have hxy : x = y := Subtype.ext (Prod.ext h1 h2)
      subst y
      rfl
    · rcases y with y | y
      · have hv := congrArg (fun p => p.1.2.val) h
        simp only [alternatingForcedPair] at hv
        omega
      · have hv := congrArg (fun p => p.1.2.val) h
        simp only [alternatingForcedPair] at hv
        omega
  · rcases x with x | x
    · rcases y with y | y
      · have hv := congrArg (fun p => p.1.2.val) h
        simp only [alternatingForcedPair] at hv
        omega
      · rcases y with y | y
        · have h1 : x.1 = y.1 := Fin.ext (congrArg (fun p => p.1.1.val) h)
          have hv := congrArg (fun p => p.1.2.val) h
          simp only [alternatingForcedPair] at hv
          have h2 : x.2 = y.2 := Fin.ext (by omega)
          have hxy : x = y := Prod.ext h1 h2
          subst y
          rfl
        · have hv := congrArg (fun p => p.1.2.val) h
          simp only [alternatingForcedPair] at hv
          omega
    · rcases y with y | y
      · have hv := congrArg (fun p => p.1.2.val) h
        simp only [alternatingForcedPair] at hv
        omega
      · rcases y with y | y
        · have hv := congrArg (fun p => p.1.2.val) h
          simp only [alternatingForcedPair] at hv
          omega
        · have h1 : x.1 = y.1 := Fin.ext (congrArg (fun p => p.1.1.val) h)
          have hv := congrArg (fun p => p.1.2.val) h
          simp only [alternatingForcedPair] at hv
          have h2 : x.2 = y.2 := Fin.ext (by omega)
          have hxy : x = y := Prod.ext h1 h2
          subst y
          rfl

/-- The concrete finite set of forced strict-upper coordinates. -/
def alternatingForcedSet (t a c : ℕ) :
    Finset {p : Fin (t + a + c) × Fin (t + a + c) // p.1 < p.2} :=
  Finset.univ.map ⟨alternatingForcedPair t a c,
    alternatingForcedPair_injective t a c⟩

theorem alternatingForcedSet_card (t a c : ℕ) :
    (alternatingForcedSet t a c).card =
      t.choose 2 + t * a + (t + a) * c := by
  classical
  rw [alternatingForcedSet, Finset.card_map, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Mathproof.Problem18AlternatingCounts20260930.card_strictPairs]
  omega

end Mathproof.Problem18AnchorForcedCoordinates20260930
end

-- Module 519/1686: Mathproof.Meta.Problem18SelfAdjointPreservationCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18SelfAdjointPreservationCount20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AnchorForcedCoordinates20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n t a c : ℕ}
variable (τ : K ≃+* K)

/-- Actual preservation forces independently selectable off-diagonal form entries.
The coordinate hypotheses describe an injective family, not a counting oracle. -/
theorem preservation_card_mul_le (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (E : (Fin (t+a+c) → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (hw : ∀i : Fin (t+a+c), i.val<t+a → E (Pi.single i 1)∈W)
    (hz : ∀j : Fin (t+a+c), j.val<t ∨ t+a≤j.val →
      ∀w∈W,B w (E (Pi.single j 1))=0) :
    Nat.card {T : selfAdjointSpace τ B // Preserves W T.val} *
      Fintype.card K^(t.choose 2+t*a+(t+a)*c) ≤ Nat.card (selfAdjointSpace τ B) := by
  classical
  let Z := alternatingForcedSet t a c
  have hc := zero_coordinates_card_mul τ eps hτ heps B hB hsym E hE Z
  have hforced (T : selfAdjointSpace τ B) (hT : Preserves W T.val)
      (p : Upper (t+a+c)) (hp : p∈Z) :
      B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    change B (T.val (E (Pi.single (alternatingForcedPair t a c u).val.1 1)))
      (E (Pi.single (alternatingForcedPair t a c u).val.2 1))=0
    rcases u with u | u
    · apply hz _ (Or.inl (by simp only [alternatingForcedPair]; exact u.val.2.isLt))
      exact hT _ (hw _ (by simp only [alternatingForcedPair]; have := u.val.1.isLt; omega))
    · rcases u with u | u
      · rw [T.property,hsym]
        have hh := hz (alternatingForcedPair t a c (Sum.inr (Sum.inl u))).val.1
          (Or.inl (by simp only [alternatingForcedPair]; exact u.1.isLt))
          (T.val (E (Pi.single (alternatingForcedPair t a c (Sum.inr (Sum.inl u))).val.2 1)))
          (hT _ (hw _ (by simp only [alternatingForcedPair]; have := u.2.isLt; omega)))
        rw [hh,map_zero,mul_zero]
      · apply hz _ (Or.inr (by simp only [alternatingForcedPair]; omega))
        exact hT _ (hw _ (by simp only [alternatingForcedPair]; exact u.1.isLt))
  have hcard : Nat.card {T : selfAdjointSpace τ B // Preserves W T.val} ≤
      Nat.card {T : selfAdjointSpace τ B // ∀p∈Z,
        B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0} :=
    Nat.card_le_card_of_injective (fun T => ⟨T.val,hforced T.val T.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg
        (fun z : {T : selfAdjointSpace τ B // ∀p∈Z,
          B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0} => z.val) h))
  have hh := Nat.mul_le_mul_right (Fintype.card K^Z.card) hcard
  rw [hc] at hh
  simpa only [Z,alternatingForcedSet_card] using hh

end Mathproof.Problem18SelfAdjointPreservationCount20260930
end

-- Module 520/1686: Mathproof.Meta.Problem18AnchorCrossEvent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Exact cross-zero event count for the low-rank anchor -/
namespace Mathproof.Problem18AnchorCrossEvent20260930

open scoped BigOperators Matrix
open Matrix

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def CrossZeroPairs (k r z : ℕ) : Type _ :=
  {P : Matrix (Fin k) (Fin r) K × Matrix (Fin z) (Fin r) K //
    ∀ i, P.1.mulVec (P.2 i) = 0}

private def crossZeroPairsEquivSigma (k r z : ℕ) :
    CrossZeroPairs (K := K) k r z ≃
      Σ A : Matrix (Fin k) (Fin r) K,
        {N : Matrix (Fin z) (Fin r) K // ∀ i, A.mulVec (N i) = 0} where
  toFun P := ⟨P.1.1, ⟨P.1.2, P.2⟩⟩
  invFun P := ⟨(P.1, P.2.1), P.2.2⟩
  left_inv P := rfl
  right_inv P := rfl

/-- The cross-zero event has exactly the rank-stratified mass used by the
anchor estimate. -/
theorem crossZero_probability_eq_rank_sum (k r z : ℕ) :
    (Nat.card (CrossZeroPairs (K := K) k r z) : ℝ) /
        Fintype.card (Matrix (Fin k) (Fin r) K × Matrix (Fin z) (Fin r) K) =
      ∑ s : Fin (min k r + 1),
        (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s.val} : ℝ) /
            Fintype.card (Matrix (Fin k) (Fin r) K) *
          ((Fintype.card K : ℝ) ^ (s.val * z))⁻¹ := by
  classical
  let q : ℝ := Fintype.card K
  let f : Matrix (Fin k) (Fin r) K → Fin (min k r + 1) := fun A =>
    ⟨A.rank, Nat.lt_succ_of_le (le_min
      (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using A.rank_le_card_width))⟩
  have hc (s : Fin (min k r + 1)) :
      Nat.card {A : Matrix (Fin k) (Fin r) K // f A = s} =
        Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s.val} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun A => Fin.ext_iff)
  have hzero (A : Matrix (Fin k) (Fin r) K) :
      Fintype.card {N : Matrix (Fin z) (Fin r) K //
          ∀ i, A.mulVec (N i) = 0} =
        Fintype.card K ^ ((r - A.rank) * z) := by
    exact Mathproof.Problem18CrossConstraint20260929.zeroRows_card
      r k z A.rank A.mulVecLin (by rfl)
  have hcross :
      (Nat.card (CrossZeroPairs (K := K) k r z) : ℝ) =
        ∑ A : Matrix (Fin k) (Fin r) K, q ^ ((r - A.rank) * z) := by
    have he := Nat.card_congr (crossZeroPairsEquivSigma (K := K) k r z)
    rw [Nat.card_sigma] at he
    rw [he, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [Nat.card_eq_fintype_card]
    change (Fintype.card {N : Matrix (Fin z) (Fin r) K //
      ∀ i, A.mulVec (N i) = 0} : ℝ) =
        (Fintype.card K : ℝ) ^ ((r - A.rank) * z)
    exact_mod_cast hzero A
  have hfiber := Fintype.sum_fiberwise' f
    (fun s => q ^ ((r - s.val) * z))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hc] at hfiber
  have hgroup :
      (∑ A : Matrix (Fin k) (Fin r) K, q ^ ((r - A.rank) * z)) =
        ∑ s : Fin (min k r + 1),
          (Nat.card {A : Matrix (Fin k) (Fin r) K // A.rank = s.val} : ℝ) *
            q ^ ((r - s.val) * z) := by
    change (∑ A, q ^ ((r - (f A).val) * z)) = _
    exact hfiber.symm
  rw [hcross, hgroup]
  have hkcard : (Fintype.card (Matrix (Fin k) (Fin r) K) : ℝ) =
      q ^ (k * r) := by
    dsimp only [q]
    norm_cast
    change Fintype.card (Fin k → Fin r → K) = _
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm r k]
  have hzcard : (Fintype.card (Matrix (Fin z) (Fin r) K) : ℝ) =
      q ^ (z * r) := by
    dsimp only [q]
    norm_cast
    change Fintype.card (Fin z → Fin r → K) = _
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm r z]
  rw [Fintype.card_prod, Nat.cast_mul, hkcard, hzcard, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.val ≤ r := (Nat.le_of_lt_succ s.isLt).trans (min_le_right _ _)
  have hexp : (r - s.val) * z + s.val * z = z * r := by
    rw [← add_mul, Nat.sub_add_cancel hs, Nat.mul_comm]
  have hq : 0 < q := by positivity
  field_simp [ne_of_gt hq]
  change _ * q ^ ((r - s.val) * z) * q ^ (s.val * z) =
    _ * q ^ (z * r)
  calc
    _ = _ * (q ^ ((r - s.val) * z) * q ^ (s.val * z)) := by ring
    _ = _ * q ^ (((r - s.val) * z) + s.val * z) := by rw [pow_add]
    _ = _ := by rw [hexp]

/-- The checked rank-stratum estimate therefore bounds the full cross-zero
event in the large-complement branch. -/
theorem crossZero_probability_largeComplement
    (k r z n : ℕ) (hkn : 2 * k ≤ n) (hrn : 2 * r ≤ n)
    (hzn : n ≤ 4 * z) :
    (Nat.card (CrossZeroPairs (K := K) k r z) : ℝ) /
        Fintype.card (Matrix (Fin k) (Fin r) K × Matrix (Fin z) (Fin r) K) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * r) / 8))⁻¹ := by
  rw [crossZero_probability_eq_rank_sum]
  exact Mathproof.Problem18AnchorRankStrata20260930.cross_rank_sum_largeComplement
    k r z n hkn hrn hzn

end Mathproof.Problem18AnchorCrossEvent20260930
end

-- Module 521/1686: Mathproof.Meta.Problem18AnchorAdaptedSubspace20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Form-adapted subspace decomposition for the low-rank anchor -/
namespace Mathproof.Problem18AnchorAdaptedSubspace20260930

open Module LinearMap Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Inside `Wᗮ`, choose a complement to the radical `W ⊓ Wᗮ`.
The resulting ambient subspace is disjoint from `W`, and its dimension is
exactly the orthogonal dimension minus the radical dimension. -/
theorem exists_orthogonal_complement
    (B : LinearMap.BilinForm K V) (W : Submodule K V) :
    ∃ C : Submodule K V,
      C ≤ B.orthogonal W ∧
      Disjoint W C ∧
      finrank K C + finrank K ↥(W ⊓ (B.orthogonal W)) =
        finrank K (B.orthogonal W) := by
  let O := B.orthogonal W
  let R : Submodule K O := W.comap O.subtype
  obtain ⟨C, hRC⟩ := Submodule.exists_isCompl R
  let C' : Submodule K V := C.map O.subtype
  refine ⟨C', ?_, ?_, ?_⟩
  · rintro x ⟨c, hc, rfl⟩
    exact c.property
  · rw [disjoint_iff]
    apply le_antisymm ?_ bot_le
    rintro x ⟨hxW, hxC⟩
    rcases hxC with ⟨c, hcC, rfl⟩
    have hcR : c ∈ R := hxW
    have hc0 : c = 0 := by
      have hcInf : c ∈ R ⊓ C := ⟨hcR, hcC⟩
      have : c ∈ (⊥ : Submodule K O) := hRC.disjoint.le_bot hcInf
      simpa only [Submodule.mem_bot] using this
    simp only [hc0, map_zero, Submodule.zero_mem]
  · have hsum := Submodule.finrank_add_eq_of_isCompl hRC
    have hRmap : R.map O.subtype = W ⊓ O := by
      ext x
      simp only [R, Submodule.mem_map, Submodule.mem_comap,
        Submodule.coe_subtype, Submodule.mem_inf]
      constructor
      · rintro ⟨y, hyW, rfl⟩
        exact ⟨hyW, y.property⟩
      · rintro ⟨hxW, hxO⟩
        exact ⟨⟨x, hxO⟩, hxW, rfl⟩
    have hCdim : finrank K C' = finrank K C := by
      exact Submodule.finrank_map_subtype_eq O C
    have hRdim : finrank K ↥(W ⊓ O) = finrank K R := by
      rw [← hRmap]
      exact Submodule.finrank_map_subtype_eq O R
    dsimp only [C', O] at hCdim ⊢
    rw [hCdim]
    rw [show finrank K ↥(W ⊓ (B.orthogonal W)) = finrank K R by
      simpa only [O] using hRdim]
    simpa only [add_comm, O] using hsum

/-- Disjoint subspaces give an injective combined test-vector map. -/
theorem subtype_coprod_injective
    {W C : Submodule K V} (hWC : Disjoint W C) :
    Function.Injective (W.subtype.coprod C.subtype) := by
  rw [← LinearMap.ker_eq_bot,
    LinearMap.ker_coprod_of_disjoint_range,
    ker_subtype, ker_subtype, Submodule.prod_bot]
  rw [range_subtype, range_subtype]
  exact hWC

end Mathproof.Problem18AnchorAdaptedSubspace20260930
end

-- Module 522/1686: Mathproof.Meta.Problem18AnchorEventMap20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # The actual invariant-subspace event maps to the checked cross-zero event -/
namespace Mathproof.Problem18AnchorEventMap20260930

open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorCrossEvent20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def anchorLeftMatrix (B : LinearMap.BilinForm K V) (eps : K)
    {k m : ℕ} (w : Fin k → V) (u : Fin m → V × V) :
    Matrix (Fin k) (Fin (m + m)) K := fun i c =>
  match finSumFinEquiv.symm c with
  | Sum.inl j => B (u j).2 (w i)
  | Sum.inr j => eps * B (u j).1 (w i)

def anchorRightMatrix (B : LinearMap.BilinForm K V)
    {z m : ℕ} (v : Fin z → V) (u : Fin m → V × V) :
    Matrix (Fin z) (Fin (m + m)) K := fun i c =>
  match finSumFinEquiv.symm c with
  | Sum.inl j => B (u j).1 (v i)
  | Sum.inr j => B (u j).2 (v i)

/-- Matrix multiplication recovers exactly the expanded hyperbolic anchor
cross equation. -/
theorem anchorLeft_mulVec_anchorRight
    (B : LinearMap.BilinForm K V) (eps : K)
    {k z m : ℕ} (w : Fin k → V) (v : Fin z → V)
    (u : Fin m → V × V) (i : Fin k) (l : Fin z) :
    (anchorLeftMatrix B eps w u).mulVec
        (anchorRightMatrix B v u l) i =
      ∑ j : Fin m,
        (B (u j).2 (w i) * B (u j).1 (v l) +
          eps * B (u j).1 (w i) * B (u j).2 (v l)) := by
  change (∑ c : Fin (m + m),
    anchorLeftMatrix B eps w u i c * anchorRightMatrix B v u l c) = _
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [anchorLeftMatrix, anchorRightMatrix, Equiv.symm_apply_apply]
  rw [← Finset.sum_add_distrib]

/-- Preservation of `W` forces the concrete paired-coordinate sample into
the exact `CrossZeroPairs` subtype. -/
def invariantSampleToCrossZero
    (B : LinearMap.BilinForm K V) (eps : K)
    {W : Submodule K V} {k z m : ℕ}
    (w : Fin k → V) (v : Fin z → V)
    (hw : ∀ i, w i ∈ W)
    (hv : ∀ l, RightOrthogonalTo B W (v l))
    (u : Fin m → V × V)
    (hpres : Preserves W (∑ j,
      Mathproof.Problem18AnchorBilinear20260930.anchorPair
        B eps (u j).1 (u j).2)) :
    CrossZeroPairs (K := K) k (m + m) z :=
  ⟨(anchorLeftMatrix B eps w u, anchorRightMatrix B v u), by
    intro l
    funext i
    rw [anchorLeft_mulVec_anchorRight]
    exact anchor_invariant_cross_equation m u hpres (hw i) (hv l)⟩

def leftTestVector {k z : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] V) (i : Fin k) : V :=
  E (Pi.single (Fin.castAdd z i) 1)

def rightTestVector {k z : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] V) (l : Fin z) : V :=
  E (Pi.single (Fin.natAdd k l) 1)

def anchorMatrixMap (B : LinearMap.BilinForm K V) (eps : K)
    {k z m : ℕ} (E : (Fin (k + z) → K) →ₗ[K] V) :
    (Fin m → V × V) →
      Matrix (Fin k) (Fin (m + m)) K ×
        Matrix (Fin z) (Fin (m + m)) K := fun u =>
  (anchorLeftMatrix B eps (leftTestVector E) u,
    anchorRightMatrix B (rightTestVector E) u)

/-- Nondegeneracy and independence of the combined test family make the
actual paired anchor coordinates jointly uniform. -/
theorem anchorMatrixMap_surjective
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    {k z m : ℕ} (E : (Fin (k + z) → K) →ₗ[K] V)
    (hE : Function.Injective E) :
    Function.Surjective (anchorMatrixMap (m := m) B eps E) := by
  classical
  intro P
  let xcoord (j : Fin m) : Fin (k + z) → K :=
    Fin.addCases
      (fun i => eps * P.1 i (finSumFinEquiv (Sum.inr j)))
      (fun l => P.2 l (finSumFinEquiv (Sum.inl j)))
  let ycoord (j : Fin m) : Fin (k + z) → K :=
    Fin.addCases
      (fun i => P.1 i (finSumFinEquiv (Sum.inl j)))
      (fun l => P.2 l (finSumFinEquiv (Sum.inr j)))
  have hs := Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_surjective
    B hB E hE
  choose x hx using fun j : Fin m => hs (xcoord j)
  choose y hy using fun j : Fin m => hs (ycoord j)
  refine ⟨fun j => (x j, y j), ?_⟩
  apply Prod.ext
  · ext i c
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    cases c with
    | inl j =>
        have h := congrFun (hy j) (Fin.castAdd z i)
        rw [Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_apply] at h
        simpa only [anchorMatrixMap, anchorLeftMatrix, leftTestVector,
          Equiv.symm_apply_apply, xcoord, ycoord, Fin.addCases_left] using h
    | inr j =>
        have h := congrFun (hx j) (Fin.castAdd z i)
        rw [Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_apply] at h
        have h' : B (x j) (leftTestVector E i) =
            eps * P.1 i (finSumFinEquiv (Sum.inr j)) := by
          simpa only [xcoord, Fin.addCases_left, leftTestVector] using h
        simp only [anchorMatrixMap, anchorLeftMatrix, Equiv.symm_apply_apply]
        change eps * B (x j) (leftTestVector E i) =
          P.1 i (finSumFinEquiv (Sum.inr j))
        rw [h']
        have heps' : eps * eps = 1 := by simpa only [pow_two] using heps
        rw [← mul_assoc, heps', one_mul]
  · ext l c
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    cases c with
    | inl j =>
        have h := congrFun (hx j) (Fin.natAdd k l)
        rw [Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_apply] at h
        simpa only [anchorMatrixMap, anchorRightMatrix, rightTestVector,
          Equiv.symm_apply_apply, xcoord, ycoord, Fin.addCases_right] using h
    | inr j =>
        have h := congrFun (hy j) (Fin.natAdd k l)
        rw [Mathproof.Problem18AnchorCoordinates20260930.pairingCoordinates_apply] at h
        simpa only [anchorMatrixMap, anchorRightMatrix, rightTestVector,
          Equiv.symm_apply_apply, xcoord, ycoord, Fin.addCases_right] using h

/-- The packed anchor coordinates form a linear map from the actual hyperbolic
sample to the two rectangular coordinate matrices. -/
noncomputable def anchorMatrixLinearMap
    (B : LinearMap.BilinForm K V) (eps : K)
    {k z m : ℕ} (E : (Fin (k + z) → K) →ₗ[K] V) :
    (Fin m → V × V) →ₗ[K]
      Matrix (Fin k) (Fin (m + m)) K ×
        Matrix (Fin z) (Fin (m + m)) K where
  toFun := anchorMatrixMap B eps E
  map_add' := by
    intro x y
    apply Prod.ext
    · ext i c
      generalize hd : finSumFinEquiv.symm c = d
      cases d <;>
        simp [anchorMatrixMap, anchorLeftMatrix, leftTestVector, hd,
          map_add, mul_add]
    · ext i c
      generalize hd : finSumFinEquiv.symm c = d
      cases d <;>
        simp [anchorMatrixMap, anchorRightMatrix, rightTestVector, hd, map_add]
  map_smul' := by
    intro a x
    apply Prod.ext
    · ext i c
      generalize hd : finSumFinEquiv.symm c = d
      cases d <;>
        simp [anchorMatrixMap, anchorLeftMatrix, leftTestVector, hd, map_smul,
          mul_assoc, mul_left_comm, mul_comm]
    · ext i c
      generalize hd : finSumFinEquiv.symm c = d
      cases d <;>
        simp [anchorMatrixMap, anchorRightMatrix, rightTestVector, hd, map_smul,
          mul_assoc, mul_left_comm, mul_comm]

@[simp] theorem anchorMatrixLinearMap_apply
    (B : LinearMap.BilinForm K V) (eps : K)
    {k z m : ℕ} (E : (Fin (k + z) → K) →ₗ[K] V)
    (u : Fin m → V × V) :
    anchorMatrixLinearMap B eps E u = anchorMatrixMap B eps E u := rfl

/-- The actual hyperbolic sample has exactly the same cross-zero probability
as the rectangular-matrix model, expressed without division. -/
theorem anchorMatrixMap_crossZero_card_mul
    [FiniteDimensional K V] [Fintype K] [Fintype V]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    {k z m : ℕ} (E : (Fin (k + z) → K) →ₗ[K] V)
    (hE : Function.Injective E) :
    Nat.card {u : Fin m → V × V //
        ∀ i, (anchorMatrixMap B eps E u).1.mulVec
          ((anchorMatrixMap B eps E u).2 i) = 0} *
      Nat.card
        (Matrix (Fin k) (Fin (m + m)) K ×
          Matrix (Fin z) (Fin (m + m)) K) =
      Nat.card (CrossZeroPairs (K := K) k (m + m) z) *
        Nat.card (Fin m → V × V) := by
  let f := anchorMatrixLinearMap (m := m) B eps E
  have hf : Function.Surjective f := by
    change Function.Surjective (anchorMatrixMap (m := m) B eps E)
    exact anchorMatrixMap_surjective B hB eps heps E hE
  exact Mathproof.Problem18AnchorCoordinates20260930.surjective_preimage_card_mul
    f hf (fun P => ∀ i, P.1.mulVec (P.2 i) = 0)

end Mathproof.Problem18AnchorEventMap20260930
end

-- Module 523/1686: Mathproof.Meta.Problem18AnchorAdaptedCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Coordinates adapted to a subspace and an orthogonal complement -/
namespace Mathproof.Problem18AnchorAdaptedCoordinates20260930

open Module LinearMap Submodule
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18AnchorAdaptedSubspace20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Split `Fin (k+z)` coordinates into their first `k` and last `z`
blocks. -/
noncomputable def finAddCoordinateEquiv (k z : ℕ) :
    (Fin (k + z) → K) ≃ₗ[K] (Fin k → K) × (Fin z → K) where
  toFun a := (fun i => a (Fin.castAdd z i), fun l => a (Fin.natAdd k l))
  invFun p := Fin.addCases p.1 p.2
  left_inv a := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun l => ?_) c <;> simp
  right_inv p := by
    apply Prod.ext <;> funext i <;> simp
  map_add' x y := by
    apply Prod.ext <;> funext i <;> rfl
  map_smul' a x := by
    apply Prod.ext <;> funext i <;> rfl

/-- A finite-dimensional subspace written in ordinary function
coordinates rather than finitely supported coordinates. -/
noncomputable def finBasisFunEquiv (W : Submodule K V) :
    (Fin (finrank K W) → K) ≃ₗ[K] W :=
  (Finsupp.linearEquivFunOnFinite K K (Fin (finrank K W))).symm.trans
    (Module.finBasis K W).repr.symm

/-- Disjoint subspaces, with the second lying in the right orthogonal of the
first, admit one injective coordinate family whose two blocks are respectively
inside those subspaces. -/
theorem exists_adaptedCoordinateMap
    (B : LinearMap.BilinForm K V) (W C : Submodule K V)
    (hCO : C ≤ B.orthogonal W) (hWC : Disjoint W C) :
    ∃ E :
        (Fin (finrank K W + finrank K C) → K) →ₗ[K] V,
      Function.Injective E ∧
      (∀ i, leftTestVector E i ∈ W) ∧
      (∀ l, RightOrthogonalTo B W (rightTestVector E l)) := by
  let split := finAddCoordinateEquiv (K := K) (finrank K W) (finrank K C)
  let bases :
      ((Fin (finrank K W) → K) × (Fin (finrank K C) → K)) ≃ₗ[K] W × C :=
    (finBasisFunEquiv W).prodCongr (finBasisFunEquiv C)
  let E :
      (Fin (finrank K W + finrank K C) → K) →ₗ[K] V :=
    (W.subtype.coprod C.subtype).comp
      (bases.toLinearMap.comp split.toLinearMap)
  refine ⟨E, ?_, ?_, ?_⟩
  · exact (subtype_coprod_injective hWC).comp
      (bases.injective.comp split.injective)
  · intro i
    have hsplit :
        split (Pi.single (Fin.castAdd (finrank K C) i) 1) =
          (Pi.single i 1, 0) := by
      apply Prod.ext
      · funext j
        simp [split, finAddCoordinateEquiv, Pi.single_apply]
      · funext j
        have hne :
            Fin.natAdd (finrank K W) j ≠
              Fin.castAdd (finrank K C) i := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        simp [split, finAddCoordinateEquiv, Pi.single_apply, hne]
    have hi :
        leftTestVector E i =
          W.subtype (finBasisFunEquiv W (Pi.single i 1)) := by
      simp [leftTestVector, E, bases, hsplit, LinearMap.coprod_apply]
    rw [hi]
    exact (finBasisFunEquiv W (Pi.single i 1)).property
  · intro l
    have hsplit :
        split (Pi.single (Fin.natAdd (finrank K W) l) 1) =
          (0, Pi.single l 1) := by
      apply Prod.ext
      · funext j
        have hne :
            Fin.castAdd (finrank K C) j ≠
              Fin.natAdd (finrank K W) l := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        simp [split, finAddCoordinateEquiv, Pi.single_apply, hne]
      · funext j
        simp [split, finAddCoordinateEquiv, Pi.single_apply]
    have hl :
        rightTestVector E l =
          C.subtype (finBasisFunEquiv C (Pi.single l 1)) := by
      simp [rightTestVector, E, bases, hsplit, LinearMap.coprod_apply]
    rw [hl]
    exact hCO (finBasisFunEquiv C (Pi.single l 1)).property

end Mathproof.Problem18AnchorAdaptedCoordinates20260930
end

-- Module 524/1686: Mathproof.Meta.Problem18SesquiAdaptedCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18SesquiAdaptedCoordinates20260930
open Module LinearMap Submodule
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18AnchorAdaptedCoordinates20260930
open Mathproof.Problem18AnchorAdaptedSubspace20260930 (subtype_coprod_injective)
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {σ : K →+* K}

/-- Inside `Wᗮ`, choose a complement to the radical `W ⊓ Wᗮ`.
The resulting ambient subspace is disjoint from `W`, and its dimension is
exactly the orthogonal dimension minus the radical dimension. -/
theorem exists_orthogonal_complement
    (B : V →ₛₗ[σ] V →ₗ[K] K) (W : Submodule K V) :
    ∃ C : Submodule K V,
      C ≤ W.orthogonalBilin B ∧
      Disjoint W C ∧
      finrank K C + finrank K ↥(W ⊓ (W.orthogonalBilin B)) =
        finrank K (W.orthogonalBilin B) := by
  let O := W.orthogonalBilin B
  let R : Submodule K O := W.comap O.subtype
  obtain ⟨C, hRC⟩ := Submodule.exists_isCompl R
  let C' : Submodule K V := C.map O.subtype
  refine ⟨C', ?_, ?_, ?_⟩
  · rintro x ⟨c, hc, rfl⟩
    exact c.property
  · rw [disjoint_iff]
    apply le_antisymm ?_ bot_le
    rintro x ⟨hxW, hxC⟩
    rcases hxC with ⟨c, hcC, rfl⟩
    have hcR : c ∈ R := hxW
    have hc0 : c = 0 := by
      have hcInf : c ∈ R ⊓ C := ⟨hcR, hcC⟩
      have : c ∈ (⊥ : Submodule K O) := hRC.disjoint.le_bot hcInf
      simpa only [Submodule.mem_bot] using this
    simp only [hc0, map_zero, Submodule.zero_mem]
  · have hsum := Submodule.finrank_add_eq_of_isCompl hRC
    have hRmap : R.map O.subtype = W ⊓ O := by
      ext x
      simp only [R, Submodule.mem_map, Submodule.mem_comap,
        Submodule.coe_subtype, Submodule.mem_inf]
      constructor
      · rintro ⟨y, hyW, rfl⟩
        exact ⟨hyW, y.property⟩
      · rintro ⟨hxW, hxO⟩
        exact ⟨⟨x, hxO⟩, hxW, rfl⟩
    have hCdim : finrank K C' = finrank K C := by
      exact Submodule.finrank_map_subtype_eq O C
    have hRdim : finrank K ↥(W ⊓ O) = finrank K R := by
      rw [← hRmap]
      exact Submodule.finrank_map_subtype_eq O R
    dsimp only [C', O] at hCdim ⊢
    rw [hCdim]
    rw [show finrank K ↥(W ⊓ (W.orthogonalBilin B)) = finrank K R by
      simpa only [O] using hRdim]
    simpa only [add_comm, O] using hsum

/-- Disjoint subspaces, with the second lying in the right orthogonal of the
first, admit one injective coordinate family whose two blocks are respectively
inside those subspaces. -/
theorem exists_adaptedCoordinateMap
    (B : V →ₛₗ[σ] V →ₗ[K] K) (W C : Submodule K V)
    (hCO : C ≤ W.orthogonalBilin B) (hWC : Disjoint W C) :
    ∃ E :
        (Fin (finrank K W + finrank K C) → K) →ₗ[K] V,
      Function.Injective E ∧
      (∀ i, leftTestVector E i ∈ W) ∧
      (∀ l, ∀w∈W,B w (rightTestVector E l)=0) := by
  let split := finAddCoordinateEquiv (K := K) (finrank K W) (finrank K C)
  let bases :
      ((Fin (finrank K W) → K) × (Fin (finrank K C) → K)) ≃ₗ[K] W × C :=
    (finBasisFunEquiv W).prodCongr (finBasisFunEquiv C)
  let E :
      (Fin (finrank K W + finrank K C) → K) →ₗ[K] V :=
    (W.subtype.coprod C.subtype).comp
      (bases.toLinearMap.comp split.toLinearMap)
  refine ⟨E, ?_, ?_, ?_⟩
  · exact (subtype_coprod_injective hWC).comp
      (bases.injective.comp split.injective)
  · intro i
    have hsplit :
        split (Pi.single (Fin.castAdd (finrank K C) i) 1) =
          (Pi.single i 1, 0) := by
      apply Prod.ext
      · funext j
        simp [split, finAddCoordinateEquiv, Pi.single_apply]
      · funext j
        have hne :
            Fin.natAdd (finrank K W) j ≠
              Fin.castAdd (finrank K C) i := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        simp [split, finAddCoordinateEquiv, Pi.single_apply, hne]
    have hi :
        leftTestVector E i =
          W.subtype (finBasisFunEquiv W (Pi.single i 1)) := by
      simp [leftTestVector, E, bases, hsplit, LinearMap.coprod_apply]
    rw [hi]
    exact (finBasisFunEquiv W (Pi.single i 1)).property
  · intro l
    have hsplit :
        split (Pi.single (Fin.natAdd (finrank K W) l) 1) =
          (0, Pi.single l 1) := by
      apply Prod.ext
      · funext j
        have hne :
            Fin.castAdd (finrank K C) j ≠
              Fin.natAdd (finrank K W) l := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        simp [split, finAddCoordinateEquiv, Pi.single_apply, hne]
      · funext j
        simp [split, finAddCoordinateEquiv, Pi.single_apply]
    have hl :
        rightTestVector E l =
          C.subtype (finBasisFunEquiv C (Pi.single l 1)) := by
      simp [rightTestVector, E, bases, hsplit, LinearMap.coprod_apply]
    rw [hl]
    exact hCO (finBasisFunEquiv C (Pi.single l 1)).property

/-- Any decomposition of the dimension of a subspace `R` into `p+z`
gives an injective coordinate family with both blocks inside `R`. -/
theorem exists_subspaceBlockCoordinateMap
    (B : V →ₛₗ[σ] V →ₗ[K] K) (W R : Submodule K V)
    (hRW : R ≤ W) (hRO : R ≤ W.orthogonalBilin B)
    (p z : ℕ) (ht : finrank K R = p + z) :
    ∃ E : (Fin (p + z) → K) →ₗ[K] V,
      Function.Injective E ∧
      (∀ i, leftTestVector E i ∈ W) ∧
      (∀ l, ∀w∈W,B w (rightTestVector E l)=0) := by
  let reindex : (Fin (p + z) → K) ≃ₗ[K]
      (Fin (finrank K R) → K) :=
    LinearEquiv.piCongrLeft K (fun _ : Fin (finrank K R) => K)
      (finCongr ht.symm)
  let basis := finBasisFunEquiv R
  let E : (Fin (p + z) → K) →ₗ[K] V :=
    R.subtype.comp (basis.toLinearMap.comp reindex.toLinearMap)
  refine ⟨E, ?_, ?_, ?_⟩
  · exact R.subtype_injective.comp (basis.injective.comp reindex.injective)
  · intro i
    exact hRW (basis (reindex (Pi.single (Fin.castAdd z i) 1))).property
  · intro l
    exact hRO (basis (reindex (Pi.single (Fin.natAdd p l) 1))).property

end Mathproof.Problem18SesquiAdaptedCoordinates20260930
end

-- Module 525/1686: Mathproof.Meta.Problem18MinimalInvariant20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18MinimalInvariant20260930
open Module
open Mathproof.Problem18AnchorInvariant20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem preserves_inf {H : Module.End K V} {U W : Submodule K V}
    (hU : Preserves U H) (hW : Preserves W H) : Preserves (U ⊓ W) H :=
  fun x hx => ⟨hU x hx.1,hW x hx.2⟩

theorem preserves_orthogonal (σ : K →+* K)
    (B : V →ₛₗ[σ] V →ₗ[K] K) (H : Module.End K V)
    (hH : ∀ x y, B (H x) y=B x (H y)) (W : Submodule K V)
    (hW : Preserves W H) : Preserves (W.orthogonalBilin B) H := by
  intro x hx w hw
  rw [← hH]
  exact hx (H w) (hW w hw)

/-- A smallest invariant subspace inside a fixed small invariant subspace is
nondegenerate or totally isotropic. No intermediate radical strata are needed. -/
theorem exists_minimal_dichotomy (σ : K →+* K)
    (B : V →ₛₗ[σ] V →ₗ[K] K) (H T : Module.End K V)
    (hH : ∀ x y, B (H x) y=B x (H y))
    (hT : ∀ x y, B (T x) y=B x (T y))
    (U : Submodule K V) (hU : U≠⊥) (hUH : Preserves U H) (hUT : Preserves U T) :
    ∃ W : Submodule K V, W≠⊥ ∧ W≤U ∧ Preserves W H ∧ Preserves W T ∧
      (W ⊓ W.orthogonalBilin B=⊥ ∨ W≤W.orthogonalBilin B) := by
  classical
  let P (k : ℕ) := ∃ W : Submodule K V,
    W≠⊥ ∧ W≤U ∧ Preserves W H ∧ Preserves W T ∧ finrank K W=k
  have hex : ∃ k, P k := ⟨finrank K U,U,hU,le_rfl,hUH,hUT,rfl⟩
  obtain ⟨W,hW,hWU,hWH,hWT,hk⟩ := Nat.find_spec hex
  refine ⟨W,hW,hWU,hWH,hWT,?_⟩
  by_cases hz : W ⊓ W.orthogonalBilin B=⊥
  · exact Or.inl hz
  · right
    have hR : P (finrank K ↥(W ⊓ W.orthogonalBilin B)) :=
      ⟨_,hz,inf_le_left.trans hWU,
        preserves_inf hWH (preserves_orthogonal σ B H hH W hWH),
        preserves_inf hWT (preserves_orthogonal σ B T hT W hWT),rfl⟩
    have hdim := Nat.find_min' hex hR
    have he : W ⊓ W.orthogonalBilin B=W :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (hk ▸ hdim)
    exact (inf_eq_left.mp he)

/-- Every reducible bilinear self-adjoint pair has a small witness of one of
these two geometric types. -/
theorem bilinear_small_witness (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (H T : Module.End K V)
    (hH : ∀ x y, B (H x) y=B x (H y))
    (hT : ∀ x y, B (T x) y=B x (T y))
    (U : Submodule K V) (hU : U≠⊥) (hUp : U≠⊤)
    (hUH : Preserves U H) (hUT : Preserves U T) :
    ∃ W : Submodule K V, W≠⊥ ∧ 2*finrank K W≤finrank K V ∧
      Preserves W H ∧ Preserves W T ∧
      (W ⊓ B.orthogonal W=⊥ ∨ W≤B.orthogonal W) := by
  have hs : ∃ L : Submodule K V, L≠⊥ ∧ 2*finrank K L≤finrank K V ∧
      Preserves L H ∧ Preserves L T := by
    by_cases hk : 2*finrank K U≤finrank K V
    · exact ⟨U,hU,hk,hUH,hUT⟩
    · refine ⟨B.orthogonal U,?_,?_,
        preserves_orthogonal (RingHom.id K) B H hH U hUH,
        preserves_orthogonal (RingHom.id K) B T hT U hUT⟩
      · intro hz
        have hd := B.finrank_orthogonal hB U
        rw [hz,finrank_bot] at hd
        have hle := Submodule.finrank_le U
        have he : U=⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        exact hUp he
      · rw [B.finrank_orthogonal hB U]
        omega
  obtain ⟨L,hL,hd,hLH,hLT⟩ := hs
  obtain ⟨W,hW,hWL,hWH,hWT,hgeom⟩ :=
    exists_minimal_dichotomy (RingHom.id K) B H T hH hT L hL hLH hLT
  refine ⟨W,hW,?_,hWH,hWT,hgeom⟩
  have := Submodule.finrank_mono hWL
  omega

end Mathproof.Problem18MinimalInvariant20260930
end

-- Module 526/1686: Mathproof.Meta.Problem18SesquiOrthogonalDimension20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18SesquiOrthogonalDimension20260930
open Module
open Mathproof.Problem18SesquilinearFrameCount20260930
open Mathproof.Problem18MinimalInvariant20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

theorem finrank_add_orthogonal (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (W : Submodule K (Fin n → K)) :
    finrank K W+finrank K (W.orthogonalBilin B)=n := by
  classical
  let k := finrank K W
  let b := Module.finBasis K W
  let u : Fin k → (Fin n → K) := fun i => (b i).val
  have hu : LinearIndependent K u := b.linearIndependent.map' W.subtype W.ker_subtype
  have hs : Submodule.span K (Set.range u)=W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact (b i).property
    · rw [finrank_span_eq_card hu,Fintype.card_fin]
  let f : (Fin n → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun x i => B (u i) x
      map_add' := by intro x y; funext i; exact map_add (B (u i)) x y
      map_smul' := by intro a x; funext i; exact map_smul (B (u i)) a x }
  have hk : k≤n := by simpa [k] using Submodule.finrank_le W
  have hf : Function.Surjective f := by
    intro a
    have hc := sesquiPairingFiber_card σ hk B hB u hu a
    have hp : 0<Nat.card (SesquiPairingFiber σ B u a) := by rw [hc]; positivity
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp hp).1
    exact ⟨x.val,funext x.property⟩
  have hker : LinearMap.ker f=W.orthogonalBilin B := by
    ext x
    constructor
    · intro hx w hw
      have hspan : Submodule.span K (Set.range u)≤LinearMap.ker (B.flip x) := by
        apply Submodule.span_le.mpr
        rintro v ⟨i,rfl⟩
        exact congrFun hx i
      rw [hs] at hspan
      exact hspan hw
    · intro hx
      funext i
      exact hx (u i) (by rw [← hs]; exact Submodule.subset_span (Set.mem_range_self i))
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,hker,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  exact hdim

/-- The small minimal-invariant dichotomy for every nonsingular sesquilinear form. -/
theorem small_witness (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (H T : Module.End K (Fin n → K))
    (hH : ∀x y,B (H x) y=B x (H y)) (hT : ∀x y,B (T x) y=B x (T y))
    (U : Submodule K (Fin n → K)) (hU : U≠⊥) (hUp : U≠⊤)
    (hUH : Preserves U H) (hUT : Preserves U T) :
    ∃ W : Submodule K (Fin n → K), W≠⊥ ∧ 2*finrank K W≤n ∧
      Preserves W H ∧ Preserves W T ∧
      (W ⊓ W.orthogonalBilin B=⊥ ∨ W≤W.orthogonalBilin B) := by
  have hs : ∃ L : Submodule K (Fin n → K), L≠⊥ ∧ 2*finrank K L≤n ∧
      Preserves L H ∧ Preserves L T := by
    by_cases hk : 2*finrank K U≤n
    · exact ⟨U,hU,hk,hUH,hUT⟩
    · have hd := finrank_add_orthogonal σ B hB U
      refine ⟨U.orthogonalBilin B,?_,by omega,
        preserves_orthogonal _ B H hH U hUH,
        preserves_orthogonal _ B T hT U hUT⟩
      intro hz
      rw [hz,finrank_bot] at hd
      exact hUp (Submodule.eq_top_of_finrank_eq (by simpa using hd))
  obtain ⟨L,hL,hd,hLH,hLT⟩ := hs
  obtain ⟨W,hW,hWL,hWH,hWT,hgeom⟩ :=
    exists_minimal_dichotomy (σ : K →+* K) B H T hH hT L hL hLH hLT
  refine ⟨W,hW,?_,hWH,hWT,hgeom⟩
  have := Submodule.finrank_mono hWL
  omega

end Mathproof.Problem18SesquiOrthogonalDimension20260930
end

-- Module 527/1686: Mathproof.Meta.Problem18GeometricPreservationCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18GeometricPreservationCount20260930
open Module
open Mathproof.Problem18SelfAdjointPreservationCount20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18SesquiAdaptedCoordinates20260930
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (τ : K ≃+* K)

theorem nondegenerate_preservation_card_mul_le (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.Nondegenerate)
    (hsym : ∀x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W ⊓ W.orthogonalBilin B=⊥) :
    Nat.card {T : selfAdjointSpace τ B // Preserves W T.val} *
      Fintype.card K^(finrank K W*(n-finrank K W)) ≤ Nat.card (selfAdjointSpace τ B) := by
  classical
  let k := finrank K W
  let O := W.orthogonalBilin B
  let z := finrank K O
  obtain ⟨E,hE,hw,hv⟩ := exists_adaptedCoordinateMap B W O le_rfl
    (disjoint_iff.mpr hW)
  have hf (i : Fin (k+z)) (hi : i.val<k) : E (Pi.single i 1)∈W := by
    let j : Fin k := ⟨i.val,hi⟩
    have he : Fin.castAdd z j=i := Fin.ext rfl
    have hh := hw j
    change E (Pi.single (Fin.castAdd z j) 1)∈W at hh
    rwa [he] at hh
  have hl (i : Fin (k+z)) (hi : k ≤ i.val) : ∀w∈W,B w (E (Pi.single i 1))=0 := by
    let j : Fin z := ⟨i.val-k,by have := i.isLt; omega⟩
    have he : Fin.natAdd k j=i := Fin.ext (by simp only [Fin.val_natAdd,j]; omega)
    have hh := hv j
    change (∀w∈W,B w (E (Pi.single (Fin.natAdd k j) 1))=0) at hh
    rwa [he] at hh
  have hg := preservation_card_mul_le τ eps hτ heps B hB.1 hsym W
    (t := 0) (a := k) (c := z)
  rw [Nat.zero_add] at hg
  simp only [Nat.choose_zero_succ,zero_mul] at hg
  have hh := hg E hE hf (by simpa only [Nat.not_lt_zero,false_or] using hl)
  have hd := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal τ B hB W
  have hz : z=n-k := by dsimp [z,O,k]; omega
  simpa only [Nat.choose_zero_succ,zero_mul,zero_add,hz,k] using hh

theorem isotropic_preservation_card_mul_le (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.Nondegenerate)
    (hsym : ∀x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W≤W.orthogonalBilin B) :
    Nat.card {T : selfAdjointSpace τ B // Preserves W T.val} *
      Fintype.card K^((finrank K W).choose 2+finrank K W*(n-2*finrank K W)) ≤
      Nat.card (selfAdjointSpace τ B) := by
  classical
  let k := finrank K W
  obtain ⟨C,hCO,hWC,hCdim⟩ := exists_orthogonal_complement B W
  let z := finrank K C
  obtain ⟨E,hE,hw,hv⟩ := exists_adaptedCoordinateMap B W C hCO hWC
  have hf (i : Fin (k+z)) (hi : i.val<k) : E (Pi.single i 1)∈W := by
    let j : Fin k := ⟨i.val,hi⟩
    have he : Fin.castAdd z j=i := Fin.ext rfl
    have hh := hw j
    change E (Pi.single (Fin.castAdd z j) 1)∈W at hh
    rwa [he] at hh
  have hl (i : Fin (k+z)) : ∀w∈W,B w (E (Pi.single i 1))=0 := by
    by_cases hi : i.val<k
    · exact hW (hf i hi)
    · let j : Fin z := ⟨i.val-k,by have := i.isLt; omega⟩
      have he : Fin.natAdd k j=i := Fin.ext (by simp only [Fin.val_natAdd,j]; omega)
      have hh := hv j
      change (∀w∈W,B w (E (Pi.single (Fin.natAdd k j) 1))=0) at hh
      rwa [he] at hh
  have hg := preservation_card_mul_le τ eps hτ heps B hB.1 hsym W
    (t := k) (a := 0) (c := z)
  simp only [Nat.add_zero,mul_zero] at hg
  have hh := hg E hE hf (fun j _ => hl j)
  have hd := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal τ B hB W
  rw [inf_eq_left.mpr hW] at hCdim
  have hz : z=n-2*k := by dsimp [z,k]; omega
  simpa only [mul_zero,add_zero,hz,k] using hh

end Mathproof.Problem18GeometricPreservationCount20260930
end

-- Module 528/1686: Mathproof.Meta.Problem18FullIsotropicPreservation20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18FullIsotropicPreservation20260930
noncomputable section
open Classical Module
open Mathproof.Problem18FullSelfAdjointCoordinates20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AnchorForcedCoordinates20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18SesquiAdaptedCoordinates20260930
variable {K : Type*} [Field K] [Fintype K] {n k z : ℕ} (τ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

/-- The diagonal constraints forced on the radical are independent of all strict-upper constraints. -/
theorem coordinate_preservation_card_mul_le (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (E : (Fin (k+z) → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (hw : ∀ i : Fin (k+z),i.val<k → E (Pi.single i 1)∈W)
    (hz : ∀ j : Fin (k+z),∀ w∈W,B w (E (Pi.single j 1))=0) :
    Nat.card {T : selfAdjointSpace τ B // Preserves W T.val}*
      (Nat.card K^(k.choose 2+k*z)*Nat.card (diagonalSpace τ eps)^k) ≤
        Nat.card (selfAdjointSpace τ B) := by
  let Z := alternatingForcedSet k 0 z
  let D : Finset (Fin (k+z)) := Finset.univ.map (Fin.castAddEmb z)
  have hD : D.card=k := by simp [D]
  have hc := mixed_fiber_card_mul τ eps hτ heps B hB hsym E hE Z D 0
  have hfirst (p : Upper (k+z)) (hp : p∈Z) : p.val.1.val<k := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    rcases u with u | u
    · exact u.val.1.isLt
    · rcases u with u | u
      · exact u.1.isLt
      · exact u.1.isLt
  have hzero (T : selfAdjointSpace τ B) (hT : Preserves W T.val) :
      mixedCoordinates τ eps B hsym E Z D T=0 := by
    apply Prod.ext
    · funext p
      exact hz _ _ (hT _ (hw _ (hfirst p.val p.property)))
    · funext i
      apply Subtype.ext
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp i.property
      have hi : i.val.val<k := by rw [← he]; exact j.isLt
      exact hz _ _ (hT _ (hw _ hi))
  have hcard : Nat.card {T : selfAdjointSpace τ B // Preserves W T.val} ≤
      Nat.card {T : selfAdjointSpace τ B // mixedCoordinates τ eps B hsym E Z D T=0} :=
    Nat.card_le_card_of_injective (fun T => ⟨T.val,hzero T.val T.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg
        (fun T : {T : selfAdjointSpace τ B // mixedCoordinates τ eps B hsym E Z D T=0} => T.val) h))
  have hbound := Nat.mul_le_mul_right
    (Nat.card K^Z.card*Nat.card (diagonalSpace τ eps)^D.card) hcard
  rw [hc] at hbound
  have hZ : Z.card=k.choose 2+k*z := by
    simpa only [mul_zero,Nat.add_zero] using alternatingForcedSet_card k 0 z
  rwa [hZ,hD] at hbound

/-- Actual geometric isotropic preservation, now including every free diagonal coordinate. -/
theorem isotropic_preservation_card_mul_le (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.Nondegenerate)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W ≤ W.orthogonalBilin B) :
    Nat.card {T : selfAdjointSpace τ B // Preserves W T.val}*
      (Nat.card K^((finrank K W).choose 2+finrank K W*(n-2*finrank K W))*
        Nat.card (diagonalSpace τ eps)^(finrank K W)) ≤ Nat.card (selfAdjointSpace τ B) := by
  let k := finrank K W
  obtain ⟨C,hCO,hWC,hCdim⟩ := exists_orthogonal_complement B W
  let z := finrank K C
  obtain ⟨E,hE,hw,hv⟩ := exists_adaptedCoordinateMap B W C hCO hWC
  have hf (i : Fin (k+z)) (hi : i.val<k) : E (Pi.single i 1)∈W := by
    let j : Fin k := ⟨i.val,hi⟩
    have he : Fin.castAdd z j=i := Fin.ext rfl
    have hh := hw j
    change E (Pi.single (Fin.castAdd z j) 1)∈W at hh
    rwa [he] at hh
  have hl (i : Fin (k+z)) : ∀ w∈W,B w (E (Pi.single i 1))=0 := by
    by_cases hi : i.val<k
    · exact hW (hf i hi)
    · let j : Fin z := ⟨i.val-k,by have := i.isLt; omega⟩
      have he : Fin.natAdd k j=i := Fin.ext (by simp only [Fin.val_natAdd,j]; omega)
      have hh := hv j
      change (∀ w∈W,B w (E (Pi.single (Fin.natAdd k j) 1))=0) at hh
      rwa [he] at hh
  have hh := coordinate_preservation_card_mul_le τ eps hτ heps B hB.1 hsym W E hE hf hl
  have hd := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal τ B hB W
  rw [inf_eq_left.mpr hW] at hCdim
  have hz : z=n-2*k := by dsimp [z,k]; omega
  change Nat.card {T : selfAdjointSpace τ B // Preserves W T.val}*
    (Nat.card K^(k.choose 2+k*z)*Nat.card (diagonalSpace τ eps)^k) ≤ _ at hh
  rw [hz] at hh
  exact hh

end
end Mathproof.Problem18FullIsotropicPreservation20260930
end

-- Module 529/1686: Mathproof.Meta.Problem18IsotropicRestrictionUniform20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IsotropicRestrictionUniform20260930
noncomputable section
open Classical
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (τ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

local instance finiteEnd {V : Type*} [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Module.End K V) :=
  Finite.of_injective (fun T : Module.End K V => (T : _ → _)) DFunLike.coe_injective

def preservingSpace (B : Form (V := Fin n → K) τ) (W : Submodule K (Fin n → K)) :
    AddSubgroup (selfAdjointSpace τ B) where
  carrier := {T | Preserves W T.val}
  zero_mem' := by intro x hx; exact W.zero_mem
  add_mem' := by intro T U hT hU x hx; exact W.add_mem (hT x hx) (hU x hx)
  neg_mem' := by intro T hT x hx; exact W.neg_mem (hT x hx)

noncomputable def restriction (B : Form (V := Fin n → K) τ)
    (W : Submodule K (Fin n → K)) : preservingSpace τ B W →+ Module.End K W where
  toFun T := T.val.val.restrict T.property
  map_zero' := by ext x; rfl
  map_add' T U := by ext x; rfl

/-- Every operator on an isotropic subspace extends to an actual self-adjoint ambient operator. -/
theorem restriction_surjective (eps : K) (heps : eps ≠ 0)
    (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W ≤ W.orthogonalBilin B) : Function.Surjective (restriction τ B W) := by
  intro A
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let f : Module.End K (Fin n → K) := W.subtype.comp (A.comp p)
  let C : Form (V := Fin n → K) τ := B.comp f+B.compl₂ f
  have hC : ∀ x y,C y x=eps*τ (C x y) := by
    intro x y
    change B (f y) x+B y (f x)=eps*τ (B (f x) y+B x (f y))
    rw [hsym x (f y),hsym (f x) y,map_add,mul_add]
    ring
  let S : selfAdjointSpace τ B := ⟨formOperator τ B hB C,
    formOperator_selfAdjoint τ B hB eps heps hsym C hC⟩
  have hfw (w : W) : f w=(A w : Fin n → K) := by
    change (A (p (W.subtype w)) : Fin n → K)=(A w : Fin n → K)
    have hpw : p (W.subtype w)=w := LinearMap.congr_fun hp w
    rw [hpw]
  have hSw (w : W) : S.val w=(A w : Fin n → K) := by
    apply (formEquiv τ B hB).injective
    change B (S.val w)=B (A w)
    apply LinearMap.ext
    intro y
    rw [show S.val=formOperator τ B hB C from rfl,formOperator_spec]
    change B (f w) y+B w (f y)=B (A w) y
    rw [hfw]
    have hz : B w (f y)=0 := hW (A (p y)).property w w.property
    rw [hz,add_zero]
  have hS : Preserves W S.val := by
    intro x hx
    have h := hSw ⟨x,hx⟩
    rw [h]
    exact (A ⟨x,hx⟩).property
  refine ⟨⟨S,hS⟩,?_⟩
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  exact hSw w

/-- Any actual characteristic-polynomial or other restriction event has its full-matrix probability. -/
theorem restriction_preimage_card_mul (eps : K) (heps : eps ≠ 0)
    (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W ≤ W.orthogonalBilin B) (p : Module.End K W → Prop) :
    Nat.card {T : preservingSpace τ B W // p (restriction τ B W T)}*
      Nat.card (Module.End K W)=Nat.card {A : Module.End K W // p A}*
        Nat.card (preservingSpace τ B W) :=
  Mathproof.Problem18AdditiveFiberCount20260930.surjective_preimage_card_mul
    (restriction τ B W) (restriction_surjective τ eps heps B hB hsym W hW) p

end
end Mathproof.Problem18IsotropicRestrictionUniform20260930
end

-- Module 530/1686: Mathproof.Meta.Problem18IsotropicPrimaryOccurrence20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18IsotropicPrimaryOccurrence20260930
noncomputable section
open Classical Module Polynomial
open Mathproof.Problem18FullSelfAdjointCoordinates20260930
open Mathproof.Problem18IsotropicRestrictionUniform20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ} (τ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

/-- Actual isotropic primary occurrence has the uniform full-matrix factor, even in arbitrary ambient characteristic. -/
theorem isotropic_primary_restriction_card (eps : K) (heps : eps ≠ 0)
    (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W ≤ W.orthogonalBilin B) (h : K[X]) (hm : h.Monic) (hi : Irreducible h) :
    Nat.card {T : preservingSpace τ B W // (restriction τ B W T).charpoly=h}*
      Nat.card K^h.natDegree ≤ 2*Nat.card (preservingSpace τ B W) := by
  letI : Finite (Module.End K W) := Finite.of_injective
    (fun T : Module.End K W => (T : W → W)) DFunLike.coe_injective
  have hc := restriction_preimage_card_mul τ eps heps B hB hsym W hW
    (fun A => A.charpoly=h)
  have hb := Mathproof.Problem18IrreducibleOperatorCard20260930.irreducible_operator_card_bound_any
    (V := W) h hm hi
  have hp : 0<Nat.card (Module.End K W) := Nat.card_pos
  apply le_of_mul_le_mul_right (a := Nat.card (Module.End K W)) _ hp
  calc
    _ = (Nat.card {T : preservingSpace τ B W // (restriction τ B W T).charpoly=h}*
        Nat.card (Module.End K W))*Nat.card K^h.natDegree := by ring
    _ = (Nat.card {A : Module.End K W // A.charpoly=h}*Nat.card K^h.natDegree)*
        Nat.card (preservingSpace τ B W) := by rw [hc]; ring
    _ ≤ (2*Nat.card (Module.End K W))*Nat.card (preservingSpace τ B W) :=
      Nat.mul_le_mul_right _ hb
    _ = _ := by ring

/-- All forced off-diagonal and diagonal costs combine with the actual irreducible restriction law. -/
theorem isotropic_primary_card_mul_le (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.Nondegenerate)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) (W : Submodule K (Fin n → K))
    (hW : W ≤ W.orthogonalBilin B) (h : K[X]) (hm : h.Monic) (hi : Irreducible h) :
    Nat.card {T : preservingSpace τ B W // (restriction τ B W T).charpoly=h}*
      (Nat.card K^h.natDegree*
        (Nat.card K^((finrank K W).choose 2+finrank K W*(n-2*finrank K W))*
          Nat.card (diagonalSpace τ eps)^(finrank K W))) ≤
            2*Nat.card (selfAdjointSpace τ B) := by
  have he : eps ≠ 0 := by intro hz; simp [hz] at heps
  have hr := isotropic_primary_restriction_card τ eps he B hB.1 hsym W hW h hm hi
  have hp := Mathproof.Problem18FullIsotropicPreservation20260930.isotropic_preservation_card_mul_le
    τ eps hτ heps B hB hsym W hW
  let c := Nat.card K^((finrank K W).choose 2+finrank K W*(n-2*finrank K W))*
    Nat.card (diagonalSpace τ eps)^(finrank K W)
  have hpc : Nat.card (preservingSpace τ B W)*c ≤ Nat.card (selfAdjointSpace τ B) := hp
  calc
    _ = (Nat.card {T : preservingSpace τ B W // (restriction τ B W T).charpoly=h}*
        Nat.card K^h.natDegree)*c := by ring
    _ ≤ (2*Nat.card (preservingSpace τ B W))*c := Nat.mul_le_mul_right c hr
    _ = 2*(Nat.card (preservingSpace τ B W)*c) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hpc

end
end Mathproof.Problem18IsotropicPrimaryOccurrence20260930
end

-- Module 531/1686: Mathproof.Meta.Problem18IsotropicSubspaceCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IsotropicSubspaceCount20260930
open scoped BigOperators
open Mathproof.Problem18SesquilinearFrameCount20260930
open Mathproof.Problem18SubspaceCountNarrow20260929
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (σ : K ≃+* K)
variable (B : (Fin n → K) →ₛₗ[σ.toRingHom] (Fin n → K) →ₗ[K] K)

def Isotropic (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x∈W, ∀ y∈W, B x y=0
abbrev IsotropicSubspace (t : ℕ) :=
  {W : Submodule K (Fin n → K) // Module.finrank K W=t ∧ Isotropic σ B W}

theorem span_isotropic {t : ℕ} (u : Fin t → (Fin n → K))
    (hu : ∀ i j, B (u i) (u j)=0) : Isotropic σ B (Submodule.span K (Set.range u)) := by
  intro x hx y hy
  have hi (i : Fin t) : B (u i) y=0 := by
    have hle : Submodule.span K (Set.range u) ≤ LinearMap.ker (B (u i)) := by
      apply Submodule.span_le.mpr
      rintro v ⟨j,rfl⟩
      exact hu i j
    exact hle hy
  have hle : Submodule.span K (Set.range u) ≤ LinearMap.ker (B.flip y) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    exact hi i
  exact hle hx

def frameSpan (t : ℕ) (u : PairingFrame σ B (fun _ _ => 0) t) : IsotropicSubspace σ B t :=
  ⟨Submodule.span K (Set.range u.val),
    by rw [finrank_span_eq_card u.property.1,Fintype.card_fin],
    span_isotropic σ B u.val u.property.2⟩

noncomputable def frameSpanFiberEquiv (t : ℕ) (W : IsotropicSubspace σ B t) :
    {u : PairingFrame σ B (fun _ _ => 0) t // frameSpan σ B t u=W} ≃
    {u : {v : Fin t → (Fin n → K) // LinearIndependent K v} //
      independentSpan t u = ⟨W.val,W.property.1⟩} where
  toFun u := ⟨⟨u.val.val,u.val.property.1⟩,Subtype.ext (congrArg (fun W : IsotropicSubspace σ B t => W.val) u.property)⟩
  invFun u := by
    have hs : Submodule.span K (Set.range u.val.val)=W.val := congrArg Subtype.val u.property
    have hm (i : Fin t) : u.val.val i ∈ W.val := by
      exact (le_of_eq hs) (Submodule.subset_span (Set.mem_range_self i))
    exact ⟨⟨u.val.val,u.val.property,fun i j => W.property.2 _ (hm i) _ (hm j)⟩,Subtype.ext hs⟩
  left_inv u := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv u := by apply Subtype.ext; apply Subtype.ext; rfl

theorem isotropic_card_mul_bases (t : ℕ) :
    Nat.card (IsotropicSubspace σ B t) *
      (∏ a : Fin t, (Fintype.card K^t-Fintype.card K^a.val)) =
      Nat.card (PairingFrame σ B (fun _ _ => 0) t) := by
  classical
  letI : Fintype (IsotropicSubspace σ B t) := Fintype.ofFinite _
  have hc := Nat.card_congr (Equiv.sigmaFiberEquiv (frameSpan σ B t))
  rw [Nat.card_sigma] at hc
  have hf (W : IsotropicSubspace σ B t) :
      Nat.card {u : PairingFrame σ B (fun _ _ => 0) t // frameSpan σ B t u=W} =
        ∏ a : Fin t, (Fintype.card K^t-Fintype.card K^a.val) := by
    rw [Nat.card_congr (frameSpanFiberEquiv σ B t W)]
    exact independentSpan_fiber_card t ⟨W.val,W.property.1⟩
  simp_rw [hf] at hc
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id] using hc

/-- Actual isotropic subspaces counted with exact basis multiplicity. -/
theorem isotropic_card_mul_bases_le (hB : B.Nondegenerate) (t : ℕ) (ht : t≤n) :
    Nat.card (IsotropicSubspace σ B t) *
      (∏ a : Fin t, (Fintype.card K^t-Fintype.card K^a.val)) ≤
      Fintype.card K ^ (∑ i∈Finset.range t,(n-i)) := by
  rw [isotropic_card_mul_bases]
  exact pairingFrame_card_le σ B hB _ t ht

end Mathproof.Problem18IsotropicSubspaceCount20260930
end

-- Module 532/1686: Mathproof.Meta.Problem18IsotropicCountBound20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IsotropicCountBound20260930
open scoped BigOperators
open Mathproof.Problem18IsotropicSubspaceCount20260930
open Mathproof.Problem18RankDensity20260929
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

theorem descending_sum_add_choose (t n : ℕ) (ht : t≤n) :
    (∑ i∈Finset.range t,(n-i))+t.choose 2=t*n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    have hi := ih (by omega)
    have hsub := Nat.sub_add_cancel (show t≤n by omega)
    nlinarith

theorem descending_exponent (t n : ℕ) (ht : 2*t≤n) :
    (∑ i∈Finset.range t,(n-i)) = t*t+(t*(n-t)-t.choose 2) := by
  have hsum := descending_sum_add_choose t n (by omega)
  have hc : t.choose 2 ≤ t*t := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left t (Nat.sub_le t 1))
  have hmul : t*t≤t*(n-t) := Nat.mul_le_mul_left t (by omega)
  have hsub := Nat.sub_add_cancel (show t≤n by omega)
  have hdecomp : t*(n-t)+t*t=t*n := by nlinarith
  omega

/-- Uniform actual isotropic Grassmannian bound, obtained from exact frame
fibers and the full-rank matrix density; no classical-group order assumption. -/
theorem isotropic_card_bound (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[σ.toRingHom] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (t : ℕ) (ht : 2*t≤n) :
    (Nat.card (IsotropicSubspace σ B t) : ℝ) ≤
      4*(Fintype.card K : ℝ)^(t*(n-t)-t.choose 2) := by
  let G := {M : Matrix (Fin t) (Fin t) K // M.rank=t}
  have htotal : Nat.card (Matrix (Fin t) (Fin t) K)=Fintype.card K^(t*t) := by
    simp [Matrix,Nat.card_eq_fintype_card,← pow_mul]
  have hg : (1/4 : ℝ)*(Fintype.card K : ℝ)^(t*t)≤Nat.card G := by
    have hd := fullRowRank_density_ge_quarter (K := K) (d := t) (n := t) le_rfl
    rw [htotal,Nat.cast_pow] at hd
    exact (le_div_iff₀ (by positivity)).mp hd
  have hi : (Nat.card (IsotropicSubspace σ B t) : ℝ)*Nat.card G≤
      (Fintype.card K : ℝ)^(∑ i∈Finset.range t,(n-i)) := by
    have hd := isotropic_card_mul_bases_le σ B hB t (show t≤n by omega)
    have he : Nat.card G=∏i : Fin t,(Fintype.card K^t-Fintype.card K^i.val) :=
      fullRowRank_card (Nat.le_refl t)
    rw [← he] at hd
    exact_mod_cast hd
  have hm := (mul_le_mul_of_nonneg_left hg
    (show (0 : ℝ)≤Nat.card (IsotropicSubspace σ B t) by positivity)).trans hi
  rw [descending_exponent t n ht,pow_add] at hm
  have hp : (0 : ℝ)<(Fintype.card K : ℝ)^(t*t) := by positivity
  nlinarith

end Mathproof.Problem18IsotropicCountBound20260930
end

-- Module 533/1686: Mathproof.Meta.Problem18GeneralIsotropicPrimaryUnion20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18GeneralIsotropicPrimaryUnion20261001
noncomputable section
open Classical Module Polynomial
open scoped BigOperators
open Mathproof.Problem18IsotropicPrimaryOccurrence20260930
open Mathproof.Problem18IsotropicRestrictionUniform20260930
open Mathproof.Problem18FullSelfAdjointCoordinates20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18IsotropicSubspaceCount20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ} (τ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

local instance finiteEnd : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective

abbrev IsoSpace (B : (Fin n → K) →ₛₗ[τ.toRingHom] (Fin n → K) →ₗ[K] K) (d : ℕ) :=
  IsotropicSubspace τ B d

def IsotropicPrimaryEvent (B : (Fin n → K) →ₛₗ[τ.toRingHom] (Fin n → K) →ₗ[K] K) (h : K[X])
    (S : selfAdjointSpace τ B) : Prop :=
  ∃ W : IsoSpace τ B h.natDegree,∃ hW : Preserves W.val S.val,(S.val.restrict hW).charpoly=h

/-- The actual isotropic witness event is covered by its finite marked fibers. -/
theorem event_card_le_sum (B : (Fin n → K) →ₛₗ[τ.toRingHom] (Fin n → K) →ₗ[K] K) (h : K[X]) :
    Nat.card {S : selfAdjointSpace τ B // IsotropicPrimaryEvent τ B h S} ≤
      ∑ W : IsoSpace τ B h.natDegree,
        Nat.card {T : preservingSpace τ B W.val //
          (restriction τ B W.val T).charpoly=h} := by
  let X := (W : IsoSpace τ B h.natDegree) ×
    {T : preservingSpace τ B W.val //
      (restriction τ B W.val T).charpoly=h}
  let f : X → {S : selfAdjointSpace τ B // IsotropicPrimaryEvent τ B h S} :=
    fun x => ⟨x.2.val.val,⟨x.1,x.2.val.property,x.2.property⟩⟩
  have hf : Function.Surjective f := by
    intro S
    obtain ⟨W,hW,hchar⟩ := S.property
    exact ⟨⟨W,⟨⟨S.val,hW⟩,hchar⟩⟩,rfl⟩
  simpa only [X,Nat.card_sigma] using Nat.card_le_card_of_surjective f hf

private theorem exponent_identity (d n : ℕ) (hd : 2*d≤n) :
    d.choose 2+d*(n-2*d)+d=d*(n-d)-d.choose 2 := by
  have ht : 2*d.choose 2+d=d*d := by
    clear hd n
    induction d with
    | zero => norm_num
    | succ d ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; nlinarith
  have h1 := Nat.sub_add_cancel hd
  have h2 := Nat.sub_add_cancel (show d≤n by omega)
  have h3 : d.choose 2 ≤ d*(n-d) := by nlinarith
  have h4 := Nat.sub_add_cancel h3
  nlinarith

/-- Actual isotropic irreducible occurrence pays every independent diagonal coordinate. -/
theorem isotropic_primary_union_bound (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : (Fin n → K) →ₛₗ[τ.toRingHom] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y,B y x=eps*τ (B x y))
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h) (hd : 2*h.natDegree≤n) :
    (Nat.card {S : selfAdjointSpace τ B // IsotropicPrimaryEvent τ B h S} : ℝ)*
      (Nat.card (diagonalSpace τ eps) : ℝ)^h.natDegree ≤ 8*Nat.card (selfAdjointSpace τ B) := by
  let d := h.natDegree
  let N := d*(n-d)-d.choose 2
  have hw (W : IsoSpace τ B d) : W.val ≤ W.val.orthogonalBilin B :=
    fun y hy x hx => W.property.2 x hx y hy
  have hf (W : IsoSpace τ B d) :
      (Nat.card {T : preservingSpace τ B W.val //
        (restriction τ B W.val T).charpoly=h} : ℝ)*
          ((Nat.card (diagonalSpace τ eps) : ℝ)^d*(Nat.card K : ℝ)^N) ≤
            2*Nat.card (selfAdjointSpace τ B) := by
    have hc := isotropic_primary_card_mul_le τ eps hτ heps B hB hsym
      W.val (hw W) h hm hi
    rw [W.property.1] at hc
    have he : Nat.card K^d*(Nat.card K^(d.choose 2+d*(n-2*d))*Nat.card (diagonalSpace τ eps)^d)=
        Nat.card (diagonalSpace τ eps)^d*Nat.card K^N := by
      dsimp only [N]
      rw [←exponent_identity d n hd,pow_add]
      ring
    change Nat.card {T : preservingSpace τ B W.val // (restriction τ B W.val T).charpoly=h} *
      (Nat.card K^d*(Nat.card K^(d.choose 2+d*(n-2*d))*Nat.card (diagonalSpace τ eps)^d)) ≤ _ at hc
    rw [he] at hc
    exact_mod_cast hc
  have hu := event_card_le_sum τ B h
  have hsum :
      (Nat.card {S : selfAdjointSpace τ B // IsotropicPrimaryEvent τ B h S} : ℝ)*
        ((Nat.card (diagonalSpace τ eps) : ℝ)^d*(Nat.card K : ℝ)^N) ≤
          (Nat.card (IsoSpace τ B d) : ℝ)*(2*Nat.card (selfAdjointSpace τ B)) := by
    have hr : (Nat.card {S : selfAdjointSpace τ B // IsotropicPrimaryEvent τ B h S} : ℝ) ≤
        ∑ W : IsoSpace τ B d,(Nat.card {T : preservingSpace τ B W.val //
          (restriction τ B W.val T).charpoly=h} : ℝ) := by exact_mod_cast hu
    calc
      _ ≤ (∑ W : IsoSpace τ B d,(Nat.card {T : preservingSpace τ B W.val //
          (restriction τ B W.val T).charpoly=h} : ℝ))*
            ((Nat.card (diagonalSpace τ eps) : ℝ)^d*(Nat.card K : ℝ)^N) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = ∑ W : IsoSpace τ B d,(Nat.card {T : preservingSpace τ B W.val //
          (restriction τ B W.val T).charpoly=h} : ℝ)*
            ((Nat.card (diagonalSpace τ eps) : ℝ)^d*(Nat.card K : ℝ)^N) := Finset.sum_mul ..
      _ ≤ ∑ _W : IsoSpace τ B d,2*(Nat.card (selfAdjointSpace τ B) : ℝ) :=
        Finset.sum_le_sum (fun W _ => hf W)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  have hg : (Nat.card (IsoSpace τ B d) : ℝ) ≤ 4*(Nat.card K : ℝ)^N := by
    simpa only [Nat.card_eq_fintype_card] using
      Mathproof.Problem18IsotropicCountBound20260930.isotropic_card_bound τ B hB d hd
  have ht := hsum.trans (mul_le_mul_of_nonneg_right hg (by positivity))
  have hq : 0<(Nat.card K : ℝ) := by exact_mod_cast (Nat.card_pos (α := K))
  have hp : 0<(Nat.card K : ℝ)^N := pow_pos hq _
  apply le_of_mul_le_mul_right (a := (Nat.card K : ℝ)^N) _ hp
  nlinarith

end
end Mathproof.Problem18GeneralIsotropicPrimaryUnion20261001
end

-- Module 534/1686: Mathproof.Meta.Problem18SimplePrimaryWitness20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false

namespace Mathproof.Problem18SimplePrimaryWitness20260930
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PfaffianSimplePrimaryModule20260930
open Mathproof.Problem18PrimaryTraceBoundary20260930
open Mathproof.Problem18PrimaryTraceCount20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Meta.Problem18SpectralBlocks20260930
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

/-- Every irreducible characteristic factor supplies an actual simple submodule,
even when the full characteristic polynomial has repeated factors. -/
theorem exists_simple_embedding (S : Module.End K V) (h : K[X])
    (hi : Irreducible h) (hd : h ∣ S.charpoly) :
    ∃ j : AdjoinRoot h →ₗ[K] V,Function.Injective j ∧
      ∀ x,j (AdjoinRoot.root h*x)=S (j x) := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  let W := LinearMap.ker (Polynomial.aeval S h)
  let T := S.restrict (primary_kernel_invariant S h)
  have hz : Polynomial.aeval T h=0 := primary_restriction_annihilated S h
  letI := simplePrimaryModule T h hz
  letI : IsScalarTower K (AdjoinRoot h) W := simplePrimaryScalarTower T h hz
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (primary_kernel_ne_bot S h hi hd)
  obtain ⟨v,hv⟩ := exists_ne (0:W)
  let j : AdjoinRoot h →ₗ[K] V :=
    W.subtype.comp ((LinearMap.toSpanSingleton (AdjoinRoot h) W v).restrictScalars K)
  have hj : Function.Injective j := W.subtype_injective.comp
    (smul_left_injective (AdjoinRoot h) hv)
  refine ⟨j,hj,?_⟩
  intro x
  change (((AdjoinRoot.root h*x) • v : W) : V)=S ((x • v : W) : V)
  rw [mul_smul,root_smul_eq T h hz]
  rfl

/-- The actual simple submodule has its constructed trace coefficient. -/
theorem exists_simple_trace_embedding (S : Module.End K V) (h : K[X])
    (hi : Irreducible h) (hd : h ∣ S.charpoly) (B : LinearMap.BilinForm K V)
    (hS : IsSelfAdjointFor B S) :
    ∃ (j : AdjoinRoot h →ₗ[K] V) (c : AdjoinRoot h),Function.Injective j ∧
      (∀ x,j (AdjoinRoot.root h*x)=S (j x)) ∧
      ∀ x y,B (j x) (j y)=Algebra.trace K (AdjoinRoot h) (c*x*y) := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  letI : FiniteDimensional K (AdjoinRoot h) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  obtain ⟨j,hj,hcomm⟩ := exists_simple_embedding S h hi hd
  let C : LinearMap.BilinForm K (AdjoinRoot h) := B.comp j j
  have ha : ∀ x y,C (AdjoinRoot.root h*x) y=C x (AdjoinRoot.root h*y) := by
    intro x y
    change B (j (AdjoinRoot.root h*x)) (j y)=B (j x) (j (AdjoinRoot.root h*y))
    rw [hcomm,hcomm]
    exact hS _ _
  have hb := balanced_of_generator C (AdjoinRoot.root h) (AdjoinRoot.adjoinRoot_eq_top (f := h)) ha
  exact ⟨j,traceCoefficient C,hj,hcomm,balanced_trace_representation C hb⟩

/-- A simple trace block is either regular or totally isotropic, with no ambient nondegeneracy assumption. -/
theorem trace_embedding_range_dichotomy {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (B : LinearMap.BilinForm K V) (j : E →ₗ[K] V) (c : E)
    (hc : ∀ x y,B (j x) (j y)=Algebra.trace K E (c*x*y)) :
    LinearMap.range j ⊓ (LinearMap.range j).orthogonalBilin B=⊥ ∨
      LinearMap.range j ≤ (LinearMap.range j).orthogonalBilin B := by
  by_cases hz : c=0
  · right
    intro v hv
    obtain ⟨y,rfl⟩ := hv
    intro w hw
    obtain ⟨x,rfl⟩ := hw
    rw [hc,hz,zero_mul,zero_mul,map_zero]
  · left
    apply le_antisymm ?_ bot_le
    intro v hv
    obtain ⟨x,rfl⟩ := hv.1
    have hx : x=0 := (scalarTraceForm_nondegenerate (K := K) c hz).2 x (by
      intro y
      change Algebra.trace K E (c*y*x)=0
      rw [← hc]
      exact hv.2 (j y) ⟨y,rfl⟩)
    change j x=0
    rw [hx,map_zero]

/-- The selected simple subspace carries the actual irreducible characteristic polynomial. -/
theorem simple_primary_charpoly_witness (S : Module.End K V) (h : K[X])
    (hm : h.Monic) (hi : Irreducible h) (hd : h ∣ S.charpoly)
    (B : LinearMap.BilinForm K V) (hS : IsSelfAdjointFor B S) :
    ∃ (W : Submodule K V) (hW : Preserves W S),
      Module.finrank K W=h.natDegree ∧ (S.restrict hW).charpoly=h ∧
        (W ⊓ W.orthogonalBilin B=⊥ ∨ W ≤ W.orthogonalBilin B) := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  letI : FiniteDimensional K (AdjoinRoot h) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  obtain ⟨j,c,hj,hcomm,htrace⟩ := exists_simple_trace_embedding S h hi hd B hS
  let W := LinearMap.range j
  have hW : Preserves W S := by
    intro v hv
    obtain ⟨x,rfl⟩ := hv
    exact ⟨AdjoinRoot.root h*x,hcomm x⟩
  let e : AdjoinRoot h ≃ₗ[K] W := LinearEquiv.ofInjective j hj
  have he : e.conj (LinearMap.mulLeft K (AdjoinRoot.root h))=S.restrict hW := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change j (AdjoinRoot.root h*e.symm x)=S x.val
    rw [hcomm]
    exact congrArg S (congrArg Subtype.val (e.apply_symm_apply x))
  refine ⟨W,hW,?_,?_,trace_embedding_range_dichotomy B j c htrace⟩
  · rw [← e.finrank_eq]
    exact finrank_quotient_span_eq_natDegree
  · rw [← he,LinearEquiv.charpoly_conj]
    exact Mathproof.Problem18IrreducibleOperatorCard20260930.root_mul_charpoly h hm
end
end Mathproof.Problem18SimplePrimaryWitness20260930
end

-- Module 535/1686: Mathproof.Meta.Problem18SimpleSesquilinearWitness20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SimpleSesquilinearWitness20261001
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18SimplePrimaryWitness20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K E V : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V]
set_option backward.isDefEq.respectTransparency false

/-- The radical of a generator-balanced simple field block is zero or the whole block. -/
theorem balanced_simple_dichotomy (σ : K ≃+* K)
    (C : E →ₛₗ[σ.toRingHom] E →ₗ[K] K) (t : E)
    (ht : Algebra.adjoin K ({t} : Set E)=⊤)
    (hc : ∀ x y,C (t*x) y=C x (t*y)) :
    C.SeparatingRight ∨ ∀ x y,C x y=0 := by
  by_cases hs : C.SeparatingRight
  · exact Or.inl hs
  · right
    simp only [LinearMap.SeparatingRight] at hs
    push Not at hs
    obtain ⟨v,hv,hv0⟩ := hs
    have hz (z : E) : ∀ w : E,(∀ x,C x w=0) → ∀ x,C x (z*w)=0 := by
      have hmem : z∈Algebra.adjoin K ({t} : Set E) := by rw [ht]; trivial
      induction hmem using Algebra.adjoin_induction with
      | mem z hz =>
        have he : z=t := Set.mem_singleton_iff.mp hz
        subst z
        intro w hw x
        rw [←hc]
        exact hw _
      | algebraMap a =>
        intro w hw x
        rw [←Algebra.smul_def,map_smul,hw,smul_zero]
      | add a b ha hb ia ib =>
        intro w hw x
        rw [add_mul,map_add,ia w hw,ib w hw,add_zero]
      | mul a b ha hb ia ib =>
        intro w hw x
        rw [mul_assoc]
        exact ia (b*w) (ib w hw) x
    intro x y
    have h := hz (y/v) v hv x
    simpa only [div_mul_cancel₀ _ hv0] using h

/-- Actual simple invariant subspaces are regular or totally isotropic for any coefficient twist. -/
theorem simple_primary_charpoly_witness [Fintype K] [FiniteDimensional K V]
    (σ : K ≃+* K) (S : Module.End K V) (h : K[X])
    (hm : h.Monic) (hi : Irreducible h) (hd : h ∣ S.charpoly)
    (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    (hS : ∀ x y,B (S x) y=B x (S y)) :
    ∃ (W : Submodule K V) (hW : Preserves W S),
      Module.finrank K W=h.natDegree ∧ (S.restrict hW).charpoly=h ∧
        (W ⊓ W.orthogonalBilin B=⊥ ∨ W ≤ W.orthogonalBilin B) := by
  letI : Fact (Irreducible h) := ⟨hi⟩
  letI : FiniteDimensional K (AdjoinRoot h) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  obtain ⟨j,hj,hcomm⟩ := exists_simple_embedding S h hi hd
  let C : (AdjoinRoot h) →ₛₗ[σ.toRingHom] (AdjoinRoot h) →ₗ[K] K := (B.comp j).compl₂ j
  have hbal : ∀ x y,C (AdjoinRoot.root h*x) y=C x (AdjoinRoot.root h*y) := by
    intro x y
    change B (j (AdjoinRoot.root h*x)) (j y)=B (j x) (j (AdjoinRoot.root h*y))
    rw [hcomm,hcomm]
    exact hS _ _
  have hsplit := balanced_simple_dichotomy σ C (AdjoinRoot.root h)
    (AdjoinRoot.adjoinRoot_eq_top (f:=h)) hbal
  let W := LinearMap.range j
  have hW : Preserves W S := by
    intro v hv
    obtain ⟨x,rfl⟩ := hv
    exact ⟨AdjoinRoot.root h*x,hcomm x⟩
  let e : AdjoinRoot h ≃ₗ[K] W := LinearEquiv.ofInjective j hj
  have he : e.conj (LinearMap.mulLeft K (AdjoinRoot.root h))=S.restrict hW := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change j (AdjoinRoot.root h*e.symm x)=S x.val
    rw [hcomm]
    exact congrArg S (congrArg Subtype.val (e.apply_symm_apply x))
  refine ⟨W,hW,?_,?_,?_⟩
  · rw [←e.finrank_eq]
    exact finrank_quotient_span_eq_natDegree
  · rw [←he,LinearEquiv.charpoly_conj]
    exact Mathproof.Problem18IrreducibleOperatorCard20260930.root_mul_charpoly h hm
  · rcases hsplit with hs|hz
    · left
      apply le_antisymm ?_ bot_le
      intro v hv
      obtain ⟨x,rfl⟩ := hv.1
      have hx : x=0 := hs x (fun y => hv.2 (j y) ⟨y,rfl⟩)
      change j x=0
      rw [hx,map_zero]
    · right
      intro v hv
      obtain ⟨x,rfl⟩ := hv
      intro w hw
      obtain ⟨y,rfl⟩ := hw
      exact hz y x

end
end Mathproof.Problem18SimpleSesquilinearWitness20261001
end

-- Module 536/1686: Mathproof.Meta.Problem18PrimaryWitnessTransport20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18PrimaryWitnessTransport20261001
noncomputable section
open Classical Module Polynomial
open Mathproof.Problem18AnchorInvariant20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

/-- Transport actual invariant restriction data along an actual linear coordinate equivalence. -/
theorem restriction_transport (e : V ≃ₗ[K] W) (S : Module.End K V)
    (U : Submodule K V) (hU : Preserves U S) :
    ∃ hZ : Preserves (U.map e.toLinearMap) (e.conj S),
      ((e.conj S).restrict hZ).charpoly=(S.restrict hU).charpoly := by
  have hZ : Preserves (U.map e.toLinearMap) (e.conj S) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨S x,hU x hx,?_⟩
    simp only [LinearEquiv.conj_apply_apply,e.symm_apply_apply,LinearEquiv.coe_coe]
  let E := e.submoduleMap U
  have he : E.conj (S.restrict hU)=(e.conj S).restrict hZ := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.surjective y
    apply Subtype.ext
    change e ((S.restrict hU) (E.symm (E x)))=(e.conj S) (e x.val)
    rw [E.symm_apply_apply]
    simp only [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
    rfl
  exact ⟨hZ,by rw [←he,LinearEquiv.charpoly_conj]⟩

/-- Isotropy is preserved by actual form coordinates. -/
theorem isotropic_transport (σ : K ≃+* K)
    (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K) (C : W →ₛₗ[σ.toRingHom] W →ₗ[K] K)
    (e : V ≃ₗ[K] W) (he : ∀ x y,C (e x) (e y)=B x y)
    (U : Submodule K V) (hU : U≤U.orthogonalBilin B) :
    U.map e.toLinearMap≤(U.map e.toLinearMap).orthogonalBilin C := by
  intro y hy x hx
  obtain ⟨y,hy,rfl⟩ := hy
  obtain ⟨x,hx,rfl⟩ := hx
  exact (he x y).trans (hU hy x hx)

end
end Mathproof.Problem18PrimaryWitnessTransport20261001
end

-- Module 537/1686: Mathproof.Meta.Problem18BilinearAnchorTransport20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BilinearAnchorTransport20260930
open scoped BigOperators
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def form (e : V ≃ₗ[K] W) (B : LinearMap.BilinForm K V) : LinearMap.BilinForm K W :=
  B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap

@[simp] theorem form_apply (e : V ≃ₗ[K] W) (B : LinearMap.BilinForm K V) (x y : W) :
    form e B x y=B (e.symm x) (e.symm y) := rfl

theorem form_nondegenerate (e : V ≃ₗ[K] W) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) : (form e B).Nondegenerate := by
  constructor
  · intro x hx
    apply e.symm.injective
    have hh : e.symm x=0 := hB.1 _ (fun y => by simpa using hx (e y))
    simpa using hh
  · intro x hx
    apply e.symm.injective
    have hh : e.symm x=0 := hB.2 _ (fun y => by simpa using hx (e y))
    simpa using hh

theorem selfAdjoint_iff (e : V ≃ₗ[K] W) (B : LinearMap.BilinForm K V) (T : Module.End K V) :
    IsSelfAdjointFor B T ↔ IsSelfAdjointFor (form e B) (e.conj T) := by
  constructor
  · intro h x y
    simpa only [form_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] using
      h (e.symm x) (e.symm y)
  · intro h x y
    have hh := h (e x) (e y)
    simpa only [form_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] using hh

noncomputable def operatorEquiv (e : V ≃ₗ[K] W) (B : LinearMap.BilinForm K V) :
    BilinearSelfAdjoint B ≃ BilinearSelfAdjoint (form e B) :=
  Equiv.subtypeEquiv e.conj.toEquiv (selfAdjoint_iff e B)

noncomputable def columnEquiv (e : V ≃ₗ[K] W) (m : ℕ) :
    (Fin m → V×V) ≃ (Fin m → W×W) :=
  Equiv.piCongrRight (fun _ => e.toEquiv.prodCongr e.toEquiv)

@[simp] theorem columnEquiv_apply (e : V ≃ₗ[K] W) {m : ℕ} (u : Fin m → V×V) (i : Fin m) :
    columnEquiv e m u i=(e (u i).1,e (u i).2) := rfl

end Mathproof.Problem18BilinearAnchorTransport20260930
end

-- Module 538/1686: Mathproof.Meta.Problem18HermitianAnchorTransport20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianAnchorTransport20260930
open scoped BigOperators
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
variable {K V W : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def form (e : V ≃ₗ[K] W) (B : HermitianForm (K := K) (V := V)) : HermitianForm (K := K) (V := W) where
  toFun x := (B (e.symm x)).comp e.symm.toLinearMap
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp only [map_smul,map_smulₛₗ,LinearMap.comp_apply,LinearMap.smul_apply]

@[simp] theorem form_apply (e : V ≃ₗ[K] W) (B : HermitianForm (K := K) (V := V)) (x y : W) :
    form e B x y=B (e.symm x) (e.symm y) := rfl

theorem form_nondegenerate (e : V ≃ₗ[K] W) (B : HermitianForm (K := K) (V := V))
    (hB : B.Nondegenerate) : (form e B).Nondegenerate := by
  constructor
  · intro x hx
    apply e.symm.injective
    have hh : e.symm x=0 := hB.1 _ (fun y => by simpa using hx (e y))
    simpa using hh
  · intro x hx
    apply e.symm.injective
    have hh : e.symm x=0 := hB.2 _ (fun y => by simpa using hx (e y))
    simpa using hh

theorem form_isSymm (e : V ≃ₗ[K] W) (B : HermitianForm (K := K) (V := V))
    (hB : B.IsSymm) : (form e B).IsSymm := by
  constructor
  intro x y
  exact hB.eq (e.symm x) (e.symm y)

theorem selfAdjoint_iff (e : V ≃ₗ[K] W) (B : HermitianForm (K := K) (V := V)) (T : Module.End K V) :
    HermitianSelfAdjoint B T ↔ HermitianSelfAdjoint (form e B) (e.conj T) := by
  constructor
  · intro h x y
    simpa only [form_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] using
      h (e.symm x) (e.symm y)
  · intro h x y
    have hh := h (e x) (e y)
    simpa only [form_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] using hh

noncomputable def operatorEquiv (e : V ≃ₗ[K] W) (B : HermitianForm (K := K) (V := V)) :
    HermitianSelfAdjointSpace B ≃ HermitianSelfAdjointSpace (form e B) :=
  Equiv.subtypeEquiv e.conj.toEquiv (selfAdjoint_iff e B)

noncomputable def columnEquiv (e : V ≃ₗ[K] W) (m : ℕ) :
    (Fin m → V×V) ≃ (Fin m → W×W) :=
  Equiv.piCongrRight (fun _ => e.toEquiv.prodCongr e.toEquiv)

@[simp] theorem columnEquiv_apply (e : V ≃ₗ[K] W) {m : ℕ} (u : Fin m → V×V) (i : Fin m) :
    columnEquiv e m u i=(e (u i).1,e (u i).2) := rfl

end Mathproof.Problem18HermitianAnchorTransport20260930
end

-- Module 539/1686: Mathproof.Meta.Problem18HermitianIsotropicOccurrence20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianIsotropicOccurrence20261001
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18PrimaryWitnessTransport20261001
open Mathproof.Problem18FullSelfAdjointCoordinates20260930
open Mathproof.Problem18HermitianAnchorTransport20260930
variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

def IsotropicOccurrence (B : V →ₗ⋆[K] V →ₗ[K] K) (h : K[X])
    (S : SelfAdjointOperators (starRingAut : K ≃+* K) B) : Prop :=
  ∃ (U : Submodule K V) (hU : Preserves U S.val),
    Module.finrank K U=h.natDegree ∧ (S.val.restrict hU).charpoly=h ∧ U≤U.orthogonalBilin B

/-- Actual isotropic irreducible occurrence in arbitrary Hermitian coordinates. -/
theorem isotropic_occurrence_bound
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h) (hd : 2*h.natDegree≤Module.finrank K V) :
    (Nat.card {S : SelfAdjointOperators (starRingAut : K ≃+* K) B // IsotropicOccurrence B h S} : ℝ)*
      (Nat.card F : ℝ)^h.natDegree ≤
        8*Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B) := by
  let σ : K ≃+* K := starRingAut
  let n := Module.finrank K V
  let e := (Module.finBasis K V).equivFun
  let C := form e B
  have hC : C.IsSymm := form_isSymm e B hB
  have hnC : C.Nondegenerate := form_nondegenerate e B hnB
  let E := operatorEquiv e B
  let X := {S : SelfAdjointOperators σ B // IsotropicOccurrence B h S}
  let Y := {S : Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace σ C //
    Mathproof.Problem18GeneralIsotropicPrimaryUnion20261001.IsotropicPrimaryEvent σ C h S}
  let f : X → Y := fun S => ⟨E S.val,by
    obtain ⟨U,hU,hdu,hcu,hiu⟩ := S.property
    obtain ⟨hZ,hχ⟩ := restriction_transport e S.val.val U hU
    let Z := U.map e.toLinearMap
    have hzdim : Module.finrank K Z=h.natDegree := (e.submoduleMap U).finrank_eq.symm.trans hdu
    have hziso : Z≤Z.orthogonalBilin C := isotropic_transport σ B C e
      (fun x y => by
        change B (e.symm (e x)) (e.symm (e y))=B x y
        rw [e.symm_apply_apply,e.symm_apply_apply]) U hiu
    refine ⟨⟨Z,hzdim,?_⟩,hZ,hχ.trans hcu⟩
    intro x hx y hy
    exact hziso hy x hx⟩
  have hf : Function.Injective f := by
    intro S T he
    apply Subtype.ext
    apply E.injective
    exact congrArg Subtype.val he
  have hcount := Nat.card_le_card_of_injective f hf
  have hb := Mathproof.Problem18GeneralIsotropicPrimaryUnion20261001.isotropic_primary_union_bound
    σ (1:K) star_involutive (by simp) C hnC (fun x y => by
      change C y x=1*star (C x y)
      simpa only [one_mul,starRingEnd_apply] using (hC.eq x y).symm)
    h hm hi hd
  have hne := Mathproof.Problem18HermitianFixedPrimaryBoundary20260930.quadratic_star_ne_one hcard hstar
  rw [diagonalSpace_quadratic_card σ star_involutive hne (Nat.card F) hcard] at hb
  have hs : Nat.card (Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace σ C)=
      Nat.card (SelfAdjointOperators σ B) := (Nat.card_congr E).symm
  rw [hs] at hb
  have hr : (Nat.card X : ℝ)≤Nat.card Y := by exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans hb
end
end Mathproof.Problem18HermitianIsotropicOccurrence20261001
end

-- Module 540/1686: Mathproof.Meta.Problem18HermitianRegularMarking20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18HermitianRegularMarking20261001
noncomputable section
open Classical Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralForgetCoordinates20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {F K V W : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

/-- Every actual regular invariant block produces a marking in the fixed Hermitian model,
without a simple-spectrum or residual-coprimality hypothesis. -/
theorem regular_marking_of_subspace
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (hsA : (sumForm (starRingAut : K ≃+* K) B C).IsSymm)
    (hnA : (sumForm (starRingAut : K ≃+* K) B C).Nondegenerate)
    (f : K[X]) (hd : Module.finrank K V=f.natDegree)
    (T : SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C))
    (U : Submodule K (V×W)) (hU : Preserves U T.val)
    (hnU : ((sumForm (starRingAut : K ≃+* K) B C).domRestrict₁₂ U U).SeparatingLeft)
    (hR : (T.val.restrict hU).charpoly=f) :
    Nonempty (SpectralMarkings (starRingAut : K ≃+* K) B C f T) := by
  let σ : K ≃+* K := starRingAut
  let A := sumForm σ B C
  let Z := U.orthogonalBilin A
  have hcomp : IsCompl U Z := Problem18HermitianRegularWitt20260929.regular_isCompl
    hcard hstar A hsA U hnU
  have hnZ : (A.domRestrict₁₂ Z Z).SeparatingLeft :=
    Problem18HermitianRegularWitt20260929.orthogonal_restrict_separatingLeft A hsA hnA.1 U hcomp
  let R := T.val.restrict hU
  have hdU : Module.finrank K V=Module.finrank K U := by
    rw [hd,←hR,LinearMap.charpoly_natDegree]
  have hdZ : Module.finrank K W=Module.finrank K Z := by
    have hh := (Submodule.prodEquivOfIsCompl U Z hcomp).finrank_eq
    rw [Module.finrank_prod,Module.finrank_prod,←hdU] at hh
    omega
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar B (A.domRestrict₁₂ U U) hB (hsA.domRestrict U) hnB.1 hnU hdU
  obtain ⟨k,hk⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar C (A.domRestrict₁₂ Z Z) hC (hsA.domRestrict Z) hnC.1 hnZ hdZ
  let E := Submodule.prodEquivOfIsCompl U Z hcomp
  have hE (x y : U×Z) : A (E x) (E y)=A x.1.val y.1.val+A x.2.val y.2.val := by
    change A (x.1.val+x.2.val) (y.1.val+y.2.val)=_
    have hfg : A x.1.val y.2.val=0 := y.2.property x.1.val x.1.property
    have hgf' : A x.2.val y.1.val=0 := hsA.isRefl.eq_zero (x.2.property y.1.val y.1.property)
    simp only [map_add,LinearMap.add_apply,hfg,hgf',add_zero,zero_add]
  let Q : Isometries σ A := ⟨(e.prodCongr k).trans E,by
    intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hE]
    exact congrArg₂ (·+·) (he x.1 y.1) (hk x.2 y.2)⟩
  let S : SelfAdjointOperators σ B := ⟨e.symm.conj R,by
    intro x y
    rw [←he,←he]
    change A ((e (e.symm (R (e x)))):V×W) (e y) =
      A (e x) ((e (e.symm (R (e y)))):V×W)
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact T.property (e x) (e y)⟩
  let j := restrictionToOrbit σ B C Q
  refine ⟨⟨j,⟨S,?_,?_⟩⟩⟩
  · change (e.symm.conj R).charpoly=f
    rw [LinearEquiv.charpoly_conj,hR]
  · intro x
    have hj (z : V) : j.val z=(e z).val := by
      change E (e z,k 0)=(e z).val
      rw [map_zero]
      change (e z).val+0=(e z).val
      exact add_zero _
    rw [hj,hj]
    change T.val (e x).val=(e (e.symm (R (e x)))).val
    rw [e.apply_symm_apply]
    rfl
end
end Mathproof.Problem18HermitianRegularMarking20261001
end

-- Module 541/1686: Mathproof.Meta.Problem18HermitianOccurrenceBound20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianOccurrenceBound20261001
noncomputable section
open Classical Module Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralOccurrenceCount20261001
open Mathproof.Problem18HermitianIsotropicOccurrence20261001
open Mathproof.Problem18InvolutionNorm20260930
variable {K V W : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

theorem sum_symmetric
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hC : C.IsSymm) :
    (sumForm (starRingAut : K ≃+* K) B C).IsSymm := by
  constructor
  intro x y
  change star (B x.1 y.1+C x.2 y.2)=B y.1 x.1+C y.2 x.2
  rw [star_add]
  exact congrArg₂ (·+·) (hB.eq x.1 y.1) (hC.eq x.2 y.2)

theorem sum_nondegenerate
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hnB : B.Nondegenerate) (hnC : C.Nondegenerate) :
    (sumForm (starRingAut : K ≃+* K) B C).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply hnB.1
      intro y
      have hh := hx (y,0)
      change B x.1 y+C x.2 0=0 at hh
      simpa using hh
    · apply hnC.1
      intro y
      have hh := hx (0,y)
      change B x.1 0+C x.2 y=0 at hh
      simpa using hh
  · intro x hx
    apply Prod.ext
    · apply hnB.2
      intro y
      have hh := hx (y,0)
      change B y x.1+C 0 x.2=0 at hh
      simpa using hh
    · apply hnC.2
      intro y
      have hh := hx (0,y)
      change B 0 x.1+C y x.2=0 at hh
      simpa using hh

private theorem event_union_card_m0540 {X : Type*} [Finite X] (A P Q : X→Prop)
    (h : ∀ x,A x→P x∨Q x) : Nat.card {x//A x}≤Nat.card {x//P x}+Nat.card {x//Q x} := by
  let f : {x//A x} → Sum {x//P x} {x//Q x} := fun x =>
    if hp : P x.val then Sum.inl ⟨x.val,hp⟩ else Sum.inr ⟨x.val,(h x.val x.property).resolve_left hp⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hh := congrArg (Sum.elim (fun z : {x//P x}=>z.val) (fun z : {x//Q x}=>z.val)) he
    by_cases hx : P x.val <;> by_cases hy : P y.val <;> simpa [f,hx,hy] using hh
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hf

/-- Uniform actual irreducible occurrence bound in a genuine Hermitian direct sum.
The estimate includes repeated primary factors and both regular and isotropic witnesses. -/
theorem sum_occurrence_bound
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : Module.finrank K V=h.natDegree) (hc : h.natDegree≤Module.finrank K W) :
    (Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C) //
      h∣T.val.charpoly} : ℝ)*(Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^h.natDegree ≤
    11*Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let σ : K ≃+* K := starRingAut
  let A := sumForm σ B C
  have hsA : A.IsSymm := sum_symmetric B C hB hC
  have hnA : A.Nondegenerate := sum_nondegenerate B C hnB hnC
  letI : Finite (V×W) := Finite.of_injective (Module.finBasis K (V×W)).equivFun
    (Module.finBasis K (V×W)).equivFun.injective
  letI : Finite (Module.End K (V×W)) := Finite.of_injective
    (fun T : Module.End K (V×W) => (T : (V×W)→(V×W))) DFunLike.coe_injective
  have hcover (T : SelfAdjointOperators σ A) (ht : h∣T.val.charpoly) :
      Nonempty (Mathproof.Problem18SpectralForgetCoordinates20260930.SpectralMarkings σ B C h T) ∨
        IsotropicOccurrence A h T := by
    obtain ⟨U,hU,hdu,hχ,hreg|hiso⟩ :=
      Mathproof.Problem18SimpleSesquilinearWitness20261001.simple_primary_charpoly_witness
        σ T.val h hm hi ht A T.property
    · left
      have hnU : (A.domRestrict₁₂ U U).SeparatingLeft := by
        intro x hx
        apply Subtype.ext
        have hz : x.val∈U⊓U.orthogonalBilin A := ⟨x.property,fun y hy=>hsA.isRefl.eq_zero (hx ⟨y,hy⟩)⟩
        rw [hreg] at hz
        exact hz
      exact Mathproof.Problem18HermitianRegularMarking20261001.regular_marking_of_subspace
        (F:=F) hcard hstar B C hB hnB hC hnC hsA hnA h hd T U hU hnU hχ
    · exact Or.inr ⟨U,hU,hdu,hχ,hiso⟩
  have hu := event_union_card_m0540 (fun T : SelfAdjointOperators σ A=>h∣T.val.charpoly)
    (fun T=>Nonempty (Mathproof.Problem18SpectralForgetCoordinates20260930.SpectralMarkings σ B C h T))
    (IsotropicOccurrence A h) hcover
  have hr := Mathproof.Problem18HermitianOccurrenceScale20261001.regular_occurrence_bound
    hcard hstar B C hB hnB hC hnC hsA hnA (hi.natDegree_pos.trans_le hc) h hm hi hd
  have hs := isotropic_occurrence_bound (F:=F) hcard hstar A hsA hnA h hm hi
    (by rw [Module.finrank_prod,hd]; omega)
  have huR : (Nat.card {T : SelfAdjointOperators σ A // h∣T.val.charpoly} : ℝ) ≤
      (Nat.card (OccurrenceOperators σ B C h) : ℝ)+
        Nat.card {T : SelfAdjointOperators σ A // IsotropicOccurrence A h T} := by exact_mod_cast hu
  have hm' := mul_le_mul_of_nonneg_right huR (show (0:ℝ)≤(Nat.card F : ℝ)^h.natDegree by positivity)
  nlinarith [hm',hr,hs]

/-- Uniform irreducible-occurrence bound for the full actual Hermitian ensemble,
in arbitrary dimension and without a squarefree ambient-spectrum assumption. -/
theorem irreducible_occurrence_bound
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h) (hd : 2*h.natDegree≤Module.finrank K V) :
    (Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) B // h∣T.val.charpoly} : ℝ)*
      (Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^h.natDegree ≤
        11*Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let σ : K ≃+* K := starRingAut
  let d := h.natDegree
  let c := Module.finrank K V-d
  let D := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) d
  let C := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) c
  have hD : D.IsSymm := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_symm d
  have hC : C.IsSymm := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_symm c
  have hnD : D.Nondegenerate := by
    have hs := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_separating (K:=K) d
    exact ⟨hs,fun x hx=>hs x (fun y=>hD.isRefl.eq_zero (hx y))⟩
  have hnC : C.Nondegenerate := by
    have hs := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_separating (K:=K) c
    exact ⟨hs,fun x hx=>hs x (fun y=>hC.isRefl.eq_zero (hx y))⟩
  let A := sumForm σ D C
  have hA : A.IsSymm := sum_symmetric D C hD hC
  have hnA : A.Nondegenerate := sum_nondegenerate D C hnD hnC
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    (F:=F) hcard hstar B A hB hA hnB.1 hnA.1 (by
      rw [Module.finrank_prod]
      simp only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      dsimp only [c,d]
      omega)
  let E := Mathproof.Problem18HermitianSampleNormalization20261001.operatorIsometryEquiv B A e he
  have hχ (T : SelfAdjointOperators σ B) : (E T).val.charpoly=T.val.charpoly :=
    LinearEquiv.charpoly_conj e T.val
  have hcount : Nat.card {T : SelfAdjointOperators σ B // h∣T.val.charpoly}=
      Nat.card {T : SelfAdjointOperators σ A // h∣T.val.charpoly} :=
    Nat.card_congr (E.subtypeEquiv (fun T=>by rw [hχ]))
  have hsamples := Nat.card_congr E
  have hr := sum_occurrence_bound hcard hstar D C hD hnD hC hnC h hm hi
    (by simp [d]) (by simp only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]; dsimp only [c,d]; omega)
  rw [←hcount,←hsamples] at hr
  exact hr

end
end Mathproof.Problem18HermitianOccurrenceBound20261001
end

-- Module 542/1686: Mathproof.Meta.Problem18HermitianResidualOccurrence20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianResidualOccurrence20261001
noncomputable section
open Classical Module Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18HermitianOccurrenceBound20261001
open Mathproof.Problem18InvolutionNorm20260930
variable {K V : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

private theorem event_card_mono {X : Type*} [Finite X] (P Q : X→Prop)
    (h : ∀ x,P x→Q x) : Nat.card {x//P x}≤Nat.card {x//Q x} :=
  Nat.card_le_card_of_injective (fun x : {x//P x}=> (⟨x.val,h x.val x.property⟩ : {x//Q x}))
    (fun _ _ he=>Subtype.ext (congrArg (fun z : {x//Q x}=>z.val) he))

private theorem event_union_card_m0541 {X : Type*} [Finite X] (A P Q : X→Prop)
    (h : ∀ x,A x→P x∨Q x) : Nat.card {x//A x}≤Nat.card {x//P x}+Nat.card {x//Q x} := by
  let f : {x//A x} → Sum {x//P x} {x//Q x} := fun x =>
    if hp : P x.val then Sum.inl ⟨x.val,hp⟩ else Sum.inr ⟨x.val,(h x.val x.property).resolve_left hp⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hh := congrArg (Sum.elim (fun z : {x//P x}=>z.val) (fun z : {x//Q x}=>z.val)) he
    by_cases hx : P x.val <;> by_cases hy : P y.val <;> simpa [f,hx,hy] using hh
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hf

/-- A fixed-field irreducible has uniformly small actual residual-occurrence probability.
The weaker half-degree exponent simultaneously covers both parity branches. -/
theorem base_irreducible_residual_bound
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hi : Irreducible f)
    (hd : 2*f.natDegree≤Module.finrank K V) :
    (Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) B //
      ¬IsCoprime (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) T.val.charpoly} : ℝ)*
      (Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(f.natDegree/2) ≤
        22*Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let σ : K ≃+* K := starRingAut
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V => (T : V→V)) DFunLike.coe_injective
  have hne := Mathproof.Problem18HermitianFixedPrimaryBoundary20260930.quadratic_star_ne_one (F:=F) hcard hstar
  have hq : (1:ℝ)≤Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α:=F)))
  rcases Mathproof.Problem18UnitaryPolynomialSplit20260930.irreducible_parity_factorization
    σ star_involutive hne (Nat.card F) hcard f hm hi with ⟨ho,hfi⟩|⟨hev,g,hgm,hgi,hfac,hne',hdeg⟩
  · let p := f.map (algebraMap F K)
    have hh := irreducible_occurrence_bound hcard hstar B hB hnB p (hm.map _) hfi
      (by simpa only [p,hm.natDegree_map] using hd)
    have he := event_card_mono
      (fun T : SelfAdjointOperators σ B=>¬IsCoprime p T.val.charpoly)
      (fun T=>p∣T.val.charpoly) (fun T h=>by
        by_contra hn
        exact h (hfi.coprime_iff_not_dvd.mpr hn))
    have heR : (Nat.card {T : SelfAdjointOperators σ B // ¬IsCoprime p T.val.charpoly} : ℝ)≤
      Nat.card {T : SelfAdjointOperators σ B // p∣T.val.charpoly} := by exact_mod_cast he
    rw [hm.natDegree_map] at hh
    have hp := pow_le_pow_right₀ hq (Nat.div_le_self f.natDegree 2)
    have hm1 := mul_le_mul_of_nonneg_right heR (show (0:ℝ)≤(Nat.card F : ℝ)^(f.natDegree/2) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤Nat.card {T : SelfAdjointOperators σ B // p∣T.val.charpoly} by positivity)
    nlinarith [hm1,hm2,hh]
  · let r := g.map σ.toRingHom
    have hri : Irreducible r := (MulEquiv.irreducible_iff (Polynomial.mapEquiv σ).toMulEquiv).mpr hgi
    have hrm : r.Monic := hgm.map _
    have hgr : r.natDegree=g.natDegree := hgm.natDegree_map _
    have hhalf : f.natDegree/2=g.natDegree := by omega
    have hg := irreducible_occurrence_bound hcard hstar B hB hnB g hgm hgi (by omega)
    have hr := irreducible_occurrence_bound hcard hstar B hB hnB r hrm hri (by rw [hgr]; omega)
    rw [hgr] at hr
    have hu := event_union_card_m0541
      (fun T : SelfAdjointOperators σ B=>¬IsCoprime (f.map (algebraMap F K)) T.val.charpoly)
      (fun T=>g∣T.val.charpoly) (fun T=>r∣T.val.charpoly) (fun T ht=>by
        by_cases hg : g∣T.val.charpoly
        · exact Or.inl hg
        · right
          by_contra hr
          apply ht
          rw [hfac]
          exact (hgi.coprime_iff_not_dvd.mpr hg).mul_left (hri.coprime_iff_not_dvd.mpr hr))
    have huR : (Nat.card {T : SelfAdjointOperators σ B // ¬IsCoprime (f.map (algebraMap F K)) T.val.charpoly} : ℝ)≤
      (Nat.card {T : SelfAdjointOperators σ B // g∣T.val.charpoly} : ℝ)+
        Nat.card {T : SelfAdjointOperators σ B // r∣T.val.charpoly} := by exact_mod_cast hu
    have hu' := mul_le_mul_of_nonneg_right huR (show (0:ℝ)≤(Nat.card F : ℝ)^g.natDegree by positivity)
    rw [hhalf]
    nlinarith [hu',hg,hr]
end
end Mathproof.Problem18HermitianResidualOccurrence20261001
end

-- Module 543/1686: Mathproof.Meta.Problem18HermitianResidualUnion20261001
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18HermitianResidualUnion20261001
noncomputable section
open Classical Module Polynomial
open scoped BigOperators
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18BoundaryNormalizedFactors20260930
variable {K V : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

private theorem finite_union_scaled {X I : Type*} [Finite X] [Fintype I]
    (P : X→Prop) (Q : I→X→Prop) (hcover : ∀ x,P x→∃i,Q i x)
    (w s : ℝ) (hw : 0≤w) (hb : ∀ i,(Nat.card {x : X//Q i x}:ℝ)*w≤ s) :
    (Nat.card {x : X//P x}:ℝ)*w≤(Nat.card I:ℝ)*s := by
  let M : {x : X//P x} → ((i : I) × {x : X//Q i x}) := fun x =>
    ⟨Classical.choose (hcover x.val x.property),x.val,Classical.choose_spec (hcover x.val x.property)⟩
  have hM : Function.Injective M := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : (i : I) × {x : X//Q i x}=>z.2.val) he)
  have hc := Nat.card_le_card_of_injective M hM
  rw [Nat.card_sigma] at hc
  have hr : (Nat.card {x : X//P x}:ℝ)≤∑i:I,(Nat.card {x : X//Q i x}:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ (∑i:I,(Nat.card {x : X//Q i x}:ℝ))*w := mul_le_mul_of_nonneg_right hr hw
    _ = ∑i:I,(Nat.card {x : X//Q i x}:ℝ)*w := Finset.sum_mul ..
    _ ≤ ∑_i:I,s := Finset.sum_le_sum (fun i _=>hb i)
    _ = (Nat.card I:ℝ)*s := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

/-- The actual residual-coprimality error for an arbitrary squarefree selected product. -/
theorem residual_union_bound
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hs : Squarefree f)
    (D : ℕ) (hlo : ∀ j : FactorIndex f,D≤j.val.natDegree)
    (hhi : ∀ j : FactorIndex f,2*j.val.natDegree≤Module.finrank K V) :
    (Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) B //
      ¬IsCoprime (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) T.val.charpoly} : ℝ)*
      (Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(D/2) ≤
    22*Nat.card (FactorIndex f)*Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let σ : K ≃+* K := starRingAut
  let X := SelfAdjointOperators σ B
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V => (T : V→V)) DFunLike.coe_injective
  let P (T : X) := ¬IsCoprime (f.map (algebraMap F K)) T.val.charpoly
  let Q (j : FactorIndex f) (T : X) := ¬IsCoprime (j.val.map (algebraMap F K)) T.val.charpoly
  have hcover (T : X) (ht : P T) : ∃j,Q j T := by
    by_contra hn
    push Not at hn
    apply ht
    rw [factor_product f hm hs,Polynomial.map_prod]
    exact IsCoprime.prod_left (fun j _=>not_not.mp (hn j))
  have hq : (1:ℝ)≤Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α:=F)))
  have hj (j : FactorIndex f) : (Nat.card {T : X//Q j T} : ℝ)*(Nat.card F : ℝ)^(D/2)≤22*Nat.card X := by
    have hb := Mathproof.Problem18HermitianResidualOccurrence20261001.base_irreducible_residual_bound
      hcard hstar B hB hnB j.val (factor_monic f j) (factor_irreducible f j) (hhi j)
    have hp : (Nat.card F : ℝ)^(D/2)≤(Nat.card F : ℝ)^(j.val.natDegree/2) :=
      pow_le_pow_right₀ hq (Nat.div_le_div_right (hlo j))
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hb
  have hu := finite_union_scaled P Q hcover ((Nat.card F:ℝ)^(D/2))
    (22*Nat.card X) (by positivity) hj
  calc
    _ ≤ (Nat.card (FactorIndex f):ℝ)*(22*Nat.card X) := hu
    _ = _ := by ring
end
end Mathproof.Problem18HermitianResidualUnion20261001
end

-- Module 544/1686: Mathproof.Meta.Problem18HermitianIntrinsicCount20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianIntrinsicCount20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Polynomial
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18HermitianIntrinsicJoint20261001
open Mathproof.Problem18InvolutionNorm20260930
variable {F K V W : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

abbrev IntrinsicOperators (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K) (f : K[X]) :=
  {T : SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C) //
    f ∣ T.val.charpoly ∧ IsCoprime f (T.val.charpoly/f)}

/-- Coordinates are completely forgotten in the actual joint-primary event. -/
noncomputable def jointEventEquiv
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (f : K[X]) (hf : f.Monic) (hff : f.map (starRingAut : K ≃+* K).toRingHom=f)
    (hd : Module.finrank K V=f.natDegree) :
    JointOperators (starRingAut : K ≃+* K) B C f ≃ IntrinsicOperators B C f where
  toFun T := ⟨T.val,
    (intrinsic_marking_iff hcard hstar B C hB hnB hC hnC f hf hff hd T.val T.property.1).mp T.property.2,
    T.property.1⟩
  invFun T := ⟨T.val,T.property.2,
    (intrinsic_marking_iff hcard hstar B C hB hnB hC hnC f hf hff hd T.val T.property.2).mpr T.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact disjoint exhaustive joint count for the intrinsic Hermitian polynomial event. -/
theorem intrinsic_joint_card
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (hne : (starRingAut : K ≃+* K)≠1)
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hs : Squarefree f)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (hd : Module.finrank K V=f.natDegree) :
    Nat.card (IntrinsicOperators B C
      (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K))) *
      (∏ j : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f,
        if Odd j.val.natDegree then Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree+1
         else Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree-1) *
      Nat.card (Isometries (starRingAut : K ≃+* K) C) =
    Nat.card (Isometries (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)) *
      Nat.card {D : SelfAdjointOperators (starRingAut : K ≃+* K) C //
        IsCoprime (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) D.val.charpoly} := by
  let F₀ := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F₀ := Fintype.ofFinite _
  have hc := Mathproof.Problem18HermitianJointCount20261001.joint_operator_card
    hcard hstar hne f hm hs B C hB hnB hd
  have he := Nat.card_congr (jointEventEquiv (F:=F₀) hcard hstar B C hB hnB hC hnC
    (f.map (algebraMap F₀ K)) (hm.map _)
    (Mathproof.Problem18UnitaryPolynomialSplit20260930.mapped_fixedField_fixed _ f)
    (hd.trans (hm.natDegree_map _).symm))
  rw [he] at hc
  exact hc
end
end Mathproof.Problem18HermitianIntrinsicCount20261001
end

-- Module 545/1686: Mathproof.Meta.Problem18HermitianJointEstimate20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianJointEstimate20261001
noncomputable section
open Classical Module Polynomial
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18HermitianSampleNormalization20261001
open Mathproof.Problem18HermitianOccurrenceBound20261001
open Mathproof.Problem18HermitianIntrinsicCount20261001
variable {K V W : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

def localWeightProduct (f : (fixedField (starRingAut : K ≃+* K))[X]) : ℕ :=
  ∏ j : FactorIndex f,if Odd j.val.natDegree then
    Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree+1
  else Nat.card (fixedField (starRingAut : K ≃+* K))^j.val.natDegree-1

private theorem product_error_m0544 (R t δ ε : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (hR : |R-1|≤δ) (ht : 1-t≤ε) : |R*t-1|≤δ+ε := by
  have hd : 0≤δ := (abs_nonneg _).trans hR
  calc
    |R*t-1|=|(R-1)*t+(t-1)| := by congr 1; ring
    _ ≤ |(R-1)*t|+|t-1| := abs_add_le _ _
    _ = |R-1| * t+(1-t) := by rw [abs_mul,abs_of_nonneg ht0,abs_of_nonpos (by linarith : t-1≤0)]; ring
    _ ≤ δ*t+ε := add_le_add (mul_le_mul_of_nonneg_right hR ht0) ht
    _ ≤ δ+ε := by nlinarith

/-- The actual Hermitian primary/complement group ratio is exponentially close to one. -/
theorem actual_order_sample_ratio_error
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (hc : 1≤Module.finrank K W) :
    |((Nat.card (Isometries (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)) : ℝ)*
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) C))/
      ((Nat.card (Isometries (starRingAut : K ≃+* K) C) : ℝ)*
        Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)))-1| ≤
      2/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(Module.finrank K W)) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let n := Module.finrank K W
  let m := Module.finrank K V
  let q : ℝ := Nat.card F
  have hq : q≠0 := by dsimp only [q]; exact_mod_cast (Nat.card_pos (α:=F)).ne'
  have hg : (Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ)≠0 := by
    exact_mod_cast (Nat.card_pos (α:=Matrix.unitaryGroup (Fin n) K)).ne'
  rw [isometry_card (F:=F) hcard hstar _ (sum_symmetric B C hB hC) (sum_nondegenerate B C hnB hnC).1,
    isometry_card (F:=F) hcard hstar C hC hnC.1,
    sample_card (F:=F) hcard hstar _ (sum_symmetric B C hB hC) (sum_nondegenerate B C hnB hnC).1,
    sample_card (F:=F) hcard hstar C hC hnC.1,Module.finrank_prod]
  push_cast
  have he : q^((n+m)^2)=q^(n^2)*q^((n+m)^2-n^2) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) 2)]
  have hratio : ((Nat.card (Matrix.unitaryGroup (Fin (m+n)) K):ℝ)*q^(n^2))/
      ((Nat.card (Matrix.unitaryGroup (Fin n) K):ℝ)*q^((m+n)^2))=
      (Nat.card (Matrix.unitaryGroup (Fin (n+m)) K):ℝ)/
        ((Nat.card (Matrix.unitaryGroup (Fin n) K):ℝ)*q^((n+m)^2-n^2)) := by
    rw [Nat.add_comm m n,he]
    field_simp [hq,hg]
  change |((Nat.card (Matrix.unitaryGroup (Fin (m+n)) K):ℝ)*q^(n^2))/
    ((Nat.card (Matrix.unitaryGroup (Fin n) K):ℝ)*q^((m+n)^2))-1|≤2/q^n
  rw [hratio]
  simpa only [div_eq_mul_inv] using Mathproof.Problem18ClassicalOrderRatios20260930.unitary_order_ratio_error
    (F:=F) hcard hstar n m hc

/-- Full actual Hermitian joint-primary comparison. All residual spectra are included,
and the displayed margins are sufficient for the finite factorial-moment sieve. -/
theorem intrinsic_joint_estimate
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (f : (fixedField (starRingAut : K ≃+* K))[X]) (hm : f.Monic) (hs : Squarefree f)
    (hd : Module.finrank K V=f.natDegree) (hc : 1≤Module.finrank K W)
    (D : ℕ) (hlo : ∀ j : FactorIndex f,D≤j.val.natDegree)
    (hhi : ∀ j : FactorIndex f,2*j.val.natDegree≤Module.finrank K W) :
    |((Nat.card (IntrinsicOperators B C (f.map (algebraMap (fixedField (starRingAut : K ≃+* K)) K))) : ℝ)/
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)))*
      localWeightProduct f-1| ≤
    2/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(Module.finrank K W))+
      (22*Nat.card (FactorIndex f))/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(D/2)) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let σ : K ≃+* K := starRingAut
  let A := sumForm σ B C
  let X := SelfAdjointOperators σ C
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun (Module.finBasis K W).equivFun.injective
  letI : Finite (Module.End K W) := Finite.of_injective (fun T : Module.End K W => (T : W→W)) DFunLike.coe_injective
  letI : Fintype X := Fintype.ofFinite _
  let P (T : X) := IsCoprime (f.map (algebraMap F K)) T.val.charpoly
  let sa : ℝ := Nat.card (SelfAdjointOperators σ A)
  let sc : ℝ := Nat.card X
  let ga : ℝ := Nat.card (Isometries σ A)
  let gc : ℝ := Nat.card (Isometries σ C)
  let r : ℝ := Nat.card {T : X//P T}
  let b : ℝ := Nat.card {T : X//¬P T}
  let q : ℝ := Nat.card F
  have hq : 0<q := by dsimp only [q]; exact_mod_cast (Nat.card_pos (α:=F))
  have hsa : 0<sa := by
    dsimp only [sa]
    rw [sample_card (F:=F) hcard hstar A (sum_symmetric B C hB hC) (sum_nondegenerate B C hnB hnC).1]
    exact_mod_cast (pow_pos (Nat.card_pos (α:=F)) _)
  have hsc : 0<sc := by
    dsimp only [sc,X]
    rw [sample_card (F:=F) hcard hstar C hC hnC.1]
    exact_mod_cast (pow_pos (Nat.card_pos (α:=F)) _)
  have hgc : 0<gc := by
    dsimp only [gc]
    rw [isometry_card (F:=F) hcard hstar C hC hnC.1]
    exact_mod_cast (Nat.card_pos (α:=Matrix.unitaryGroup (Fin (Module.finrank K W)) K))
  have htotal : r+b=sc := by
    have hh := Fintype.card_subtype_compl P
    have hl := Fintype.card_subtype_le P
    have he : Fintype.card {T : X//P T}+Fintype.card {T : X//¬P T}=Fintype.card X := by omega
    dsimp only [r,b,sc]
    simpa only [Nat.card_eq_fintype_card,Nat.cast_add] using congrArg (fun n : ℕ=>(n:ℝ)) he
  have hr0 : 0≤ r := by positivity
  have hb0 : 0≤b := by positivity
  have ht0 : 0≤ r/sc := div_nonneg hr0 hsc.le
  have ht1 : r/sc≤1 := (div_le_one hsc).mpr (by linarith)
  have hb := Mathproof.Problem18HermitianResidualUnion20261001.residual_union_bound
    hcard hstar C hC hnC f hm hs D hlo hhi
  change b*q^(D/2)≤22*Nat.card (FactorIndex f)*sc at hb
  have ht : 1-r/sc≤(22*Nat.card (FactorIndex f))/q^(D/2) := by
    have hpow : 0<q^(D/2) := pow_pos hq _
    apply (le_div_iff₀ hpow).mpr
    apply (le_of_mul_le_mul_right (a:=sc) _ hsc)
    have he : (1-r/sc)*q^(D/2)*sc=b*q^(D/2) := by
      field_simp [hsc.ne']
      nlinarith [htotal]
    rw [he]
    exact hb
  have hne := Mathproof.Problem18HermitianFixedPrimaryBoundary20260930.quadratic_star_ne_one (F:=F) hcard hstar
  have heN := intrinsic_joint_card hcard hstar hne f hm hs B C hB hnB hC hnC hd
  have he : (Nat.card (IntrinsicOperators B C (f.map (algebraMap F K))) : ℝ)*
      localWeightProduct f*gc=ga*r := by
    dsimp only [localWeightProduct,gc,ga,r,P,X]
    exact_mod_cast heN
  have hp : ((Nat.card (IntrinsicOperators B C (f.map (algebraMap F K))) : ℝ)/sa)*localWeightProduct f=
      ((ga*sc)/(gc*sa))*(r/sc) := by
    field_simp [hsc.ne',hsa.ne',hgc.ne']
    nlinarith [he]
  rw [hp]
  exact product_error_m0544 _ _ _ _ ht0 ht1
    (actual_order_sample_ratio_error hcard hstar B C hB hnB hC hnC hc) ht

end
end Mathproof.Problem18HermitianJointEstimate20261001
end

-- Module 546/1686: Mathproof.Meta.Problem18SelectedFactorIndex20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SelectedFactorIndex20261001
noncomputable section
open Classical Polynomial UniqueFactorizationMonoid
open scoped BigOperators
open Mathproof.Problem18BoundaryNormalizedFactors20260930
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι]

/-- Distinct actual monic irreducibles are pairwise coprime. -/
theorem selected_coprime (g : ι→K[X]) (hm : ∀i,(g i).Monic) (hi : ∀i,Irreducible (g i))
    (hinj : Function.Injective g) : Pairwise (fun i j=>IsCoprime (g i) (g j)) := by
  intro i j hij
  apply (hi i).coprime_iff_not_dvd.mpr
  intro hd
  exact hij (hinj (eq_of_monic_of_associated (hm i) (hm j) ((hi i).associated_of_dvd (hi j) hd)))

/-- Canonical normalized factors of the actual selected product are exactly its selected labels. -/
noncomputable def selectedFactorEquiv (g : ι→K[X]) (hm : ∀i,(g i).Monic) (hi : ∀i,Irreducible (g i))
    (hinj : Function.Injective g) : ι≃FactorIndex (∏i,g i) := by
  have hp : (∏i,g i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>(hi i).ne_zero)
  let F : ι→FactorIndex (∏i,g i) := fun i=>⟨g i,by
    apply Multiset.mem_toFinset.mpr
    apply (mem_normalizedFactors_iff' hp).mpr
    exact ⟨hi i,(hm i).normalize_eq_self,Finset.dvd_prod_of_mem g (Finset.mem_univ i)⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j he
    exact hinj (congrArg Subtype.val he)
  · intro p
    have hp' := (mem_normalizedFactors_iff' hp).mp (Multiset.mem_toFinset.mp p.property)
    obtain ⟨i,_,hd⟩ := hp'.1.prime.dvd_finsetProd_iff g |>.mp hp'.2.2
    refine ⟨i,Subtype.ext ?_⟩
    exact (eq_of_monic_of_associated (factor_monic _ p) (hm i)
      (hp'.1.associated_of_dvd (hi i) hd)).symm

@[simp] theorem selectedFactorEquiv_val (g : ι→K[X]) (hm : ∀i,(g i).Monic) (hi : ∀i,Irreducible (g i))
    (hinj : Function.Injective g) (i : ι) : (selectedFactorEquiv g hm hi hinj i).val=g i := rfl

/-- Products of any actual primary weights reindex without a factorization oracle. -/
theorem selected_weight_product {M : Type*} [CommMonoid M]
    (g : ι→K[X]) (hm : ∀i,(g i).Monic) (hi : ∀i,Irreducible (g i))
    (hinj : Function.Injective g) (w : K[X]→M) :
    (∏p : FactorIndex (∏i,g i),w p.val)=∏i,w (g i) := by
  simpa only [selectedFactorEquiv_val] using ((selectedFactorEquiv g hm hi hinj).prod_comp (fun p=>w p.val)).symm

theorem selected_factor_card (g : ι→K[X]) (hm : ∀i,(g i).Monic) (hi : ∀i,Irreducible (g i))
    (hinj : Function.Injective g) : Nat.card (FactorIndex (∏i,g i))=Nat.card ι :=
  (Nat.card_congr (selectedFactorEquiv g hm hi hinj)).symm
end
end Mathproof.Problem18SelectedFactorIndex20261001
end

-- Module 547/1686: Mathproof.Meta.Problem18SimpleProductEvent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SimpleProductEvent20261001
noncomputable section
open Polynomial
open scoped BigOperators
variable {K ι : Type*} [Field K] [Fintype ι]

/-- The actual product event equals the intersection of the actual individual events,
without imposing any condition on repeated factors outside the selected product. -/
theorem simple_product_iff (g : ι → K[X]) (hg : ∀ i,g i≠0)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) (p : K[X]) :
    ((∏ i,g i) ∣ p ∧ IsCoprime (∏ i,g i) (p/(∏ i,g i))) ↔
      ∀ i,g i ∣ p ∧ IsCoprime (g i) (p/g i) := by
  classical
  let P := ∏ i,g i
  let r (i : ι) := ∏ j ∈ Finset.univ.erase i,g j
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hg i)
  have hsplit (i : ι) : P=g i*r i := (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)).symm
  have hdP (i : ι) : g i ∣ P := ⟨r i,hsplit i⟩
  have hquot (hp : P ∣ p) (i : ι) : p/g i=r i*(p/P) := by
    have hfactor : p=P*(p/P) := (EuclideanDomain.mul_div_cancel' hP hp).symm
    calc
      p/g i=(P*(p/P))/g i := congrArg (fun v => v/g i) hfactor
      _=(g i*r i*(p/P))/g i := congrArg (fun v => (v*(p/P))/g i) (hsplit i)
      _=r i*(p/P) := by rw [mul_assoc,mul_div_cancel_left₀ _ (hg i)]
  have hcr (i : ι) : IsCoprime (g i) (r i) := by
    apply IsCoprime.prod_right
    intro j hj
    exact hcop (Finset.ne_of_mem_erase hj).symm
  constructor
  · rintro ⟨hp,hc⟩ i
    change P ∣ p at hp
    change IsCoprime P (p/P) at hc
    refine ⟨(hdP i).trans hp,?_⟩
    rw [hquot hp i]
    exact (hcr i).mul_right (hc.of_isCoprime_of_dvd_left (hdP i))
  · intro h
    have hp : P ∣ p := Fintype.prod_dvd_of_coprime hcop (fun i => (h i).1)
    refine ⟨hp,?_⟩
    apply IsCoprime.prod_left
    intro i _
    have hc := (h i).2
    rw [hquot hp i] at hc
    exact IsCoprime.mul_right_iff.mp hc |>.2
end
end Mathproof.Problem18SimpleProductEvent20261001
end

-- Module 548/1686: Mathproof.Meta.Problem18HermitianSelectedJoint20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianSelectedJoint20261001
noncomputable section
open Classical Module Polynomial
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18HermitianIntrinsicCount20261001
open Mathproof.Problem18HermitianJointEstimate20261001
open Mathproof.Problem18SelectedFactorIndex20261001
variable {K V W ι : Type*} [Field K] [Fintype K] [StarRing K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

/-- Literal intersection of the selected simple-primary events. -/
def SelectedEvent (g : ι→(fixedField (starRingAut : K ≃+* K))[X])
    (T : Module.End K (V×W)) : Prop :=
  ∀ i, (g i).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K) ∣ T.charpoly ∧
    IsCoprime ((g i).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K))
      (T.charpoly/((g i).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)))

/-- Actual multi-event Hermitian comparison, with no independence assumption. -/
theorem selected_joint_estimate
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (hC : C.IsSymm) (hnC : C.Nondegenerate)
    (g : ι→(fixedField (starRingAut : K ≃+* K))[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i)) (hinj : Function.Injective g)
    (hd : Module.finrank K V=∑ i,(g i).natDegree) (hc : 1≤Module.finrank K W)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree) (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K W) :
    |((Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K)
        (sumForm (starRingAut : K ≃+* K) B C) // SelectedEvent g T.val} : ℝ)/
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) (sumForm (starRingAut : K ≃+* K) B C)))*
      (∏ i,if Odd (g i).natDegree then
        Nat.card (fixedField (starRingAut : K ≃+* K))^(g i).natDegree+1
        else Nat.card (fixedField (starRingAut : K ≃+* K))^(g i).natDegree-1)-1| ≤
    2/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(Module.finrank K W))+
      (22*Nat.card ι)/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(D/2)) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let f := ∏ i,g i
  have hcop := selected_coprime g hm hi hinj
  have hfm : f.Monic := monic_prod_of_monic _ _ (fun i _=>hm i)
  have hfs : Squarefree f := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact (hcop hij).isRelPrime
    · intro i _
      exact (hi i).squarefree
  have hfd : Module.finrank K V=f.natDegree := by
    rw [hd]
    exact (natDegree_prod_of_monic _ _ (fun i _=>hm i)).symm
  let e := selectedFactorEquiv g hm hi hinj
  have hl : ∀ j : FactorIndex f,D≤j.val.natDegree := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact hlo i
  have hh : ∀ j : FactorIndex f,2*j.val.natDegree≤Module.finrank K W := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact hhi i
  have hevent (T : Module.End K (V×W)) :
      (f.map (algebraMap F K) ∣ T.charpoly ∧
        IsCoprime (f.map (algebraMap F K)) (T.charpoly/(f.map (algebraMap F K)))) ↔ SelectedEvent g T := by
    have hg0 (i : ι) : (g i).map (algebraMap F K)≠0 := (hm i).map (algebraMap F K) |>.ne_zero
    have hc' : Pairwise (fun i j=>IsCoprime ((g i).map (algebraMap F K)) ((g j).map (algebraMap F K))) := by
      intro i j hij
      exact (hcop hij).map (Polynomial.mapRingHom (algebraMap F K))
    simpa only [f,Polynomial.map_prod,SelectedEvent] using
      Mathproof.Problem18SimpleProductEvent20261001.simple_product_iff
        (fun i=>(g i).map (algebraMap F K)) hg0 hc' T.charpoly
  have hcount : Nat.card (IntrinsicOperators B C (f.map (algebraMap F K)))=
      Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K)
        (sumForm (starRingAut : K ≃+* K) B C) // SelectedEvent g T.val} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun T=>hevent T.val))
  have hw : localWeightProduct f=∏ i,if Odd (g i).natDegree then Nat.card F^(g i).natDegree+1
      else Nat.card F^(g i).natDegree-1 :=
    selected_weight_product g hm hi hinj (fun p=>if Odd p.natDegree then Nat.card F^p.natDegree+1 else Nat.card F^p.natDegree-1)
  have hn : Nat.card (FactorIndex f)=Nat.card ι := selected_factor_card g hm hi hinj
  have hb := intrinsic_joint_estimate hcard hstar B C hB hnB hC hnC f hfm hfs hfd hc D hl hh
  rw [hcount,hw,hn] at hb
  exact hb
end
end Mathproof.Problem18HermitianSelectedJoint20261001
end

-- Module 549/1686: Mathproof.Meta.Problem18HermitianAmbientJoint20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianAmbientJoint20261001
noncomputable section
open Classical Module Polynomial
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18HermitianOccurrenceBound20261001
variable {K V ι : Type*} [Field K] [Fintype K] [StarRing K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

def PrimaryEvent (f : K[X]) (T : Module.End K V) : Prop :=
  f∣T.charpoly ∧ IsCoprime f (T.charpoly/f)

/-- The actual full Hermitian ensemble satisfies the selected joint comparison in arbitrary
coordinates. Neither a supplied primary decomposition nor a standard-form hypothesis is needed. -/
theorem ambient_joint_estimate
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (g : ι→(fixedField (starRingAut : K ≃+* K))[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i)) (hinj : Function.Injective g)
    (hc : (∑ i,(g i).natDegree)+1≤Module.finrank K V)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V-∑ i,(g i).natDegree) :
    |((Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) B //
        ∀ i,PrimaryEvent ((g i).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) T.val} : ℝ)/
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B))*
      (∏ i,if Odd (g i).natDegree then
        Nat.card (fixedField (starRingAut : K ≃+* K))^(g i).natDegree+1
        else Nat.card (fixedField (starRingAut : K ≃+* K))^(g i).natDegree-1)-1| ≤
    2/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(Module.finrank K V-∑ i,(g i).natDegree))+
      (22*Nat.card ι)/((Nat.card (fixedField (starRingAut : K ≃+* K)) : ℝ)^(D/2)) := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let σ : K ≃+* K := starRingAut
  let d := ∑ i,(g i).natDegree
  let c := Module.finrank K V-d
  let P := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) d
  let C := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) c
  have hP : P.IsSymm := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_symm d
  have hC : C.IsSymm := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_symm c
  have hnP : P.Nondegenerate := by
    have hs := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_separating (K:=K) d
    exact ⟨hs,fun x hx=>hs x (fun y=>hP.isRefl.eq_zero (hx y))⟩
  have hnC : C.Nondegenerate := by
    have hs := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_separating (K:=K) c
    exact ⟨hs,fun x hx=>hs x (fun y=>hC.isRefl.eq_zero (hx y))⟩
  let A := sumForm σ P C
  have hA : A.IsSymm := sum_symmetric P C hP hC
  have hnA : A.Nondegenerate := sum_nondegenerate P C hnP hnC
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    (F:=F) hcard hstar B A hB hA hnB.1 hnA.1 (by
      rw [Module.finrank_prod]
      simp only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      dsimp only [c,d]
      omega)
  let E := Mathproof.Problem18HermitianSampleNormalization20261001.operatorIsometryEquiv B A e he
  have hχ (T : SelfAdjointOperators σ B) : (E T).val.charpoly=T.val.charpoly :=
    LinearEquiv.charpoly_conj e T.val
  have hcount : Nat.card {T : SelfAdjointOperators σ B //
      ∀ i,PrimaryEvent ((g i).map (algebraMap F K)) T.val}=
    Nat.card {T : SelfAdjointOperators σ A //
      Mathproof.Problem18HermitianSelectedJoint20261001.SelectedEvent g T.val} := by
    apply Nat.card_congr
    exact E.subtypeEquiv (fun T=>by
      simp only [PrimaryEvent,Mathproof.Problem18HermitianSelectedJoint20261001.SelectedEvent,hχ,F])
  have hsamples := Nat.card_congr E
  have hr := Mathproof.Problem18HermitianSelectedJoint20261001.selected_joint_estimate
    hcard hstar P C hP hnP hC hnC g hm hi hinj (by simp [d])
    (by simp only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one]; dsimp only [c,d]; omega)
    D hlo (by
      intro i
      simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,smul_eq_mul,mul_one] using hhi i)
  rw [←hcount,←hsamples] at hr
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using hr
end
end Mathproof.Problem18HermitianAmbientJoint20261001
end

-- Module 550/1686: Mathproof.Meta.Problem18SpectralWindowParameters20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralWindowParameters20260930
noncomputable section

/-- Concrete degree window and even sieve depth, with no asymptotic parameter oracle. -/
theorem window_parameters (b : ℕ) (hb : 1 ≤ b)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2 ≤ b) :
    let t := Nat.ceil (Real.log (b:ℝ))+1
    let D := 4096*t
    let k := 8*t
    let L := b/(1024*t)
    2 ≤ D ∧ D ≤ L ∧ Even k ∧ 8*Real.log (b:ℝ) ≤ (k:ℝ) ∧
    k*L ≤ b/128 ∧
    Real.log (b:ℝ)-2*Real.log (1+Real.log (b:ℝ))-64 ≤
      Real.log (L+1:ℝ)-Real.log (D:ℝ)-13 ∧
    9+Real.log (L:ℝ) ≤ (5/4:ℝ)*Real.log (b:ℝ) := by
  let t := Nat.ceil (Real.log (b:ℝ))+1
  let D := 4096*t
  let k := 8*t
  let L := b/(1024*t)
  change 2 ≤ D ∧ D ≤ L ∧ Even k ∧ _ ∧ k*L ≤ b/128 ∧ _ ∧ _
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hz : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg hbR
  have ht0 : 0<t := by dsimp [t]; omega
  have htR : (0:ℝ)<t := by exact_mod_cast ht0
  have htlo : Real.log (b:ℝ) ≤ (t:ℝ) := by
    have hh := Nat.le_ceil (Real.log (b:ℝ))
    dsimp [t]
    push_cast
    linarith
  have hthi : (t:ℝ) ≤ 2*(1+Real.log (b:ℝ)) := by
    have hh := Nat.ceil_le_floor_add_one (Real.log (b:ℝ))
    have hhR : (Nat.ceil (Real.log (b:ℝ)):ℝ) ≤ (Nat.floor (Real.log (b:ℝ)):ℝ)+1 := by exact_mod_cast hh
    have hf := Nat.floor_le hz
    dsimp [t]
    push_cast
    linarith
  have hlog2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    linarith
  have hlog2hi : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  have hbhuge : (2:ℝ)^80 ≤ b := by
    have hsq : (1:ℝ) ≤ (1+Real.log (b:ℝ))^2 := by nlinarith
    nlinarith [mul_nonneg (show (0:ℝ)≤2^80 by positivity) (sub_nonneg.mpr hsq)]
  have hlogb : 40 ≤ Real.log (b:ℝ) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^80) hbhuge
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  have hden : 0<1024*t := by omega
  have hD2 : 2≤D := by dsimp [D]; omega
  have hDL : D≤L := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    have hsq : (t:ℝ)^2 ≤ 4*(1+Real.log (b:ℝ))^2 := by
      calc (t:ℝ)^2 ≤ (2*(1+Real.log (b:ℝ)))^2 := pow_le_pow_left₀ htR.le hthi 2
           _ = _ := by ring
    have hh : ((D*(1024*t):ℕ):ℝ) ≤ b := by
      dsimp [D]
      push_cast
      nlinarith [sq_nonneg (1+Real.log (b:ℝ))]
    exact_mod_cast hh
  have hL0 : 0<L := by omega
  have hLR : (0:ℝ)<L := by exact_mod_cast hL0
  have hmass : k*L ≤ b/128 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0<128)).mpr
    have hh := Nat.div_mul_le_self b (1024*t)
    change L*(1024*t)≤b at hh
    dsimp [k]
    nlinarith
  have hdiv : (b:ℝ) < ((L:ℝ)+1)*(1024*(t:ℝ)) := by
    have hr := Nat.mod_lt b hden
    have he := Nat.mod_add_div b (1024*t)
    have hh : b<(L+1)*(1024*t) := by dsimp [L]; nlinarith
    exact_mod_cast hh
  have hlogdiv : Real.log (b:ℝ) ≤ Real.log ((L:ℝ)+1)+10*Real.log 2+Real.log (t:ℝ) := by
    have hh := Real.log_le_log hb0 hdiv.le
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (ne_of_gt htR)] at hh
    have h1024 : Real.log (1024:ℝ)=10*Real.log 2 := by
      rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow]
      norm_num
    rw [h1024] at hh
    linarith
  have hlogt : Real.log (t:ℝ) ≤ Real.log 2+Real.log (1+Real.log (b:ℝ)) := by
    have hh := Real.log_le_log htR hthi
    rwa [Real.log_mul (by norm_num) (by positivity)] at hh
  have hlogD : Real.log (D:ℝ)=12*Real.log 2+Real.log (t:ℝ) := by
    dsimp [D]
    push_cast
    rw [Real.log_mul (by norm_num) (ne_of_gt htR)]
    congr 1
    rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow]
    norm_num
  have hmeanlo : Real.log (b:ℝ)-2*Real.log (1+Real.log (b:ℝ))-64 ≤
      Real.log (L+1:ℝ)-Real.log (D:ℝ)-13 := by
    rw [hlogD]
    linarith
  have hLb : L≤b := Nat.div_le_self _ _
  have hlogL : Real.log (L:ℝ)≤Real.log (b:ℝ) :=
    Real.log_le_log hLR (by exact_mod_cast hLb)
  refine ⟨hD2,hDL,?_,?_,hmass,hmeanlo,?_⟩
  · exact ⟨4*t,by dsimp [k]; omega⟩
  · change 8*Real.log (b:ℝ) ≤ ((8*t:ℕ):ℝ)
    push_cast
    linarith
  · linarith

end
end Mathproof.Problem18SpectralWindowParameters20260930
end

-- Module 551/1686: Mathproof.Meta.Problem18SpectralJointError20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralJointError20261001
noncomputable section

private theorem linear_prefactor (t : ℕ) (ht : 1≤t) : (2:ℝ)+176*t≤2^(16*t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction n with
  | zero => norm_num
  | succ n ih =>
    have he : 16*(1+(n+1))=16*(1+n)+16 := by omega
    rw [he,pow_add]
    push_cast at ih ⊢
    norm_num at ih ⊢
    nlinarith [pow_nonneg (show (0:ℝ)≤2 by norm_num) (16*(1+n))]

/-- The actual joint-spectrum error is small enough for the certified finite sieve. -/
theorem joint_error_small (q b : ℝ) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (t c D j : ℕ) (ht : 1 ≤ t) (hlog : Real.log b ≤ t)
    (hc : 32*t ≤ c) (hD : 64*t ≤ D) (hj : j ≤ 8*t) :
    2/q^c + (22*j)/q^(D/2) ≤ Real.exp (-3*Real.log b) := by
  have hq0 : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  have hD' : 32*t≤D/2 := by omega
  have hpow : (0:ℝ)<2^(32*t) := by positivity
  have hc' : (2:ℝ)^(32*t)≤q^c :=
    (pow_le_pow_left₀ (by norm_num) hq _).trans (pow_le_pow_right₀ hq1 hc)
  have hD'' : (2:ℝ)^(32*t)≤q^(D/2) :=
    (pow_le_pow_left₀ (by norm_num) hq _).trans (pow_le_pow_right₀ hq1 hD')
  have hj' : (j:ℝ)≤8*t := by exact_mod_cast hj
  have hcB : (2:ℝ)/q^c≤2/2^(32*t) :=
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hpow hc'
  have hDB : (22*(j:ℝ))/q^(D/2)≤(22*(j:ℝ))/2^(32*t) :=
    div_le_div_of_nonneg_left (by positivity : (0:ℝ)≤22*(j:ℝ)) hpow hD''
  have he : 2/q^c+(22*j)/q^(D/2)≤((2:ℝ)+176*t)/2^(32*t) := by
    calc
      2/q^c+(22*(j:ℝ))/q^(D/2) ≤ 2/2^(32*t)+(22*(j:ℝ))/2^(32*t) := add_le_add hcB hDB
      _ = (2+22*(j:ℝ))/2^(32*t) := (add_div _ _ _).symm
      _ ≤ ((2:ℝ)+176*t)/2^(32*t) := div_le_div_of_nonneg_right (by linarith) hpow.le
  have hratio : (2:ℝ)^(16*t)/2^(32*t)=((2:ℝ)^(16*t))⁻¹ := by
    rw [show 32*t=16*t+16*t by omega,pow_add]
    field_simp
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    linarith
  calc
    _ ≤ ((2:ℝ)+176*t)/2^(32*t) := he
    _ ≤ (2:ℝ)^(16*t)/2^(32*t) := div_le_div_of_nonneg_right (linear_prefactor t ht) hpow.le
    _ = ((2:ℝ)^(16*t))⁻¹ := hratio
    _ = Real.exp (-(16*t:ℝ)*Real.log 2) := by
      rw [show -(16*t:ℝ)*Real.log 2= -((16*t:ℝ)*Real.log 2) by ring,
        Real.exp_neg]
      rw [show (16*t:ℝ)=((16*t:ℕ):ℝ) by push_cast; ring]
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ Real.exp (-3*Real.log b) := by
      apply Real.exp_le_exp.mpr
      have ht0 : (0:ℝ)≤t := by positivity
      nlinarith
end
end Mathproof.Problem18SpectralJointError20261001
end

-- Module 552/1686: Mathproof.Meta.Problem18HermitianWindowJoint20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianWindowJoint20261001
noncomputable section
open Classical Module Polynomial
open scoped BigOperators
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18HermitianAmbientJoint20261001
variable {K V ι : Type*} [Field K] [Fintype K] [StarRing K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

/-- Actual Hermitian multi-primary events in exactly the finite sieve's integer window.
All complement margins follow from the displayed median threshold. -/
theorem window_joint_estimate
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (b : ℕ) (hb : 1≤b) (hbn : b≤Module.finrank K V)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b)
    (g : ι→(fixedField (starRingAut : K ≃+* K))[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i)) (hinj : Function.Injective g)
    (hj : Nat.card ι≤8*(Nat.ceil (Real.log (b:ℝ))+1))
    (hlo : ∀ i,4096*(Nat.ceil (Real.log (b:ℝ))+1)≤(g i).natDegree)
    (hhi : ∀ i,(g i).natDegree≤b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))) :
    |((Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) B //
        ∀ i,PrimaryEvent ((g i).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) T.val} : ℝ)/
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B))*
      (∏ i,if Odd (g i).natDegree then
        Nat.card (fixedField (starRingAut : K ≃+* K))^(g i).natDegree+1
        else Nat.card (fixedField (starRingAut : K ≃+* K))^(g i).natDegree-1)-1| ≤
      Real.exp (-3*Real.log (b:ℝ)) := by
  let t := Nat.ceil (Real.log (b:ℝ))+1
  let D := 4096*t
  let L := b/(1024*t)
  let k := 8*t
  let d := ∑ i,(g i).natDegree
  let c := Module.finrank K V-d
  have ht : 1≤t := by dsimp only [t]; omega
  have hw := Mathproof.Problem18SpectralWindowParameters20260930.window_parameters b hb hlarge
  change 2≤D ∧ D≤L ∧ Even k ∧ _ ∧ k*L≤b/128 ∧ _ ∧ _ at hw
  have hd : d≤k*L := by
    calc
      d ≤ ∑ _i : ι,L := Finset.sum_le_sum (fun i _=>hhi i)
      _ = Nat.card ι*L := by simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
      _ ≤ k*L := Nat.mul_le_mul_right L hj
  have hdk : d≤b/128 := hd.trans hw.2.2.2.2.1
  have hk : 1≤k := by dsimp only [k]; omega
  have hL : L≤b/128 := by nlinarith [hw.2.2.2.2.1]
  have hb128 : 128*(b/128)≤b := by nlinarith [Nat.div_mul_le_self b 128]
  have hDc : 32*t≤ c := by
    have hDL := hw.2.1
    dsimp only [D] at hDL
    dsimp only [c]
    omega
  have hc : d+1≤Module.finrank K V := by
    have : 0<c := by omega
    dsimp only [c] at this
    omega
  have hmargin : ∀ i,2*(g i).natDegree≤ c := by
    intro i
    have hg := hhi i
    change (g i).natDegree≤L at hg
    dsimp only [c]
    omega
  have he := ambient_joint_estimate hcard hstar B hB hnB g hm hi hinj hc D hlo hmargin
  apply he.trans
  apply Mathproof.Problem18SpectralJointError20261001.joint_error_small
    (Nat.card (fixedField (starRingAut : K ≃+* K))) (b:ℝ)
    (by exact_mod_cast (Finite.one_lt_card (α:=fixedField (starRingAut : K ≃+* K))))
    (by exact_mod_cast hb) t c D (Nat.card ι) ht
    (by have := Nat.le_ceil (Real.log (b:ℝ)); dsimp only [t]; push_cast; linarith)
    hDc (by dsimp only [D]; omega) hj
end
end Mathproof.Problem18HermitianWindowJoint20261001
end

-- Module 553/1686: Mathproof.Meta.Problem18FiniteSieve20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite Bonferroni comparison for dependent counts. The reference count can
have any finite law; no independence of the actual count is assumed. -/
namespace Mathproof.Problem18FiniteSieve20260930
open scoped BigOperators
open Finset

noncomputable def truncation (k z : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1 : ℝ)^j * (z.choose j : ℝ)

noncomputable def moment {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (Z : Ω → ℕ) (j : ℕ) : ℝ :=
  ∑ x, μ x * ((Z x).choose j : ℝ)

noncomputable def zeroMass {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (Z : Ω → ℕ) : ℝ :=
  ∑ x, μ x * if Z x = 0 then 1 else 0

theorem truncation_zero (k : ℕ) : truncation k 0 = 1 := by
  unfold truncation
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
  · simp

theorem truncation_positive {z : ℕ} (hz : 0 < z) (k : ℕ) :
    truncation k z = (-1 : ℝ)^k * ((z-1).choose k : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := z-1) (m := k)
  rw [Nat.sub_add_cancel hz] at h
  unfold truncation
  exact_mod_cast h

/-- The exact pointwise Bonferroni upper bound and one-term remainder. -/
theorem truncation_bounds (k z : ℕ) (hk : Even k) :
    (if z = 0 then (1 : ℝ) else 0) ≤ truncation k z ∧
    truncation k z ≤ (if z = 0 then (1 : ℝ) else 0) +
      (z.choose (k+1) : ℝ) := by
  by_cases hz : z = 0
  · subst z
    simp [truncation_zero]
  · rw [if_neg hz, truncation_positive (Nat.pos_of_ne_zero hz), hk.neg_one_pow]
    simp only [one_mul, zero_add]
    constructor
    · positivity
    · have hc : (z-1).choose k ≤ z.choose (k+1) := by
        have h := Nat.choose_succ_succ (z-1) k
        simp only [Nat.succ_eq_add_one] at h
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] at h
        omega
      exact_mod_cast hc

theorem average_truncation {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (Z : Ω → ℕ) (k : ℕ) :
    (∑ x, μ x * truncation k (Z x)) =
      ∑ j ∈ range (k+1), (-1 : ℝ)^j * moment μ Z j := by
  simp only [truncation, moment, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro x hx
  ring

/-- Comparing factorial moments transfers the zero-event bound, without
selecting factors or conditioning on the realized count. -/
theorem zeroMass_comparison
    {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (Z : Ω → ℕ) (Y : Ξ → ℕ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (k : ℕ) (hk : Even k) :
    zeroMass μ Z ≤ zeroMass ν Y + moment ν Y (k+1) +
      ∑ j ∈ range (k+1), |moment μ Z j - moment ν Y j| := by
  have hlo : zeroMass μ Z ≤ ∑ x, μ x * truncation k (Z x) := by
    apply sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (truncation_bounds k (Z x) hk).1 (hμ x)
  have hhi : (∑ y, ν y * truncation k (Y y)) ≤
      zeroMass ν Y + moment ν Y (k+1) := by
    calc
      _ ≤ ∑ y, ν y * ((if Y y = 0 then 1 else 0) +
          ((Y y).choose (k+1) : ℝ)) := by
        apply sum_le_sum
        intro y hy
        exact mul_le_mul_of_nonneg_left (truncation_bounds k (Y y) hk).2 (hν y)
      _ = _ := by simp [zeroMass, moment, mul_add, sum_add_distrib]
  rw [average_truncation] at hlo hhi
  have herr :
      (∑ j ∈ range (k+1), (-1 : ℝ)^j * moment μ Z j) ≤
      (∑ j ∈ range (k+1), (-1 : ℝ)^j * moment ν Y j) +
      ∑ j ∈ range (k+1), |moment μ Z j - moment ν Y j| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hab := le_abs_self ((-1 : ℝ)^j * (moment μ Z j - moment ν Y j))
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hab
    nlinarith
  linarith

/-- Relative joint-moment control suffices for the finite spectral sieve.
Both moments here are actual finite sums, with no moment-oracle fields. -/
theorem zeroMass_comparison_relative
    {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (Z : Ω → ℕ) (Y : Ξ → ℕ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (k : ℕ) (hk : Even k) (ε : ℝ)
    (hclose : ∀ j ∈ range (k+1),
      |moment μ Z j - moment ν Y j| ≤ ε * moment ν Y j) :
    zeroMass μ Z ≤ zeroMass ν Y + moment ν Y (k+1) +
      ε * ∑ j ∈ range (k+1), moment ν Y j := by
  apply (zeroMass_comparison μ ν Z Y hμ hν k hk).trans
  apply add_le_add_right
  rw [mul_sum]
  exact sum_le_sum hclose

end Mathproof.Problem18FiniteSieve20260930
end

-- Module 554/1686: Mathproof.Meta.Problem18BernoulliSieve20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The reference law is the explicit finite Boolean product measure. Actual
spectral factors enter only through their joint-event probabilities. -/
namespace Mathproof.Problem18BernoulliSieve20260930
open scoped BigOperators
open Finset Classical
open Mathproof.Problem18FiniteSieve20260930
variable {ι : Type*} [Fintype ι]

noncomputable def mass (w : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then w i else 1-w i

noncomputable def count (x : ι → Bool) : ℕ :=
  (univ.filter fun i => x i = true).card

noncomputable def elementary (w : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ univ.powersetCard j, ∏ i ∈ s, w i

theorem mass_nonneg (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (x : ι → Bool) : 0 ≤ mass w x := by
  apply prod_nonneg
  intro i hi
  split <;> first | exact hw0 i | exact sub_nonneg.mpr (hw1 i)

theorem joint_mass (w : ι → ℝ) (s : Finset ι) :
    (∑ x, mass w x * if ∀ i ∈ s, x i = true then 1 else 0) = ∏ i ∈ s, w i := by
  have hp (x : ι → Bool) :
      (if ∀ i ∈ s, x i = true then (1 : ℝ) else 0) =
      ∏ i, if i ∈ s → x i = true then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  simp_rw [hp, mass, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (v : Bool) =>
    (if v then w i else 1-w i) * if i ∈ s → v = true then (1 : ℝ) else 0)]
  have hi (i : ι) :
      (∑ v : Bool, (if v then w i else 1-w i) *
        if i ∈ s → v = true then (1 : ℝ) else 0) = if i ∈ s then w i else 1 := by
    by_cases h : i ∈ s <;> simp [h]
  simp_rw [hi]
  exact prod_ite_mem_eq s w

theorem choose_count_eq (x : ι → Bool) (j : ℕ) :
    ((count x).choose j : ℝ) =
      ∑ s ∈ univ.powersetCard j, if ∀ i ∈ s, x i = true then 1 else 0 := by
  have he : (univ.filter fun i => x i = true).powersetCard j =
      (univ.powersetCard j).filter fun s => ∀ i ∈ s, x i = true := by
    ext s
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and, subset_iff,
      mem_filter, mem_univ, true_and]
    tauto
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [← he, card_powersetCard]
  rfl

/-- Exact factorial moments of the auxiliary independent law. -/
theorem factorial_moment (w : ι → ℝ) (j : ℕ) :
    moment (mass w) count j = elementary w j := by
  unfold moment
  simp_rw [choose_count_eq, mul_sum]
  rw [sum_comm]
  simp only [joint_mass, elementary]

theorem zero_mass (w : ι → ℝ) :
    zeroMass (mass w) count = ∏ i, (1-w i) := by
  have hz (x : ι → Bool) : count x = 0 ↔ x = fun _ => false := by
    simp only [count, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left]
    constructor
    · intro h
      funext i
      cases hx : x i <;> simp_all
    · rintro rfl
      simp
  unfold zeroMass
  simp only [hz]
  rw [sum_eq_single (fun _ => false)]
  · simp [mass]
  · intro x hx hn
    simp [hn]
  · simp

theorem elementary_nonneg (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    0 ≤ elementary w j :=
  sum_nonneg (fun s _ => prod_nonneg (fun i _ => hw i))

theorem elementary_eq_zero (w : ι → ℝ) (j : ℕ) (hj : Fintype.card ι < j) :
    elementary w j = 0 := by
  unfold elementary
  rw [powersetCard_eq_empty.mpr (by simpa using hj), sum_empty]

/-- The generating product sums every factorial moment exactly. -/
theorem elementary_generating_product (w : ι → ℝ) (t : ℝ) :
    (∑ j ∈ range (Fintype.card ι+1), elementary w j * t^j) =
      ∏ i, (1+t*w i) := by
  rw [prod_one_add, sum_powerset]
  apply sum_congr rfl
  intro j hj
  rw [elementary, sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]
  ring

theorem elementary_tail_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : ℕ) (t : ℝ) (ht : 0 < t) :
    elementary w j ≤ Real.exp (t * ∑ i, w i) / t^j := by
  apply (le_div_iff₀ (pow_pos ht j)).mpr
  by_cases hj : j ≤ Fintype.card ι
  · calc
      _ ≤ ∑ l ∈ range (Fintype.card ι+1), elementary w l * t^l :=
        single_le_sum (fun l _ => mul_nonneg (elementary_nonneg w hw l)
          (pow_nonneg ht.le l)) (mem_range.mpr (by omega))
      _ = ∏ i, (1+t*w i) := elementary_generating_product w t
      _ ≤ Real.exp (∑ i, t*w i) :=
        Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg ht.le (hw i))
      _ = _ := by rw [mul_sum]
  · rw [elementary_eq_zero w j (by omega), zero_mul]
    positivity

theorem elementary_partial_sum_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    (∑ j ∈ range (k+1), elementary w j) ≤ Real.exp (∑ i, w i) := by
  have hall : (∑ j ∈ range (Fintype.card ι+1), elementary w j) ≤
      Real.exp (∑ i, w i) := by
    have he := elementary_generating_product w 1
    simp only [one_pow, mul_one, one_mul] at he
    rw [he]
    exact Real.prod_one_add_le_exp_sum _ hw
  apply le_trans _ hall
  by_cases hk : k ≤ Fintype.card ι
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => elementary_nonneg w hw j)
  · apply le_of_eq
    symm
    apply sum_subset (range_mono (by omega))
    intro j hj hn
    exact elementary_eq_zero w j (by simp only [mem_range] at hj hn; omega)

theorem zero_mass_le_exp (w : ι → ℝ) (hw1 : ∀ i, w i ≤ 1) :
    zeroMass (mass w) count ≤ Real.exp (-(∑ i, w i)) := by
  rw [zero_mass, ← sum_neg_distrib]
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hw1 i))
  intro i hi
  simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-w i)

/-- An explicit finite sieve bound. The reference independence is proved by
its Boolean product law and never asserted for the actual count. A free t
replaces the factorial/Stirling estimate by the exact generating product. -/
theorem sieve_exponential_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (Z : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (k : ℕ) (hk : Even k) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ j ∈ range (k+1), |moment μ Z j - elementary w j| ≤ ε * elementary w j)
    (t : ℝ) (ht : 0 < t) :
    zeroMass μ Z ≤ Real.exp (-(∑ i, w i)) +
      Real.exp (t * ∑ i, w i) / t^(k+1) + ε * Real.exp (∑ i, w i) := by
  have h := zeroMass_comparison_relative μ (mass w) Z count hμ
    (mass_nonneg w hw0 hw1) k hk ε (by simpa only [factorial_moment] using hclose)
  simp only [factorial_moment] at h
  exact h.trans (add_le_add
    (add_le_add (zero_mass_le_exp w hw1) (elementary_tail_le w hw0 (k+1) t ht))
    (mul_le_mul_of_nonneg_left (elementary_partial_sum_le w hw0 k) hε))

/-- Expansion for actual, possibly dependent factor indicators. -/
theorem actual_factorial_moment {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (X : Ω → ι → Bool) (j : ℕ) :
    moment μ (fun x => count (X x)) j =
      ∑ s ∈ univ.powersetCard j, ∑ x,
        μ x * if ∀ i ∈ s, X x i = true then 1 else 0 := by
  unfold moment
  simp_rw [choose_count_eq, mul_sum]
  exact sum_comm

/-- Summing relative errors of the genuine joint events yields the required
relative factorial-moment error. -/
theorem actual_factorial_moment_error {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (X : Ω → ι → Bool) (w : ι → ℝ) (ε : ℝ) (j : ℕ)
    (hjoint : ∀ s ∈ univ.powersetCard j,
      |(∑ x, μ x * if ∀ i ∈ s, X x i = true then 1 else 0) - ∏ i ∈ s, w i| ≤
        ε * ∏ i ∈ s, w i) :
    |moment μ (fun x => count (X x)) j - elementary w j| ≤ ε * elementary w j := by
  rw [actual_factorial_moment, elementary, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hjoint)

end Mathproof.Problem18BernoulliSieve20260930
end

-- Module 555/1686: Mathproof.Meta.Problem18SpectralSieveParameters20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18SpectralSieveParameters20260930
open scoped BigOperators
open Mathproof.Problem18FiniteSieve20260930
open Mathproof.Problem18BernoulliSieve20260930

private theorem log_four_ge_one : (1 : ℝ) ≤ Real.log 4 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have he : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [he]
  norm_num at h
  linarith

theorem generating_remainder_le_inv
    (b μ : ℝ) (hb : 1 ≤ b) (hμ : μ ≤ (5/4:ℝ)*Real.log b)
    (k : ℕ) (hk : 8*Real.log b ≤ (k : ℝ)) :
    Real.exp (4*μ) / (4:ℝ)^(k+1) ≤ b⁻¹ := by
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  have hden : (4:ℝ)^(k+1) = Real.exp ((k+1:ℕ)*Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hden, ← Real.exp_sub, ← Real.exp_log hb0, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left log_four_ge_one
    (show (0 : ℝ) ≤ (k+1:ℕ) by positivity)
  push_cast at hm ⊢
  nlinarith

theorem mean_zero_bound
    (b μ C : ℝ) (hb : 1 ≤ b)
    (hμ : Real.log b - 2*Real.log (1+Real.log b)-C ≤ μ) :
    Real.exp (-μ) ≤ Real.exp C * (1+Real.log b)^2 / b := by
  have hb0 : 0 < b := by linarith
  have hl : 0 < 1+Real.log b := by have := Real.log_nonneg hb; linarith
  calc
    _ ≤ Real.exp (C + 2*Real.log (1+Real.log b) - Real.log b) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hb0]
      rw [show (2:ℝ)*Real.log (1+Real.log b) =
        Real.log (1+Real.log b)+Real.log (1+Real.log b) by ring,
        Real.exp_add, Real.exp_log hl]
      ring

theorem moment_error_le_inv
    (b μ ε : ℝ) (hb : 1 ≤ b)
    (hμ : μ ≤ (5/4:ℝ)*Real.log b)
    (hε : ε ≤ Real.exp (-3*Real.log b)) :
    ε * Real.exp μ ≤ b⁻¹ := by
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  calc
    _ ≤ Real.exp (-3*Real.log b) * Real.exp μ :=
      mul_le_mul_of_nonneg_right hε (Real.exp_nonneg _)
    _ = Real.exp (-3*Real.log b + μ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-Real.log b) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log hb0]

/-- Universal numerical specialization of the proved finite sieve to the
required logarithm-squared density rate. -/
theorem sieve_log_squared_bound
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (Z : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (b C ε : ℝ) (hb : 1 ≤ b) (hε0 : 0 ≤ ε)
    (hε : ε ≤ Real.exp (-3*Real.log b))
    (hmeanlo : Real.log b - 2*Real.log (1+Real.log b)-C ≤ ∑ i, w i)
    (hmeanhi : (∑ i, w i) ≤ (5/4:ℝ)*Real.log b)
    (k : ℕ) (hkeven : Even k) (hk : 8*Real.log b ≤ (k:ℝ))
    (hclose : ∀ j ∈ Finset.range (k+1),
      |moment μ Z j - elementary w j| ≤ ε * elementary w j) :
    zeroMass μ Z ≤ (Real.exp C+2)*(1+Real.log b)^2/b := by
  have hs := sieve_exponential_bound μ Z hμ w hw0 hw1 k hkeven ε hε0 hclose 4 (by norm_num)
  have hz := mean_zero_bound b (∑ i,w i) C hb hmeanlo
  have ht := generating_remainder_le_inv b (∑ i,w i) hb hmeanhi k hk
  have he := moment_error_le_inv b (∑ i,w i) ε hb hmeanhi hε
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  have hsq : (1:ℝ) ≤ (1+Real.log b)^2 := by nlinarith
  have hi : b⁻¹ ≤ (1+Real.log b)^2/b := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right hsq hb0.le
  calc
    _ ≤ Real.exp C*(1+Real.log b)^2/b + b⁻¹ + b⁻¹ :=
      hs.trans (add_le_add (add_le_add hz ht) he)
    _ ≤ Real.exp C*(1+Real.log b)^2/b +
        (1+Real.log b)^2/b + (1+Real.log b)^2/b :=
      add_le_add (add_le_add (le_refl _) hi) hi
    _ = _ := by ring

end Mathproof.Problem18SpectralSieveParameters20260930
end

-- Module 556/1686: Mathproof.Meta.Problem18UniformFiniteSieve20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18UniformFiniteSieve20261001
noncomputable section
open Classical
open scoped BigOperators
open Mathproof.Problem18BernoulliSieve20260930
open Mathproof.Problem18FiniteSieve20260930
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Exact finite uniform event probability as the sum consumed by the sieve. -/
theorem uniform_event_sum (P : Ω→Prop) :
    (∑ x : Ω,(Nat.card Ω : ℝ)⁻¹*(if P x then 1 else 0))=
      (Nat.card {x : Ω//P x} : ℝ)/Nat.card Ω := by
  rw [←Finset.mul_sum,Finset.sum_boole]
  rw [←Fintype.card_subtype P]
  simp only [Nat.card_eq_fintype_card,div_eq_mul_inv,mul_comm]

/-- Normalize the actual integer local denominators into the reference event weights. -/
theorem relative_joint_divide (p N ε : ℝ) (hN : 0<N) (h : |p*N-1|≤ε) :
    |p-N⁻¹|≤ε*N⁻¹ := by
  have he : p-N⁻¹=(p*N-1)/N := by field_simp [hN.ne']
  rw [he,abs_div,abs_of_pos hN,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h hN.le

/-- A cardinal version of the finite factorial-moment sieve for actual dependent events. -/
theorem uniform_sieve_bound (P : Ω→ι→Prop) (w : ι→ℝ)
    (hw0 : ∀ i,0≤w i) (hw1 : ∀ i,w i≤1)
    (b C ε : ℝ) (hb : 1≤b) (hε0 : 0≤ε) (hε : ε≤Real.exp (-3*Real.log b))
    (hmeanlo : Real.log b-2*Real.log (1+Real.log b)-C≤∑ i,w i)
    (hmeanhi : (∑ i,w i)≤(5/4:ℝ)*Real.log b)
    (k : ℕ) (hk : Even k) (hkl : 8*Real.log b≤(k:ℝ))
    (hjoint : ∀ s : Finset ι,s.card≤k→
      |(Nat.card {x : Ω//∀ i∈s,P x i} : ℝ)/Nat.card Ω-∏ i∈s,w i|≤ε*∏ i∈s,w i) :
    (Nat.card {x : Ω//∀ i,¬P x i} : ℝ)/Nat.card Ω≤
      (Real.exp C+2)*(1+Real.log b)^2/b := by
  let X (x : Ω) (i : ι) : Bool := decide (P x i)
  let μ (_ : Ω) : ℝ := (Nat.card Ω : ℝ)⁻¹
  have hclose (j : ℕ) (hj : j∈Finset.range (k+1)) :
      |moment μ (fun x=>count (X x)) j-elementary w j|≤ε*elementary w j := by
    apply actual_factorial_moment_error μ X w ε j
    intro s hs
    have hsj : s.card=j := (Finset.mem_powersetCard.mp hs).2
    have hsk : s.card≤k := by simp only [Finset.mem_range] at hj; omega
    have he : (∑ x : Ω,μ x*(if ∀ i∈s,X x i=true then 1 else 0))=
        (Nat.card {x : Ω//∀ i∈s,P x i} : ℝ)/Nat.card Ω := by
      rw [←uniform_event_sum (fun x=>∀ i∈s,P x i)]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : ∀ i∈s,P x i <;> simp [μ,X,hp]
    rw [he]
    exact hjoint s hsk
  have hs := Mathproof.Problem18SpectralSieveParameters20260930.sieve_log_squared_bound
    μ (fun x=>count (X x)) (fun _=>by positivity) w hw0 hw1 b C ε hb hε0 hε
    hmeanlo hmeanhi k hk hkl hclose
  have hz (x : Ω) : count (X x)=0 ↔ ∀ i,¬P x i := by
    simp only [count,X,Finset.card_eq_zero,Finset.filter_eq_empty_iff,Finset.mem_univ,true_implies,
      decide_eq_true_eq]
  have he : zeroMass μ (fun x=>count (X x))=
      (Nat.card {x : Ω//∀ i,¬P x i} : ℝ)/Nat.card Ω := by
    unfold zeroMass
    simp_rw [hz]
    rw [←uniform_event_sum (fun x=>∀ i,¬P x i)]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : ∀ i,¬P x i <;> simp [μ,hp]
  rw [he] at hs
  exact hs
end
end Mathproof.Problem18UniformFiniteSieve20261001
end

