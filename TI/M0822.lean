/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0814
public import TI.M0815

@[expose] public section
set_option linter.all false

-- Module 663/1686: Mathproof.Meta.Problem18AnchorPrimaryEvent20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorPrimaryEvent20261001
noncomputable section
open Classical Matrix Polynomial Module
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18AnchorFixedSubspaceCoordinates20261001
open Mathproof.Problem18AnchorCoordinateEvent20261001
open Mathproof.Problem18ActualPrimaryBlock20261001
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open scoped Matrix
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {a b c d l : ℕ}
set_option backward.isDefEq.respectTransparency false

theorem tensor_selfAdjoint (A : Matrix (Fin c) (Fin a×Fin b) K) :
    ∀x y,standardHermitian c ((A*Aᴴ).toLin' x) y=
      standardHermitian c x ((A*Aᴴ).toLin' y) := by
  intro x y
  rw [standardHermitian_apply,standardHermitian_apply]
  change star ((A*Aᴴ)*ᵥx) ⬝ᵥ y=star x ⬝ᵥ ((A*Aᴴ)*ᵥy)
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

/-- The actual simple nonzero primary event supplies every algebraic clause in
the fixed-coordinate probability event, including a genuine CRT polynomial.
The fixed basis can have been chosen before A was sampled. -/
theorem primary_event_coordinates
    (W : Submodule K (Fin c→K))
    (hc : IsCompl W (W.orthogonalBilin (standardHermitian c)))
    (f : (Fin d→K) ≃ₗ[K] W)
    (g : (Fin l→K) ≃ₗ[K] W.orthogonalBilin (standardHermitian c))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate)
    (A : Matrix (Fin c) (Fin a×Fin b) K) (p : K[X])
    (hm : p.Monic) (hp : p.coeff 0≠0) (hdvd : p∣(A*Aᴴ).charpoly)
    (hcop : IsCoprime p ((A*Aᴴ).charpoly/p))
    (hfix : p.map (starRingAut : K ≃+* K).toRingHom=p)
    (hχfix : (A*Aᴴ).charpoly.map (starRingAut : K ≃+* K).toRingHom=(A*Aᴴ).charpoly)
    (hW : W=LinearMap.ker (aeval (A*Aᴴ).toLin' p)) :
    primaryCoordinates (E W hc f g) (U W hc f g) A := by
  subst W
  let S := (A*Aᴴ).toLin'
  have hdvd' : p∣S.charpoly := by simpa only [S,Matrix.charpoly_toLin'] using hdvd
  have hcop' : IsCoprime p (S.charpoly/p) := by simpa only [S,Matrix.charpoly_toLin'] using hcop
  have hχ : S.charpoly=p*(S.charpoly/p) :=
    (EuclideanDomain.mul_div_cancel' hm.ne_zero hdvd').symm
  have hqfix : (S.charpoly/p).map (starRingAut : K ≃+* K).toRingHom=S.charpoly/p := by
    rw [Polynomial.map_div,hfix]
    congr 1
    simpa only [S,Matrix.charpoly_toLin'] using hχfix
  let hpres := primary_kernel_invariant S p
  have hb : Function.Bijective (S.restrict hpres) :=
    (primary_operator_properties S p hm hp hdvd' hcop').2.2.1
  refine ⟨?_,?_,?_⟩
  · simpa only [S,LinearMap.toMatrix'_toLin'] using
      restriction_block_isUnit _ hc f g S hpres hb
  · simpa only [S,LinearMap.toMatrix'_toLin'] using invariant_block_zero _ hc f g S hpres
  · obtain ⟨t,_,ht⟩ := primary_projector_matrix _ hc f g S p (S.charpoly/p) rfl hnW
      (tensor_selfAdjoint A) hfix hqfix hcop' hχ
    exact ⟨t,by simpa only [S,LinearMap.toMatrix'_toLin'] using ht⟩

end
end Mathproof.Problem18AnchorPrimaryEvent20261001
end

-- Module 664/1686: Mathproof.Meta.Problem18AnchorHermitianSubspace20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorHermitianSubspace20261001
noncomputable section
open Classical Matrix Module Polynomial
open scoped Matrix
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18AnchorFixedSubspaceCoordinates20261001
open Mathproof.Problem18AnchorCoordinateEvent20261001
open Mathproof.Problem18AnchorCoordinateBounds20261001
open Mathproof.Problem18AnchorMetricCoordinates20261001
open Mathproof.Problem18AnchorComplementCoordinates20261001
open Mathproof.Problem18AnchorPrimaryEvent20261001
open Mathproof.Problem18AnchorSourceReference20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedUniformError20261001
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {m r a b c : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- Literal simple nonzero primary-kernel event. All polynomial and kernel data
are evaluated on the same sampled tensor. -/
def primaryAt (W : Submodule K (Fin c→K)) (A : Matrix (Fin c) (Fin a×Fin b) K) : Prop :=
  ∃p : K[X],p.Monic ∧ p.coeff 0≠0 ∧ p∣(A*Aᴴ).charpoly ∧
    IsCoprime p ((A*Aᴴ).charpoly/p) ∧
    p.map (starRingAut : K ≃+* K).toRingHom=p ∧
    (A*Aᴴ).charpoly.map (starRingAut : K ≃+* K).toRingHom=(A*Aᴴ).charpoly ∧
    W=LinearMap.ker (aeval (A*Aᴴ).toLin' p)

/-- Full quantitative estimate for one actual fixed Hermitian regular subspace.
Its source/complement bases are constructed before sampling A. No basis count,
postselection uniformity or conditional independence premise appears. -/
theorem fixed_subspace_bound {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (W : Submodule K (Fin c→K))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate)
    (hdW : Module.finrank K W=(m+m)+r)
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b)
    (hbc : b≤ c) (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryAt W A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*(c-((m+m)+r))))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have hcomp := Problem18HermitianRegularWitt20260929.regular_isCompl
    hcard hstar (standardHermitian c) (standardHermitian_symm c) W hnW.1
  let bW := (Module.finBasis K W).reindex (finCongr hdW)
  obtain ⟨f,hf⟩ := hermitian_source_coordinates hcard hstar m r
    ((standardHermitian c).domRestrict₁₂ W W) ((standardHermitian_symm c).domRestrict W) hnW bW
  obtain ⟨g⟩ := exists_complement_basis W hcomp hdW
  let J := complementMetric W g
  have hJ : J.IsHermitian := complement_hermitian W g
  have hnJ : J.det≠0 := complement_det_ne_zero W hcomp g
  have hGram : (E W hcomp f g)ᴴ*E W hcomp f g=
      fromBlocks (sourceMetric (m:=m) (1 : Matrix (Fin r) (Fin r) K)) 0 0 J :=
    full_adapted_gram W hcomp g f _ hf
  have hbound := hermitian_coordinate_bound hcard hstar hc ha hb hd (Nat.sub_le_sub_right hbc _)
    (1 : Matrix (Fin r) (Fin r) K) (by simp) (by simp) J hJ hnJ
    (E W hcomp f g) (U W hcomp f g) (inverse_left W hcomp f g) (inverse_right W hcomp f g)
    hGram (sourceMetric_isUnit _ (by simp)) hr hrb
  apply le_trans _ hbound
  apply probability_mono
  intro A hA
  rcases hA.1 with ⟨p,hm,hp,hdvd,hcop,hfix,hχfix,hW⟩
  exact ⟨primary_event_coordinates W hcomp f g hnW A p hm hp hdvd hcop hfix hχfix hW,hA.2⟩

end
end Mathproof.Problem18AnchorHermitianSubspace20261001
end

-- Module 665/1686: Mathproof.Meta.Problem18AnchorOrdinarySubspace20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorOrdinarySubspace20261001
noncomputable section
open Classical Matrix Module Polynomial
open scoped Matrix
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18AnchorFixedSubspaceCoordinates20261001
open Mathproof.Problem18AnchorCoordinateEvent20261001
open Mathproof.Problem18AnchorCoordinateBounds20261001
open Mathproof.Problem18AnchorMetricCoordinates20261001
open Mathproof.Problem18AnchorComplementCoordinates20261001
open Mathproof.Problem18AnchorPrimaryEvent20261001
open Mathproof.Problem18AnchorSourceReference20261001
open Mathproof.Problem18AnchorHermitianSubspace20261001 (primaryAt)
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedUniformError20261001
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K] {m r a b c l : ℕ}
set_option backward.isDefEq.respectTransparency false

def ordinaryForm (c : ℕ) : LinearMap.BilinForm K (Fin c→K) := (1 : Matrix (Fin c) (Fin c) K).toBilin'

theorem ordinary_apply (x y : Fin c→K) : ordinaryForm (K:=K) c x y=standardHermitian c x y := by
  simp only [ordinaryForm,Matrix.toBilin'_apply',Matrix.one_mulVec,standardHermitian_apply,star_trivial]

theorem ordinary_symmetric : (ordinaryForm (K:=K) c).IsSymm :=
  ⟨fun x y=>by rw [ordinary_apply,ordinary_apply]; simp only [standardHermitian_apply,star_trivial]; exact dotProduct_comm x y⟩

theorem ordinary_restrict_nondegenerate (W : Submodule K (Fin c→K))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate) :
    ((ordinaryForm c).restrict W).Nondegenerate := by
  constructor
  · intro x hx
    apply hnW.1 x
    intro y
    change standardHermitian c x.val y.val=0
    rw [←ordinary_apply]
    exact hx y
  · intro x hx
    apply hnW.2 x
    intro y
    change standardHermitian c y.val x.val=0
    rw [←ordinary_apply]
    exact hx y

theorem ordinary_toHermitian_nondegenerate (W : Submodule K (Fin c→K))
    (hnW : ((ordinaryForm c).restrict W).Nondegenerate) :
    ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate := by
  constructor
  · intro x hx
    apply hnW.1 x
    intro y
    change ordinaryForm c x.val y.val=0
    rw [ordinary_apply]
    exact hx y
  · intro x hx
    apply hnW.2 x
    intro y
    change ordinaryForm c y.val x.val=0
    rw [ordinary_apply]
    exact hx y

theorem ordinary_nondegenerate : (ordinaryForm (K:=K) c).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp)

theorem ordinary_orthogonal (W : Submodule K (Fin c→K)) :
    (ordinaryForm c).orthogonal W=W.orthogonalBilin (standardHermitian c) := by
  ext x
  change (∀y∈W,ordinaryForm c y x=0)↔(∀y∈W,standardHermitian c y x=0)
  simp only [ordinary_apply]

theorem regular_isCompl (W : Submodule K (Fin c→K))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate) :
    IsCompl W (W.orthogonalBilin (standardHermitian c)) := by
  rw [←ordinary_orthogonal (K:=K) W]
  have hr : ((ordinaryForm (K:=K) c).restrict W).Nondegenerate :=
    ordinary_restrict_nondegenerate (K:=K) W hnW
  exact (ordinaryForm (K:=K) c).isCompl_orthogonal_of_restrict_nondegenerate (W:=W)
    (ordinary_symmetric (K:=K) (c:=c)).isRefl hr

theorem complement_alt_iff (W : Submodule K (Fin c→K))
    (g : (Fin l→K) ≃ₗ[K] W.orthogonalBilin (standardHermitian c)) :
    (complementMetric W g).toBilin'.IsAlt ↔
      ((ordinaryForm c).restrict (W.orthogonalBilin (standardHermitian c))).IsAlt := by
  constructor
  · intro h x
    obtain ⟨u,rfl⟩ := g.surjective x
    change ordinaryForm c (g u).val (g u).val=0
    rw [ordinary_apply,complement_pairing]
    simpa only [Matrix.toBilin'_apply',star_trivial] using h u
  · intro h x
    have hh := h (g x)
    change ordinaryForm c (g x).val (g x).val=0 at hh
    rw [ordinary_apply,complement_pairing] at hh
    simpa only [Matrix.toBilin'_apply',star_trivial] using hh

/-- Full odd-field fixed-subspace bound, with actual source and complement bases
constructed from the regular subspace and no additional form-model hypothesis. -/
theorem odd_fixed_subspace_bound (hodd : ringChar K≠2)
    (W : Submodule K (Fin c→K))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate)
    (hdW : Module.finrank K W=(m+m)+(r+1))
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+(r+1))≤b)
    (hbc : b≤ c) (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryAt W A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+(r+1))*(c-((m+m)+(r+1)))))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have h2 : (2:K)≠0 := by
    intro h
    letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero (R:=K) Nat.prime_two).mpr h
    exact hodd (ringChar.eq K 2)
  have hcomp := regular_isCompl W hnW
  let bW := (Module.finBasis K W).reindex (finCongr hdW)
  obtain ⟨C,f,hC,hsC,hB,hf⟩ := odd_source_coordinates hodd m r ((ordinaryForm c).restrict W)
    (ordinary_symmetric.restrict W) (ordinary_restrict_nondegenerate W hnW) bW
  have hf' : ∀x y,standardHermitian c (f x).val (f y).val=star x ⬝ᵥ(sourceMetric C*ᵥy) := by
    intro x y
    rw [←ordinary_apply]
    exact hf x y
  obtain ⟨g⟩ := exists_complement_basis W hcomp hdW
  let J := complementMetric W g
  have hJ : J.IsSymm := Matrix.isHermitian_iff_isSymm.mp (complement_hermitian W g)
  have hnJ : J.det≠0 := complement_det_ne_zero W hcomp g
  have hGram := full_adapted_gram W hcomp g f (sourceMetric C) hf'
  have hbound := odd_coordinate_bound h2 hc ha hb hd (Nat.sub_le_sub_right hbc _)
    C hC hsC J hJ hnJ (E W hcomp f g) (U W hcomp f g)
    (inverse_left W hcomp f g) (inverse_right W hcomp f g) hGram hB hr hrb
  apply le_trans _ hbound
  apply probability_mono
  intro A hA
  rcases hA.1 with ⟨p,hm,hp,hdvd,hcop,hfix,hχfix,hW⟩
  exact ⟨primary_event_coordinates W hcomp f g hnW A p hm hp hdvd hcop hfix hχfix hW,hA.2⟩

/-- Full ordinary characteristic-two fixed-subspace bound. Alternating and
nonalternating complements are handled by their respective actual Gram laws. -/
theorem charTwo_fixed_subspace_bound [CharP K 2]
    (W : Submodule K (Fin c→K))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate)
    (haW : ¬((ordinaryForm c).restrict W).IsAlt)
    (hdW : Module.finrank K W=(m+m)+(r+1))
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+(r+1))≤b)
    (hbc : b≤ c) (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryAt W A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+(r+1))*(c-((m+m)+(r+1)))))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have hcomp := regular_isCompl W hnW
  let bW := (Module.finBasis K W).reindex (finCongr hdW)
  obtain ⟨C,f,hC,hsC,hB,hf⟩ := charTwo_source_coordinates m r ((ordinaryForm c).restrict W)
    (ordinary_symmetric.restrict W) (ordinary_restrict_nondegenerate W hnW) haW bW
  have hf' : ∀x y,standardHermitian c (f x).val (f y).val=star x ⬝ᵥ(sourceMetric C*ᵥy) := by
    intro x y
    rw [←ordinary_apply]
    exact hf x y
  let Z := W.orthogonalBilin (standardHermitian c)
  have hdim : Module.finrank K Z=c-((m+m)+(r+1)) := by
    have he := (Submodule.prodEquivOfIsCompl W Z hcomp).finrank_eq
    rw [Module.finrank_prod,hdW] at he
    simp only [Module.finrank_pi,Module.finrank_self,Fintype.card_fin,mul_one] at he
    omega
  have reduce {l : ℕ} (g : (Fin l→K) ≃ₗ[K] Z) :
      probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryAt W A ∧ firstBad A)≤
      probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>
        primaryCoordinates (E W hcomp f g) (U W hcomp f g) A ∧ firstBad A) := by
    apply probability_mono
    intro A hA
    rcases hA.1 with ⟨p,hm,hp,hdvd,hcop,hfix,hχfix,hW⟩
    exact ⟨primary_event_coordinates W hcomp f g hnW A p hm hp hdvd hcop hfix hχfix hW,hA.2⟩
  by_cases hZ : ((ordinaryForm c).restrict Z).IsAlt
  · have hnZ := ordinary_restrict_nondegenerate Z (complement_nondegenerate W hcomp)
    have hev := Mathproof.Problem18AlternatingClassification20260930.even_finrank_of_nondegenerate_alt
      ((ordinaryForm c).restrict Z) hZ hnZ
    obtain ⟨t,ht⟩ := hev
    let g : (Fin (t+t)→K) ≃ₗ[K] Z := ((Module.finBasis K Z).reindex (finCongr ht)).equivFun.symm
    let J := complementMetric W g
    have hJ : J.IsSymm := Matrix.isHermitian_iff_isSymm.mp (complement_hermitian W g)
    have hnJ := complement_det_ne_zero W hcomp g
    have halt : J.toBilin'.IsAlt := (complement_alt_iff W g).mpr hZ
    have hsize : t+t=c-((m+m)+(r+1)) := ht.symm.trans hdim
    have hbound := alternating_coordinate_bound hc ha hb hd (by omega)
      C hC hsC J hJ hnJ halt (E W hcomp f g) (U W hcomp f g)
      (inverse_left W hcomp f g) (inverse_right W hcomp f g)
      (full_adapted_gram W hcomp g f _ hf') hB hr hrb
    have hout := (reduce g).trans hbound
    simpa only [show 2*t=t+t by omega,hsize] using hout
  · obtain ⟨g⟩ := exists_complement_basis W hcomp hdW
    let J := complementMetric W g
    have hJ : J.IsSymm := Matrix.isHermitian_iff_isSymm.mp (complement_hermitian W g)
    have hnJ := complement_det_ne_zero W hcomp g
    have halt : ¬J.toBilin'.IsAlt := fun h=>hZ ((complement_alt_iff W g).mp h)
    have hbound := charTwo_coordinate_bound hc ha hb hd (Nat.sub_le_sub_right hbc _)
      C hC hsC J hJ hnJ halt (E W hcomp f g) (U W hcomp f g)
      (inverse_left W hcomp f g) (inverse_right W hcomp f g)
      (full_adapted_gram W hcomp g f _ hf') hB hr hrb
    exact (reduce g).trans hbound

end
end Mathproof.Problem18AnchorOrdinarySubspace20261001
end

-- Module 666/1686: Mathproof.Meta.Problem18AnchorSubspaceUnion20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorSubspaceUnion20261001
noncomputable section
open Classical
open scoped BigOperators
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18AnchorCoordinateEvent20261001 (probability_mono)
variable {X I : Type*} [Fintype X] [Fintype I]

/-- The union bound is on actual finite events, so no independence is required. -/
theorem probability_exists_le_sum (P : I→X→Prop) :
    probability (fun x=>∃i,P i x)≤∑i,probability (P i) := by
  unfold probability
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f : {x : X//∃i,P i x}→((i : I)×{x : X//P i x}) :=
    fun x=>⟨Classical.choose x.property,⟨x.val,Classical.choose_spec x.property⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : ((i : I)×{x : X//P i x})=>z.2.val) h)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hc
  exact_mod_cast hc

theorem probability_or_le (P Q : X→Prop) :
    probability (fun x=>P x ∨ Q x)≤probability P+probability Q := by
  have hh := probability_exists_le_sum (fun i : Bool=>if i then P else Q)
  simpa only [Bool.exists_bool,Bool.false_eq_true,if_false,if_true,Fintype.sum_bool,or_comm] using hh

variable {K : Type*} [Field K] [Fintype K] {c : ℕ}
attribute [local instance] Fintype.ofFinite

/-- Summing over actual subspaces cancels the exact raw-cross probability power.
Each subspace is counted once; no choice of basis contributes multiplicity. -/
theorem subspace_union_bound (d : ℕ) (hd : d≤ c) (ε : ℝ) (hε : 0≤ε)
    (P : {W : Submodule K (Fin c→K)//Module.finrank K W=d}→X→Prop)
    (hP : ∀W,probability (P W)≤((Fintype.card K:ℝ)^(d*(c-d)))⁻¹*ε) :
    probability (fun x=>∃W,P W x)≤4*ε := by
  let S := {W : Submodule K (Fin c→K)//Module.finrank K W=d}
  have hc : (Nat.card S:ℝ)≤4*(Fintype.card K:ℝ)^(d*(c-d)) := by
    simpa only [Module.finrank_pi,Module.finrank_self,Fintype.card_fin,mul_one] using
      (Mathproof.Problem18ExtensionSubspaceFraction20260930.subspace_card_bounds
        (K:=K) (V:=Fin c→K) d (by simpa using hd)).2
  have hq : (0:ℝ)<(Fintype.card K:ℝ)^(d*(c-d)) := by positivity
  calc
    _≤∑W,probability (P W) := probability_exists_le_sum P
    _≤∑_W : S,((Fintype.card K:ℝ)^(d*(c-d)))⁻¹*ε := Finset.sum_le_sum (fun W _=>hP W)
    _=(Nat.card S:ℝ)*(((Fintype.card K:ℝ)^(d*(c-d)))⁻¹*ε) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _≤(4*(Fintype.card K:ℝ)^(d*(c-d)))*(((Fintype.card K:ℝ)^(d*(c-d)))⁻¹*ε) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (inv_nonneg.mpr hq.le) hε)
    _=4*ε := by rw [mul_assoc,←mul_assoc ((Fintype.card K:ℝ)^(d*(c-d))),mul_inv_cancel₀ hq.ne',one_mul]

/-- Actual subspace and degree union for a finite primary window. -/
theorem window_union_bound (D L b : ℕ) (hD : 1≤D) (hLb : L≤b) (hLc : L≤ c)
    (ε : ℝ) (hε : 0≤ε)
    (P : ∀d : {d : ℕ//d∈Finset.Icc D L},
      {W : Submodule K (Fin c→K)//Module.finrank K W=d.val}→X→Prop)
    (hP : ∀d W,probability (P d W)≤((Fintype.card K:ℝ)^(d.val*(c-d.val)))⁻¹*ε) :
    probability (fun x=>∃d W,P d W x)≤4*(b:ℝ)*ε := by
  have hcard : Fintype.card {d : ℕ//d∈Finset.Icc D L}≤b := by
    rw [Fintype.card_coe,Nat.card_Icc]
    omega
  calc
    _≤∑d,probability (fun x=>∃W,P d W x) := probability_exists_le_sum _
    _≤∑_d : {d : ℕ//d∈Finset.Icc D L},4*ε := by
      apply Finset.sum_le_sum
      intro d _
      exact subspace_union_bound d.val ((Finset.mem_Icc.mp d.property).2.trans hLc) ε hε (P d) (hP d)
    _=(Fintype.card {d : ℕ//d∈Finset.Icc D L}:ℝ)*(4*ε) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _≤(b:ℝ)*(4*ε) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _=4*(b:ℝ)*ε := by ring

end
end Mathproof.Problem18AnchorSubspaceUnion20261001
end

-- Module 667/1686: Mathproof.Meta.Problem18AnchorWindowDecay20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorWindowDecay20261001
noncomputable section
open Mathproof.Problem18RootConditionedUniformError20261001

private theorem log_two_lower : (1/2:ℝ)≤Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h ⊢
  linarith

/-- The actual full-anchor constant is absorbed by the chosen spectral degree
window, retaining the integer ceiling in the certified anchor exponent. -/
theorem anchor_error_small (q b : ℝ) (hq : 2≤q) (hb : 1≤b)
    (t m : ℕ) (ht : 1≤t) (hlog : Real.log b≤t) (hm : 1024*t≤ m) :
    640*(q^((m+m+127)/128))⁻¹≤Real.exp (-3*Real.log b) := by
  have hq0 : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  have hexp : 16*t≤(m+m+127)/128 := by omega
  have hden : (2:ℝ)^(16*t)≤q^((m+m+127)/128) :=
    (pow_le_pow_left₀ (by norm_num) hq _).trans (pow_le_pow_right₀ hq1 hexp)
  have hnum : (640:ℝ)≤2^(10*t) := by
    calc
      (640:ℝ)≤2^10 := by norm_num
      _≤2^(10*t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hratio : (2:ℝ)^(10*t)/2^(16*t)=((2:ℝ)^(6*t))⁻¹ := by
    rw [show 16*t=10*t+6*t by omega,pow_add]
    field_simp
  calc
    _ = (640:ℝ)/q^((m+m+127)/128) := (div_eq_mul_inv ..).symm
    _ ≤ (640:ℝ)/2^(16*t) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ ≤ (2:ℝ)^(10*t)/2^(16*t) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((2:ℝ)^(6*t))⁻¹ := hratio
    _ = Real.exp (-((6*t:ℕ):ℝ)*Real.log 2) := by
      rw [show -((6*t:ℕ):ℝ)*Real.log 2= -(((6*t:ℕ):ℝ)*Real.log 2) by ring,
        Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ Real.exp (-3*Real.log b) := by
      apply Real.exp_le_exp.mpr
      have ht0 : (0:ℝ)≤t := by positivity
      have hh := log_two_lower
      push_cast
      nlinarith

/-- The common actual replacement error is exponentially small throughout the
same degree window; its square-root factor is absorbed explicitly. -/
theorem replacement_error_small (q : ℝ) (hq : 2≤q) (b t : ℕ)
    (hb : 1≤b) (ht : 1≤t) (hlog : Real.log (b:ℝ)≤t) (hbt : 1024*t≤b) :
    errorBound q b≤Real.exp (-3*Real.log (b:ℝ)) := by
  have hq0 : 0<q := by linarith
  have hbR : (1:ℝ)≤b := by exact_mod_cast hb
  have hb0 : (0:ℝ)<b := by linarith
  have ht0 : (0:ℝ)≤t := by positivity
  have hbtR : 1024*(t:ℝ)≤b := by exact_mod_cast hbt
  have hlogq : (1/2:ℝ)≤Real.log q := log_two_lower.trans
    (Real.log_le_log (by norm_num) hq)
  have hs0 : Real.sqrt (b:ℝ)≤b := (Real.sqrt_le_left hb0.le).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbR) hb0.le])
  have hs : Real.sqrt (b:ℝ)≤Real.exp (t:ℝ) :=
    hs0.trans (by
      rw [←Real.exp_log hb0]
      exact Real.exp_le_exp.mpr hlog)
  have h2 : (2:ℝ)≤Real.exp 1 := by
    have hh := Real.add_one_le_exp (1:ℝ)
    norm_num at hh ⊢
    exact hh
  have h12 : (12:ℝ)≤Real.exp (4*(t:ℝ)) := by
    calc
      12≤(2:ℝ)^4 := by norm_num
      _≤(2:ℝ)^(4*t) := pow_le_pow_right₀ (by norm_num) (by omega)
      _≤(Real.exp 1)^(4*t) := pow_le_pow_left₀ (by norm_num) h2 _
      _=Real.exp (4*(t:ℝ)) := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpow : q^(-((b:ℝ)/32))≤Real.exp (-16*(t:ℝ)) := by
    rw [Real.rpow_def_of_pos hq0]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogq hb0.le]
  calc
    errorBound q b≤Real.exp (4*(t:ℝ))*Real.exp (t:ℝ)*Real.exp (-16*(t:ℝ)) := by
      unfold errorBound
      exact mul_le_mul (mul_le_mul h12 hs (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        hpow (by positivity) (by positivity)
    _=Real.exp (-11*(t:ℝ)) := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
    _≤Real.exp (-3*Real.log (b:ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
/-- Every integer degree in the actual sieve window meets the anchor rank,
residual-dimension and raw-conditioning margins used in the first-family bound. -/
theorem window_rank_parameters (b d : ℕ) (hb : 1≤b)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b)
    (hlo : 4096*(Nat.ceil (Real.log (b:ℝ))+1)≤d)
    (hhi : d≤b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))) :
    let t := Nat.ceil (Real.log (b:ℝ))+1
    let m := d/4
    1≤t ∧ Real.log (b:ℝ)≤t ∧ 1024*t≤ m ∧ 256≤ m+m ∧
      2*(m+m)≤b ∧ 1≤d-(m+m) ∧ (m+m)+(d-(m+m))=d ∧
      64*d≤b ∧ 1024*t≤b := by
  let t := Nat.ceil (Real.log (b:ℝ))+1
  let m := d/4
  have ht : 1≤t := by dsimp [t]; omega
  have hlog : Real.log (b:ℝ)≤(t:ℝ) := by
    have hh := Nat.le_ceil (Real.log (b:ℝ))
    dsimp [t]
    push_cast
    linarith
  have hlow : 4096*t≤d := hlo
  have hhigh : d≤b/(1024*t) := hhi
  have hm : 1024*t≤ m := by dsimp [m]; omega
  have hprod : d*(1024*t)≤b :=
    (Nat.le_div_iff_mul_le (by omega : 0<1024*t)).mp hhigh
  have hd : d≤b := by nlinarith
  have hm4 : 4*m≤d := by dsimp [m]; omega
  refine ⟨ht,hlog,hm,by omega,by omega,?_,?_,?_,?_⟩
  · omega
  · omega
  · nlinarith
  · nlinarith

/-- After the actual subspace power has canceled, summing the common window
error retains the required inverse-square-root rate. -/
theorem degree_union_error (b : ℝ) (hb : 1≤b) :
    8*b*Real.exp (-3*Real.log b)≤8/Real.sqrt b := by
  have hb0 : 0<b := by linarith
  have hs : 0<Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsle : Real.sqrt b≤b := (Real.sqrt_le_left hb0.le).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hb0.le])
  have he : Real.exp (-3*Real.log b)=(b^3)⁻¹ := by
    rw [show -3*Real.log b= -(3*Real.log b) by ring,Real.exp_neg]
    congr 1
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hb0]
  rw [he]
  apply (le_div_iff₀ hs).mpr
  have heq : (8*b*(b^3)⁻¹)*Real.sqrt b=(8*Real.sqrt b)/(b^2) := by field_simp
  rw [heq]
  apply (div_le_iff₀ (pow_pos hb0 2)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) hb0.le]

end
end Mathproof.Problem18AnchorWindowDecay20261001
end

-- Module 668/1686: Mathproof.Meta.Problem18OrdinaryFirstGeneration20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryFirstGeneration20261001
noncomputable section
open Classical Matrix Polynomial Module
open scoped Matrix BigOperators
open Mathproof.Problem18AnchorHermitianSubspace20261001 (primaryAt)
open Mathproof.Problem18AnchorOrdinarySubspace20261001
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18AnchorCoordinateEvent20261001
open Mathproof.Problem18AnchorSubspaceUnion20261001
open Mathproof.Problem18AnchorWindowDecay20261001
open Mathproof.Problem18AnchorPrimaryEvent20261001
open Mathproof.Problem18ActualPrimaryBlock20261001
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedUniformError20261001
open Mathproof.Problem18SpectralWindowWeights20260930
open Mathproof.Problem18HermitianSpectralSieve20261001 (windowPolynomial)
open Mathproof.Problem18HermitianSpectralMatrix20261001 (window_constant_ne_zero)
open Mathproof.Problem18RectangularPrimaryTransfer20261001
open Mathproof.Problem18InvolutionNorm20260930
attribute [local instance] Fintype.ofFinite
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K]
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Finset.univ

/-- Actual ordinary odd first-family failure, including all complementary form types. -/
theorem odd_first_family_failure_le (hodd : ringChar K≠2)
    (a b c : ℕ) (ha : 2≤a+1) (hb : 8≤b) (hbc : b≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>
      Algebra.adjoin K (Set.range (Mathproof.Problem18LargeSourcePredicate20261001.firstFamily A))≠⊤)≤
      (Real.sqrt ((12:ℝ)*(Real.exp 64+2))+8)*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  have h2 : (2:K)≠0 := by
    intro h
    letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero (R:=K) Nat.prime_two).mpr h
    exact hodd (ringChar.eq K 2)
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let p (z : Window K D L) := windowPolynomial z
  let N (A : Matrix (Fin c) (Fin (a+1)×Fin b) K) := NoPrimary p (A*Aᴴ)
  let P (d : {d : ℕ//d∈Finset.Icc D L})
      (W : {W : Submodule K (Fin c→K)//Module.finrank K W=d.val})
      (A : Matrix (Fin c) (Fin (a+1)×Fin b) K) :=
    ((standardHermitian c).domRestrict₁₂ W.val W.val).Nondegenerate ∧ primaryAt W.val A ∧ firstBad A
  have hD : 2≤D := by dsimp [D]; omega
  have hLb : L≤b := Nat.div_le_self _ _
  have hLc : L≤ c := hLb.trans hbc
  have hq : (2:ℝ)≤Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  have hper : ∀d W,probability (P d W)≤
      ((Fintype.card K:ℝ)^(d.val*(c-d.val)))⁻¹*(2*Real.exp (-3*Real.log (b:ℝ))) := by
    intro d W
    by_cases hnW : ((standardHermitian c).domRestrict₁₂ W.val W.val).Nondegenerate
    · let m := d.val/4
      let r := d.val-(m+m)-1
      have hh := window_rank_parameters b d.val (by omega) hlarge
        (Finset.mem_Icc.mp d.property).1 (Finset.mem_Icc.mp d.property).2
      dsimp only at hh
      rcases hh with ⟨ht,hlog,hm,hr,hrb,hres,hdim0,hd,hbt⟩
      change 1≤d.val-(m+m) at hres
      change (m+m)+(d.val-(m+m))=d.val at hdim0
      have hdim : (m+m)+(r+1)=d.val := by dsimp only [r]; omega
      have hdW : Module.finrank K W.val=(m+m)+(r+1) := W.property.trans hdim.symm
      have hf := odd_fixed_subspace_bound hodd W.val hnW hdW
        (by omega) ha hb (by simpa only [hdim] using hd) hbc hr hrb
      have he1 := anchor_error_small (Fintype.card K:ℝ) (b:ℝ) hq (by exact_mod_cast (show 1≤b by omega))
        (Nat.ceil (Real.log (b:ℝ))+1) m ht hlog hm
      have he2 := replacement_error_small (Fintype.card K:ℝ) hq b
        (Nat.ceil (Real.log (b:ℝ))+1) (by omega) ht hlog hbt
      have hsum : 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b≤
          2*Real.exp (-3*Real.log (b:ℝ)) := by linarith
      have hout := hf.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      simpa only [P,hnW,not_false_eq_true,true_and,hdim] using hout
    · have hz : probability (P d W)=0 := by simp [P,hnW,probability]
      rw [hz]
      positivity
  have hu := window_union_bound (K:=K) D L b (by omega) hLb hLc
    (2*Real.exp (-3*Real.log (b:ℝ))) (by positivity) P hper
  have hu' : probability (fun A=>∃d W,P d W A)≤8/Real.sqrt (b:ℝ) := by
    apply hu.trans
    calc
      4*(b:ℝ)*(2*Real.exp (-3*Real.log (b:ℝ))) =
          8*(b:ℝ)*Real.exp (-3*Real.log (b:ℝ)) := by ring
      _ ≤ 8/Real.sqrt (b:ℝ) :=
        degree_union_error (b:ℝ) (by exact_mod_cast (show 1≤b by omega))
  have hi : ∀A,firstBad A→N A ∨ ∃d W,P d W A := by
    intro A hbad
    by_cases hN : N A
    · exact Or.inl hN
    · right
      change ¬∀z : Window K D L,¬(p z∣(A*Aᴴ).charpoly ∧ IsCoprime (p z) ((A*Aᴴ).charpoly/p z)) at hN
      push_neg at hN
      obtain ⟨z,hdvd,hcop⟩ := hN
      have hm : (p z).Monic := z.2.val.property.1
      have hp : (p z).coeff 0≠0 := window_constant_ne_zero hD z
      have hfix : (p z).map (starRingAut : K ≃+* K).toRingHom=p z := by
        ext i
        rw [Polynomial.coeff_map]
        exact star_trivial _
      let S := (A*Aᴴ).toLin'
      let W := LinearMap.ker (aeval S (p z))
      have hdvd' : p z∣S.charpoly := by simpa only [S,Matrix.charpoly_toLin'] using hdvd
      have hcop' : IsCoprime (p z) (S.charpoly/p z) := by simpa only [S,Matrix.charpoly_toLin'] using hcop
      have hdW : Module.finrank K W=z.1.val := by
        have hh := (primary_operator_properties S (p z) hm hp hdvd' hcop').1
        exact hh.trans z.2.val.property.2
      have hSB : ∀x y,ordinaryForm c (S x) y=ordinaryForm c x (S y) := by
        intro x y
        rw [ordinary_apply,ordinary_apply]
        exact tensor_selfAdjoint A x y
      have hnWb := ordinary_primary_regular (ordinaryForm c) ordinary_symmetric ordinary_nondegenerate
        S hSB (p z) hdvd' hcop' hm.ne_zero
      have hnW := ordinary_toHermitian_nondegenerate W hnWb
      have hχfix : (A*Aᴴ).charpoly.map (starRingAut : K ≃+* K).toRingHom=(A*Aᴴ).charpoly := by
        ext i
        rw [Polynomial.coeff_map]
        exact star_trivial _
      exact ⟨z.1,⟨W,hdW⟩,hnW,⟨p z,hm,hp,hdvd,hcop,hfix,hχfix,rfl⟩,hbad⟩
  have hs : probability N≤Real.sqrt ((12:ℝ)*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
    simpa only [probability,Mathproof.Problem18TensorSpectralTransfer20261001.density,Nat.card_eq_fintype_card] using
      Mathproof.Problem18OrdinarySpectralMatrix20261001.odd_tensor_spectral_failure_le h2
        (a+1) b c (by omega) (by omega) hbc hlarge
  have hbad := (probability_mono firstBad (fun A=>N A ∨ ∃d W,P d W A) hi).trans
    (probability_or_le N (fun A=>∃d W,P d W A))
  have hlog : 0≤Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤b by omega))
  change probability firstBad≤_
  apply (hbad.trans (add_le_add hs hu')).trans
  have hsqrt : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [←add_div]
  apply (div_le_div_iff_of_pos_right hsqrt).mpr
  nlinarith

/-- Actual ordinary charTwo first-family failure, including all complementary form types. -/
theorem charTwo_first_family_failure_le [CharP K 2]
    (a b c : ℕ) (ha : 2≤a+1) (hb : 8≤b) (hbc : b≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>
      Algebra.adjoin K (Set.range (Mathproof.Problem18LargeSourcePredicate20261001.firstFamily A))≠⊤)≤
      (Real.sqrt ((5:ℝ)*(Real.exp 64+2))+8)*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let p (z : Window K D L) := windowPolynomial z
  let N (A : Matrix (Fin c) (Fin (a+1)×Fin b) K) := NoPrimary p (A*Aᴴ)
  let P (d : {d : ℕ//d∈Finset.Icc D L})
      (W : {W : Submodule K (Fin c→K)//Module.finrank K W=d.val})
      (A : Matrix (Fin c) (Fin (a+1)×Fin b) K) :=
    (((standardHermitian c).domRestrict₁₂ W.val W.val).Nondegenerate ∧ ¬((ordinaryForm c).restrict W.val).IsAlt) ∧ primaryAt W.val A ∧ firstBad A
  have hD : 2≤D := by dsimp [D]; omega
  have hLb : L≤b := Nat.div_le_self _ _
  have hLc : L≤ c := hLb.trans hbc
  have hq : (2:ℝ)≤Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  have hper : ∀d W,probability (P d W)≤
      ((Fintype.card K:ℝ)^(d.val*(c-d.val)))⁻¹*(2*Real.exp (-3*Real.log (b:ℝ))) := by
    intro d W
    by_cases hnW : ((standardHermitian c).domRestrict₁₂ W.val W.val).Nondegenerate ∧ ¬((ordinaryForm c).restrict W.val).IsAlt
    · let m := d.val/4
      let r := d.val-(m+m)-1
      have hh := window_rank_parameters b d.val (by omega) hlarge
        (Finset.mem_Icc.mp d.property).1 (Finset.mem_Icc.mp d.property).2
      dsimp only at hh
      rcases hh with ⟨ht,hlog,hm,hr,hrb,hres,hdim0,hd,hbt⟩
      change 1≤d.val-(m+m) at hres
      change (m+m)+(d.val-(m+m))=d.val at hdim0
      have hdim : (m+m)+(r+1)=d.val := by dsimp only [r]; omega
      have hdW : Module.finrank K W.val=(m+m)+(r+1) := W.property.trans hdim.symm
      have hf := charTwo_fixed_subspace_bound W.val hnW.1 hnW.2 hdW
        (by omega) ha hb (by simpa only [hdim] using hd) hbc hr hrb
      have he1 := anchor_error_small (Fintype.card K:ℝ) (b:ℝ) hq (by exact_mod_cast (show 1≤b by omega))
        (Nat.ceil (Real.log (b:ℝ))+1) m ht hlog hm
      have he2 := replacement_error_small (Fintype.card K:ℝ) hq b
        (Nat.ceil (Real.log (b:ℝ))+1) (by omega) ht hlog hbt
      have hsum : 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b≤
          2*Real.exp (-3*Real.log (b:ℝ)) := by linarith
      have hout := hf.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      simpa only [P,hnW,not_false_eq_true,true_and,hdim] using hout
    · have hz : probability (P d W)=0 := by simp [P,hnW,probability]
      rw [hz]
      positivity
  have hu := window_union_bound (K:=K) D L b (by omega) hLb hLc
    (2*Real.exp (-3*Real.log (b:ℝ))) (by positivity) P hper
  have hu' : probability (fun A=>∃d W,P d W A)≤8/Real.sqrt (b:ℝ) := by
    apply hu.trans
    calc
      4*(b:ℝ)*(2*Real.exp (-3*Real.log (b:ℝ))) =
          8*(b:ℝ)*Real.exp (-3*Real.log (b:ℝ)) := by ring
      _ ≤ 8/Real.sqrt (b:ℝ) :=
        degree_union_error (b:ℝ) (by exact_mod_cast (show 1≤b by omega))
  have hi : ∀A,firstBad A→N A ∨ ∃d W,P d W A := by
    intro A hbad
    by_cases hN : N A
    · exact Or.inl hN
    · right
      change ¬∀z : Window K D L,¬(p z∣(A*Aᴴ).charpoly ∧ IsCoprime (p z) ((A*Aᴴ).charpoly/p z)) at hN
      push_neg at hN
      obtain ⟨z,hdvd,hcop⟩ := hN
      have hm : (p z).Monic := z.2.val.property.1
      have hp : (p z).coeff 0≠0 := window_constant_ne_zero hD z
      have hfix : (p z).map (starRingAut : K ≃+* K).toRingHom=p z := by
        ext i
        rw [Polynomial.coeff_map]
        exact star_trivial _
      let S := (A*Aᴴ).toLin'
      let W := LinearMap.ker (aeval S (p z))
      have hdvd' : p z∣S.charpoly := by simpa only [S,Matrix.charpoly_toLin'] using hdvd
      have hcop' : IsCoprime (p z) (S.charpoly/p z) := by simpa only [S,Matrix.charpoly_toLin'] using hcop
      have hdW : Module.finrank K W=z.1.val := by
        have hh := (primary_operator_properties S (p z) hm hp hdvd' hcop').1
        exact hh.trans z.2.val.property.2
      have hSB : ∀x y,ordinaryForm c (S x) y=ordinaryForm c x (S y) := by
        intro x y
        rw [ordinary_apply,ordinary_apply]
        exact tensor_selfAdjoint A x y
      have hnWb := ordinary_primary_regular (ordinaryForm c) ordinary_symmetric ordinary_nondegenerate
        S hSB (p z) hdvd' hcop' hm.ne_zero
      have hnW := ordinary_toHermitian_nondegenerate W hnWb
      have hχfix : (A*Aᴴ).charpoly.map (starRingAut : K ≃+* K).toRingHom=(A*Aᴴ).charpoly := by
        ext i
        rw [Polynomial.coeff_map]
        exact star_trivial _
      have hpos : 0<Module.finrank K W := by
        rw [hdW]
        have hz := (Finset.mem_Icc.mp z.1.property).1
        omega
      letI : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      let hpres := primary_kernel_invariant S (p z)
      have hsp : Squarefree (S.restrict hpres).charpoly := by
        rw [(primary_operator_properties S (p z) hm hp hdvd' hcop').2.1]
        exact z.2.property.squarefree
      have haW : ¬((ordinaryForm c).restrict W).IsAlt :=
        Mathproof.Problem18GramEmbeddingCard20260930.squarefree_balanced_not_alternating
          ((ordinaryForm c).restrict W) (ordinary_symmetric.restrict W) hnWb
          (S.restrict hpres) (fun x y=>hSB x.val y.val) hsp
      exact ⟨z.1,⟨W,hdW⟩,⟨hnW,haW⟩,⟨p z,hm,hp,hdvd,hcop,hfix,hχfix,rfl⟩,hbad⟩
  have hs : probability N≤Real.sqrt ((5:ℝ)*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
    have hspec := Mathproof.Problem18OrdinarySpectralMatrix20261001.charTwo_tensor_spectral_failure_le
      (K:=K) (a+1) b c (by omega) (by omega) hbc hlarge
    dsimp only at hspec
    simp only [N,p,D,L,probability,Mathproof.Problem18TensorSpectralTransfer20261001.density,
      ←Nat.card_eq_fintype_card,Matrix.conjTranspose_eq_transpose_of_trivial] at hspec ⊢
    convert! hspec using 1 <;> rfl
  have hbad := (probability_mono firstBad (fun A=>N A ∨ ∃d W,P d W A) hi).trans
    (probability_or_le N (fun A=>∃d W,P d W A))
  have hlog : 0≤Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤b by omega))
  change probability firstBad≤_
  apply (hbad.trans (add_le_add hs hu')).trans
  have hsqrt : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [←add_div]
  apply (div_le_div_iff_of_pos_right hsqrt).mpr
  nlinarith

end
end Mathproof.Problem18OrdinaryFirstGeneration20261001
end

-- Module 669/1686: Mathproof.Meta.Problem18HermitianFirstGeneration20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianFirstGeneration20261001
noncomputable section
open Classical Matrix Polynomial Module
open scoped Matrix BigOperators
open Mathproof.Problem18AnchorHermitianSubspace20261001
open Mathproof.Problem18AnchorCoordinateEvent20261001
open Mathproof.Problem18AnchorSubspaceUnion20261001
open Mathproof.Problem18AnchorWindowDecay20261001
open Mathproof.Problem18AnchorPrimaryEvent20261001
open Mathproof.Problem18ActualPrimaryBlock20261001
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedUniformError20261001
open Mathproof.Problem18SpectralWindowWeights20260930
open Mathproof.Problem18HermitianSpectralSieve20261001 (windowPolynomial)
open Mathproof.Problem18HermitianSpectralMatrix20261001 (window_constant_ne_zero)
open Mathproof.Problem18RectangularPrimaryTransfer20261001
open Mathproof.Problem18InvolutionNorm20260930
attribute [local instance] Fintype.ofFinite
variable {K : Type*} [Field K] [Fintype K] [StarRing K]
set_option backward.isDefEq.respectTransparency false

/-- Literal frozen first-family generation in the unitary branch. The proof
sums fixed actual primary subspaces, with all tensor coordinates and selections
retained, and then adds the certified actual tensor spectral failure. -/
theorem first_family_failure_le
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀x:K,star x=x^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (a b c : ℕ) (ha : 2≤a+1) (hb : 8≤b) (hbc : b≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>
      Algebra.adjoin K (Set.range (Mathproof.Problem18LargeSourcePredicate20261001.firstFamily A))≠⊤)≤
      (Real.sqrt ((5/2:ℝ)*(Real.exp 64+2))+8)*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  let F := fixedField (starRingAut : K ≃+* K)
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let p (z : Window F D L) := (windowPolynomial z).map (algebraMap F K)
  let N (A : Matrix (Fin c) (Fin (a+1)×Fin b) K) := NoPrimary p (A*Aᴴ)
  let P (d : {d : ℕ//d∈Finset.Icc D L})
      (W : {W : Submodule K (Fin c→K)//Module.finrank K W=d.val})
      (A : Matrix (Fin c) (Fin (a+1)×Fin b) K) :=
    ((standardHermitian c).domRestrict₁₂ W.val W.val).Nondegenerate ∧ primaryAt W.val A ∧ firstBad A
  have hD : 2≤D := by dsimp [D]; omega
  have hLb : L≤b := Nat.div_le_self _ _
  have hLc : L≤ c := hLb.trans hbc
  have hq : (2:ℝ)≤Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  have hper : ∀d W,probability (P d W)≤
      ((Fintype.card K:ℝ)^(d.val*(c-d.val)))⁻¹*(2*Real.exp (-3*Real.log (b:ℝ))) := by
    intro d W
    by_cases hnW : ((standardHermitian c).domRestrict₁₂ W.val W.val).Nondegenerate
    · let m := d.val/4
      let r := d.val-(m+m)
      have hh := window_rank_parameters b d.val (by omega) hlarge
        (Finset.mem_Icc.mp d.property).1 (Finset.mem_Icc.mp d.property).2
      dsimp only at hh
      rcases hh with ⟨ht,hlog,hm,hr,hrb,_,hdim,hd,hbt⟩
      change (m+m)+r=d.val at hdim
      have hdW : Module.finrank K W.val=(m+m)+r := W.property.trans hdim.symm
      have hf := fixed_subspace_bound (F:=F) hcard hstar W.val hnW hdW
        (by omega) ha hb (by simpa only [hdim] using hd) hbc hr hrb
      have he1 := anchor_error_small (Fintype.card K:ℝ) (b:ℝ) hq (by exact_mod_cast (show 1≤b by omega))
        (Nat.ceil (Real.log (b:ℝ))+1) m ht hlog hm
      have he2 := replacement_error_small (Fintype.card K:ℝ) hq b
        (Nat.ceil (Real.log (b:ℝ))+1) (by omega) ht hlog hbt
      have hsum : 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b≤
          2*Real.exp (-3*Real.log (b:ℝ)) := by linarith
      have hout := hf.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      simpa only [P,hnW,true_and,hdim] using hout
    · have hz : probability (P d W)=0 := by simp [P,hnW,probability]
      rw [hz]
      positivity
  have hu := window_union_bound (K:=K) D L b (by omega) hLb hLc
    (2*Real.exp (-3*Real.log (b:ℝ))) (by positivity) P hper
  have hu' : probability (fun A=>∃d W,P d W A)≤8/Real.sqrt (b:ℝ) := by
    apply hu.trans
    calc
      _ = 8*(b:ℝ)*Real.exp (-3*Real.log (b:ℝ)) := by ring
      _ ≤ _ := degree_union_error (b:ℝ) (by exact_mod_cast (show 1≤b by omega))
  have hi : ∀A,firstBad A→N A ∨ ∃d W,P d W A := by
    intro A hbad
    by_cases hN : N A
    · exact Or.inl hN
    · right
      change ¬∀z : Window F D L,¬(p z∣(A*Aᴴ).charpoly ∧ IsCoprime (p z) ((A*Aᴴ).charpoly/p z)) at hN
      push_neg at hN
      obtain ⟨z,hdvd,hcop⟩ := hN
      have hm : (p z).Monic := z.2.val.property.1.map _
      have hp : (p z).coeff 0≠0 := by
        rw [Polynomial.coeff_map]
        exact (_root_.map_ne_zero (algebraMap F K)).mpr (window_constant_ne_zero hD z)
      have hfix : (p z).map (starRingAut : K ≃+* K).toRingHom=p z :=
        Mathproof.Problem18UnitaryPolynomialSplit20260930.mapped_fixedField_fixed _ _
      let S := (A*Aᴴ).toLin'
      let W := LinearMap.ker (aeval S (p z))
      have hdvd' : p z∣S.charpoly := by simpa only [S,Matrix.charpoly_toLin'] using hdvd
      have hcop' : IsCoprime (p z) (S.charpoly/p z) := by simpa only [S,Matrix.charpoly_toLin'] using hcop
      have hdW : Module.finrank K W=z.1.val := by
        have hh := (primary_operator_properties S (p z) hm hp hdvd' hcop').1
        rw [Polynomial.natDegree_map] at hh
        exact hh.trans z.2.val.property.2
      have hnB : (standardHermitian (K:=K) c).Nondegenerate :=
        ⟨standardHermitian_separating c,fun x hx=>standardHermitian_separating c x
          (fun y=>(standardHermitian_symm c).isRefl.eq_zero (hx y))⟩
      have hnW := hermitian_primary_regular hcard hstar (standardHermitian c) (standardHermitian_symm c)
        hnB S (tensor_selfAdjoint A) (p z) hm.ne_zero hfix hdvd' hcop'
      have hχfix : (A*Aᴴ).charpoly.map (starRingAut : K ≃+* K).toRingHom=(A*Aᴴ).charpoly := by
        simpa only [S,Matrix.charpoly_toLin'] using
          Mathproof.Problem18HermitianIntrinsicJoint20261001.selfAdjoint_charpoly_fixed hcard hstar
            (standardHermitian c) (standardHermitian_symm c) (standardHermitian_separating c) S (tensor_selfAdjoint A)
      exact ⟨z.1,⟨W,hdW⟩,hnW,⟨p z,hm,hp,hdvd,hcop,hfix,hχfix,rfl⟩,hbad⟩
  have hs : probability N≤Real.sqrt ((5/2:ℝ)*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
    simpa only [probability,Mathproof.Problem18TensorSpectralTransfer20261001.density,Nat.card_eq_fintype_card] using
      Mathproof.Problem18HermitianSpectralMatrix20261001.tensor_spectral_failure_le hcard hstar
        (a+1) b c (by omega) (by omega) hbc hlarge
  have hbad := (probability_mono firstBad (fun A=>N A ∨ ∃d W,P d W A) hi).trans
    (probability_or_le N (fun A=>∃d W,P d W A))
  have hlog : 0≤Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤b by omega))
  change probability firstBad≤_
  apply (hbad.trans (add_le_add hs hu')).trans
  have hsqrt : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [←add_div]
  apply (div_le_div_iff_of_pos_right hsqrt).mpr
  nlinarith

end
end Mathproof.Problem18HermitianFirstGeneration20261001
end

-- Module 670/1686: Mathproof.Meta.Problem18SpectralUniversalThreshold20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SpectralUniversalThreshold20261001
noncomputable section
open Filter
open scoped Topology

/-- The concrete degree-window margin holds above one absolute natural
threshold, uniformly in every field and every tensor format. -/
theorem exists_uniform_window_threshold :
    ∃ b₀ : ℕ,1≤b₀ ∧ ∀ b : ℕ,b₀≤b → (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b := by
  have h0 : Tendsto (fun x : ℝ=>1/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ=>(Real.log x)^2/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hh : Tendsto (fun x : ℝ=>(2:ℝ)^80*(1+Real.log x)^2/x) atTop (𝓝 0) := by
    have hl := ((h0.add (h1.const_mul 2)).add h2).const_mul ((2:ℝ)^80)
    convert hl using 1
    · funext x
      ring
    · norm_num
  have he : ∀ᶠ x : ℝ in atTop,(2:ℝ)^80*(1+Real.log x)^2/x<1 :=
    hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  refine ⟨max 1 (Nat.ceil R),le_max_left _ _,?_⟩
  intro b hb
  have hb1 : 1≤b := (le_max_left _ _).trans hb
  have hb0 : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hRb : R≤(b:ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil R)).trans hb)
  have h := (div_lt_iff₀ hb0).mp (hR (b:ℝ) hRb)
  simpa only [one_mul] using h.le
end
end Mathproof.Problem18SpectralUniversalThreshold20261001
end

-- Module 671/1686: Mathproof.Meta.Problem18RootFirstGeneration20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18RootFirstGeneration20261001
noncomputable section
open Classical Matrix
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18LargeRootPredicate20261001
open Mathproof.Problem18LargeSourcePredicate20261001
open Mathproof.Problem18RootConditionedAssembly20261001
variable {K : Type} [Field K] [Fintype K]

def firstConstant : ℝ := Real.sqrt (12*(Real.exp 64+2))+8

private theorem enlarge_constant (b : ℕ) (hb : 8≤b) (C : ℝ)
    (hC : C≤12) :
    (Real.sqrt (C*(Real.exp 64+2))+8)*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ)≤
      firstConstant*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by linarith [Real.log_nonneg (show (1:ℝ)≤b by exact_mod_cast (show 1≤b by omega))])
  unfold firstConstant
  exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hC (by positivity))) le_rfl

/-- One absolute bound for the first family in every frozen root field and mode.
The root's literal q-power action supplies the unitary involution internally. -/
theorem raw_first_failure_le (u : Bool) (q : ℕ) (hv : validSize K u q)
    (a b c : ℕ) (ha : 2≤a) (hb : 8≤b) (hab : a≤b) (hbc : b≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    probability (fun A : RectTensor a b c K=>Algebra.adjoin K (Set.range (rawFirst u q A))≠⊤)≤
      firstConstant*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  cases u with
  | false =>
    letI : StarRing K := identityStar
    letI : TrivialStar K := ⟨fun _=>rfl⟩
    have he : (fun A : RectTensor (a+1) b c K=>Algebra.adjoin K (Set.range (rawFirst false q A))≠⊤)=
        (fun A=>Algebra.adjoin K (Set.range (firstFamily A))≠⊤) := by
      funext A
      rw [rawFirst_eq false q (fun _=>rfl)]
    rw [he]
    by_cases hchar : ringChar K=2
    · letI : CharP K 2 := by rw [←hchar]; infer_instance
      have hh := Mathproof.Problem18OrdinaryFirstGeneration20261001.charTwo_first_family_failure_le (K:=K) a b c ha hb hbc hlarge
      exact hh.trans (enlarge_constant b hb 5 (by norm_num))
    · exact Mathproof.Problem18OrdinaryFirstGeneration20261001.odd_first_family_failure_le (K:=K) hchar a b c ha hb hbc hlarge
  | true =>
    let d := Classical.choice (Mathproof.Problem18UnitaryRootField20260930.exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    have he : (fun A : RectTensor (a+1) b c K=>Algebra.adjoin K (Set.range (rawFirst true q A))≠⊤)=
        (fun A=>Algebra.adjoin K (Set.range (firstFamily A))≠⊤) := by
      funext A
      rw [rawFirst_eq true q (fun x=>(d.star_eq_power x).symm)]
    rw [he]
    have hσ : (starRingAut : K ≃+* K)=d.automorphism := by
      ext x
      rfl
    have hcard : Nat.card K=Nat.card (Mathproof.Problem18InvolutionNorm20260930.fixedField
        (starRingAut : K ≃+* K))^2 := by
      rw [hσ]
      exact d.quadratic_card
    have hstar : ∀x:K,star x=x^Nat.card (Mathproof.Problem18InvolutionNorm20260930.fixedField
        (starRingAut : K ≃+* K)) := by
      rw [hσ]
      exact d.star_eq_fixed_card
    have hh := Mathproof.Problem18HermitianFirstGeneration20261001.first_family_failure_le
      hcard hstar a b c ha hb hbc hlarge
    exact hh.trans (enlarge_constant b hb (5/2) (by norm_num))

/-- Roadmap22's absolute threshold and constant, with the exact frozen first
family and no oracle, distribution, independence or recovery premise. -/
theorem first_generation_universal :
    ∃b₀ : ℕ,8≤b₀ ∧ 0<firstConstant ∧
      ∀(K : Type) [Field K] [Fintype K] (u : Bool) (q a b c : ℕ),validSize K u q→
        2≤a→a≤b→b≤ c→b₀≤b→
        probability (fun A : RectTensor a b c K=>Algebra.adjoin K (Set.range (rawFirst u q A))≠⊤)≤
          firstConstant*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  obtain ⟨B,hB,hlarge⟩ := Mathproof.Problem18SpectralUniversalThreshold20261001.exists_uniform_window_threshold
  refine ⟨max 8 B,le_max_left _ _,by unfold firstConstant; positivity,?_⟩
  intro K _ _ u q a b c hv ha hab hbc hb
  exact raw_first_failure_le u q hv a b c ha ((le_max_left _ _).trans hb) hab hbc
    (hlarge b ((le_max_right _ _).trans hb))

end
end Mathproof.Problem18RootFirstGeneration20261001
end

-- Module 672/1686: Mathproof.Meta.Problem18LargeCrossGramDensity20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18LargeCrossGramDensity20261001
noncomputable section
open scoped BigOperators
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18LargeSourcePredicate20261001
open Problem18FiveSliceDensity20260929
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {a b c : ℕ}

/-- Literal coordinate permutation from raw root tensors to their middle slices. -/
def middleSliceEquiv : RectTensor a b c K ≃ (Fin b → Slice K a c) where
  toFun := middleSlice
  invFun s j ik := s ik.2 ik.1 j
  left_inv A := rfl
  right_inv s := rfl

/-- The old concrete five-slice event is exactly the frozen second-family event. -/
theorem fullCross_middleSlice_iff (A : RectTensor a b c K) :
    FullCross (middleSlice A) ↔ Algebra.adjoin K (Set.range (secondFamily A))=⊤ := by
  let e : Matrix (Fin a) (Fin a) K ≃ₐ[K] Module.End K (Fin a → K) := Matrix.toLinAlgEquiv'
  have he : e.toAlgHom '' Set.range (secondFamily A)=
      Set.range (fun ij : Fin b×Fin b =>
        Matrix.toLinAlgEquiv' (middleSlice A ij.1*(middleSlice A ij.2).conjTranspose)) := by
    ext y
    constructor
    · rintro ⟨x,⟨ij,rfl⟩,rfl⟩
      exact ⟨ij,rfl⟩
    · rintro ⟨ij,rfl⟩
      exact ⟨secondFamily A ij,⟨ij,rfl⟩,rfl⟩
  have ht : (⊤ : Subalgebra K (Matrix (Fin a) (Fin a) K)).map e.toAlgHom=⊤ := by
    rw [Algebra.map_top]
    exact (AlgHom.range_eq_top e.toAlgHom).mpr e.surjective
  change Algebra.adjoin K _=⊤ ↔ _
  rw [←he,←AlgHom.map_adjoin,←ht]
  exact ⟨fun h => Subalgebra.map_injective (f:=e.toAlgHom) e.injective h,
    fun h => congrArg (Subalgebra.map e.toAlgHom) h⟩

/-- Exact raw-tensor failure count for the actual frozen second family. -/
theorem second_generation_failure_card (ha : 2≤a) (hac : a≤ c) :
    32^(b/5)*Nat.card {A : RectTensor a b c K //
      Algebra.adjoin K (Set.range (secondFamily A))≠⊤} ≤
      29^(b/5)*Nat.card (RectTensor a b c K) := by
  let e : {A : RectTensor a b c K // Algebra.adjoin K (Set.range (secondFamily A))≠⊤} ≃
      {s : Fin b → Slice K a c // ¬FullCross s} :=
    middleSliceEquiv.subtypeEquiv (fun A => not_congr (fullCross_middleSlice_iff A).symm)
  have h := full_cross_failure_all_shapes (K:=K) ha hac b
  rw [←Nat.card_congr e,←Nat.card_congr (middleSliceEquiv (K:=K) (a:=a) (b:=b) (c:=c))] at h
  exact h

/-- The actual second-family failure probability is exponentially small. -/
theorem second_generation_failure_probability (ha : 2≤a) (hac : a≤ c) :
    (Nat.card {A : RectTensor a b c K //
      Algebra.adjoin K (Set.range (secondFamily A))≠⊤}:ℝ)/Nat.card (RectTensor a b c K) ≤
      (29/32:ℝ)^(b/5) := by
  have ht : (0:ℝ)<Nat.card (RectTensor a b c K) := by exact_mod_cast Nat.card_pos
  have hp : (0:ℝ)<(32:ℝ)^(b/5) := by positivity
  rw [div_pow]
  apply (div_le_div_iff₀ ht hp).mpr
  have h := second_generation_failure_card (K:=K) (b:=b) ha hac
  have h' : (32:ℝ)^(b/5)*Nat.card {A : RectTensor a b c K //
      Algebra.adjoin K (Set.range (secondFamily A))≠⊤} ≤
      (29:ℝ)^(b/5)*Nat.card (RectTensor a b c K) := by exact_mod_cast h
  simpa only [mul_comm] using h'
end
end Mathproof.Problem18LargeCrossGramDensity20261001
end

-- Module 673/1686: Mathproof.Meta.Problem18LargeRootDensityBase20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18LargeRootDensityBase20261001
noncomputable section
open Classical
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18LargeRootPredicate20261001
open Mathproof.Problem18LargeSourcePredicate20261001
open Mathproof.Problem18RootConditionedAssembly20261001

/-- Complementary events partition the original finite sample space. -/
theorem probability_add_not {X : Type*} [Fintype X] [Nonempty X] (P : X→Prop) :
    probability P+probability (fun x=>¬P x)=1 := by
  rw [probability_filter,probability_filter,←add_div,←Nat.cast_add]
  rw [Finset.card_filter_add_card_filter_not]
  simp

variable {K : Type} [Field K] [Fintype K]

/-- The certified cross-Gram estimate transported to the root's literal
transpose or q-power transpose, with no supplied involution. -/
theorem raw_second_failure_le (u : Bool) (q : ℕ) (hv : validSize K u q)
    (a b c : ℕ) (ha : 2≤a) (hac : a≤ c) :
    probability (fun A : RectTensor a b c K=>
      Algebra.adjoin K (Set.range (rawSecond u q A))≠⊤)≤(29/32:ℝ)^(b/5) := by
  cases u with
  | false =>
    letI : StarRing K := identityStar
    have he : (fun A : RectTensor a b c K=>
        Algebra.adjoin K (Set.range (rawSecond false q A))≠⊤)=
        (fun A=>Algebra.adjoin K (Set.range (secondFamily A))≠⊤) := by
      funext A
      rw [rawSecond_eq false q (fun _=>rfl)]
    rw [he]
    simpa only [probability,Nat.card_eq_fintype_card] using
      (Mathproof.Problem18LargeCrossGramDensity20261001.second_generation_failure_probability
        (K:=K) (b:=b) ha hac)
  | true =>
    let d := Classical.choice (Mathproof.Problem18UnitaryRootField20260930.exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    have he : (fun A : RectTensor a b c K=>
        Algebra.adjoin K (Set.range (rawSecond true q A))≠⊤)=
        (fun A=>Algebra.adjoin K (Set.range (secondFamily A))≠⊤) := by
      funext A
      rw [rawSecond_eq true q (fun x=>(d.star_eq_power x).symm)]
    rw [he]
    simpa only [probability,Nat.card_eq_fintype_card] using
      (Mathproof.Problem18LargeCrossGramDensity20261001.second_generation_failure_probability
        (K:=K) (b:=b) ha hac)

/-- Actual failure of the Boolean conjunction has a union bound; no
independence is assumed between the two families. -/
theorem raw_failure_union (u : Bool) (q a b c : ℕ) :
    probability (fun A : RectTensor a b c K=>¬RawGood u q A)≤
      probability (fun A : RectTensor a b c K=>Algebra.adjoin K (Set.range (rawFirst u q A))≠⊤)+
      probability (fun A : RectTensor a b c K=>Algebra.adjoin K (Set.range (rawSecond u q A))≠⊤) := by
  simpa only [RawGood,not_and_or] using
    (Mathproof.Problem18AnchorSubspaceUnion20261001.probability_or_le
      (fun A : RectTensor a b c K=>Algebra.adjoin K (Set.range (rawFirst u q A))≠⊤)
      (fun A : RectTensor a b c K=>Algebra.adjoin K (Set.range (rawSecond u q A))≠⊤))

/-- A failure bound is exactly a lower bound for acceptance of the actual check. -/
theorem raw_check_acceptance (u : Bool) (q a b c : ℕ) :
    probability (fun A : RectTensor a b c K=>rawCheck u q A=true)=
      1-probability (fun A : RectTensor a b c K=>¬RawGood u q A) := by
  simp_rw [rawCheck_correct]
  linarith [probability_add_not (fun A : RectTensor a b c K=>RawGood u q A)]
end
end Mathproof.Problem18LargeRootDensityBase20261001
end

-- Module 674/1686: Mathproof.Meta.Problem18LargeDensityAnalytic20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18LargeDensityAnalytic20261001
noncomputable section
open Filter
open scoped Topology

/-- The existing five-slice bound is uniformly smaller than an inverse square root. -/
theorem five_slice_sqrt_bound (b : ℕ) (hb : 1≤b) :
    (29/32:ℝ)^(b/5) ≤ 50/Real.sqrt (b:ℝ) := by
  let k := b/5
  let p : ℝ := (29/32:ℝ)^k
  have hp : 0≤p := by positivity
  have hbern : 1+(k:ℝ)*(3/29)≤(32/29:ℝ)^k := by
    simpa only [show (32/29:ℝ)-1=3/29 by norm_num] using
      (one_add_mul_sub_le_pow (by norm_num : (-1:ℝ)≤32/29) k)
  have hinv : p*(32/29:ℝ)^k=1 := by
    dsimp [p]
    rw [←mul_pow]
    norm_num
  have hmul : (1+(k:ℝ)*(3/29))*p≤1 := by
    nlinarith [mul_le_mul_of_nonneg_right hbern hp]
  have hnat : b≤5*k+4 := by dsimp [k]; omega
  have hbnd : (b:ℝ)≤50*(1+(k:ℝ)*(3/29)) := by
    have hh : (b:ℝ)≤5*(k:ℝ)+4 := by exact_mod_cast hnat
    have hk : (0:ℝ)≤k := by positivity
    nlinarith
  have hbp : (b:ℝ)*p≤50 := by
    nlinarith [mul_le_mul_of_nonneg_right hbnd hp]
  have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
  have hs : Real.sqrt (b:ℝ)≤b := Real.sqrt_le_self_iff.mpr (Or.inr hb1)
  have hpos : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.2 (by linarith)
  apply (le_div_iff₀ hpos).2
  change p*Real.sqrt (b:ℝ)≤50
  nlinarith [mul_le_mul_of_nonneg_left hs hp]

/-- One threshold chosen before every finite field and tensor shape makes the
recognizer's quantitative failure estimate at most one half. -/
theorem exists_half_threshold (C : ℝ) (hC : 0≤C) :
    ∃ B : ℕ, 1≤B ∧ ∀b : ℕ, B≤b →
      C*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ)≤1/2 := by
  have h0 : Tendsto (fun x : ℝ=>1/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ=>(Real.log x)^2/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hh : Tendsto (fun x : ℝ=>C^2*(1+Real.log x)^2/x) atTop (𝓝 0) := by
    have hl := ((h0.add (h1.const_mul 2)).add h2).const_mul (C^2)
    convert hl using 1
    · funext x; ring
    · norm_num
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  refine ⟨max 1 (Nat.ceil R),le_max_left _ _,?_⟩
  intro b hb
  have hb1 : 1≤b := (le_max_left _ _).trans hb
  have hb0 : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hRb : R≤(b:ℝ) := (Nat.le_ceil R).trans
    (by exact_mod_cast (le_max_right 1 (Nat.ceil R)).trans hb)
  have hsq := (div_lt_iff₀ hb0).mp (hR (b:ℝ) hRb)
  have hlog : 0≤1+Real.log (b:ℝ) := by
    have := Real.log_nonneg (show (1:ℝ)≤b by exact_mod_cast hb1)
    linarith
  have hs := Real.sq_sqrt hb0.le
  have hs0 := Real.sqrt_nonneg (b:ℝ)
  apply (div_le_iff₀ (Real.sqrt_pos.2 hb0)).2
  nlinarith [mul_nonneg hC hlog, sq_nonneg (2*C*(1+Real.log (b:ℝ))+Real.sqrt (b:ℝ))]
end
end Mathproof.Problem18LargeDensityAnalytic20261001
end

-- Module 675/1686: Mathproof.Meta.Problem18LargeRootDensity20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18LargeRootDensity20261001
noncomputable section
open Classical
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18LargeRootPredicate20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18LargeRootDensityBase20261001
open Mathproof.Problem18LargeDensityAnalytic20261001
open Mathproof.Problem18RootFirstGeneration20261001

def largeConstant : ℝ := firstConstant+50

/-- Full roadmap24: the exact executable conjunction has the required uniform
failure estimate and accepts at least half the sources above an absolute threshold. -/
theorem large_density_package :
    ∃B : ℕ, 8≤B ∧ 0<largeConstant ∧
      ∀(K : Type) [Field K] [Fintype K] (u : Bool) (q a b c : ℕ),
        validSize K u q→2≤a→a≤b→b≤ c→B≤b→
        probability (fun A : RectTensor a b c K=>¬RawGood u q A)≤
          largeConstant*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) ∧
        1/2≤probability (fun A : RectTensor a b c K=>rawCheck u q A=true) := by
  obtain ⟨B1,hB1,hC,hfirst⟩ := first_generation_universal
  have hLC : 0<largeConstant := by unfold largeConstant; linarith
  obtain ⟨B2,hB2,hhalf⟩ := exists_half_threshold largeConstant hLC.le
  refine ⟨max B1 B2,hB1.trans (le_max_left _ _),hLC,?_⟩
  intro K _ _ u q a b c hv ha hab hbc hb
  have hb1 : B1≤b := (le_max_left _ _).trans hb
  have hb2 : B2≤b := (le_max_right _ _).trans hb
  have hbpos : 1≤b := hB2.trans hb2
  have hlog : 0≤Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hbpos)
  have hsecond := (raw_second_failure_le u q hv a b c ha (hab.trans hbc)).trans
    (five_slice_sqrt_bound b hbpos)
  have hsecond' : probability (fun A : RectTensor a b c K=>
      Algebra.adjoin K (Set.range (rawSecond u q A))≠⊤)≤
      50*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
    apply hsecond.trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith
  have hbad := (raw_failure_union (K:=K) u q a b c).trans
    (add_le_add (hfirst K u q a b c hv ha hab hbc hb1) hsecond')
  have hbound : probability (fun A : RectTensor a b c K=>¬RawGood u q A)≤
      largeConstant*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
    calc
      _ ≤ _ := hbad
      _ = _ := by unfold largeConstant; ring
  refine ⟨hbound,?_⟩
  rw [raw_check_acceptance]
  have hh := hbound.trans (hhalf b hb2)
  linarith
end
end Mathproof.Problem18LargeRootDensity20261001
end

-- Module 676/1686: Mathproof.Meta.Problem18UniformDensityAssembly20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UniformDensityAssembly20261001
noncomputable section
open Classical
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
  Problem18TypedSourceCheck20261001 Problem18LargeRootDensity20261001
  Problem18RootConditionedAssembly20261001 Problem18LargeRootDensityBase20261001
  Problem18OrthogonalTensorBoundaryDensity20260930
open Problem18OrthogonalAssembly (RectTensor)

def c0 : Real := min Problem18BoundaryUniformDensity20261001.boundaryConstant (1/2)

theorem c0_pos : 0<c0 := lt_min Problem18BoundaryUniformDensity20261001.boundaryConstant_pos (by norm_num)

theorem density_eq_probability {X : Type*} [Fintype X] (P : X→Prop) : density P=probability P := by
  simp only [density,probability,Nat.card_eq_fintype_card]

theorem density_true {X : Type*} [Fintype X] [Nonempty X] : density (fun _ : X=>True)=1 := by
  rw [density_eq_probability,probability_filter]
  simp

theorem density_bounds {X : Type*} [Fintype X] [Nonempty X] (P : X→Prop) :
    0≤ density P ∧ density P≤1 := by
  rw [density_eq_probability,probability_filter]
  constructor
  · positivity
  · apply (div_le_one (by exact_mod_cast Fintype.card_pos (α:=X))).mpr
    exact_mod_cast Finset.card_filter_le (s:=Finset.univ) (p:=P)

theorem valid_q_one {K : Type} [Field K] [Fintype K] (u : Bool) (q : Nat)
    (hv : validSize K u q) : 1≤ q := by
  have hc := Fintype.card_pos (α:=K)
  cases u with
  | false => change q=Fintype.card K at hv; omega
  | true => change _ ∧ Fintype.card K=q*q at hv; nlinarith [hv.2]

def sourceDensity {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (B : Nat) (u : Bool) (q a b c : Nat) : Real :=
  density (fun A : RectTensor a b c K=>sourceCheck B u q A=true)

theorem sorted_density {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (B : Nat) (u : Bool) (q a b c : Nat) :
    sourceDensity (K:=K) B u q a b c=
      density (fun A : RectTensor (shape (sortOrder a b c) a b c).1
        (shape (sortOrder a b c) a b c).2.1 (shape (sortOrder a b c) a b c).2.2 K=>
          sortedCheck B u q A=true) := by
  unfold sourceDensity sourceCheck
  exact density_pullback
    (X:=RectTensor a b c K)
    (Y:=RectTensor (shape (sortOrder a b c) a b c).1
      (shape (sortOrder a b c) a b c).2.1 (shape (sortOrder a b c) a b c).2.2 K)
    (tensorEquiv (K:=K) (a:=a) (b:=b) (c:=c) (sortOrder a b c))
    (fun A=>sortedCheck B u q A=true)

theorem shape_two (o : Order) {a b c : Nat} (ha : 2≤ a) (hb : 2≤ b) (hc : 2≤ c) :
    2≤(shape o a b c).1 ∧ 2≤(shape o a b c).2.1 ∧ 2≤(shape o a b c).2.2 := by
  cases o <;> simp_all [shape]

/-- Uniform constants for the one actual typed predicate. The encoded
`goodDensity` endpoint additionally needs the concrete p36 encoding refinement. -/
theorem uniform_typed_density :
    ∃ B : Nat, 8≤ B ∧ 0<c0 ∧ 0<largeConstant ∧
      ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
        (u : Bool) (q a b c : Nat), validSize K u q→0<a→0<b→0<c→
        c0/(q:Real)≤ sourceDensity (K:=K) B u q a b c ∧
        (2≤ a→2≤ b→2≤ c→1-sourceDensity (K:=K) B u q a b c≤
          min 1 (largeConstant*(1+Real.log (median a b c))/Real.sqrt (median a b c))) ∧
        (median a b c<B→∀A : RectTensor a b c K,sourceCheck B u q A=true) := by
  obtain ⟨B,hB,hC,hlarge⟩ := large_density_package
  refine ⟨B,hB,c0_pos,hC,?_⟩
  intro K _ _ _ _ _ u q a b c hv ha hb hc
  have hq : (1:Real)≤ q := by exact_mod_cast valid_q_one u q hv
  have hcle : c0/(q:Real)≤ c0 := div_le_self c0_pos.le hq
  have hchalf : c0≤(1/2:Real) := min_le_right _ _
  have hsort := sorted_shape a b c
  have hpos := shape_positive (sortOrder a b c) ha hb hc
  have hmid := sorted_middle_median a b c
  let s := shape (sortOrder a b c) a b c
  have hs : s.1≤ s.2.1 ∧ s.2.1≤ s.2.2 := hsort
  have hp : 0<s.1 ∧ 0<s.2.1 ∧ 0<s.2.2 := hpos
  have hm : s.2.1=median a b c := hmid
  have hdens := sorted_density (K:=K) B u q a b c
  change sourceDensity (K:=K) B u q a b c=
    density (fun A : RectTensor s.1 s.2.1 s.2.2 K=>sortedCheck B u q A=true) at hdens
  have hlower : c0/(q:Real)≤ sourceDensity (K:=K) B u q a b c := by
    rw [hdens]
    by_cases hsmall : s.2.1<B
    · simp only [sortedCheck,if_pos hsmall,Bool.true_eq,density_true]
      linarith
    · have hbig : B≤ s.2.1 := Nat.le_of_not_lt hsmall
      by_cases hone : s.1=1
      · have hbd := Problem18BoundaryUniformDensity20261001.first_good_density
          (K:=K) (b:=s.2.1) (c:=s.2.2) u q hv (by omega) (by omega)
        have he : (fun A : RectTensor s.1 s.2.1 s.2.2 K=>sortedCheck B u q A=true)=
            (fun A=>Problem18BoundaryUniformDensity20261001.FirstRawGood u q (hone ▸ A)) := by
          funext A
          simp only [sortedCheck,if_neg hsmall,dif_pos hone,
            Problem18BoundaryRawChecks20261001.firstCheck_correct]
        rw [he]
        have heq : density (fun A : RectTensor s.1 s.2.1 s.2.2 K=>
          Problem18BoundaryUniformDensity20261001.FirstRawGood u q (hone ▸ A))=
          density (Problem18BoundaryUniformDensity20261001.FirstRawGood (K:=K)
            (b:=s.2.1) (c:=s.2.2) u q) := by
          have transport (x y z : Nat) (h : x=1) :
              density (fun A : RectTensor x y z K=>
                Problem18BoundaryUniformDensity20261001.FirstRawGood u q (h ▸ A))=
              density (Problem18BoundaryUniformDensity20261001.FirstRawGood (K:=K)
                (b:=y) (c:=z) u q) := by subst x; rfl
          exact transport s.1 s.2.1 s.2.2 hone
        rw [heq]
        exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans hbd
      · have hh := (hlarge K u q s.1 s.2.1 s.2.2 hv (by omega) hs.1 hs.2 hbig).2
        simp only [sortedCheck,if_neg hsmall,dif_neg hone]
        rw [density_eq_probability]
        apply (hcle.trans hchalf).trans
        simpa only [Problem18LargeRootPredicate20261001.rawCheck_correct] using hh
  refine ⟨hlower,?_,fun hsmall A=>sourceCheck_small B u q hsmall A⟩
  intro ha2 hb2 hc2
  have ht := shape_two (sortOrder a b c) ha2 hb2 hc2
  have ht' : 2≤ s.1 ∧ 2≤ s.2.1 ∧ 2≤ s.2.2 := ht
  have hlog : 0≤ Real.log (median a b c:Real) := Real.log_nonneg (by
    have hmed : 1≤ median a b c := by omega
    exact_mod_cast hmed)
  apply le_min
  · have hnonneg := (density_bounds (fun A : RectTensor a b c K=>sourceCheck B u q A=true)).1
    change 0≤ sourceDensity (K:=K) B u q a b c at hnonneg
    linarith
  · by_cases hsmall : s.2.1<B
    · rw [hdens]
      simp only [sortedCheck,if_pos hsmall,Bool.true_eq,density_true,sub_self]
      positivity
    · have hbig : B≤ s.2.1 := Nat.le_of_not_lt hsmall
      have hone : s.1≠1 := by omega
      have hbound := (hlarge K u q s.1 s.2.1 s.2.2 hv ht'.1 hs.1 hs.2 hbig).1
      rw [hdens]
      simp only [sortedCheck,if_neg hsmall,dif_neg hone]
      rw [density_eq_probability]
      simp only [Problem18LargeRootPredicate20261001.rawCheck_correct]
      have hacc := raw_check_acceptance (K:=K) u q s.1 s.2.1 s.2.2
      simp only [Problem18LargeRootPredicate20261001.rawCheck_correct] at hacc
      rw [hacc]
      simpa only [sub_sub_cancel,hm] using hbound

end
end Mathproof.Problem18UniformDensityAssembly20261001
end

-- Module 677/1686: Mathproof.Meta.Problem18RAMAnswerCodec20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RAMAnswerCodec20261001
open Turing Problem18FiniteTransducer20261001 Problem18OperationalMachine20260930
open Lax51.BinaryWordEncoding (Symbol)

/-- The RAM query branch returns one numerical bit, or no word for rejection. -/
def answerWords : Option Bool → List Nat
  | none=>[]
  | some false=>[0]
  | some true=>[1]

inductive State | start | zero | one | invalid deriving DecidableEq,Fintype

def nextState : State→Symbol→State
  | .start,.separator=>.zero
  | .zero,.one=>.one
  | _,_=>.invalid

def finish : State→List Bool
  | .zero=>[false]
  | .one=>[true]
  | _=>[]

def decoder : Transducer Symbol Bool State where
  initial:=.start
  next s a:=(nextState s a,[])
  finish:=finish
  next_bound _ _:=by simp
  finish_bound s:=by cases s <;> simp [finish]

theorem decode_answer (a : Option Bool) :
    Problem18FiniteTransducer20261001.run decoder .start (Lax51.BinaryWordEncoding.encode (answerWords a))=encodeAnswer a := by
  cases a with
  | none=>rfl
  | some a=>cases a <;> decide

/-- Actual total finite transducer; malformed output words produce no answer. -/
noncomputable def answerMachine : TM2ComputableInPolyTime
    (fun a=>Lax51.BinaryWordEncoding.encode (answerWords a)) encodeAnswer id where
  tm:=(computable decoder).tm
  inputAlphabet:=(computable decoder).inputAlphabet
  outputAlphabet:=(computable decoder).outputAlphabet
  time:=(computable decoder).time
  outputsFun a:=by
    have hi : decoder.initial=State.start:=rfl
    simpa only [id_eq,hi,decode_answer] using
      (computable decoder).outputsFun (Lax51.BinaryWordEncoding.encode (answerWords a))

theorem answerMachine_finite (k : answerMachine.tm.K) : Finite (answerMachine.tm.Γ k) := by
  change Finite (Alphabet Symbol Bool k)
  cases k <;> dsimp [Alphabet] <;> infer_instance

end Mathproof.Problem18RAMAnswerCodec20261001
end

-- Module 678/1686: Mathproof.Meta.Problem18DeterministicRuntime20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A worst-case bound on actual stack-machine execution implies the root's
finite-survival expected-time bound. No runtime annotation is introduced. -/
namespace Mathproof.Problem18DeterministicRuntime20260930
open Mathproof.Problem18OperationalMachine20260930
open scoped BigOperators

theorem foldl_fixed_of_halted (M : CoinMachine) (c : M.tm.Cfg)
    (h : c.l = none) (coins : List Bool) :
    coins.foldl (fun c bit => (Turing.TM2.step (M.program bit) c).getD c) c = c := by
  have hs : ∀ bit, (Turing.TM2.step (M.program bit) c).getD c = c := by
    intro bit
    cases c with
    | mk l v s =>
      dsimp at h
      subst l
      rfl
  induction coins with
  | nil => rfl
  | cons b bs ih =>
    change bs.foldl (fun c bit => (Turing.TM2.step (M.program bit) c).getD c)
      ((Turing.TM2.step (M.program b) c).getD c) = c
    rw [hs]
    exact ih

theorem run_append_of_halted (M : CoinMachine) (input coins tail : List Bool)
    (h : halted M input coins = true) :
    run M input (coins ++ tail) = run M input coins := by
  have hl : (run M input coins).l = none := by
    cases he : (run M input coins).l <;> simp_all [halted]
  unfold run
  erw [List.foldl_append]
  change tail.foldl (fun c bit => (Turing.TM2.step (M.program bit) c).getD c)
    (run M input coins) = run M input coins
  exact foldl_fixed_of_halted M _ hl tail

theorem halted_append (M : CoinMachine) (input coins tail : List Bool)
    (h : halted M input coins = true) : halted M input (coins ++ tail) = true := by
  unfold halted
  rw [run_append_of_halted M input coins tail h]
  exact h

theorem halted_of_length_ge (M : CoinMachine) (input : List Bool) (T : ℕ)
    (hT : ∀ coins : List Bool, coins.length = T → halted M input coins = true)
    (coins : List Bool) (hc : T ≤ coins.length) : halted M input coins = true := by
  have ht : (coins.take T).length = T := by simp [List.length_take, Nat.min_eq_left hc]
  have h := halted_append M input (coins.take T) (coins.drop T) (hT _ ht)
  simpa only [List.take_append_drop] using h

theorem survival_le_one (M : CoinMachine) (input : List Bool) (n : ℕ) :
    survival M input n ≤ 1 := by
  unfold survival
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ n)).mpr
  have hc := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun coins => halted M input (List.ofFn coins) = false)
  have hn : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [hn] at hc
  exact_mod_cast hc

theorem survival_eq_zero_of_halts_at (M : CoinMachine) (input : List Bool) (T n : ℕ)
    (hT : ∀ coins : List Bool, coins.length = T → halted M input coins = true)
    (hn : T ≤ n) : survival M input n = 0 := by
  have h : ∀ coins : Fin n → Bool, halted M input (List.ofFn coins) = true := by
    intro coins
    apply halted_of_length_ge M input T hT
    simpa using hn
  simp [survival, h]

/-- A sufficient operational bridge, valid even if the programs use their coins. -/
theorem expectedStepsLE_of_halts_at (M : CoinMachine) (input : List Bool) (T : ℕ)
    (hT : ∀ coins : List Bool, coins.length = T → halted M input coins = true) :
    ExpectedStepsLE M input (T : ℝ) := by
  intro N
  calc
    (∑ n ∈ Finset.range N, survival M input n) ≤
        ∑ n ∈ Finset.range N, if n < T then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro n _
      split_ifs with hn
      · exact survival_le_one M input n
      · rw [survival_eq_zero_of_halts_at M input T n hT (Nat.le_of_not_gt hn)]
    _ = (((Finset.range N).filter (fun n => n < T)).card : ℝ) := by simp
    _ ≤ (T : ℝ) := by
      have hsub : (Finset.range N).filter (fun n => n < T) ⊆ Finset.range T := by
        intro n hn
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range T)

end Mathproof.Problem18DeterministicRuntime20260930
end

-- Module 679/1686: Mathproof.Meta.Problem18TM2OperationalBridge20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Replay existing verified finite-alphabet TM2 programs in the root's exact
coin-machine semantics. No time annotation is accepted without a run certificate. -/
namespace Mathproof.Problem18TM2OperationalBridge20260930
open Mathproof.Problem18OperationalMachine20260930
open Mathproof.Problem18DeterministicRuntime20260930

noncomputable def deterministic (A : Turing.TM2ComputableAux Bool Bool)
    (hΓ : ∀ k, Fintype (A.tm.Γ k)) : CoinMachine where
  toTM2ComputableAux := A
  program _ := A.tm.m
  alphabetFinite := hΓ

def totalStep {σ : Type*} (f : σ → Option σ) (x : σ) : σ := (f x).getD x

theorem iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (fun x : Option σ => x.bind f)^[n] none = none :=
  Function.iterate_fixed rfl n

theorem total_iterate_of_some {σ : Type*} (f : σ → Option σ)
    (n : ℕ) (a b : σ)
    (h : (fun x : Option σ => x.bind f)^[n] (some a) = some b) :
    (totalStep f)^[n] a = b := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    cases hf : f a with
    | none =>
      simp only [Option.bind_some, hf, iterate_bind_none] at h
      contradiction
    | some c =>
      simp only [Option.bind_some, hf] at h
      simpa only [totalStep, hf, Option.getD_some] using ih c h

theorem total_iterate_of_reaches {σ : Type*} (f : σ → Option σ)
    (a b : σ) (h : StateTransition.EvalsTo f a (some b)) :
    (totalStep f)^[h.steps] a = b :=
  total_iterate_of_some f h.steps a b h.evals_in_steps

theorem total_iterate_terminal {σ : Type*} (f : σ → Option σ)
    (a b : σ) (h : StateTransition.EvalsTo f a (some b)) (hb : f b = none)
    (n : ℕ) (hn : h.steps ≤ n) : (totalStep f)^[n] a = b := by
  rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply,
    total_iterate_of_reaches f a b h]
  exact Function.iterate_fixed (by simp [totalStep, hb]) _

theorem deterministic_run (A : Turing.TM2ComputableAux Bool Bool)
    (hΓ : ∀ k, Fintype (A.tm.Γ k)) (input coins : List Bool) :
    run (deterministic A hΓ) input coins =
      (totalStep A.tm.step)^[coins.length]
        (Turing.initList A.tm (input.map A.inputAlphabet.symm)) := by
  unfold run
  change coins.foldl (fun c _ => totalStep A.tm.step c) _ = _
  exact List.foldl_const _ _ _

theorem deterministic_reaches_terminal (A : Turing.TM2ComputableAux Bool Bool)
    (hΓ : ∀ k, Fintype (A.tm.Γ k)) (input : List Bool) (c : A.tm.Cfg)
    (h : StateTransition.EvalsTo A.tm.step
      (Turing.initList A.tm (input.map A.inputAlphabet.symm)) (some c))
    (hc : A.tm.step c = none) (coins : List Bool) (hn : h.steps ≤ coins.length) :
    run (deterministic A hΓ) input coins = c := by
  rw [deterministic_run]
  exact total_iterate_terminal _ _ _ h hc _ hn

/-- Every verified deterministic output run supplies both exact root semantics. -/
theorem deterministic_outputs (A : Turing.TM2ComputableAux Bool Bool)
    (hΓ : ∀ k, Fintype (A.tm.Γ k)) (input : List Bool) (answer : Option Bool)
    (T : ℕ)
    (h : Turing.TM2OutputsInTime A.tm (input.map A.inputAlphabet.symm)
      (some ((encodeAnswer answer).map A.outputAlphabet.symm)) T) :
    ZeroError (deterministic A hΓ) input answer ∧
      ExpectedStepsLE (deterministic A hΓ) input (T : ℝ) := by
  let c := Turing.haltList A.tm ((encodeAnswer answer).map A.outputAlphabet.symm)
  have hc : A.tm.step c = none := rfl
  let he : StateTransition.EvalsTo A.tm.step
      (Turing.initList A.tm (input.map A.inputAlphabet.symm)) (some c) := h.toEvalsTo
  have hrun (coins : List Bool) (hn : T ≤ coins.length) :
      run (deterministic A hΓ) input coins = c :=
    deterministic_reaches_terminal A hΓ input c he hc coins (h.steps_le_m.trans hn)
  have hhalt (coins : List Bool) (hn : T ≤ coins.length) :
      halted (deterministic A hΓ) input coins = true := by
    unfold halted
    rw [hrun coins hn]
    rfl
  constructor
  · intro coins hh
    have hext := run_append_of_halted (deterministic A hΓ) input coins
      (List.replicate T false) hh
    have hlong := hrun (coins ++ List.replicate T false) (by simp)
    have hr : run (deterministic A hΓ) input coins = c := hext.symm.trans hlong
    unfold output
    rw [hr]
    simp [c, deterministic, Turing.haltList, List.map_map, Function.comp_def]
    change List.map (fun x : Bool => A.outputAlphabet (A.outputAlphabet.symm x))
      (encodeAnswer answer) = encodeAnswer answer
    have hout : (fun x => A.outputAlphabet (A.outputAlphabet.symm x)) = id :=
      funext A.outputAlphabet.apply_symm_apply
    rw [hout, List.map_id]
  · apply expectedStepsLE_of_halts_at
    intro coins hn
    exact hhalt coins hn.ge

end Mathproof.Problem18TM2OperationalBridge20260930
end

-- Module 680/1686: Mathproof.Meta.Problem18RAMRootCompiler20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RAMRootCompiler20261001
open Turing
open Lax51.RamPolytime
open Mathproof.Problem18RootWordCodec20261001
open Mathproof.Problem18EncodedTMComposition20261001

/-- The actual root-to-RAM transducer has only finite work alphabets. -/
theorem rootToRAM_finite (k : rootToRAM.tm.K) : Finite (rootToRAM.tm.Γ k) := by
  change Finite (Problem18FiniteTransducer20261001.Alphabet Bool Lax51.BinaryWordEncoding.Symbol k)
  infer_instance

theorem ramToRoot_finite (k : ramToRoot.tm.K) : Finite (ramToRoot.tm.Γ k) := by
  change Finite (Problem18FiniteTransducer20261001.Alphabet Lax51.BinaryWordEncoding.Symbol Bool k)
  infer_instance

end Mathproof.Problem18RAMRootCompiler20261001
end

-- Module 681/1686: Mathproof.Meta.Problem18RootPolynomialRuntime20260930
section
namespace Mathproof.Problem18RootPolynomialRuntime20260930
open scoped BigOperators
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18SerializedInputBound20260930

open Problem18TM2Composition20260930
open Mathproof.Problem18OperationalMachine20260930
open Problem18OrthogonalAssembly

/-- A computable monomial bound for any actual natural-coefficient time polynomial. -/
theorem eval_le_monomial (P : Polynomial ℕ) (x S : ℕ)
    (hS : 1 ≤ S) (hx : x ≤ 128*S^2) :
    P.eval x ≤ (P.eval 1 * 128^P.natDegree) * S^(2*P.natDegree) := by
  have hb : 1 ≤ 128*S^2 := by nlinarith [sq_nonneg (S : ℤ)]
  have h : P.eval x ≤ P.eval 1 * (128*S^2)^P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simp only [one_pow, mul_one]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left hx i).trans
      (pow_le_pow_right₀ hb (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  calc
    _ ≤ P.eval 1 * (128*S^2)^P.natDegree := h
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end Mathproof.Problem18RootPolynomialRuntime20260930
end

-- Module 682/1686: Mathproof.Meta.Problem18RAMUniformRootRuntime20261001
section
/-! Uniform operational runtime bridge for P39.
The input is a genuinely polynomial-time numerical RAM program, not an
operation-count annotation. The output is one finite coin machine and one
pair of constants, chosen before all represented fields and tensor formats.
This does not construct the still-required tensor query program. -/
namespace Mathproof.Problem18RAMUniformRootRuntime20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18OperationalMachine20260930
open Mathproof.Problem18SerializedInputBound20260930
open Mathproof.Problem18RootPolynomialRuntime20260930
open Mathproof.Problem18RAMRootCompiler20261001
open Problem18OrthogonalAssembly
open Lax51.RamPolytime

/-- The literal numerical input underlying the frozen query encoding. -/
def queryWords {K : Type} [Field K] (F : FieldPresentation K)
    (unitary : Bool) (q : ℕ) {a b c : ℕ} (A B : RectTensor a b c K) : List ℕ :=
  1 :: (header F unitary q a b c ++ tensorCoordinates F A ++ tensorCoordinates F B)

@[simp] theorem encode_queryWords {K : Type} [Field K] (F : FieldPresentation K)
    (unitary : Bool) (q : ℕ) {a b c : ℕ} (A B : RectTensor a b c K) :
    BitstringEncoding.bitEncode (queryWords F unitary q A B) =
      queryBits F unitary q A B := rfl

/-- Any genuine serialized polynomial is bounded in the exact root scale.
The positive coefficient and exponent also cover zero/constant polynomials. -/
theorem polynomial_query_bound (P : Polynomial ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
      ∀ (K : Type) [Field K] [Fintype K]
        (F : FieldPresentation K) (unitary : Bool) (q a b c : ℕ),
        validSize K unitary q → 0<a → 0<b → 0<c →
        ∀ A B : RectTensor a b c K,
          ((P.eval (queryBits F unitary q A B).length : ℕ) : ℝ) ≤
            C * (((a*b*c+1)*(q.size+1)) : ℝ)^d := by
  refine ⟨P.eval 1 * 128^P.natDegree + 1, 2*P.natDegree+1,
    by omega, by omega, ?_⟩
  intro K _ _ F unitary q a b c hv ha hb hc A B
  let S := (a*b*c+1)*(q.size+1)
  have hS : 1 ≤ S := Nat.succ_le_of_lt (by dsimp [S]; positivity)
  have hlen := queryBits_length_le F unitary q a b c hv ha hb hc A B
  have hp := eval_le_monomial P (queryBits F unitary q A B).length S hS hlen
  have hpow : S^(2*P.natDegree) ≤ S^(2*P.natDegree+1) :=
    pow_le_pow_right₀ hS (by omega)
  have hbound : P.eval (queryBits F unitary q A B).length ≤
      (P.eval 1 * 128^P.natDegree+1)*S^(2*P.natDegree+1) :=
    hp.trans (Nat.mul_le_mul (by omega) hpow)
  exact_mod_cast hbound

end Mathproof.Problem18RAMUniformRootRuntime20261001
end

-- Module 684/1686: Mathproof.Meta.Problem18RAMRootAssembly20261001
section
/-! Final sufficient assembly, with the remaining program and source contracts
explicit. This is not an unconditional proof of AllFormatRoot. -/
namespace Mathproof.Problem18RAMRootAssembly20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18RAMUniformRootRuntime20261001
open Problem18OrthogonalAssembly
open Lax51.RamPolytime

/-- Exactly the four nonoperational root conjuncts, with literal encoded sources.
No weaker typed-only density or recognizer is substituted. -/
def SourceConclusions (recognize : List Bool → Bool) (c₀ C : ℝ) (B₀ : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K]
    (F : FieldPresentation K) (unitary : Bool) (q a b c : ℕ),
    validSize K unitary q → 0<a → 0<b → 0<c →
    (∀ A B : RectTensor a b c K, equivalent unitary q A B →
      recognize (sourceBits F unitary q A) = recognize (sourceBits F unitary q B)) ∧
    c₀ / q ≤ goodDensity F recognize unitary q a b c ∧
    (2≤a → 2≤b → 2≤ c →
      1-goodDensity F recognize unitary q a b c ≤
        min 1 (C*(1+Real.log (median a b c))/Real.sqrt (median a b c))) ∧
    (median a b c < B₀ → ∀ A : RectTensor a b c K,
      recognize (sourceBits F unitary q A) = true)

end Mathproof.Problem18RAMRootAssembly20261001
end

-- Module 685/1686: Mathproof.Meta.Problem18EncodedDensityClosure20261001
section
/-! Uniform density for every larger threshold, and its exact encoded-root
integration. The final assembly explicitly requires the concrete programs and
their refinements. This module does NOT assert unconditional package closure. -/
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18EncodedDensityClosure20261001
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
  Problem18TypedSourceCheck20261001 Problem18UniformDensityAssembly20261001
  Problem18LargeRootDensity20261001 Problem18RAMRootAssembly20261001
  Problem18RAMUniformRootRuntime20261001
open Problem18OrthogonalAssembly (RectTensor)
open Lax51.RamPolytime

section Typed
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

theorem sourceCheck_threshold_mono {B D : Nat} (hBD : B ≤ D)
    (u : Bool) (q : Nat) {a b c : Nat} (A : RectTensor a b c K)
    (h : sourceCheck B u q A = true) : sourceCheck D u q A = true := by
  unfold sourceCheck sortedCheck at h ⊢
  by_cases hD : (shape (sortOrder a b c) a b c).2.1 < D
  · simp only [if_pos hD]
  · have hB : ¬ (shape (sortOrder a b c) a b c).2.1 < B := by omega
    simpa only [if_neg hD, if_neg hB] using h

theorem sourceDensity_threshold_mono {B D : Nat} (hBD : B ≤ D)
    (u : Bool) (q a b c : Nat) :
    sourceDensity (K := K) B u q a b c ≤ sourceDensity (K := K) D u q a b c := by
  classical
  unfold sourceDensity
  rw [density_eq_probability, density_eq_probability]
  exact Problem18AnchorCoordinateEvent20261001.probability_mono _ _
    (fun A hA => sourceCheck_threshold_mono hBD u q A hA)
end Typed

/-- Increasing the threshold only replaces tested sources by unconditional
acceptance, so the original constants work for the entire threshold family. -/
theorem uniform_typed_density_above :
    ∃ Bmin : Nat, 8 ≤ Bmin ∧ 0 < c0 ∧ 0 < largeConstant ∧
      ∀ B : Nat, Bmin ≤ B →
      ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
        (u : Bool) (q a b c : Nat), validSize K u q → 0 < a → 0 < b → 0 < c →
        c0/(q:Real) ≤ sourceDensity (K := K) B u q a b c ∧
        (2 ≤ a → 2 ≤ b → 2 ≤ c → 1-sourceDensity (K := K) B u q a b c ≤
          min 1 (largeConstant*(1+Real.log (median a b c))/Real.sqrt (median a b c))) ∧
        (median a b c < B → ∀ A : RectTensor a b c K, sourceCheck B u q A = true) := by
  obtain ⟨Bmin, hBmin, hc0, hC, h⟩ := uniform_typed_density
  refine ⟨Bmin, hBmin, hc0, hC, ?_⟩
  intro B hB K _ _ _ _ _ u q a b c hv ha hb hc
  obtain ⟨hl, hu, _⟩ := h K u q a b c hv ha hb hc
  have hm := sourceDensity_threshold_mono (K := K) hB u q a b c
  refine ⟨hl.trans hm, ?_, fun hs A => sourceCheck_small B u q hs A⟩
  intro ha2 hb2 hc2
  exact (sub_le_sub_left hm 1).trans (hu ha2 hb2 hc2)

/-- This is a refinement contract, not a supplied recognizer or a proof of its
existence. It demands the literal bit encoding and the actual typed predicate. -/
def EncodedRefines (B : Nat) (recognize : List Bool → Bool) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K) (u : Bool) (q a b c : Nat),
    validSize K u q → 0 < a → 0 < b → 0 < c →
    ∀ A : RectTensor a b c K,
      recognize (sourceBits F u q A) = sourceCheck B u q A

theorem encoded_density_eq {B : Nat} {recognize : List Bool → Bool}
    (href : EncodedRefines B recognize)
    {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K) (u : Bool) (q a b c : Nat)
    (hv : validSize K u q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    goodDensity F recognize u q a b c = sourceDensity (K := K) B u q a b c := by
  classical
  unfold goodDensity sourceDensity Problem18OrthogonalTensorBoundaryDensity20260930.density
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, href K F u q a b c hv ha hb hc]

/-- No numerical, density, sorting or invariance obligation remains after the
exact encoded-source refinement. Constants precede fields and formats. -/
theorem encoded_source_conclusions :
    ∃ Bmin : Nat, 8 ≤ Bmin ∧ 0 < c0 ∧ 0 < largeConstant ∧
      ∀ B : Nat, Bmin ≤ B → ∀ recognize : List Bool → Bool,
        EncodedRefines B recognize → SourceConclusions recognize c0 largeConstant B := by
  obtain ⟨Bmin, hBmin, hc0, hC, h⟩ := uniform_typed_density_above
  refine ⟨Bmin, hBmin, hc0, hC, ?_⟩
  intro B hB recognize href K _ _ F u q a b c hv ha hb hc
  classical
  obtain ⟨hl, hu, hs⟩ := h B hB K u q a b c hv ha hb hc
  have hd := encoded_density_eq href F u q a b c hv ha hb hc
  refine ⟨?_, hd ▸ hl, ?_, ?_⟩
  · intro A A' heq
    rw [href K F u q a b c hv ha hb hc A, href K F u q a b c hv ha hb hc A']
    exact sourceCheck_invariant B u q hv A A' heq
  · simpa only [hd] using hu
  · intro hm A
    rw [href K F u q a b c hv ha hb hc A]
    exact hs hm A

end Mathproof.Problem18EncodedDensityClosure20261001
end

-- Module 686/1686: Mathproof.Meta.Problem18P36TotalInputClose20261003
section
/-!
P36 total-input adapter.

This file reuses the already audited guarded root parser and numeric dispatcher.  Its
only new implementation is the three-state finite transducer converting the canonical
`BitstringEncoding (List Bool)` representation to the raw Boolean tape consumed by the
root parser.  It then packages arbitrary concrete routed-word branch code as one total
polynomial-time Boolean recognizer.  Malformed raw root strings are sent to the single
rejection word `[0]`; valid source strings retain the exact P36 source predicate.
-/
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36TotalInputClose20261003

open Turing
open Mathproof.Problem18FiniteTransducer20261001
open Mathproof.Problem18EncodedTMComposition20261001
open Mathproof.Problem18EncodedSourceDispatchMachine20261001
open Mathproof.Problem18EncodedDensityClosure20261001
open Mathproof.Problem18RootParser20261001
open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)

/-! ### Canonical `List Bool` input to the raw root bit tape -/

inductive InputPhase
  | delimiter
  | payload
  | terminator
  deriving DecidableEq, Fintype

/-- Each Boolean in the canonical list encoding is the block `[true,b,false]`.
The transducer emits its middle symbol and is total on arbitrary tapes. -/
def canonicalInput : Transducer Bool Bool InputPhase where
  initial := .delimiter
  next q b := match q with
    | .delimiter => (.payload, [])
    | .payload => (.terminator, [b])
    | .terminator => (.delimiter, [])
  finish _ := []
  next_bound q b := by cases q <;> simp
  finish_bound q := by cases q <;> simp

@[simp] theorem canonicalInput_block (b : Bool) (tail : List Bool) :
    run canonicalInput .delimiter (true :: b :: false :: tail) =
      b :: run canonicalInput .delimiter tail := rfl

/-- Exact semantic seam needed because `ComplexityTheory.IsPolyTime` uses the
canonical list encoding, while the root parser deliberately consumes raw bits. -/
theorem canonicalInput_encode (bits : List Bool) :
    run canonicalInput .delimiter (BitstringEncoding.bitEncode bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      change run canonicalInput .delimiter
        (BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode bits) = b :: bits
      simpa [BitstringEncoding.delimit] using congrArg (List.cons b) ih

/-- A concrete polynomial-time decoder from the canonical semantic input encoding
onto the raw bit tape.  Its underlying transducer halts on every physical tape. -/
noncomputable def canonicalInputMachine : TM2ComputableInPolyTime
    (BitstringEncoding.bitEncode : List Bool → List Bool) id id where
  toTM2ComputableAux := (computable canonicalInput).toTM2ComputableAux
  time := (computable canonicalInput).time
  outputsFun bits := by
    have h := (computable canonicalInput).outputsFun
      (BitstringEncoding.bitEncode bits)
    have he : run canonicalInput canonicalInput.initial
        (BitstringEncoding.bitEncode bits) = bits := canonicalInput_encode bits
    simpa only [id_eq, he] using h

/-! ### Totalization of a concrete routed-word decision program -/

/-- The total source recognizer obtained by guarded parsing, header validation,
routing and the supplied *concrete machine-backed* branch function. -/
def recognize (B : Nat) (decideWords : List Nat → Bool) (bits : List Bool) : Bool :=
  decideWords (dispatchedWords B bits)

/-- Concrete word-level contract required from the branch controller.  This is
stated on the exact words already emitted by the audited source dispatcher. -/
def RoutedSourceRefines (B : Nat) (decideWords : List Nat → Bool) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K) (u : Bool) (q a b c : Nat),
    validSize K u q → 0 < a → 0 < b → 0 < c →
    ∀ A : RectTensor a b c K,
      decideWords
        ([0, u.toNat, q, F.p, F.e, a, b, c] ++
          Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 a b c ++
          (List.finRange F.e).map (fun i => (F.modulus i).val) ++
          tensorCoordinates F A) =
        Mathproof.Problem18TypedSourceCheck20261001.sourceCheck B u q A

/-- Valid sources pass through the total parser/dispatcher unchanged, so a routed
word-level correctness proof is exactly the encoded refinement P36 needs. -/
theorem encodedRefines_of_routed {B : Nat} {decideWords : List Nat → Bool}
    (href : RoutedSourceRefines B decideWords) :
    EncodedRefines B (recognize B decideWords) := by
  unfold RoutedSourceRefines at href
  intro K _ _ _ _ _ F u q a b c hv ha hb hc A
  unfold recognize
  rw [dispatch_source_words F B u q ha hb hc A]
  exact href K F u q a b c hv ha hb hc A

/-- Compose the canonical-input adapter, the already compiled total dispatcher,
and an actual routed-word decision machine.  The result is the exact canonical
`IsPolyTime` witness, and execution remains total on all semantic bitstrings. -/
theorem recognize_isPolyTime (B : Nat) (decideWords : List Nat → Bool)
    (D : TM2ComputableInPolyTime Lax51.BinaryWordEncoding.encode
      BitstringEncoding.bitEncode decideWords) :
    ComplexityTheory.IsPolyTime (recognize B decideWords) := by
  obtain ⟨P, _hP⟩ := dispatch_machine B
  let parsed := TMComposition.computableInPolyTime canonicalInputMachine P
  let closed := TMComposition.computableInPolyTime parsed D
  unfold ComplexityTheory.IsPolyTime ComplexityTheory.IsPolyTimeWithEncoding
  change Nonempty (TM2ComputableInPolyTime BitstringEncoding.bitEncode
    BitstringEncoding.bitEncode (recognize B decideWords))
  refine ⟨{
    toTM2ComputableAux := closed.toTM2ComputableAux
    time := closed.time
    outputsFun := fun bits => by
      simpa only [Function.comp_apply, id_eq, recognize] using closed.outputsFun bits
  }⟩

end Mathproof.Problem18P36TotalInputClose20261003
end

-- Module 687/1686: Mathproof.Meta.Problem18P36TotalRuntimeClose20261003
section
/-!
# Problem 18, package 36: routed RAM runtime closure

The total-input adapter already composes the canonical `List Bool` decoder and
root parser/router.  This file closes its remaining runtime seam: an actual
polynomial-time routed-word RAM controller is compiled and followed by the
existing finite answer decoder.  The resulting Boolean machine is total on all
canonical bitstrings, including malformed ones.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P36TotalRuntimeClose20261003

open Turing ComplexityTheory
open Mathproof.Problem18EncodedTMComposition20261001
open Mathproof.Problem18RAMAnswerCodec20261001
open Mathproof.Problem18P36TotalInputClose20261003
open Mathproof.Problem18EncodedDensityClosure20261001
open Lax51.RamPolytime

/-- Numeric output convention accepted by the already verified finite answer
transducer.  A source recognizer always returns exactly one Boolean. -/
def resultWords (decideWords : List Nat → Bool) (xs : List Nat) : List Nat :=
  answerWords (some (decideWords xs))

end Mathproof.Problem18P36TotalRuntimeClose20261003
end

-- Module 688/1686: Mathproof.Meta.Problem18IMPPartialCompiler20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPartialCompiler20261001
open Lax13Proofs.Compile Lax13Proofs.Imp Lax13Proofs.Reasoning
open Lax13Proofs.Simulation Lax51.RamPolytime Lax51.BinaryWordEncoding
open Problem18IMPWordBounds20261001

/-- A uniform concrete RAM program, with correctness and polynomial bounds on
an explicitly specified input domain. No behavior outside that domain is assumed. -/
def RamPolytimeOn (valid : List ℕ → Prop) (f : List ℕ → List ℕ) : Prop :=
  ∃ (p : Lax13.Ram.Program) (wordBound timeBound : Polynomial ℕ),
    ∀ x, valid x →
      FitsInWords (wordBound.eval (bitSize x)) ((x.length::x)++f x) ∧
      ∀ w, wordBound.eval (bitSize x) ≤ w →
        ∃ t ≤ timeBound.eval (bitSize x), Lax13.Ram.RunsTo w p (x.length::x) (f x) t

theorem ramPolytimeOn_of_bounded_imp
    (valid : List ℕ → Prop) (L : Layout) (c : Com) (f : List ℕ → List ℕ) (P T : Polynomial ℕ)
    (hok : Com.Ok L c)
    (hrun : ∀ x : List ℕ, valid x → ∃ (ext : String → ℕ) (σ : Env),
      Run (2^(P.eval (bitSize x)+bitSize x+1)) c
        (initEnv ext (x.length::x)) σ (T.eval (bitSize x)) ∧ σ.out=f x) :
    RamPolytimeOn valid f := by
  let C := L.temps+2+L.scalars.length+L.arrays.length+1
  let W : Polynomial ℕ := P+Polynomial.X+Polynomial.C (1+C)
  let U : Polynomial ℕ := Polynomial.C L.const*T
  refine ⟨compileProgram L c,W,U,?_⟩
  intro x hx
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
  obtain ⟨ext,σ,⟨k,hk,hbs⟩,hout⟩ := hrun x hx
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

end Mathproof.Problem18IMPPartialCompiler20261001
end

-- Module 689/1686: Mathproof.Meta.Problem18P36DispatchRangeRuntime20261004
section
/-!
# P36 runtime restricted to the actual dispatcher range

The downstream arithmetic controller is never fed an arbitrary numerical list:
the already certified total parser/dispatcher emits either `[0]` or a routed
source.  Compiling it on this explicit subtype avoids reproving termination on
unreachable malformed numerical headers, while the composed Boolean machine is
still total on every physical input tape.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36DispatchRangeRuntime20261004

open Turing ComplexityTheory
open Mathproof.Problem18EncodedTMComposition20261001
open Mathproof.Problem18RAMAnswerCodec20261001
open Mathproof.Problem18P36TotalInputClose20261003
open Mathproof.Problem18EncodedDensityClosure20261001
open Mathproof.Problem18EncodedSourceDispatchMachine20261001
open Mathproof.Problem18IMPPartialCompiler20261001

/-- Numeric output convention consumed by the existing finite answer decoder. -/
def resultWords (decideWords : List Nat → Bool) (xs : List Nat) : List Nat :=
  answerWords (some (decideWords xs))

end Mathproof.Problem18P36DispatchRangeRuntime20261004
end

-- Module 690/1686: Mathproof.Meta.Problem18IMPUniformCompiler20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPUniformCompiler20261001
open Lax13Proofs.Compile Lax13Proofs.Imp Lax13Proofs.Reasoning
open Lax13Proofs.Simulation Lax51.RamPolytime Lax51.BinaryWordEncoding
open Problem18IMPWordBounds20261001

noncomputable def wordBound (L : Layout) (P : Polynomial Nat) : Polynomial Nat :=
  P+Polynomial.X+Polynomial.C (1+(L.temps+2+L.scalars.length+L.arrays.length+1))
noncomputable def timeBound (L : Layout) (T : Polynomial Nat) : Polynomial Nat :=Polynomial.C L.const*T

/-- One literal program and fixed polynomials work for every semantic input
whose actual IMP execution is supplied; no per-presentation machine is chosen. -/
theorem compileProgram_runs_polynomial (L : Layout) (c : Com) (P T : Polynomial Nat)
    (hok : Com.Ok L c) (x y : List Nat)
    (hrun : ∃(ext : String→Nat)(σ : Env),
      Run (2^(P.eval (bitSize x)+bitSize x+1)) c (initEnv ext (x.length::x)) σ
        (T.eval (bitSize x)) ∧ σ.out=y) :
    FitsInWords ((wordBound L P).eval (bitSize x)) ((x.length::x)++y) ∧
      ∀w,(wordBound L P).eval (bitSize x) ≤ w →
        ∃t ≤ (timeBound L T).eval (bitSize x),
          Lax13.Ram.RunsTo w (compileProgram L c) (x.length::x) y t := by
  let C := L.temps+2+L.scalars.length+L.arrays.length+1
  let W := wordBound L P
  let U := timeBound L T
  let n := bitSize x
  let s := P.eval n+n
  let B := 2^(s+1)
  have hW : W.eval n=s+1+C := by simp [W,wordBound,C,s]; omega
  have hT : U.eval n=L.const*T.eval n := by simp [U,timeBound]
  have hinput : ∀v ∈ x.length::x,v<B := by
    intro v hv
    have hp : 2^(bitSize x+1) ≤ B := Nat.pow_le_pow_right (by omega) (by dsimp [s,n]; omega)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one x).trans_le hp
    · exact (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hv).trans_le hp
  obtain ⟨ext,σ,⟨k,hk,hbs⟩,hout⟩ := hrun
  have hfit : L.FitsWords B (W.eval n) := by
    rw [hW]
    exact layoutFitsWords L s
  have houtput : ∀v ∈ y,v<B := by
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

end Mathproof.Problem18IMPUniformCompiler20261001
end

-- Module 691/1686: Mathproof.Meta.Problem18RAMUniformCompiler20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RAMUniformCompiler20261001
open Turing Lax51.RamPolytime Lax51.BinaryWordEncoding
open Problem18EncodedTMComposition20261001
open Lax51Proofs.RamToTM Lax51Proofs.Microcode
universe u v
noncomputable section
/-- A single finite machine serves all semantic presentations indexed by ι.
Only numerical input words reach the machine; the index is erased by encoding. -/
theorem uniform_finite_machine {ι : Type} (input output : ι→List Nat)
    (p₀ : Lax13.Ram.Program) (wordBound timeBound₀ : Polynomial Nat)
    (hram₀ : ∀i,FitsInWords (wordBound.eval (bitSize (input i)))
      (((input i).length::input i)++output i) ∧
      ∀w,wordBound.eval (bitSize (input i)) ≤ w →
        ∃t ≤ timeBound₀.eval (bitSize (input i)),
          Lax13.Ram.RunsTo w p₀ ((input i).length::input i) (output i) t) :
    ∃M : TM2ComputableInPolyTime (fun i=>encode (input i)) encode output,
      ∀k,Finite (M.tm.Γ k) := by
  let p := Lax51Proofs.CellToMicrocode.compile p₀
  let timeBound : Polynomial Nat := 3*timeBound₀
  have hram (i : ι) :
      FitsInWords (wordBound.eval (bitSize (input i))) (((input i).length::input i)++output i) ∧
      ∀ w, wordBound.eval (bitSize (input i)) ≤ w →
        ∃ t ≤ timeBound.eval (bitSize (input i)),
          Lax51Proofs.Microcode.RunsTo w p ((input i).length::input i) (output i) t := by
    obtain ⟨hfits,hall⟩ := hram₀ i
    refine ⟨hfits,?_⟩
    intro w hw
    obtain ⟨t,ht,hr⟩ := hall w hw
    exact ⟨3*t,by simpa [timeBound] using Nat.mul_le_mul_left 3 ht,
      Lax51Proofs.CellToMicrocode.runsTo hr⟩
  refine ⟨{
    tm := ramSimulationTM p wordBound
    inputAlphabet := Equiv.refl Symbol
    outputAlphabet := Equiv.refl Symbol
    time := ramToTMTimePolynomial p wordBound timeBound
    outputsFun := ?_ }, ?_⟩
  · intro i
    let x := input i
    rcases hram i with ⟨hfits, hallWidths⟩
    have hw : wordBound.eval (bitSize x) ≤ simulationWordWidth wordBound x :=
      (polynomial_eval_le_simpleMajorant wordBound (bitSize x)).trans
        (by simp [simulationWordWidth])
    let witness := Classical.indefiniteDescription
      (fun t => t ≤ timeBound.eval (bitSize x) ∧
        RunsTo (simulationWordWidth wordBound x) p
          (x.length :: x) (output i) t)
      (hallWidths (simulationWordWidth wordBound x) hw)
    rcases witness with ⟨t, ht, hrun⟩
    let simulationWitness := Classical.indefiniteDescription
      (fun steps => steps ≤
          (ramToTMTimePolynomial p wordBound timeBound).eval (bitSize x) ∧
        ((fun o => o.bind (TM2.step
          (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
          (some (mapLabelCfg embedInputCombined
            (fullInputCfg (.inl (.inl .scan))
              (default : WrapperState (programArgumentBound p))
              (inputWidthInitialStacks (encode x))))) =
        some ⟨none, default,
          wrapperCoreStacks (fun _ => []) [] (encode (output i))⟩)
      (combined_runsTo_bounded p wordBound timeBound x (output i) t
        hfits ht hrun)
    rcases simulationWitness with ⟨steps, hsteps, htm⟩
    refine ⟨⟨steps, ?_⟩, hsteps⟩
    rw [ramSimulation_initList]
    simp only [Option.map_some]
    rw [ramSimulation_haltList]
    have mapSymmRefl (xs : List Symbol) :
        List.map (⇑(Equiv.refl Symbol).symm) xs = xs := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons]; rw [ih]; rfl
    have mapInvRefl (xs : List Symbol) :
        List.map (Equiv.refl Symbol).invFun xs = xs := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons]; rw [ih]; rfl
    have hstart : mapLabelCfg
        (embedInputCombined (p := p) (N := programArgumentBound p)
          (wordBound := wordBound))
        (fullInputCfg (.inl (.inl .scan))
          (default : WrapperState (programArgumentBound p))
          (inputWidthInitialStacks
            (List.map (Equiv.refl Symbol).invFun (encode x)))) =
        mapLabelCfg
          (embedInputCombined (p := p) (N := programArgumentBound p)
            (wordBound := wordBound))
          (fullInputCfg (.inl (.inl .scan)) default
            (inputWidthInitialStacks (encode x))) := by
      congr 6
      exact mapInvRefl _
    have hend : (⟨none, default,
        wrapperCoreStacks (fun _ => []) []
          (List.map (Equiv.refl Symbol).invFun (encode (output i)))⟩ :
        TM2.Cfg WrapperAlphabet
          (CombinedLabel p (programArgumentBound p) wordBound)
          (WrapperState (programArgumentBound p))) =
        ⟨none, default,
          wrapperCoreStacks (fun _ => []) [] (encode (output i))⟩ := by
      congr 6
      exact mapInvRefl _
    change ((fun o => o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
      (some (mapLabelCfg
        (embedInputCombined (p := p) (N := programArgumentBound p)
          (wordBound := wordBound))
        (fullInputCfg (.inl (.inl .scan)) default
          (inputWidthInitialStacks
            (List.map (Equiv.refl Symbol).invFun (encode x)))))) =
      some ⟨none, default,
        wrapperCoreStacks (fun _ => []) []
          (List.map (Equiv.refl Symbol).invFun (encode (output i)))⟩
    rw [hstart, hend]
    exact htm
  · intro k
    change Finite (WrapperAlphabet k)
    infer_instance

/-- The same numerical simulator, preceded and followed by actual finite
codecs, handles every presentation under the root's fixed Boolean encoding. -/
theorem uniform_root_machine {ι : Type} (input output : ι→List Nat)
    (p : Lax13.Ram.Program) (W T : Polynomial Nat)
    (hram : ∀i,FitsInWords (W.eval (bitSize (input i)))
      (((input i).length::input i)++output i) ∧
      ∀w,W.eval (bitSize (input i)) ≤ w →
        ∃t ≤ T.eval (bitSize (input i)),
          Lax13.Ram.RunsTo w p ((input i).length::input i) (output i) t) :
    ∃M : TM2ComputableInPolyTime (fun i=>BitstringEncoding.bitEncode (input i))
      BitstringEncoding.bitEncode output, ∀k,Finite (M.tm.Γ k) := by
  obtain ⟨M,hM⟩:=uniform_finite_machine input output p W T hram
  let codec : TM2ComputableInPolyTime (fun i=>BitstringEncoding.bitEncode (input i))
      (fun i=>encode (input i)) (id : ι→ι) :=
    {toTM2ComputableAux:=Problem18RootWordCodec20261001.rootToRAM.toTM2ComputableAux,
     time:=Problem18RootWordCodec20261001.rootToRAM.time,
     outputsFun:=fun i=>Problem18RootWordCodec20261001.rootToRAM.outputsFun (input i)}
  have hc : ∀k,Finite (codec.tm.Γ k):=Problem18RAMRootCompiler20261001.rootToRAM_finite
  let first:=TMComposition.computableInPolyTime codec M
  let both:=TMComposition.computableInPolyTime first Problem18RootWordCodec20261001.ramToRoot
  exact ⟨both,Problem18EncodedTMComposition20261001.composition_finite first
    Problem18RootWordCodec20261001.ramToRoot
    (Problem18EncodedTMComposition20261001.composition_finite codec M hc hM)
    Problem18RAMRootCompiler20261001.ramToRoot_finite⟩

/-- Mathlib's semantic index is restricted to Type0. This certificate changes
only that universe restriction: machine data and actual bounded output traces
are exactly the same finite TM2 objects. -/
structure IndexedTM2ComputableInPolyTime {α : Type u} {β : Type v}
    {αΓ βΓ : Type} (ea : α→List αΓ) (eb : β→List βΓ) (f : α→β)
    extends TM2ComputableAux αΓ βΓ where
  time : Polynomial Nat
  outputsFun : ∀a,TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea a))
    (some (List.map outputAlphabet.invFun (eb (f a)))) (time.eval (ea a).length)

/-- Shrink the semantic index to actual word pairs, without selecting a new
machine for each presentation. No information beyond input words reaches the
same compiled simulator. -/
theorem indexed_root_machine {ι : Type u} (input output : ι→List Nat)
    (p : Lax13.Ram.Program) (W T : Polynomial Nat)
    (hram : ∀i,FitsInWords (W.eval (bitSize (input i)))
      (((input i).length::input i)++output i) ∧
      ∀w,W.eval (bitSize (input i)) ≤ w →
        ∃t ≤ T.eval (bitSize (input i)),
          Lax13.Ram.RunsTo w p ((input i).length::input i) (output i) t) :
    ∃M : IndexedTM2ComputableInPolyTime (fun i=>BitstringEncoding.bitEncode (input i))
      BitstringEncoding.bitEncode output,∀k,Finite (M.tm.Γ k) := by
  let J : Type := {z : List Nat×List Nat // ∃i,input i=z.1 ∧ output i=z.2}
  have hj : ∀z:J,FitsInWords (W.eval (bitSize z.val.1))
      ((z.val.1.length::z.val.1)++z.val.2) ∧
      ∀w,W.eval (bitSize z.val.1)≤w→∃t≤T.eval (bitSize z.val.1),
        Lax13.Ram.RunsTo w p (z.val.1.length::z.val.1) z.val.2 t := by
    intro z
    obtain ⟨i,hi,ho⟩:=z.property
    simpa only [←hi,←ho] using hram i
  obtain ⟨M,hM⟩:=uniform_root_machine (fun z:J=>z.val.1) (fun z:J=>z.val.2) p W T hj
  refine ⟨{toTM2ComputableAux:=M.toTM2ComputableAux,time:=M.time,outputsFun:=?_},hM⟩
  intro i
  exact M.outputsFun ⟨(input i,output i),⟨i,rfl,rfl⟩⟩

end
end Mathproof.Problem18RAMUniformCompiler20261001
end

-- Module 692/1686: Mathproof.Meta.Problem18P34Frozen20261002
section
/-! Frozen package-34 target: one deterministic finite machine for every fixed
median cutoff, uniform over all represented finite fields and valid tensor pairs.
This is a specification only; no theorem or witness is asserted here. -/
namespace Mathproof.Problem18P34Frozen20261002
open Problem18OperationalMachine20260930 Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
noncomputable def P34 : Prop := by
  classical
  exact ∀ cutoff : Nat, ∃ (M : CoinMachine) (timeConstant timeExponent : Nat),
    (∀ bit, M.program bit = M.program false) ∧
    ∀ (K : Type) [Field K] [Fintype K] (F : FieldPresentation K)
      (unitary : Bool) (q a b c : Nat),
      validSize K unitary q → 0<a → 0<b → 0<c → median a b c<cutoff →
      ∀ A T : RectTensor a b c K,
        ZeroError M (queryBits F unitary q A T) (some (decide (equivalent unitary q A T))) ∧
        ExpectedStepsLE M (queryBits F unitary q A T)
          (timeConstant * (((a*b*c+1)*(q.size+1)) : Real)^timeExponent)
end Mathproof.Problem18P34Frozen20261002
end

-- Module 693/1686: Mathproof.Meta.Problem18P34Machine20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Machine20261002
open Turing Lax51.RamPolytime Lax51.BinaryWordEncoding
open Problem18EncodedTMComposition20261001 Problem18RAMUniformCompiler20261001
open Problem18AllFormatRoot20260930 Problem18OperationalMachine20260930
open Problem18RAMUniformRootRuntime20261001
open Lax13Proofs.Compile Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPUniformCompiler20261001
universe u
noncomputable section
attribute [local instance] Classical.propDecidable

/-! Actual compiler assembly for P34. The semantic index never reaches the
machine. This file proves the final compilation step; supplying the concrete
initialized controller execution is a separate obligation, not an axiom. -/

theorem deterministic_query_small {ι : Type} (input : ι→List Nat) (answer : ι→Option Bool)
    (p : Lax13.Ram.Program) (W T : Polynomial Nat)
    (hram : ∀i,FitsInWords (W.eval (bitSize (input i)))
      (((input i).length::input i)++Problem18RAMAnswerCodec20261001.answerWords (answer i)) ∧
      ∀w,W.eval (bitSize (input i)) ≤ w →
        ∃t ≤ T.eval (bitSize (input i)),
          Lax13.Ram.RunsTo w p ((input i).length::input i)
            (Problem18RAMAnswerCodec20261001.answerWords (answer i)) t) :
    ∃C : Problem18OperationalMachine20260930.CoinMachine, ∃P : Polynomial Nat,
      (∀ bit, C.program bit = C.program false) ∧
      ∀i,Problem18OperationalMachine20260930.ZeroError C
          (BitstringEncoding.bitEncode (input i)) (answer i) ∧
        Problem18OperationalMachine20260930.ExpectedStepsLE C
          (BitstringEncoding.bitEncode (input i))
          ((P.eval (BitstringEncoding.bitEncode (input i)).length : Nat) : ℝ) := by
  classical
  obtain ⟨M,hM⟩:=uniform_finite_machine input
    (fun i=>Problem18RAMAnswerCodec20261001.answerWords (answer i)) p W T hram
  let codec : TM2ComputableInPolyTime (fun i=>BitstringEncoding.bitEncode (input i))
      (fun i=>encode (input i)) (id : ι→ι) :=
    {toTM2ComputableAux:=Problem18RootWordCodec20261001.rootToRAM.toTM2ComputableAux,
     time:=Problem18RootWordCodec20261001.rootToRAM.time,
     outputsFun:=fun i=>Problem18RootWordCodec20261001.rootToRAM.outputsFun (input i)}
  let mid : TM2ComputableInPolyTime (fun i=>encode (input i))
      (fun a=>encode (Problem18RAMAnswerCodec20261001.answerWords a)) answer :=
    {toTM2ComputableAux:=M.toTM2ComputableAux,time:=M.time,outputsFun:=M.outputsFun}
  let first:=TMComposition.computableInPolyTime codec mid
  let both:=TMComposition.computableInPolyTime first Problem18RAMAnswerCodec20261001.answerMachine
  have hc : ∀k,Finite (codec.tm.Γ k):=Problem18RAMRootCompiler20261001.rootToRAM_finite
  have hm : ∀k,Finite (mid.tm.Γ k):=hM
  have hboth:=Problem18EncodedTMComposition20261001.composition_finite first
    Problem18RAMAnswerCodec20261001.answerMachine
    (Problem18EncodedTMComposition20261001.composition_finite codec mid hc hm)
    Problem18RAMAnswerCodec20261001.answerMachine_finite
  let hfin (k:both.tm.K) : Fintype (both.tm.Γ k):=@Fintype.ofFinite _ (hboth k)
  refine ⟨Problem18TM2OperationalBridge20260930.deterministic both.toTM2ComputableAux hfin,
    both.time,fun _=>rfl,?_⟩
  intro i
  exact Problem18TM2OperationalBridge20260930.deterministic_outputs
    both.toTM2ComputableAux hfin (BitstringEncoding.bitEncode (input i)) (answer i)
    (both.time.eval (BitstringEncoding.bitEncode (input i)).length) (both.outputsFun i)

theorem deterministic_query {ι : Type u} (input : ι→List Nat) (answer : ι→Option Bool)
    (p : Lax13.Ram.Program) (W T : Polynomial Nat)
    (hram : ∀i,FitsInWords (W.eval (bitSize (input i)))
      (((input i).length::input i)++Problem18RAMAnswerCodec20261001.answerWords (answer i)) ∧
      ∀w,W.eval (bitSize (input i))≤w→∃t≤T.eval (bitSize (input i)),
        Lax13.Ram.RunsTo w p ((input i).length::input i)
          (Problem18RAMAnswerCodec20261001.answerWords (answer i)) t) :
    ∃C : CoinMachine,∃P : Polynomial Nat,
      (∀bit,C.program bit=C.program false) ∧
      ∀i,ZeroError C (BitstringEncoding.bitEncode (input i)) (answer i) ∧
        ExpectedStepsLE C (BitstringEncoding.bitEncode (input i))
          ((P.eval (BitstringEncoding.bitEncode (input i)).length : Nat) : ℝ) := by
  let J : Type := {z : List Nat×Option Bool // ∃i,input i=z.1 ∧ answer i=z.2}
  have hj : ∀z:J,FitsInWords (W.eval (bitSize z.val.1))
      ((z.val.1.length::z.val.1)++Problem18RAMAnswerCodec20261001.answerWords z.val.2) ∧
      ∀w,W.eval (bitSize z.val.1)≤w→∃t≤T.eval (bitSize z.val.1),
        Lax13.Ram.RunsTo w p (z.val.1.length::z.val.1)
          (Problem18RAMAnswerCodec20261001.answerWords z.val.2) t := by
    intro z
    obtain ⟨i,hi,ho⟩:=z.property
    simpa only [←hi,←ho] using hram i
  obtain ⟨C,P,hd,hC⟩:=deterministic_query_small
    (fun z:J=>z.val.1) (fun z:J=>z.val.2) p W T hj
  exact ⟨C,P,hd,fun i=>hC ⟨(input i,answer i),⟨i,rfl,rfl⟩⟩⟩

/-- Bounded execution of one literal IMP program is sufficient to compile its
actual traces to one deterministic finite bit machine and a bit-time polynomial. -/
theorem compile_query {ι : Type u} (input : ι→List Nat) (answer : ι→Option Bool)
    (L : Layout) (c : Com) (P T : Polynomial Nat) (hok : Com.Ok L c)
    (hrun : ∀i,∃(ext : String→Nat)(σ : Env),
      Run (2^(P.eval (bitSize (input i))+bitSize (input i)+1)) c
        (initEnv ext ((input i).length::input i)) σ (T.eval (bitSize (input i))) ∧
      σ.out=Problem18RAMAnswerCodec20261001.answerWords (answer i)) :
    ∃C : CoinMachine,∃Q : Polynomial Nat,
      (∀bit,C.program bit=C.program false) ∧
      ∀i,ZeroError C (BitstringEncoding.bitEncode (input i)) (answer i) ∧
        ExpectedStepsLE C (BitstringEncoding.bitEncode (input i))
          ((Q.eval (BitstringEncoding.bitEncode (input i)).length : Nat) : ℝ) := by
  apply deterministic_query input answer (compileProgram L c)
    (wordBound L P) (timeBound L T)
  intro i
  exact compileProgram_runs_polynomial L c P T hok (input i)
    (Problem18RAMAnswerCodec20261001.answerWords (answer i)) (hrun i)

/-- Semantic bundling does not enter the machine: only `words` is its input. -/
structure FieldData where
  carrier : Type
  fieldInst : Field carrier
  finiteInst : Fintype carrier
  presentation : @FieldPresentation carrier fieldInst
instance (F : FieldData) : Field F.carrier := F.fieldInst
instance (F : FieldData) : Fintype F.carrier := F.finiteInst

structure Query (cutoff : Nat) where
  fieldData : FieldData
  unitary : Bool
  q : Nat
  a : Nat
  b : Nat
  c : Nat
  valid : validSize fieldData.carrier unitary q
  positiveA : 0<a
  positiveB : 0<b
  positiveC : 0<c
  bounded : median a b c<cutoff
  source : Problem18OrthogonalAssembly.RectTensor a b c fieldData.carrier
  target : Problem18OrthogonalAssembly.RectTensor a b c fieldData.carrier

def words {cutoff : Nat} (x : Query cutoff) : List Nat :=
  queryWords x.fieldData.presentation x.unitary x.q x.source x.target
noncomputable def answer {cutoff : Nat} (x : Query cutoff) : Option Bool := by
  classical
  exact some (decide (equivalent x.unitary x.q x.source x.target))

/-- The exact missing producer statement. This is an execution specification,
not an assumed primitive: callers must prove it for their explicit `c`. -/
def Executes (cutoff : Nat) (c : Com) (P T : Polynomial Nat) : Prop :=
  ∀x : Query cutoff,∃(ext : String→Nat)(σ : Env),
    Run (2^(P.eval (bitSize (words x))+bitSize (words x)+1)) c
      (initEnv ext ((words x).length::words x)) σ (T.eval (bitSize (words x))) ∧
    σ.out=Problem18RAMAnswerCodec20261001.answerWords (answer x)

/-- All bit-machine correctness and runtime obligations are discharged by the
existing concrete compilers once the literal query program's execution is proved.
The cutoff and code are chosen before every field, dimension and tensor pair. -/
theorem finish_cutoff (cutoff : Nat) (L : Layout) (c : Com) (P T : Polynomial Nat)
    (hok : Com.Ok L c) (hrun : Executes cutoff c P T) :
    ∃ (M : CoinMachine) (timeConstant timeExponent : Nat),
      (∀bit,M.program bit=M.program false) ∧
      ∀ (K : Type) [Field K] [Fintype K] (F : FieldPresentation K)
        (unitary : Bool) (q a b c : Nat),
        validSize K unitary q → 0<a → 0<b → 0<c → median a b c<cutoff →
        ∀ A B : Problem18OrthogonalAssembly.RectTensor a b c K,
          ZeroError M (queryBits F unitary q A B) (some (decide (equivalent unitary q A B))) ∧
          ExpectedStepsLE M (queryBits F unitary q A B)
            (timeConstant * (((a*b*c+1)*(q.size+1)) : Real)^timeExponent) := by
  classical
  obtain ⟨M,Q,hd,hM⟩:=compile_query (@words cutoff) (@answer cutoff) L c P T hok hrun
  obtain ⟨C,d,hC,hdpos,hQ⟩:=polynomial_query_bound Q
  refine ⟨M,C,d,hd,?_⟩
  intro K _ _ F unitary q a b c hv ha hb hc hcut A B
  let x : Query cutoff :=
    {fieldData:={carrier:=K,fieldInst:=inferInstance,finiteInst:=inferInstance,presentation:=F},
     unitary:=unitary,q:=q,a:=a,b:=b,c:=c,valid:=hv,
     positiveA:=ha,positiveB:=hb,positiveC:=hc,bounded:=hcut,source:=A,target:=B}
  have hm := hM x
  change ZeroError M (queryBits F unitary q A B)
      (some (decide (equivalent unitary q A B))) ∧
    ExpectedStepsLE M (queryBits F unitary q A B)
      ((Q.eval (queryBits F unitary q A B).length : Nat) : ℝ) at hm
  refine ⟨hm.1,?_⟩
  intro N
  exact (hm.2 N).trans (hQ K F unitary q a b c hv ha hb hc A B)

/-- Sufficient assembly into the unchanged frozen P34 proposition. No execution
hypothesis is discharged by this theorem: the producer must supply every run. -/
theorem finish
    (producer : ∀cutoff,∃(L : Layout)(c : Com)(P T : Polynomial Nat),
      Com.Ok L c ∧ Executes cutoff c P T) : Problem18P34Frozen20261002.P34 := by
  classical
  intro cutoff
  obtain ⟨L,c,P,T,hok,hrun⟩:=producer cutoff
  exact finish_cutoff cutoff L c P T hok hrun

end
end Mathproof.Problem18P34Machine20261002
end

-- Module 694/1686: Mathproof.Meta.Problem18P34Machine20261002Layout
section
/-! Construct the finite compiler layout directly from any IMP syntax tree.
No manual name list, expression-depth assertion, or external compiler is needed. -/
namespace Mathproof.Problem18P34Machine20261002Layout
open Lax13Proofs.Imp Lax13Proofs.Compile Lax13Proofs.Reasoning
open Problem18P34Machine20261002

structure Includes (L L' : Layout) : Prop where
  scalars : L.scalars ⊆ L'.scalars
  arrays : L.arrays ⊆ L'.arrays
  temps : L.temps ≤ L'.temps

def merge (L R : Layout) : Layout :=
  ⟨L.scalars++R.scalars,L.arrays++R.arrays,max L.temps R.temps⟩
theorem left (L R : Layout) : Includes L (merge L R) :=
  ⟨fun _ h=>List.mem_append_left _ h,fun _ h=>List.mem_append_left _ h,le_max_left _ _⟩
theorem right (L R : Layout) : Includes R (merge L R) :=
  ⟨fun _ h=>List.mem_append_right _ h,fun _ h=>List.mem_append_right _ h,le_max_right _ _⟩

theorem expr_mono {L R : Layout} (h : Includes L R) (e : Expr) (d : Nat)
    (he : Expr.Ok L e d) : Expr.Ok R e d := by
  induction e generalizing d with
  | lit n => trivial
  | var x => exact h.scalars he
  | get a i ih => exact ⟨h.arrays he.1,ih d he.2.1,he.2.2.trans_le h.temps⟩
  | bin op e f ie iff => exact ⟨iff d he.1,ie (d+1) he.2.1,he.2.2.trans_le h.temps⟩

theorem com_mono {L R : Layout} (h : Includes L R) (c : Com)
    (hc : Com.Ok L c) : Com.Ok R c := by
  induction c with
  | skip => trivial
  | assign x e => exact ⟨h.scalars hc.1,expr_mono h e 0 hc.2⟩
  | store a i e => exact ⟨h.arrays hc.1,expr_mono h i 0 hc.2.1,
      expr_mono h e 1 hc.2.2.1,hc.2.2.2.trans_le h.temps⟩
  | seq c d ic id => exact ⟨ic hc.1,id hc.2⟩
  | ite b c d ic id => exact ⟨expr_mono h (condExpr b) 0 hc.1,ic hc.2.1,id hc.2.2⟩
  | «while» b c ic => exact ⟨expr_mono h (condExpr b) 0 hc.1,ic hc.2⟩
  | read x => exact h.scalars hc
  | write e => exact ⟨expr_mono h e 0 hc.1,hc.2.trans_le h.temps⟩

def exprScalars : Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .get _ i => exprScalars i
  | .bin _ e f => exprScalars e++exprScalars f
def exprArrays : Expr → List String
  | .lit _ => []
  | .var _ => []
  | .get a i => a::exprArrays i
  | .bin _ e f => exprArrays e++exprArrays f

theorem expr_ok (e : Expr) (L : Layout) (d : Nat)
    (hs : exprScalars e ⊆ L.scalars) (ha : exprArrays e ⊆ L.arrays)
    (hd : d+e.size ≤ L.temps) : Expr.Ok L e d := by
  induction e generalizing d with
  | lit n => trivial
  | var x => exact hs (by simp [exprScalars])
  | get a i ih =>
    simp only [exprScalars,exprArrays] at hs ha

    simp only [Expr.size] at hd
    exact ⟨ha (by simp),ih d hs (fun _ h=>ha (List.mem_cons_of_mem _ h)) (by omega),by omega⟩
  | bin op e f ie iff =>

    simp only [Expr.size] at hd
    refine ⟨iff d (fun _ h=>hs (List.mem_append_right _ h))
      (fun _ h=>ha (List.mem_append_right _ h)) (by omega),
      ie (d+1) (fun _ h=>hs (List.mem_append_left _ h))
      (fun _ h=>ha (List.mem_append_left _ h)) (by omega),by omega⟩

def exprLayout (e : Expr) (d : Nat) : Layout := ⟨exprScalars e,exprArrays e,d+e.size⟩
theorem exprLayout_ok (e : Expr) (d : Nat) : Expr.Ok (exprLayout e d) e d :=
  expr_ok e _ d (fun _ h=>h) (fun _ h=>h) le_rfl

def empty : Layout := ⟨[],[],1⟩
def scalar (x : String) : Layout := ⟨[x],[],1⟩
def array (x : String) : Layout := ⟨[],[x],1⟩
def layout : Com → Layout
  | .skip => empty
  | .assign x e => merge (scalar x) (exprLayout e 0)
  | .store a i e => merge (array a) (merge (exprLayout i 0) (exprLayout e 1))
  | .seq c d => merge (layout c) (layout d)
  | .ite b c d => merge (exprLayout (condExpr b) 0) (merge (layout c) (layout d))
  | .while b c => merge (exprLayout (condExpr b) 0) (layout c)
  | .read x => scalar x
  | .write e => merge empty (exprLayout e 0)

theorem layout_ok (c : Com) : Com.Ok (layout c) c := by
  induction c with
  | skip => trivial
  | assign x e =>
    exact ⟨by simp [layout,merge,scalar],expr_mono (right _ _) e 0 (exprLayout_ok e 0)⟩
  | store a i e =>
    refine ⟨by simp [layout,merge,array],?_,?_,?_⟩
    · exact expr_mono (right _ _) i 0 (expr_mono (left _ _) i 0 (exprLayout_ok i 0))
    · exact expr_mono (right _ _) e 1 (expr_mono (right _ _) e 1 (exprLayout_ok e 1))
    · simp [layout,merge,array]
  | seq c d ic id => exact ⟨com_mono (left _ _) c ic,com_mono (right _ _) d id⟩
  | ite b c d ic id =>
    exact ⟨expr_mono (left _ _) (condExpr b) 0 (exprLayout_ok _ 0),
      com_mono (right _ _) c (com_mono (left _ _) c ic),
      com_mono (right _ _) d (com_mono (right _ _) d id)⟩
  | «while» b c ic => exact ⟨expr_mono (left _ _) (condExpr b) 0 (exprLayout_ok _ 0),
      com_mono (right _ _) c ic⟩
  | read x => simp [layout,scalar,Com.Ok]
  | write e => exact ⟨expr_mono (right _ _) e 0 (exprLayout_ok e 0),by simp [layout,merge,empty]⟩

/-- The producer no longer has a compiler side obligation: its entire remaining
contract is one concrete initialized bounded run for every valid query. -/
theorem finish_auto
    (producer : ∀cutoff,∃(c : Com)(P T : Polynomial Nat),Executes cutoff c P T) :
    Mathproof.Problem18P34Frozen20261002.P34 := by
  apply Problem18P34Machine20261002.finish
  intro cutoff
  obtain ⟨c,P,T,hr⟩:=producer cutoff
  exact ⟨layout c,c,P,T,layout_ok c,hr⟩

end Mathproof.Problem18P34Machine20261002Layout
end

-- Module 695/1686: Mathproof.Meta.Problem18P36ControllerExtraction20261004
section
/-!
# Extracting the P36 decision function from a concrete IMP controller

The routed controller is deterministic, but its mathematical output function
does not need to be reimplemented a second time. A certified terminating run
already contains the bit written by the literal controller. This module chooses
that certified bit on the dispatcher's range and feeds the same run to the
existing partial IMP compiler. The choice is proof-only: the compiled machine
still executes the supplied concrete `Com`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ControllerExtraction20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Lax51.RamPolytime Lax51.BinaryWordEncoding
open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18P36DispatchRangeRuntime20261004
open Mathproof.Problem18P36TotalInputClose20261003
open Mathproof.Problem18EncodedSourceDispatchMachine20261001
open Mathproof.Problem18IMPPartialCompiler20261001
open Mathproof.Problem18RAMAnswerCodec20261001

/-- A literal controller run which writes exactly one Boolean word. -/
def OneBitRun (c : Com) (P T : Polynomial Nat) (xs : List Nat) (b : Bool) : Prop :=
  ∃ (ext : String → Nat) (tau : Env) (cost : Nat),
    cost ≤ T.eval (bitSize xs) ∧
    Run (2 ^ (P.eval (bitSize xs) + bitSize xs + 1)) c
      (initEnv ext (xs.length :: xs)) tau cost ∧
    tau.out = answerWords (some b)

/-- The exact correctness facts needed at a routed word list. Most dispatcher
outputs represent no field at all, so their correctness condition is vacuous;
they still carry an actual terminating run. -/
def RoutedBitCorrect (cutoff : Nat) (words : List Nat) (result : Bool) : Prop :=
  (words = [0] → result = false) ∧
  ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K]
    [DecidableEq K] (F : FieldPresentation K) (u : Bool)
    (q a b c : Nat), validSize K u q → 0 < a → 0 < b → 0 < c →
    ∀ A : RectTensor a b c K,
      words =
        [0,u.toNat,q,F.p,F.e,a,b,c] ++
          Mathproof.Problem18IMPSourceDispatch20261001.routeWords
            cutoff 0 a b c ++
          (List.finRange F.e).map (fun i => (F.modulus i).val) ++
          tensorCoordinates F A →
      result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck
        cutoff u q A

/-- Select the output already produced by a certified concrete run. Outside the
certified domain its value is irrelevant, because the downstream machine is
compiled on the corresponding subtype. -/
noncomputable def extractedDecision {valid : List Nat → Prop}
    (c : Com) (P T : Polynomial Nat) (spec : List Nat → Bool → Prop)
    (total : ∀ xs, valid xs → ∃ b, OneBitRun c P T xs b ∧ spec xs b) :
    List Nat → Bool := by
  classical
  exact fun xs => if h : valid xs then Classical.choose (total xs h) else false

theorem extractedDecision_run {valid : List Nat → Prop}
    (c : Com) (P T : Polynomial Nat) (spec : List Nat → Bool → Prop)
    (total : ∀ xs, valid xs → ∃ b, OneBitRun c P T xs b ∧ spec xs b)
    (xs : List Nat) (hx : valid xs) :
    OneBitRun c P T xs (extractedDecision c P T spec total xs) := by
  unfold extractedDecision
  simp only [dif_pos hx]
  exact (Classical.choose_spec (total xs hx)).1

theorem extractedDecision_spec {valid : List Nat → Prop}
    (c : Com) (P T : Polynomial Nat) (spec : List Nat → Bool → Prop)
    (total : ∀ xs, valid xs → ∃ b, OneBitRun c P T xs b ∧ spec xs b)
    (xs : List Nat) (hx : valid xs) :
    spec xs (extractedDecision c P T spec total xs) := by
  unfold extractedDecision
  simp only [dif_pos hx]
  exact (Classical.choose_spec (total xs hx)).2

/-- The extracted function is computed by the unchanged literal IMP program.
No evaluator, callback, or oracle is inserted into the machine. -/
theorem extractedDecision_ramPolytimeOn {valid : List Nat → Prop}
    (c : Com) (L : Layout) (P T : Polynomial Nat)
    (spec : List Nat → Bool → Prop) (hok : Com.Ok L c)
    (total : ∀ xs, valid xs → ∃ b, OneBitRun c P T xs b ∧ spec xs b) :
    RamPolytimeOn valid
      (resultWords (extractedDecision c P T spec total)) := by
  apply ramPolytimeOn_of_bounded_imp valid L c
    (resultWords (extractedDecision c P T spec total)) P T hok
  intro xs hx
  obtain ⟨ext,tau,cost,hcost,hr,hout⟩ :=
    extractedDecision_run c P T spec total xs hx
  exact ⟨ext,tau,hr.mono hcost,by simpa [resultWords] using hout⟩

end Mathproof.Problem18P36ControllerExtraction20261004
end

-- Module 777/1686: Mathproof.Meta.Problem18CoordinateLargeSource20261002
section
/-! Unconditional encoded recognition and density on formats with all three
dimensions at least two. The function below is deliberately named for this
scope: the singleton-axis boundary branch is NOT claimed here. No polynomial
machine certificate is inferred merely from these executable definitions. -/
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CoordinateLargeSource20261002
open Problem18AllFormatRoot20260930 Problem18CoordinateArithmetic20261002
open Problem18CoordinateCovariants20261002 Problem18EncodedTensorSort20261001
open Problem18RootParser20261001 Problem18TensorSorting20261001
open Problem18TypedSourceCheck20261001 Problem18UniformDensityAssembly20261001
open Problem18EncodedDensityClosure20261001 Problem18LargeRootDensity20261001
open Problem18OrthogonalAssembly (RectTensor)

def modulusCoefficients (d : ParsedInput) : Coeff d.e :=
  Vector.ofFn fun i=>d.modulus.getD i.val 0

def largeSourceCheck (B : Nat) (bits : List Bool) : Bool :=
  match sortedSource bits with
  | none => false
  | some d => if d.b<B then true else
      largeCheck d.p d.e d.a d.b d.c (modulusCoefficients d)
        (d.unitary==1) d.q d.coordinates

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K)

end Mathproof.Problem18CoordinateLargeSource20261002
end

-- Module 778/1686: Mathproof.Meta.Problem18P36RecognizerAssembly20261003
section
/-!
# Problem 18 P36: exact source-recognizer branch assembly

This module is the pure semantic dispatcher used by the total P36 machine.  It
reuses the canonical parser/sorter and the already verified numeric large-source
predicate.  Only the singleton-axis Boolean is supplied by the concrete P36
boundary machine; the contract below says exactly what that Boolean must compute
on the branch where it is selected.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P36RecognizerAssembly20261003

open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18TensorSorting20261001 Problem18RootParser20261001
open Problem18EncodedTensorSort20261001 Problem18TypedSourceCheck20261001
open Problem18CoordinateLargeSource20261002

/-- One total Boolean dispatcher.  Malformed/query encodings are rejected;
small-median sources are accepted immediately; singleton-axis sources use the
concrete boundary Boolean; every remaining positive source uses the existing
coordinate large-source Boolean. -/
def recognize (B : Nat) (boundary : List Bool → Bool) (bits : List Bool) : Bool :=
  match sortedSource bits with
  | none => false
  | some d =>
      if d.b < B then true
      else if d.a = 1 then boundary bits
      else largeSourceCheck B bits

end Mathproof.Problem18P36RecognizerAssembly20261003
end

-- Module 784/1686: Mathproof.Meta.Problem18IMPAlgebraCandidateStep20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraCandidateStep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPCopy20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002
noncomputable section
def anchor_m0783 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def generatorCount : String := "P18.alg.generators"
def generatorBase : String := "P18.alg.genBase"
def basisCount : String := "P18.alg.rank"
def basisIndex : String := "P18.alg.bi"
def generatorIndex : String := "P18.alg.gi"
def basisSource : Expr := stBase q (.sub (.sub (.var basisCount) (.lit 1)) (.var basisIndex))
def basisCopy : Com := copyLoop (fieldMacros anchor_m0783) q (.var rightReg) basisSource
def candidateIndex : Expr := .add (.var basisCount)
  (.add (.mul (.var basisIndex) (.var generatorCount)) (.var generatorIndex))
def leftExpr : Expr := .add (.var generatorBase) (.mul (.var generatorIndex) (.var q.N))
def program : Com := .seq (.assign leftReg leftExpr)
  (.seq (.assign destinationReg (inBase q candidateIndex))
    (.seq Problem18IMPAlgebraProductAppend20261002.program
      (.assign generatorIndex (.add (.var generatorIndex) (.lit 1)))))
def candidateRow (σ : Env) : ℕ := σ.vars basisCount+
  σ.vars basisIndex*σ.vars generatorCount+σ.vars generatorIndex
def targetSlot (σ : Env) : ℕ := inStart (σ.vars q.N) (candidateRow σ)
def sourceSlot (σ : Env) : ℕ := σ.vars generatorBase+σ.vars generatorIndex*σ.vars q.N

structure Input (B Sn : ℕ) (σ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B σ
  modulus : σ.vars canonical.modBase=0
  workspace : σ.vars q.WS=F.e+1
  length : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e
  dim : σ.vars q.N=σ.vars sizeReg*σ.vars sizeReg
  basis_le : σ.vars basisCount ≤ σ.vars q.N
  basis_index : σ.vars basisIndex< σ.vars basisCount
  generator_index : σ.vars generatorIndex< σ.vars generatorCount
  generators_word : σ.vars generatorCount< B
  candidates_before : inStart (σ.vars q.N) (σ.vars q.N*(σ.vars generatorCount+1)) ≤ σ.vars generatorBase
  generators_before : σ.vars generatorBase+σ.vars generatorCount*σ.vars q.N ≤ σ.vars rightReg
  right_before : σ.vars rightReg+σ.vars q.N ≤ σ.vars outputReg
  output_before : σ.vars outputReg+σ.vars q.N ≤ σ.vars scratchReg
  fit : σ.vars scratchReg+3 ≤ Sn

private theorem bounds_m0783 {B Sn : ℕ} {σ : Env} (h : Input F B Sn σ) :
    targetSlot σ+σ.vars q.N ≤ σ.vars generatorBase ∧
    sourceSlot σ+σ.vars q.N ≤ σ.vars rightReg := by
  have hi:=Nat.mul_le_mul_right (σ.vars generatorCount) (Nat.succ_le_of_lt h.basis_index)
  have hc:=Nat.mul_le_mul_right (σ.vars generatorCount+1) h.basis_le
  have hj:=h.generator_index
  have hrow:candidateRow σ+1 ≤ σ.vars q.N*(σ.vars generatorCount+1) := by
    unfold candidateRow; nlinarith
  have hr:=Nat.mul_le_mul_right (σ.vars q.N) hrow
  have hbefore:=h.candidates_before
  have hg:=Nat.mul_le_mul_right (σ.vars q.N) (Nat.succ_le_of_lt h.generator_index)
  have hgb:=h.generators_before
  constructor
  · unfold targetSlot inStart at *; nlinarith
  · unfold sourceSlot; nlinarith

/-- The current newest-first chosen basis row is copied into the separate
square-product input, using the actual row-copy implementation. -/
theorem basis_copy_run {B Sn : ℕ} {σ : Env} (h : Input F B Sn σ) :
    ∃τ,Run B basisCopy σ τ (copyCost (fieldMacros F) (.var rightReg) basisSource (σ.vars q.N)) ∧
      Slots F canonical q.WS Sn B τ ∧
      slotMatrix F q.WS τ (σ.vars rightReg) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (stStart (σ.vars q.N) (σ.vars basisCount-1-σ.vars basisIndex))
          (σ.vars sizeReg) ∧
      (∀s< Sn,(s< σ.vars rightReg ∨ σ.vars rightReg+σ.vars q.N ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=h.slots.slots_word
  have hfit:=h.fit
  have hright:=h.right_before
  have hout:=h.output_before
  have hgen:=h.generators_before
  have hcand:=h.candidates_before
  have hcc:=h.basis_le
  have hbi:=h.basis_index
  have hidx:σ.vars basisCount-1-σ.vars basisIndex< σ.vars q.N:=by omega
  have hstore:=Problem18ClaudeIMPCompress20261001.stStart_succ_le hidx
  have hfirst:inStart (σ.vars q.N) 0 ≤ inStart (σ.vars q.N) (σ.vars q.N*(σ.vars generatorCount+1)):=by
    unfold inStart; omega
  have hsource:stStart (σ.vars q.N) (σ.vars basisCount-1-σ.vars basisIndex)+σ.vars q.N ≤ σ.vars rightReg:=by
    omega
  have hNword:σ.vars q.N< B:=by omega
  have hccword:σ.vars basisCount< B:=by omega
  have hbiword:σ.vars basisIndex< B:=by omega
  have eind : (Expr.sub (.sub (.var basisCount) (.lit 1)) (.var basisIndex)).evalB B σ=
      some (σ.vars basisCount-1-σ.vars basisIndex) :=
    evalB_bin (evalB_bin (evalB_var hccword) (evalB_lit (by omega)) (by change σ.vars basisCount-1 < B; omega))
      (evalB_var hbiword) (by change σ.vars basisCount-1-σ.vars basisIndex < B; omega)
  have es:basisSource.evalB B σ=some (stStart (σ.vars q.N) (σ.vars basisCount-1-σ.vars basisIndex)):=
    evalB_stBase q eind rfl (by omega)
  obtain ⟨τ,hr,hτ,hvals,hmem,hregs,hj,harr,hin,hout⟩:=
    copy_run (fieldMacros F) q q_valid [rightReg,basisCount,basisIndex,q.N] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> constructor <;> decide)
      (.var rightReg) basisSource (by simp [VarsIn])
      (by simp [basisSource,stBase,plus,nn,VarsIn]) h.slots
      (evalB_var (by omega)) es rfl (by omega) (by omega) (Or.inr hsource)
  refine ⟨τ,hr,hτ,?_,hmem,hregs,hin,hout⟩
  ext i j
  change val F canonical q.WS τ (σ.vars rightReg+i.val*σ.vars sizeReg+j.val)=
    val F canonical q.WS σ (stStart (σ.vars q.N) (σ.vars basisCount-1-σ.vars basisIndex)+i.val*σ.vars sizeReg+j.val)
  have ht:=Problem18IMPMatrixMemory20261001.index_lt i j
  rw [←h.dim] at ht
  simpa only [Nat.add_assoc] using hvals (i.val*σ.vars sizeReg+j.val) ht

/-- One actual runtime-indexed generator/basis product, stored in its precise
row of the next candidate list, followed by a real counter increment. -/
theorem candidate_step_run {B Sn : ℕ} {σ : Env} (h : Input F B Sn σ) :
    ∃τ,Run B program σ τ
      (Problem18IMPAlgebraProductAppend20261002.cost F (σ.vars sizeReg)+60) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars generatorIndex=σ.vars generatorIndex+1 ∧
      slotMatrix F q.WS τ (targetSlot σ) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (sourceSlot σ) (σ.vars sizeReg)*
          slotMatrix F q.WS σ (σ.vars rightReg) (σ.vars sizeReg) ∧
      (∀s< Sn,s+1 ≤ σ.vars outputReg →
        (s< targetSlot σ ∨ targetSlot σ+σ.vars q.N ≤ s) →
          val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨htarget,hsource⟩:=bounds_m0783 F h
  have hsword:=h.slots.slots_word
  have hfit:=h.fit
  have hright:=h.right_before
  have houtbound:=h.output_before
  have hgen:=h.generators_before
  have hbasis:=h.basis_le
  have hbi:=h.basis_index
  have hNword:σ.vars q.N< B:=by omega
  have hsourceB:sourceSlot σ< B:=by omega
  have htargetB:targetSlot σ< B:=by omega
  have hgword:σ.vars generatorIndex< B:=lt_trans h.generator_index h.generators_word
  have hbword:σ.vars basisCount< B:=by omega
  have hiword:σ.vars basisIndex< B:=by omega
  have hcand:candidateRow σ< B := by
    have hNpos:0< σ.vars q.N:=by have hh:=h.basis_index; have hc:=h.basis_le; omega
    have hh:=Nat.le_mul_of_pos_right (candidateRow σ) hNpos
    unfold targetSlot inStart at htargetB
    omega
  have eleft : leftExpr.evalB B σ=some (sourceSlot σ) := by
    unfold leftExpr sourceSlot
    exact evalB_bin (evalB_var (by unfold sourceSlot at hsourceB; omega))
      (evalB_bin (evalB_var hgword) (evalB_var hNword) (by change σ.vars generatorIndex*σ.vars q.N < B; unfold sourceSlot at hsourceB; omega))
      hsourceB
  have ecand : candidateIndex.evalB B σ=some (candidateRow σ) := by
    have ep : (Expr.mul (.var basisIndex) (.var generatorCount)).evalB B σ=
        some (σ.vars basisIndex*σ.vars generatorCount):=
      evalB_bin (evalB_var hiword) (evalB_var h.generators_word)
        (by change σ.vars basisIndex*σ.vars generatorCount < B; unfold candidateRow at hcand; omega)
    have ei : (Expr.add (.mul (.var basisIndex) (.var generatorCount)) (.var generatorIndex)).evalB B σ=
        some (σ.vars basisIndex*σ.vars generatorCount+σ.vars generatorIndex):=
      evalB_bin ep (evalB_var hgword)
        (by change σ.vars basisIndex*σ.vars generatorCount+σ.vars generatorIndex < B; unfold candidateRow at hcand; omega)
    have eo := evalB_bin (op:=Bop.add) (evalB_var hbword) ei
      (show σ.vars basisCount+(σ.vars basisIndex*σ.vars generatorCount+σ.vars generatorIndex) < B by
        simpa only [candidateRow,Nat.add_assoc] using hcand)
    simpa only [candidateIndex,candidateRow,Nat.add_assoc,Bop.apply] using eo
  have etarget : (inBase q candidateIndex).evalB B σ=some (targetSlot σ) :=
    evalB_inBase q ecand rfl htargetB
  let ξ := (σ.setVar leftReg (sourceSlot σ)).setVar destinationReg (targetSlot σ)
  have hξ : Slots F canonical q.WS Sn B ξ :=
    Slots.setVar F canonical (Slots.setVar F canonical h.slots (by decide) (by decide) _)
      (by decide) (by decide) _
  have einstall : (inBase q candidateIndex).evalB B (σ.setVar leftReg (sourceSlot σ))=
      some (targetSlot σ) := by
    simpa [inBase,candidateIndex,plus,nn,Expr.evalB,q,leftReg,basisCount,basisIndex,generatorCount,generatorIndex] using etarget
  have hNξ : ξ.vars q.N=ξ.vars sizeReg*ξ.vars sizeReg := by
    simpa [ξ,q,leftReg,destinationReg,sizeReg] using h.dim
  obtain ⟨ρ,hprod,hρ,hmat,hframe,hregs,hin,hout⟩:=product_append_run F hξ
    (by simpa [ξ,canonical,leftReg,destinationReg] using h.modulus)
    (by simpa [ξ,q,leftReg,destinationReg] using h.workspace) h.length hNξ
    (by
      have hh:targetSlot σ+σ.vars sizeReg*σ.vars sizeReg ≤ sourceSlot σ:=by
        rw [←h.dim]
        exact htarget.trans (Nat.le_add_right _ _)
      simpa [ξ,leftReg,destinationReg,sizeReg] using hh)
    (by
      have hh:sourceSlot σ+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars rightReg:=by rw [←h.dim]; exact hsource
      simpa [ξ,leftReg,destinationReg,sizeReg,rightReg] using hh)
    (by
      have hh:σ.vars rightReg+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars outputReg:=by rw [←h.dim]; exact h.right_before
      simpa [ξ,leftReg,destinationReg,sizeReg,rightReg,outputReg] using hh)
    (by
      have hh:σ.vars outputReg+σ.vars sizeReg*σ.vars sizeReg ≤ σ.vars scratchReg:=by rw [←h.dim]; exact h.output_before
      simpa [ξ,leftReg,destinationReg,sizeReg,scratchReg,outputReg] using hh)
    (by simpa [ξ,leftReg,destinationReg,scratchReg] using h.fit)
  have hj : ρ.vars generatorIndex=σ.vars generatorIndex := by
    simpa [ξ,leftReg,destinationReg,generatorIndex] using hregs generatorIndex (by decide)
  have einc : (Expr.add (.var generatorIndex) (.lit 1)).evalB B ρ=
      some (σ.vars generatorIndex+1) := by
    exact evalB_bin (by rw [←hj]; exact evalB_var (by rw [hj]; exact hgword))
      (evalB_lit (by omega)) (by change _< B; exact lt_of_le_of_lt (Nat.succ_le_of_lt h.generator_index) h.generators_word)
  have hall := (Run.assign (x:=leftReg) eleft).seq
    ((Run.assign (x:=destinationReg) einstall).seq (hprod.seq (Run.assign (x:=generatorIndex) einc)))
  refine ⟨ρ.setVar generatorIndex (σ.vars generatorIndex+1),hall.mono ?_,
    Slots.setVar F canonical hρ (by decide) (by decide) _,by simp,?_,?_,(run_frame hall).1,
    (run_frame hall).2.2.2.1 (by repeat' constructor),(run_frame hall).2.2.2.2 (by repeat' constructor)⟩
  · simp [Expr.size,leftExpr,inBase,candidateIndex,plus,nn,ξ,sizeReg,leftReg,destinationReg]
    omega
  · simpa [slotMatrix_setVar,val_setVar,ξ,q,leftReg,destinationReg,sizeReg,rightReg,generatorIndex] using hmat
  · intro s hs ho hx
    have hx' : s < targetSlot σ ∨ targetSlot σ+σ.vars sizeReg*σ.vars sizeReg ≤ s:=by
      simpa only [←h.dim] using hx
    simpa [val_setVar,ξ,q,leftReg,destinationReg,sizeReg,outputReg,generatorIndex] using
      hframe s hs (by simpa [ξ,leftReg,destinationReg,outputReg] using ho)
        (by simpa [ξ,leftReg,destinationReg,sizeReg] using hx')

def inputRegs : List String := [canonical.modBase,q.WS,q.N,sizeReg,basisCount,basisIndex,
  generatorIndex,generatorCount,generatorBase,rightReg,outputReg,scratchReg]

private theorem input_of_frame {B Sn : ℕ} {σ τ : Env} (h : Input F B Sn σ)
    (hs : Slots F canonical q.WS Sn B τ)
    (hlen : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hr : ∀x∈inputRegs,τ.vars x=σ.vars x) : Input F B Sn τ := by
  have hm:=hr canonical.modBase (by simp [inputRegs])
  have hw:=hr q.WS (by simp [inputRegs])
  have hn:=hr q.N (by simp [inputRegs])
  have hz:=hr sizeReg (by simp [inputRegs])
  have hc:=hr basisCount (by simp [inputRegs])
  have hi:=hr basisIndex (by simp [inputRegs])
  have hj:=hr generatorIndex (by simp [inputRegs])
  have hg:=hr generatorCount (by simp [inputRegs])
  have hb:=hr generatorBase (by simp [inputRegs])
  have hright:=hr rightReg (by simp [inputRegs])
  have ho:=hr outputReg (by simp [inputRegs])
  have ht:=hr scratchReg (by simp [inputRegs])
  exact ⟨hs,hm.trans h.modulus,hw.trans h.workspace,hlen.trans h.length,
    by simpa only [hn,hz] using h.dim,
    by simpa only [hc,hn] using h.basis_le,
    by simpa only [hi,hc] using h.basis_index,
    by simpa only [hj,hg] using h.generator_index,
    by simpa only [hg] using h.generators_word,
    by simpa only [hn,hg,hb] using h.candidates_before,
    by simpa only [hb,hg,hn,hright] using h.generators_before,
    by simpa only [hright,hn,ho] using h.right_before,
    by simpa only [ho,hn,ht] using h.output_before,
    by simpa only [ht] using h.fit⟩

def basisProduct : Com := .seq basisCopy program

/-- Complete generator/basis step: read the actual chosen row, multiply by the
actual generator, append the exact candidate, and advance the runtime index. -/
theorem basis_product_run {B Sn : ℕ} {σ : Env} (h : Input F B Sn σ) :
    ∃τ,Run B basisProduct σ τ
      (copyCost (fieldMacros F) (.var rightReg) basisSource (σ.vars q.N)+
        Problem18IMPAlgebraProductAppend20261002.cost F (σ.vars sizeReg)+60) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars generatorIndex=σ.vars generatorIndex+1 ∧
      slotMatrix F q.WS τ (targetSlot σ) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (sourceSlot σ) (σ.vars sizeReg)*
          slotMatrix F q.WS σ (stStart (σ.vars q.N) (σ.vars basisCount-1-σ.vars basisIndex))
            (σ.vars sizeReg) ∧
      (∀s< Sn,s< σ.vars rightReg → (s< targetSlot σ ∨ targetSlot σ+σ.vars q.N ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉scalarWrites basisProduct → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hcopy,hξ,hbasis,hcopymem,hcopyregs,hin,hout⟩:=basis_copy_run F h
  have hcontrols : ∀x∈inputRegs,ξ.vars x=σ.vars x := by
    intro x hx
    exact (run_frame hcopy).1 x (by
      simp only [inputRegs,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hinput:=input_of_frame F h hξ ((run_frame hcopy).2.2.1 _) hcontrols
  have hn:=hcontrols q.N (by simp [inputRegs])
  have hz:=hcontrols sizeReg (by simp [inputRegs])
  have hc:=hcontrols basisCount (by simp [inputRegs])
  have hi:=hcontrols basisIndex (by simp [inputRegs])
  have hj:=hcontrols generatorIndex (by simp [inputRegs])
  have hg:=hcontrols generatorCount (by simp [inputRegs])
  have hb:=hcontrols generatorBase (by simp [inputRegs])
  have hright:=hcontrols rightReg (by simp [inputRegs])
  have ho:=hcontrols outputReg (by simp [inputRegs])
  have ht:targetSlot ξ=targetSlot σ:=by simp only [targetSlot,candidateRow,hn,hc,hi,hg,hj]
  have hsrc:sourceSlot ξ=sourceSlot σ:=by simp only [sourceSlot,hb,hj,hn]
  obtain ⟨τ,hstep,hτ,hj',hproduct,hmem,hregs,hin',hout'⟩:=candidate_step_run F hinput
  have hall:=hcopy.seq hstep
  refine ⟨τ,hall.mono (by rw [hz]; omega),hτ,hj'.trans (congrArg (·+1) hj),?_,?_,
    (run_frame hall).1,hin'.trans hin,hout'.trans hout⟩
  · rw [ht,hz,hsrc,hright,hbasis] at hproduct
    rw [hproduct]
    congr 1
    ext i j
    apply hcopymem
    · have hi':=Problem18IMPMatrixMemory20261001.index_lt i j
      have hs:=(bounds_m0783 F h).2
      have hfit:=h.fit
      have hright':=h.right_before
      have ho':=h.output_before
      rw [h.dim] at hs
      omega
    · left
      have hi':=Problem18IMPMatrixMemory20261001.index_lt i j
      have hs:=(bounds_m0783 F h).2
      rw [h.dim] at hs
      omega
  · intro s hs hsr hso
    rw [hmem s hs (by rw [ho]; have hh:=h.right_before; omega)
      (by simpa only [ht,hn] using hso)]
    exact hcopymem s hs (Or.inl hsr)

end
end Mathproof.Problem18IMPAlgebraCandidateStep20261002
end

-- Module 785/1686: Mathproof.Meta.Problem18IMPAlgebraFlatStep20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraFlatStep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002 Problem18IMPAlgebraCandidateStep20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
def position : String := "P18.alg.position"
def remainder : Expr := .sub (.var position) (.mul (.var basisIndex) (.var generatorCount))

def program : Com := .seq (.assign basisIndex (.div (.var position) (.var generatorCount)))
  (.seq (.assign generatorIndex remainder)
    (.seq basisProduct (.assign position (.add (.var position) (.lit 1)))))
def configured (σ : Env) : Env :=
  (σ.setVar basisIndex (σ.vars position/σ.vars generatorCount)).setVar generatorIndex
    (σ.vars position%σ.vars generatorCount)
def cost (n : ℕ) : ℕ := copyCost (fieldMacros F) (.var rightReg) basisSource (n*n)+
  Problem18IMPAlgebraProductAppend20261002.cost F n+100

structure Ready (B Sn : ℕ) (σ : Env) : Prop where
  slots : Slots F canonical q.WS Sn B σ
  modulus : σ.vars canonical.modBase=0
  workspace : σ.vars q.WS=F.e+1
  length : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e
  dim : σ.vars q.N=σ.vars sizeReg*σ.vars sizeReg
  basis_le : σ.vars basisCount ≤ σ.vars q.N
  generators_word : σ.vars generatorCount< B
  candidates_before : inStart (σ.vars q.N) (σ.vars q.N*(σ.vars generatorCount+1)) ≤ σ.vars generatorBase
  generators_before : σ.vars generatorBase+σ.vars generatorCount*σ.vars q.N ≤ σ.vars rightReg
  right_before : σ.vars rightReg+σ.vars q.N ≤ σ.vars outputReg
  output_before : σ.vars outputReg+σ.vars q.N ≤ σ.vars scratchReg
  fit : σ.vars scratchReg+3 ≤ Sn

theorem product_count_word {B Sn : ℕ} {σ : Env} (h : Ready F B Sn σ) :
    σ.vars basisCount*σ.vars generatorCount< B := by
  have hh:=Nat.mul_le_mul_right (σ.vars generatorCount) h.basis_le
  have hg:=h.generators_before
  have hr:=h.right_before
  have ho:=h.output_before
  have hf:=h.fit
  have hb:=h.slots.slots_word
  nlinarith

private theorem configured_input {B Sn : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hk : σ.vars position< σ.vars basisCount*σ.vars generatorCount) :
    Input F B Sn (configured σ) := by
  have hm : 0< σ.vars generatorCount := by nlinarith
  have hdiv : σ.vars position/σ.vars generatorCount< σ.vars basisCount :=
    (Nat.div_lt_iff_lt_mul hm).mpr hk
  have hrem:=Nat.mod_lt (σ.vars position) hm
  have hs:Slots F canonical q.WS Sn B (configured σ):=
    Slots.setVar F canonical (Slots.setVar F canonical h.slots (by decide) (by decide) _)
      (by decide) (by decide) _
  refine ⟨hs,?_,?_,h.length,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [configured,canonical,basisIndex,generatorIndex] using h.modulus
  · simpa [configured,q,basisIndex,generatorIndex] using h.workspace
  · simpa [configured,q,sizeReg,basisIndex,generatorIndex] using h.dim
  · simpa [configured,q,basisCount,basisIndex,generatorIndex] using h.basis_le
  · simpa [configured,basisCount,basisIndex,generatorIndex] using hdiv
  · simpa [configured,generatorCount,basisIndex,generatorIndex] using hrem
  · simpa [configured,generatorCount,basisIndex,generatorIndex] using h.generators_word
  · simpa [configured,q,generatorCount,generatorBase,basisIndex,generatorIndex] using h.candidates_before
  · simpa [configured,q,generatorCount,generatorBase,rightReg,basisIndex,generatorIndex] using h.generators_before
  · simpa [configured,q,rightReg,outputReg,basisIndex,generatorIndex] using h.right_before
  · simpa [configured,q,outputReg,scratchReg,basisIndex,generatorIndex] using h.output_before
  · simpa [configured,scratchReg,basisIndex,generatorIndex] using h.fit

/-- One uniform flat candidate step. Quotient and remainder select the basis
and generator at runtime; the underlying multiplication and copies are real. -/
theorem flat_step_run {B Sn : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hk : σ.vars position< σ.vars basisCount*σ.vars generatorCount) :
    ∃τ,Run B program σ τ (cost F (σ.vars sizeReg)) ∧ Slots F canonical q.WS Sn B τ ∧
      τ.vars position=σ.vars position+1 ∧
      slotMatrix F q.WS τ (inStart (σ.vars q.N) (σ.vars basisCount+σ.vars position)) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (σ.vars generatorBase+(σ.vars position%σ.vars generatorCount)*σ.vars q.N)
          (σ.vars sizeReg)*
        slotMatrix F q.WS σ (stStart (σ.vars q.N) (σ.vars basisCount-1-σ.vars position/σ.vars generatorCount))
          (σ.vars sizeReg) ∧
      (∀s< Sn,s< σ.vars rightReg →
        (s< inStart (σ.vars q.N) (σ.vars basisCount+σ.vars position) ∨
          inStart (σ.vars q.N) (σ.vars basisCount+σ.vars position)+σ.vars q.N ≤ s) →
          val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have htotal:=product_count_word F h
  have hkB:σ.vars position< B:=lt_trans hk htotal
  have hdivB:σ.vars position/σ.vars generatorCount< B:=lt_of_le_of_lt (Nat.div_le_self _ _) hkB
  have hm:0< σ.vars generatorCount:=by nlinarith
  have hremB:σ.vars position%σ.vars generatorCount< B:=lt_trans (Nat.mod_lt _ hm) h.generators_word
  have ediv : (Expr.div (.var position) (.var generatorCount)).evalB B σ=
      some (σ.vars position/σ.vars generatorCount) :=
    evalB_bin (evalB_var hkB) (evalB_var h.generators_word) hdivB
  have erem : remainder.evalB B
      (σ.setVar basisIndex (σ.vars position/σ.vars generatorCount))=
      some (σ.vars position%σ.vars generatorCount) := by
    have hmul:=Nat.div_mul_le_self (σ.vars position) (σ.vars generatorCount)
    have ei : (Expr.var basisIndex).evalB B (σ.setVar basisIndex (σ.vars position/σ.vars generatorCount))=
        some (σ.vars position/σ.vars generatorCount):=by
      exact evalB_var (by simpa using hdivB)
    have eg : (Expr.var generatorCount).evalB B (σ.setVar basisIndex (σ.vars position/σ.vars generatorCount))=
        some (σ.vars generatorCount):=by
      simpa [Expr.evalB,generatorCount,basisIndex] using evalB_var h.generators_word
    have ep : (Expr.var position).evalB B (σ.setVar basisIndex (σ.vars position/σ.vars generatorCount))=
        some (σ.vars position):=by
      simpa [Expr.evalB,position,basisIndex] using evalB_var hkB
    have em := evalB_bin (op:=Bop.mul) ei eg
      (show σ.vars position/σ.vars generatorCount*σ.vars generatorCount < B by omega)
    have ee := evalB_bin (op:=Bop.sub) ep em
      (show σ.vars position-σ.vars position/σ.vars generatorCount*σ.vars generatorCount < B by omega)
    simpa only [remainder,Bop.apply,Nat.mod_eq_sub_div_mul] using ee
  have hi:=configured_input F h hk
  obtain ⟨ρ,hr,hρ,hj,hmat,hmem,hregs,hin,hout⟩:=basis_product_run F hi
  have hpos : ρ.vars position=σ.vars position := by
    simpa [configured,position,basisIndex,generatorIndex] using hregs position (by decide)
  have einc : (Expr.add (.var position) (.lit 1)).evalB B ρ=some (σ.vars position+1) :=
    evalB_bin (by rw [←hpos]; exact evalB_var (by rw [hpos]; exact hkB))
      (evalB_lit (by omega)) (by change σ.vars position+1 < B; omega)
  have hall:=(Run.assign (x:=basisIndex) ediv).seq
    ((Run.assign (x:=generatorIndex) erem).seq (hr.seq (Run.assign (x:=position) einc)))
  have hidx : σ.vars position/σ.vars generatorCount*σ.vars generatorCount+
      σ.vars position%σ.vars generatorCount=σ.vars position := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (σ.vars position) (σ.vars generatorCount)
  have htarget : targetSlot (configured σ)=inStart (σ.vars q.N) (σ.vars basisCount+σ.vars position) := by
    simp [targetSlot,candidateRow,configured,q,basisCount,basisIndex,generatorIndex,generatorCount]
    congr 1
    simpa only [basisCount,generatorCount,Nat.add_assoc] using
      congrArg (fun t=>σ.vars basisCount+t) hidx
  refine ⟨ρ.setVar position (σ.vars position+1),hall.mono ?_,
    Slots.setVar F canonical hρ (by decide) (by decide) _,by simp,?_,?_,(run_frame hall).1,
    (run_frame hall).2.2.2.1 (by repeat' constructor),
    (run_frame hall).2.2.2.2 (by repeat' constructor)⟩
  · have hd : σ.vars "P18.alg.N"=σ.vars "P18.alg.size"*σ.vars "P18.alg.size":=h.dim
    simp [cost,configured,q,sizeReg,basisIndex,generatorIndex,Expr.size,remainder,hd]
    omega
  · rw [htarget] at hmat
    simpa [slotMatrix_setVar,val_setVar,configured,q,sizeReg,basisCount,basisIndex,generatorIndex,
      generatorBase,generatorCount,sourceSlot,position] using hmat
  · intro s hs hsr hso
    have hs' : s<(configured σ).vars rightReg := by simpa [configured,rightReg,basisIndex,generatorIndex] using hsr
    have ho' : s< targetSlot (configured σ) ∨ targetSlot (configured σ)+(configured σ).vars q.N ≤ s := by
      rw [htarget]
      simpa [configured,q,basisIndex,generatorIndex] using hso
    simpa [val_setVar,configured,q,basisIndex,generatorIndex,position] using hmem s hs hs' ho'

end
end Mathproof.Problem18IMPAlgebraFlatStep20261002
end

-- Module 787/1686: Mathproof.Meta.Problem18IMPAlgebraProductTable20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraProductTable20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPLoad20261001
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002 Problem18IMPAlgebraCandidateStep20261002
open Problem18IMPAlgebraFlatStep20261002
open Problem18ClaudeIMPChosenPrefix20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
def limit : String := "P18.alg.productLimit"
def program : Com := .seq (.assign limit (.mul (.var basisCount) (.var generatorCount)))
  (.seq (.assign position (.lit 0))
    (.while (.lt (.var position) (.var limit)) Problem18IMPAlgebraFlatStep20261002.program))
def total (σ : Env) : ℕ := σ.vars basisCount*σ.vars generatorCount
def row (σ : Env) (k : ℕ) : ℕ := inStart (σ.vars q.N) (σ.vars basisCount+k)
def beginSlot (σ : Env) : ℕ := row σ 0
def endSlot (σ : Env) : ℕ := row σ (total σ)
def generatorSlot (σ : Env) (k : ℕ) : ℕ :=
  σ.vars generatorBase+(k%σ.vars generatorCount)*σ.vars q.N
def storedSlot (σ : Env) (k : ℕ) : ℕ :=
  stStart (σ.vars q.N) (σ.vars basisCount-1-k/σ.vars generatorCount)
def cost (n c m : ℕ) : ℕ :=
  10+(4+Problem18IMPAlgebraFlatStep20261002.cost F n)*(c*m)
def controls : List String := [canonical.modBase,q.WS,q.N,sizeReg,basisCount,
  generatorCount,generatorBase,rightReg,outputReg,scratchReg]

theorem ready_transport {B Sn : ℕ} {σ τ : Env} (h : Ready F B Sn σ)
    (hs : Slots F canonical q.WS Sn B τ)
    (hlen : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hr : ∀x∈controls,τ.vars x=σ.vars x) : Ready F B Sn τ := by
  have hm:=hr canonical.modBase (by simp [controls])
  have hw:=hr q.WS (by simp [controls])
  have hn:=hr q.N (by simp [controls])
  have hz:=hr sizeReg (by simp [controls])
  have hc:=hr basisCount (by simp [controls])
  have hg:=hr generatorCount (by simp [controls])
  have hb:=hr generatorBase (by simp [controls])
  have hright:=hr rightReg (by simp [controls])
  have ho:=hr outputReg (by simp [controls])
  have ht:=hr scratchReg (by simp [controls])
  exact ⟨hs,hm.trans h.modulus,hw.trans h.workspace,hlen.trans h.length,
    by simpa only [hn,hz] using h.dim,
    by simpa only [hc,hn] using h.basis_le,
    by simpa only [hg] using h.generators_word,
    by simpa only [hn,hg,hb] using h.candidates_before,
    by simpa only [hb,hg,hn,hright] using h.generators_before,
    by simpa only [hright,hn,ho] using h.right_before,
    by simpa only [ho,hn,ht] using h.output_before,
    by simpa only [ht] using h.fit⟩

theorem region_bounds {B Sn : ℕ} {σ : Env} (h : Ready F B Sn σ) :
    endSlot σ ≤ σ.vars generatorBase ∧ σ.vars rightReg ≤ Sn := by
  have hh:=Nat.mul_le_mul_right (σ.vars generatorCount+1) h.basis_le
  have hc:σ.vars basisCount+total σ ≤ σ.vars q.N*(σ.vars generatorCount+1):=by
    unfold total; nlinarith
  have hi:=inStart_mono (N:=σ.vars q.N) hc
  have hbefore:=h.candidates_before
  have hr:=h.right_before
  have ho:=h.output_before
  have hf:=h.fit
  exact ⟨hi.trans hbefore,by omega⟩

private theorem source_regions {B Sn : ℕ} {σ : Env} (h : Ready F B Sn σ)
    {k : ℕ} (hk : k< total σ) :
    endSlot σ ≤ generatorSlot σ k ∧ generatorSlot σ k+σ.vars q.N ≤ σ.vars rightReg ∧
    storedSlot σ k+σ.vars q.N ≤ beginSlot σ := by
  have hm:0< σ.vars generatorCount:=by unfold total at hk; nlinarith
  have hrem:=Nat.mod_lt k hm
  have hdiv:k/σ.vars generatorCount< σ.vars basisCount:=
    (Nat.div_lt_iff_lt_mul hm).mpr hk
  have hh:=Nat.mul_le_mul_right (σ.vars q.N) (Nat.succ_le_of_lt hrem)
  have hbefore:=h.generators_before
  have hbase:=(region_bounds F h).1
  have hstored:=stStart_below (show σ.vars basisCount-1-k/σ.vars generatorCount+1 ≤ σ.vars q.N by
    have hcpos:0 < σ.vars basisCount:=lt_of_le_of_lt (Nat.zero_le _) hdiv
    have hpred:=Nat.sub_add_cancel (Nat.succ_le_of_lt hcpos)
    have hc:=h.basis_le
    exact (Nat.add_le_add_right (Nat.sub_le (σ.vars basisCount-1) (k/σ.vars generatorCount)) 1).trans
      (by omega))
  have hstart:=inStart_mono (N:=σ.vars q.N) (Nat.zero_le (σ.vars basisCount))
  refine ⟨?_,?_,?_⟩
  · unfold generatorSlot; omega
  · unfold generatorSlot; nlinarith
  · unfold storedSlot beginSlot row; simpa using hstored.trans hstart

private structure Invariant_m0786 {B Sn : ℕ} (σ τ : Env) : Prop where
  ready : Ready F B Sn τ
  fixed : ∀x∈controls,τ.vars x=σ.vars x
  limit_eq : τ.vars limit=total σ
  position_le : τ.vars position ≤ total σ
  products : ∀k< τ.vars position,
    slotMatrix F q.WS τ (row σ k) (σ.vars sizeReg)=
      slotMatrix F q.WS σ (generatorSlot σ k) (σ.vars sizeReg)*
        slotMatrix F q.WS σ (storedSlot σ k) (σ.vars sizeReg)
  memory : ∀s< Sn,s< σ.vars rightReg → (s< beginSlot σ ∨ endSlot σ ≤ s) →
    val F canonical q.WS τ s=val F canonical q.WS σ s
  input : τ.inp=σ.inp
  output : τ.out=σ.out

/-- All products of the actual stored chosen basis with the actual generator
family, in quotient/remainder order. This is a single literal bounded loop. -/
theorem product_table_run {B Sn : ℕ} {σ : Env} (h : Ready F B Sn σ) :
    ∃τ,Run B program σ τ (cost F (σ.vars sizeReg) (σ.vars basisCount) (σ.vars generatorCount)) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀k< total σ,slotMatrix F q.WS τ (row σ k) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (generatorSlot σ k) (σ.vars sizeReg)*
          slotMatrix F q.WS σ (storedSlot σ k) (σ.vars sizeReg)) ∧
      (∀s< Sn,s< σ.vars rightReg → (s< beginSlot σ ∨ endSlot σ ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x∈controls,τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hTB:=product_count_word F h
  change total σ< B at hTB
  have hBB:σ.vars basisCount< B:=by
    have hb:=h.slots.slots_word
    have hc:=h.basis_le
    have hr:=h.right_before
    have ho:=h.output_before
    have hf:=h.fit
    omega
  have etotal : (Expr.mul (.var basisCount) (.var generatorCount)).evalB B σ=some (total σ):=
    evalB_bin (evalB_var hBB) (evalB_var h.generators_word) hTB
  let ζ := (σ.setVar limit (total σ)).setVar position 0
  have hζS : Slots F canonical q.WS Sn B ζ :=
    Slots.setVar F canonical (Slots.setVar F canonical h.slots (by decide) (by decide) _)
      (by decide) (by decide) _
  have hfixζ : ∀x∈controls,ζ.vars x=σ.vars x := by
    intro x hx
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ζ,limit,position,canonical,q,sizeReg,basisCount,generatorCount,generatorBase,rightReg,outputReg,scratchReg]
  have hI0 : Invariant_m0786 F (B:=B) (Sn:=Sn) σ ζ := by
    refine ⟨ready_transport F h hζS rfl hfixζ,hfixζ,?_,?_,?_,?_,rfl,rfl⟩
    · simp [ζ,limit,position]
    · simp [ζ]
    · intro k hk
      simp [ζ] at hk
    · intro s hs hr ho
      simp [ζ,val_setVar,q,limit,position]
  have hdef : ∀τ,Invariant_m0786 F (B:=B) (Sn:=Sn) σ τ →
      ∃v,(Cond.lt (.var position) (.var limit)).evalB B τ=some v := by
    intro τ ht
    exact evalB_condLt_vars (by have hh:=ht.position_le; omega) (by rw [ht.limit_eq]; exact hTB)
  have hstep : ∀τ,Invariant_m0786 F (B:=B) (Sn:=Sn) σ τ →
      (Cond.lt (.var position) (.var limit)).evalB B τ=some true →
      ∃τ',Run B Problem18IMPAlgebraFlatStep20261002.program τ τ'
        (Problem18IMPAlgebraFlatStep20261002.cost F (σ.vars sizeReg)) ∧
        Invariant_m0786 F (B:=B) (Sn:=Sn) σ τ' ∧ total σ-τ'.vars position< total σ-τ.vars position := by
    intro τ ht hcond
    have hpos:=ht.position_le
    have hlt:τ.vars position< total σ:=by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [ht.limit_eq]; exact hTB))] at hcond
      simpa [ht.limit_eq] using hcond
    have hN:=ht.fixed q.N (by simp [controls])
    have hn:=ht.fixed sizeReg (by simp [controls])
    have hc:=ht.fixed basisCount (by simp [controls])
    have hm:=ht.fixed generatorCount (by simp [controls])
    have hg:=ht.fixed generatorBase (by simp [controls])
    have hr:=ht.fixed rightReg (by simp [controls])
    have hk:τ.vars position< τ.vars basisCount*τ.vars generatorCount:=by simpa [total,hc,hm] using hlt
    obtain ⟨τ',hbody,hS',hpos',hp,hfr,hregs,hin,hout⟩:=flat_step_run F ht.ready hk
    have hfix' : ∀x∈controls,τ'.vars x=σ.vars x := by
      intro x hx
      rw [hregs x (by
        simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      exact ht.fixed x hx
    have hready':Ready F B Sn τ':=ready_transport F h hS'
      (((run_frame hbody).2.2.1 _).trans (by
        rw [ht.ready.length,h.length])) hfix'
    have hrowstart:beginSlot σ ≤ row σ (τ.vars position):=inStart_mono (by omega)
    have hrowend:row σ (τ.vars position)+σ.vars q.N ≤ endSlot σ:=by
      have hh:=inStart_mono (N:=σ.vars q.N) (show σ.vars basisCount+τ.vars position+1 ≤ σ.vars basisCount+total σ by omega)
      rw [inStart_succ] at hh
      exact hh
    have hregions:=region_bounds F h
    have hbefore:=h.generators_before
    have hnewframe : ∀s< Sn,s< σ.vars rightReg →
        (s< row σ (τ.vars position) ∨ row σ (τ.vars position)+σ.vars q.N ≤ s) →
        val F canonical q.WS τ' s=val F canonical q.WS τ s := by
      intro s hs hsright hsout
      apply hfr s hs (by simpa only [hr] using hsright)
      simpa only [hN,hc,row] using hsout
    have hsource : ∀s, (s=generatorSlot σ (τ.vars position) ∨ s=storedSlot σ (τ.vars position)) →
        slotMatrix F q.WS τ s (σ.vars sizeReg)=slotMatrix F q.WS σ s (σ.vars sizeReg) := by
      intro s hs
      obtain ⟨hgenlo,hgenhi,hstorehi⟩:=source_regions F h hlt
      ext i j
      change val F canonical q.WS τ (s+i.val*σ.vars sizeReg+j.val)=_
      have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
      rw [←h.dim] at hij
      apply ht.memory
      · rcases hs with rfl|rfl <;> omega
      · rcases hs with rfl|rfl <;> omega
      · rcases hs with rfl|rfl
        · right; omega
        · left; omega
    have hp' : slotMatrix F q.WS τ' (row σ (τ.vars position)) (σ.vars sizeReg)=
        slotMatrix F q.WS σ (generatorSlot σ (τ.vars position)) (σ.vars sizeReg)*
          slotMatrix F q.WS σ (storedSlot σ (τ.vars position)) (σ.vars sizeReg) := by
      rw [hn] at hp
      simp only [hN,hc,hm,hg] at hp
      change slotMatrix F q.WS τ' (row σ (τ.vars position)) (σ.vars sizeReg)=
        slotMatrix F q.WS τ (generatorSlot σ (τ.vars position)) (σ.vars sizeReg)*
          slotMatrix F q.WS τ (storedSlot σ (τ.vars position)) (σ.vars sizeReg) at hp
      rw [hsource _ (Or.inl rfl),hsource _ (Or.inr rfl)] at hp
      exact hp
    refine ⟨τ',?_,⟨hready',hfix',?_,by omega,?_,?_,hin.trans ht.input,hout.trans ht.output⟩,by omega⟩
    · simpa only [hn] using hbody
    · rw [hregs limit (by decide)]; exact ht.limit_eq
    · intro k hk'
      by_cases he:k=τ.vars position
      · simpa only [he] using hp'
      · have hkold:k< τ.vars position:=by omega
        rw [←ht.products k hkold]
        ext i j
        change val F canonical q.WS τ' (row σ k+i.val*σ.vars sizeReg+j.val)=_
        have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
        rw [←h.dim] at hij
        have hprior:=Problem18ClaudeIMPCompress20261001.inStart_le
          (N:=σ.vars q.N) (show σ.vars basisCount+k< σ.vars basisCount+τ.vars position by omega)
        change row σ k+σ.vars q.N ≤ row σ (τ.vars position) at hprior
        apply hnewframe _ (by omega) (by omega) (Or.inl (by omega))
    · intro s hs hsright hsout
      rw [hnewframe s hs hsright (by
        rcases hsout with hh|hh
        · exact Or.inl (lt_of_lt_of_le hh hrowstart)
        · exact Or.inr (hrowend.trans hh))]
      exact ht.memory s hs hsright hsout
  obtain ⟨τ,hloop,ht,hfalse⟩:=Run.while_count
    (Invariant_m0786 F (B:=B) (Sn:=Sn) σ) (fun τ=>total σ-τ.vars position)
    (Problem18IMPAlgebraFlatStep20261002.cost F (σ.vars sizeReg)) hdef hstep hI0
  have hpos:τ.vars position=total σ:=by
    have hle:=ht.position_le
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [ht.limit_eq]; exact hTB))] at hfalse
    simp only [Option.some.injEq,decide_eq_false_iff_not,not_lt] at hfalse
    rw [ht.limit_eq] at hfalse
    omega
  have hall:=(Run.assign (x:=limit) etotal).seq
    ((Run.assign (x:=position) (evalB_lit (show 0< B by omega))).seq hloop)
  refine ⟨τ,hall.mono ?_,ht.ready.slots,?_,ht.memory,ht.fixed,ht.input,ht.output⟩
  · simp [cost,Expr.size,ζ,total]
    omega
  · intro k hk
    exact ht.products k (by rw [hpos]; exact hk)

section Encoding
open Problem18EliminationWords20260929 Problem18ArrayElimination20260929
open Problem18ClaudeIMPCompress20261001 Problem18IMPAlgebraGenerationReference20261001
variable [DecidableEq K] {n m : ℕ}

theorem chosen_get_read (g : ℕ→K) (N c : ℕ) (i : Fin c) :
    read ((chosenOf g N c)[i.val]'(by simpa only [chosenOf_length] using i.isLt))=
      Problem18ClaudeIMPPivot20261001.rowVec g (stStart N (c-1-i.val)) N := by
  simp [chosenOf,List.getElem_reverse,Nat.sub_sub,Nat.add_comm]

theorem chosen_get_matrix (g : ℕ→K) (c : ℕ) (i : Fin c) :
    unpack ((chosenOf g (n*n) c)[i.val]'(by simpa only [chosenOf_length] using i.isLt))=
      fun a b : Fin n=>g (stStart (n*n) (c-1-i.val)+a.val*n+b.val) := by
  ext a b
  change read ((chosenOf g (n*n) c)[i.val]'_) (finProdFinEquiv (a,b))=_
  rw [chosen_get_read]
  simp [Problem18ClaudeIMPPivot20261001.rowVec,finProdFinEquiv,
    Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem products_get (S : Fin m→Matrix (Fin n) (Fin n) K)
    (vs : List (Vector K (n*n))) (i : ℕ) (hi : i< vs.length) (j : Fin m) :
    (products S vs)[i*m+j.val]'(by
      rw [products_length]
      have hh:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      have hj:=j.isLt
      nlinarith)=pack (S j*unpack (vs[i]'hi)) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [products,List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using j.isLt)]
      simp
    | succ i =>
      have hi' : i< vs.length:=by simpa using hi
      simp only [products,List.flatMap_cons,List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp only [List.length_ofFn,Nat.succ_mul]; omega)]
      have hix:i*m+(m+j.val)-m=i*m+j.val:=by omega
      simpa only [products,List.length_ofFn,Nat.succ_mul,Nat.add_assoc,hix] using ih i hi'
end Encoding

end
end Mathproof.Problem18IMPAlgebraProductTable20261002
end

-- Module 847/1686: Mathproof.Meta.Problem18IMPAlgebraInitialization20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraInitialization20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPPivot20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18IMPConcreteElimination20261001
open Problem18ClaudeIMPIdentitySeed20261002 Problem18ClaudeIMPChosenPrefix20261002
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002 Problem18IMPAlgebraCandidateStep20261002
open Problem18IMPAlgebraFlatStep20261002 Problem18IMPAlgebraProductTable20261002
open Problem18IMPAlgebraGenerationReference20261001
open Problem18ArrayElimination20260929 Problem18EliminationWords20260929
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def cn : CNames := ⟨"P18.alg.ct","P18.alg.rank","P18.alg.R","P18.alg.cz","P18.alg.ck"⟩
def program : Com := .seq (seedCom canonical q sizeReg seedT seedCi)
  (.seq (.assign cn.R (.lit 1)) (compressProgram q cn))
def budget (n : ℕ) : ℕ := seedCost q sizeReg seedT F.e (n*n)+2+
  4200*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n*n+1)^3

/-- Actual identity stores followed by native compression establish the
initial basisTable invariant without any promised seed data. -/
theorem initialize_run {B Sn n m : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hn : σ.vars sizeReg=n) (hm : σ.vars generatorCount=m)
    (S : Fin m→Matrix (Fin n) (Fin n) K)
    (hg : ∀i:Fin m,slotMatrix F q.WS σ (σ.vars generatorBase+i.val*(n*n)) n=S i) :
    ∃τ,Run B program σ τ (budget F n) ∧ Ready F B Sn τ ∧
      τ.vars basisCount=(basisTable S 0).length ∧
      basisTable S 0=chosenOf (val F canonical q.WS τ) (n*n) (τ.vars basisCount) ∧
      τ.vars sizeReg=n ∧ τ.vars generatorCount=m ∧
      (∀i:Fin m,slotMatrix F q.WS τ (τ.vars generatorBase+i.val*(n*n)) n=S i) ∧
      val F canonical q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hN:σ.vars q.N=n*n:=by rw [h.dim,hn]
  have hcap:inStart (n*n) (n*n*(m+1)) ≤ σ.vars generatorBase:=by
    simpa only [hN,hm] using h.candidates_before
  have hseedbefore:inStart (n*n) 1 ≤ σ.vars generatorBase:=by
    by_cases h0:n*n=0
    · simpa only [h0,Nat.zero_mul,inStart,Nat.mul_zero,Nat.add_zero] using hcap
    · exact (inStart_mono (show 1 ≤ n*n*(m+1) from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h0 (Nat.succ_ne_zero m)))).trans hcap
  have hr:=h.right_before; have ho:=h.output_before; have hf:=h.fit
  have hgb:=h.generators_before
  have hB:1 < B:=by have hs:=h.slots.slots_word; omega
  obtain ⟨ξ,hseed,hξ,hzero,hidentity,hkeep,hregs,harr,hin,hout⟩:=
    seed_run_sizeReg (F:=F) q (by decide) (by decide) h.slots hN hn (by omega)
  let ζ:=ξ.setVar cn.R 1
  have hζ:Slots F canonical q.WS Sn B ζ:=Slots.setVar F canonical hξ (by decide) (by decide) _
  have hNξ:ξ.vars q.N=n*n:=(hregs _ (by decide) (by decide)).trans hN
  have hζN:ζ.vars q.N=n*n:=by simpa [ζ,cn,q] using hNξ
  have hζzero:val F canonical q.WS ζ 0=0:=by
    rw [val_setVar F canonical (show cn.R≠q.WS by decide)]; exact hzero
  obtain ⟨τ,hred,hτ,hrank,hbasis,hmem,hfix,harrays,hi,ho'⟩:=
    compress_run_concrete F q q_valid cn (by constructor <;> decide) hζ
      ([pack (1:Matrix (Fin n) (Fin n) K)]) hζN (by simp [ζ]) (by simpa using (show inStart (n*n) 1 ≤ Sn by omega))
      hζzero (by simpa using hB) (by
        intro t ht k
        have ht0:t=0:=by simp only [List.length_cons,List.length_nil] at ht; omega
        subst t
        obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective k
        rw [val_setVar F canonical (show cn.R≠q.WS by decide)]
        simp only [List.getElem_cons_zero,read_pack]
        change val F canonical q.WS ξ (inStart (n*n) 0+(finProdFinEquiv (i,j)).val)=
          (1:Matrix (Fin n) (Fin n) K) (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
            (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2
        rw [Equiv.symm_apply_apply]
        simpa [Matrix.one_apply,finProdFinEquiv,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using hidentity i j)
  have hall:=hseed.seq ((Run.assign (x:=cn.R) (evalB_lit hB)).seq hred)
  have hfixed : ∀x∈controls,x≠basisCount → τ.vars x=σ.vars x:=by
    intro x hx hxc
    exact (run_frame hall).1 x (by
      simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | contradiction | decide)
  have hNτ:τ.vars q.N=n*n:=(hfixed q.N (by simp [controls]) (by decide)).trans hN
  have hnτ:τ.vars sizeReg=n:=(hfixed sizeReg (by simp [controls]) (by decide)).trans hn
  have hmτ:τ.vars generatorCount=m:=(hfixed generatorCount (by simp [controls]) (by decide)).trans hm
  have hcc:τ.vars basisCount=(basisTable S 0).length:=by
    have hh:=congrArg List.length hbasis
    simpa only [chosenOf_length,basisTable,cn,basisCount] using hh.symm
  have hcle:τ.vars basisCount ≤ n*n:=by rw [hcc]; exact basisTable_length S 0
  have hready:Ready F B Sn τ:=by
    have hmod:=hfixed canonical.modBase (by simp [controls]) (by decide)
    have hws:=hfixed q.WS (by simp [controls]) (by decide)
    have hbase:=hfixed generatorBase (by simp [controls]) (by decide)
    have hright:=hfixed rightReg (by simp [controls]) (by decide)
    have hout:=hfixed outputReg (by simp [controls]) (by decide)
    have hwork:=hfixed scratchReg (by simp [controls]) (by decide)
    refine ⟨hτ,hmod.trans h.modulus,hws.trans h.workspace,
      ((run_frame hall).2.2.1 _).trans h.length,by rw [hNτ,hnτ],by simpa [hNτ] using hcle,
      by rw [hmτ]; simpa only [hm] using h.generators_word,?_,?_,?_,?_,?_⟩
    · simpa only [hNτ,hmτ,hbase,hN,hm] using h.candidates_before
    · simpa only [hbase,hmτ,hNτ,hright,hN,hm] using h.generators_before
    · simpa only [hright,hNτ,hout,hN] using h.right_before
    · simpa only [hout,hNτ,hwork,hN] using h.output_before
    · simpa only [hwork] using h.fit
  refine ⟨τ,hall.mono ?_,hready,hcc,hbasis,hnτ,hmτ,?_,?_,hi.trans hin,ho'.trans hout⟩
  · have hh:=Problem18IMPConcreteEliminationBounds20261001.compress_cost F q cn (n*n) 1
    have hbound:compressCost (fieldMacros F) q cn (n*n) 1 ≤
        4200*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n*n+1)^3:=by
      calc
        _ ≤ 2100*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n*n+1)^3*(1+1):=hh
        _ = _ := by ring
    simp only [List.length_cons,List.length_nil,Expr.size,Nat.zero_add,budget]
    omega
  · intro i
    rw [hfixed generatorBase (by simp [controls]) (by decide),←hg i]
    ext a b
    change val F canonical q.WS τ (σ.vars generatorBase+i.val*(n*n)+a.val*n+b.val)=_
    have hab:=Problem18IMPMatrixMemory20261001.index_lt a b
    have hj:=Nat.mul_le_mul_right (n*n) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hj
    have hgb':σ.vars generatorBase+m*(n*n) ≤ σ.vars rightReg:=by simpa only [hN,hm] using hgb
    have hs0:0 < inStart (n*n) 0:=by simp [inStart,rowStart]
    have hs1:=inStart_mono (N:=n*n) (show 0 ≤ 1 by omega)
    rw [hmem _ (by omega) (Or.inr (by omega)),val_setVar F canonical (show cn.R≠q.WS by decide)]
    exact hkeep _ (by omega) (by omega) (Or.inr (by omega))
  · rw [hmem 0 (by have hs:=h.slots.slots_word; omega) (Or.inl rfl)]
    exact hζzero

end
end Mathproof.Problem18IMPAlgebraInitialization20261002
end

-- Module 848/1686: Mathproof.Meta.Problem18IMPAlgebraRound20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraRound20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPConcreteElimination20261001 Problem18ClaudeIMPChosenPrefix20261002
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002 Problem18IMPAlgebraCandidateStep20261002
open Problem18IMPAlgebraFlatStep20261002 Problem18IMPAlgebraProductTable20261002
open Problem18IMPAlgebraGenerationReference20261001
open Problem18PolynomialCompression20261001 Problem18ClaudeIMPPivot20261001
open Problem18ArrayElimination20260929 Problem18EliminationWords20260929
noncomputable section
def anchor_m0847 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def gatherIndex : String := "P18.alg.gatherIndex"
def gatherSource : String := "P18.alg.gatherSource"
def gatherDestination : String := "P18.alg.gatherDestination"
def gather : Com := chosenCom (fieldMacros anchor_m0847) q basisCount gatherIndex gatherSource gatherDestination
def candidates : Com := .seq gather Problem18IMPAlgebraProductTable20261002.program
def cn : CNames := ⟨"P18.alg.ct","P18.alg.rank","P18.alg.R","P18.alg.cz","P18.alg.ck"⟩
def program : Com := .seq candidates
  (.seq (.assign cn.R (.mul (.var basisCount) (.add (.var generatorCount) (.lit 1))))
    (compressProgram q cn))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def candidatesCost (n c m : ℕ) : ℕ :=
  chosenCost (fieldMacros F) q basisCount gatherIndex gatherSource gatherDestination (n*n) c+
    Problem18IMPAlgebraProductTable20261002.cost F n c m

def cost (n c m : ℕ) : ℕ := candidatesCost F n c m+6+
  compressCost (fieldMacros F) q cn (n*n) (c*(m+1))

/-- A displayed polynomial in n, m, presentation degree and prime bit size. -/
def budget (n m : ℕ) : ℕ := candidatesCost F n (n*n) m+6+
  2100*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n*n+1)^3*(n*n*(m+1)+1)

theorem cost_le {n c m : ℕ} (hc : c ≤ n*n) : cost F n c m ≤ budget F n m := by
  have h1:=Nat.mul_le_mul_left
    (4+chosenStep (fieldMacros F) q basisCount gatherIndex gatherSource gatherDestination (n*n)) hc
  have h2:=Nat.mul_le_mul_left
    (4+Problem18IMPAlgebraFlatStep20261002.cost F n) (Nat.mul_le_mul_right m hc)
  have h3:=Problem18IMPConcreteEliminationBounds20261001.compress_cost F q cn (n*n) (c*(m+1))
  have h4:=Nat.mul_le_mul_left
    (2100*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n*n+1)^3)
    (Nat.add_le_add_right (Nat.mul_le_mul_right (m+1) hc) 1)
  unfold cost budget candidatesCost chosenCost Problem18IMPAlgebraProductTable20261002.cost
  omega

theorem cn_valid : cn.Valid canonical q := by constructor <;> decide

private theorem matrix_read {n : ℕ} {g : ℕ→K} {s : ℕ} {v : Vector K (n*n)}
    (h : (fun i j : Fin n=>g (s+i.val*n+j.val))=unpack v) (k : Fin (n*n)) :
    g (s+k.val)=read v k := by
  obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective k
  have hh:=congrFun (congrFun h i) j
  simpa [unpack,encoding,Problem18EliminationRecord20260929.matrixEncoding,finProdFinEquiv,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using hh

/-- Exact vector decoding of the concrete candidate rows. -/
theorem candidate_rows {n m : ℕ} (S : Fin m→Matrix (Fin n) (Fin n) K)
    (vs : List (Vector K (n*n))) (g : ℕ→K)
    (hp : ∀i (hi:i < vs.length) (k:Fin (n*n)),g (inStart (n*n) i+k.val)=read (vs[i]'hi) k)
    (ht : ∀i (hi:i < vs.length) (j:Fin m),
      (fun a b : Fin n=>g (inStart (n*n) (vs.length+i*m+j.val)+a.val*n+b.val))=
        S j*unpack (vs[i]'hi)) :
    ∀i (hi:i < (vs++products S vs).length) (k:Fin (n*n)),
      g (inStart (n*n) i+k.val)=read ((vs++products S vs)[i]'hi) k := by
  intro i hi k
  by_cases h:i < vs.length
  · rw [List.getElem_append_left h]
    exact hp i h k
  · have hle:vs.length ≤ i:=by omega
    have hk:i-vs.length < vs.length*m:=by
      rw [List.length_append,products_length] at hi
      omega
    have hm:0 < m:=by nlinarith
    have hdiv:(i-vs.length)/m < vs.length:=(Nat.div_lt_iff_lt_mul hm).mpr hk
    let j : Fin m:=⟨(i-vs.length)%m,Nat.mod_lt _ hm⟩
    have he : vs.length+(i-vs.length)/m*m+j.val=i:=by
      have hh:=Nat.div_add_mod (i-vs.length) m
      rw [Nat.mul_comm m] at hh
      dsimp [j]
      omega
    rw [List.getElem_append_right hle]
    have hex:(i-vs.length)/m*m+j.val=i-vs.length:=by
      have hh:=Nat.div_add_mod (i-vs.length) m
      rw [Nat.mul_comm m] at hh
      dsimp [j]
      omega
    have hg:=products_get S vs _ hdiv j
    simp only [hex] at hg
    rw [hg]
    apply matrix_read
    rw [unpack_pack]
    simpa only [he] using ht _ hdiv j

/-- The actual chosen-prefix loader and actual bounded product loop construct
precisely the list fed to the next native compression. -/
theorem candidates_run {B Sn n m : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hn : σ.vars sizeReg=n) (hm : σ.vars generatorCount=m)
    (S : Fin m→Matrix (Fin n) (Fin n) K) (vs : List (Vector K (n*n)))
    (hc : σ.vars basisCount=vs.length)
    (hv : vs=chosenOf (val F canonical q.WS σ) (n*n) vs.length)
    (hg : ∀i:Fin m,slotMatrix F q.WS σ (σ.vars generatorBase+i.val*(n*n)) n=S i) :
    ∃τ,Run B candidates σ τ (candidatesCost F n vs.length m) ∧ Ready F B Sn τ ∧
      (∀i (hi:i < (vs++products S vs).length) (k:Fin (n*n)),
        val F canonical q.WS τ (inStart (n*n) i+k.val)=read ((vs++products S vs)[i]'hi) k) ∧
      (∀s < Sn,s < σ.vars rightReg → (s < inStart (n*n) 0 ∨ inStart (n*n) (vs.length*(m+1)) ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x∈controls,τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hN:σ.vars q.N=n*n:=by rw [h.dim,hn]
  have hcap:inStart (n*n) (n*n*(m+1)) ≤ σ.vars generatorBase:=by
    simpa only [hN,hm] using h.candidates_before
  have hcN:vs.length ≤ n*n:=by simpa only [hN,hc] using h.basis_le
  have hf:=h.fit
  have hr:=h.right_before
  have ho:=h.output_before
  have hgb:=h.generators_before
  have hprefixfit:inStart (n*n) vs.length ≤ Sn:=by
    have hh:=inStart_mono (N:=n*n) (show vs.length ≤ n*n*(m+1) by nlinarith)
    omega
  obtain ⟨ξ,hrg,hξ,hprefix,hkeep,hNξ,hcξ,hfix,harrays,hin,hout⟩:=
    chosen_run_canonical (F:=F) q q_valid basisCount gatherIndex gatherSource gatherDestination
      (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl <;> repeat' constructor <;> decide)
      (by decide) h.slots hN hc hcN hprefixfit
  change Run B gather σ ξ _ at hrg
  have hfixξ : ∀x∈controls,ξ.vars x=σ.vars x:=by
    intro x hx
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (run_frame hrg).1 _ (by decide)
  have hreadyξ:Ready F B Sn ξ:=ready_transport F h hξ ((run_frame hrg).2.2.1 _) hfixξ
  obtain ⟨τ,hrt,hτ,hproducts,hframe,hfixed,hi,ho'⟩:=product_table_run F hreadyξ
  have hall:=hrg.seq hrt
  have hfixed' : ∀x∈controls,τ.vars x=σ.vars x:=fun x hx=>(hfixed x hx).trans (hfixξ x hx)
  have hreadyτ:Ready F B Sn τ:=ready_transport F h hτ ((run_frame hall).2.2.1 _) hfixed'
  have hsizeξ:ξ.vars sizeReg=n:=(hfixξ sizeReg (by simp [controls])).trans hn
  have hmξ:ξ.vars generatorCount=m:=(hfixξ generatorCount (by simp [controls])).trans hm
  have hgenξ:ξ.vars generatorBase=σ.vars generatorBase:=hfixξ generatorBase (by simp [controls])
  have hrightξ:ξ.vars rightReg=σ.vars rightReg:=hfixξ rightReg (by simp [controls])
  have hend:endSlot ξ=inStart (n*n) (vs.length*(m+1)):=by
    simp only [endSlot,row,total,hNξ,hcξ,hmξ]; congr 1; ring
  have hbegin:beginSlot ξ=inStart (n*n) vs.length:=by simp [beginSlot,row,hNξ,hcξ]
  have hdata : ∀i (hi:i < vs.length) (k:Fin (n*n)),
      val F canonical q.WS τ (inStart (n*n) i+k.val)=read (vs[i]'hi) k := by
    intro i hi k
    have hs:=inStart_le (N:=n*n) hi
    have hk:=k.isLt
    have hbl:inStart (n*n) vs.length ≤ Sn:=hprefixfit
    have hbr:inStart (n*n) vs.length ≤ ξ.vars rightReg:=by
      have hh:=inStart_mono (N:=n*n) (show vs.length ≤ n*n*(m+1) by nlinarith)
      rw [hrightξ]
      omega
    have hfr:=hframe (inStart (n*n) i+k.val) (by omega) (by omega) (Or.inl (by rw [hbegin]; omega))
    rw [hfr]
    simpa only [←hv] using hprefix i hi k
  have hprod : ∀i (hi:i < vs.length) (j:Fin m),
      (fun a b : Fin n=>val F canonical q.WS τ
        (inStart (n*n) (vs.length+i*m+j.val)+a.val*n+b.val))=S j*unpack (vs[i]'hi) := by
    intro i hi j
    have hk:i*m+j.val < total ξ:=by
      simp only [total,hcξ,hmξ]
      have hh:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      have hj:=j.isLt
      nlinarith
    have hmpos:0 < m:=lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hd:(i*m+j.val)/m=i:=by
      rw [Nat.mul_comm i m,Nat.mul_add_div hmpos i j.val,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
    have he:(i*m+j.val)%m=j.val:=Nat.mul_add_mod_of_lt j.isLt
    have hh:=hproducts (i*m+j.val) hk
    rw [hsizeξ] at hh
    simp only [row,generatorSlot,storedSlot,hNξ,hcξ,hmξ,hsizeξ,hgenξ,hd,he,Nat.add_assoc] at hh
    rw [show vs.length+(i*m+j.val)=vs.length+i*m+j.val by omega] at hh
    change (fun a b : Fin n=>val F canonical q.WS τ
      (inStart (n*n) (vs.length+i*m+j.val)+a.val*n+b.val))=_ at hh
    rw [hh]
    congr 1
    · rw [←hg j]
      ext a b
      change val F canonical q.WS ξ (σ.vars generatorBase+j.val*(n*n)+a.val*n+b.val)=_
      have hab:=Problem18IMPMatrixMemory20261001.index_lt a b
      have hj:=Nat.mul_le_mul_right (n*n) (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hj
      have hpref:inStart (n*n) vs.length ≤ σ.vars generatorBase:=
        (inStart_mono (show vs.length ≤ n*n*(m+1) by nlinarith)).trans hcap
      have hgfit:σ.vars generatorBase+m*(n*n) ≤ σ.vars rightReg:=by simpa only [hN,hm] using h.generators_before
      apply hkeep _ (by omega) (Or.inr (by omega))
    · have hchosen:=chosen_get_matrix (n:=n) (val F canonical q.WS σ) vs.length ⟨i,hi⟩
      simp only [←hv] at hchosen
      rw [hchosen]
      ext a b
      change val F canonical q.WS ξ (stStart (n*n) (vs.length-1-i)+a.val*n+b.val)=_
      have hab:=Problem18IMPMatrixMemory20261001.index_lt a b
      have hs:=stStart_below (N:=n*n) (s:=vs.length-1-i) (by omega)
      have hlo:=inStart_mono (N:=n*n) (Nat.zero_le vs.length)
      apply hkeep _ (by omega) (Or.inl (by omega))
  refine ⟨τ,?_,hreadyτ,candidate_rows S vs _ hdata hprod,?_,hfixed',hi.trans hin,ho'.trans hout⟩
  · simpa only [candidates,candidatesCost,hsizeξ,hcξ,hmξ] using hall
  · intro s hs hsr hso
    have hstart:=inStart_mono (N:=n*n) (Nat.zero_le vs.length)
    have hstop:=inStart_mono (N:=n*n) (show vs.length ≤ vs.length*(m+1) by nlinarith)
    rw [hframe s hs (by simpa only [hrightξ] using hsr) (by rw [hbegin,hend]; rcases hso with hso|hso <;> omega)]
    exact hkeep s hs (by rcases hso with hso|hso <;> omega)

/-- One complete native basis-closure round. Its output is the actual
compression of the prior basis and every left-generator product. -/
theorem round_run {B Sn n m : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hn : σ.vars sizeReg=n) (hm : σ.vars generatorCount=m) (hmB : m+1 < B)
    (S : Fin m→Matrix (Fin n) (Fin n) K) (vs : List (Vector K (n*n)))
    (hc : σ.vars basisCount=vs.length)
    (hv : vs=chosenOf (val F canonical q.WS σ) (n*n) vs.length)
    (hg : ∀i:Fin m,slotMatrix F q.WS σ (σ.vars generatorBase+i.val*(n*n)) n=S i)
    (hz : val F canonical q.WS σ 0=0) :
    ∃τ,Run B program σ τ (cost F n vs.length m) ∧ Ready F B Sn τ ∧
      (compress (vs++products S vs)).1=
        chosenOf (val F canonical q.WS τ) (n*n) (τ.vars basisCount) ∧
      τ.vars basisCount=(compress (vs++products S vs)).1.length ∧
      (∀i:Fin m,slotMatrix F q.WS τ (σ.vars generatorBase+i.val*(n*n)) n=S i) ∧
      val F canonical q.WS τ 0=0 ∧
      (∀x∈controls,x≠basisCount → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hrows,hmem,hfix,hin,hout⟩:=candidates_run F h hn hm S vs hc hv hg
  let rows:=vs++products S vs
  have hlen:rows.length=vs.length*(m+1):=by simp [rows,products_length]; ring
  have hN:σ.vars q.N=n*n:=by rw [h.dim,hn]
  have hNξ:ξ.vars q.N=n*n:=(hfix q.N (by simp [controls])).trans hN
  have hmξ:ξ.vars generatorCount=m:=(hfix generatorCount (by simp [controls])).trans hm
  have hcξ:ξ.vars basisCount=vs.length:=(hfix basisCount (by simp [controls])).trans hc
  have hnξ:ξ.vars sizeReg=n:=(hfix sizeReg (by simp [controls])).trans hn
  have hcap:inStart (n*n) (n*n*(m+1)) ≤ σ.vars generatorBase:=by
    simpa only [hN,hm] using h.candidates_before
  have hcN:vs.length ≤ n*n:=by simpa only [hN,hc] using h.basis_le
  have hfit:inStart (n*n) rows.length ≤ Sn:=by
    have hh:=inStart_mono (N:=n*n) (Nat.mul_le_mul_right (m+1) hcN)
    have hb:=h.generators_before
    have hh1:=h.right_before
    have hh2:=h.output_before
    have hh3:=h.fit
    rw [hlen]
    omega
  have hRB:rows.length < B:=by
    have hSB:=h.slots.slots_word
    by_cases h0:n*n=0
    · have hc0:vs.length=0:=by omega
      simp only [hlen,hc0,Nat.zero_mul]
      omega
    · have hpos:1 ≤ n*n:=by omega
      unfold inStart rowStart at hfit
      nlinarith
  have hccB:vs.length < B:=by rw [hlen] at hRB; nlinarith
  have er : (Expr.mul (.var basisCount) (.add (.var generatorCount) (.lit 1))).evalB B ξ=
      some rows.length:=by
    rw [hlen]
    exact evalB_bin (by rw [←hcξ]; exact evalB_var (by rw [hcξ]; exact hccB))
      (evalB_bin (by rw [←hmξ]; exact evalB_var (by rw [hmξ]; omega))
        (evalB_lit (by omega)) hmB) (by simpa only [Bop.apply,hlen] using hRB)
  let ζ:=ξ.setVar cn.R rows.length
  have hζ:Slots F canonical q.WS Sn B ζ:=Slots.setVar F canonical hξ.slots (by decide) (by decide) _
  have hzero:val F canonical q.WS ζ 0=0:=by
    rw [val_setVar F canonical (show cn.R≠q.WS by decide)]
    have hspos : 0 < Sn := by have hf:=h.fit; omega
    rw [hmem 0 hspos (by
      have hi:=h.candidates_before; have hj:=h.generators_before
      unfold inStart rowStart at hi
      omega) (Or.inl (by simp [inStart,rowStart]))]
    exact hz
  obtain ⟨τ,hred,hτ,hrank,hbasis,hkeep,hregs,harrays,hi,ho⟩:=
    compress_run_concrete F q q_valid cn cn_valid hζ rows
      (by simpa [ζ,cn,q] using hNξ) (by simp [ζ]) hfit hzero hRB
      (by intro t ht k; rw [val_setVar F canonical (show cn.R≠q.WS by decide)]; exact hrows t ht k)
  have hall:=hr.seq ((Run.assign (x:=cn.R) er).seq hred)
  have hfixed : ∀x∈controls,x≠basisCount → τ.vars x=σ.vars x:=by
    intro x hx hxc
    exact (run_frame hall).1 x (by
      simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | contradiction | change _ ∉ scalarWrites program; decide)
  have hNτ:τ.vars q.N=n*n:=(hfixed q.N (by simp [controls]) (by decide)).trans hN
  have hnτ:τ.vars sizeReg=n:=(hfixed sizeReg (by simp [controls]) (by decide)).trans hn
  have hmτ:τ.vars generatorCount=m:=(hfixed generatorCount (by simp [controls]) (by decide)).trans hm
  have hcc:τ.vars basisCount=(compress rows).1.length:=by
    have hh:=congrArg List.length hbasis
    simpa only [chosenOf_length,cn,basisCount] using hh.symm
  have hcle:τ.vars basisCount ≤ n*n:=by rw [hcc]; exact Problem18PolynomialCompression20261001.compress_length rows
  have hready:Ready F B Sn τ:=by
    have hmod:=hfixed canonical.modBase (by simp [controls]) (by decide)
    have hws:=hfixed q.WS (by simp [controls]) (by decide)
    have hgb:=hfixed generatorBase (by simp [controls]) (by decide)
    have hright:=hfixed rightReg (by simp [controls]) (by decide)
    have hout:=hfixed outputReg (by simp [controls]) (by decide)
    have hwork:=hfixed scratchReg (by simp [controls]) (by decide)
    refine ⟨hτ,hmod.trans h.modulus,hws.trans h.workspace,
      ((run_frame hall).2.2.1 _).trans h.length,by rw [hNτ,hnτ],by simpa [hNτ] using hcle,
      by rw [hmτ]; omega,?_,?_,?_,?_,?_⟩
    · simpa only [hNτ,hmτ,hgb,hN,hm] using h.candidates_before
    · simpa only [hgb,hmτ,hNτ,hright,hN,hm] using h.generators_before
    · simpa only [hright,hNτ,hout,hN] using h.right_before
    · simpa only [hout,hNτ,hwork,hN] using h.output_before
    · simpa only [hwork] using h.fit
  have hvals : ∀s < Sn,s < σ.vars rightReg → (s=0 ∨ inStart (n*n) rows.length ≤ s) →
      val F canonical q.WS τ s=val F canonical q.WS σ s:=by
    intro s hs hright hsout
    have hstart:=inStart_mono (N:=n*n) (Nat.zero_le rows.length)
    have hkout:s=0 ∨ inStart (n*n) 0 ≤ s:=by
      rcases hsout with hh|hh
      · exact Or.inl hh
      · exact Or.inr (hstart.trans hh)
    rw [hkeep s hs hkout,val_setVar F canonical (show cn.R≠q.WS by decide)]
    apply hmem s hs hright
    rw [←hlen]
    rcases hsout with hh|hh
    · subst s; left; simp [inStart,rowStart]
    · exact Or.inr hh
  refine ⟨τ,?_,hready,hbasis,hcc,?_,?_,hfixed,hi.trans hin,ho.trans hout⟩
  · refine hall.mono ?_
    simp only [cost,Expr.size,hlen]
    omega
  · intro i
    rw [←hg i]
    ext a b
    change val F canonical q.WS τ (σ.vars generatorBase+i.val*(n*n)+a.val*n+b.val)=_
    have hab:=Problem18IMPMatrixMemory20261001.index_lt a b
    have hj:=Nat.mul_le_mul_right (n*n) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hj
    have hb:σ.vars generatorBase+m*(n*n) ≤ σ.vars rightReg:=by simpa only [hN,hm] using h.generators_before
    have hf:=h.fit; have hr:=h.right_before; have ho:=h.output_before
    have hstop:=inStart_mono (N:=n*n) (Nat.mul_le_mul_right (m+1) hcN)
    rw [←hlen] at hstop
    apply hvals _ (by omega) (by omega) (Or.inr (by omega))
  · have hspos:0 < Sn:=by have hf:=h.fit; omega
    rw [hvals 0 hspos (by
      have hi:=h.candidates_before; have hj:=h.generators_before
      unfold inStart rowStart at hi; omega) (Or.inl rfl)]
    exact hz

end
end Mathproof.Problem18IMPAlgebraRound20261002
end

-- Module 849/1686: Mathproof.Meta.Problem18IMPAlgebraGeneration20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPAlgebraGeneration20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPCompress20261001
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002 Problem18IMPAlgebraCandidateStep20261002
open Problem18IMPAlgebraFlatStep20261002 Problem18IMPAlgebraProductTable20261002
open Problem18IMPAlgebraGenerationReference20261001
open Problem18ArrayElimination20260929 Problem18EliminationWords20260929
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def stage : String := "P18.alg.stage"
def stageLimit : String := "P18.alg.limit"
def result : String := "P18.alg.result"
def body : Com := .seq Problem18IMPAlgebraRound20261002.program
  (.assign stage (.add (.var stage) (.lit 1)))
def loop : Com := .while (.lt (.var stage) (.var stageLimit)) body
def closure : Com := .seq (.assign stage (.lit 0))
  (.seq (.assign stageLimit (.add (.var q.N) (.lit 1))) loop)
def finish : Com := .ite (.eq (.var basisCount) (.var q.N))
  (.assign result (.lit 1)) (.assign result (.lit 0))
def program : Com := .seq closure finish

def cost (n m : ℕ) : ℕ := 30+(Problem18IMPAlgebraRound20261002.budget F n m+10)*(n*n+1)

private structure Invariant_m0848 {B Sn n m : ℕ} (S : Fin m→Matrix (Fin n) (Fin n) K)
    (σ τ : Env) : Prop where
  ready : Ready F B Sn τ
  size : τ.vars sizeReg=n
  generators : τ.vars generatorCount=m
  stage_le : τ.vars stage ≤ n*n+1
  limit_eq : τ.vars stageLimit=n*n+1
  rank : τ.vars basisCount=(basisTable S (τ.vars stage)).length
  basis : basisTable S (τ.vars stage)=chosenOf (val F canonical q.WS τ) (n*n) (τ.vars basisCount)
  matrices : ∀i:Fin m,slotMatrix F q.WS τ (τ.vars generatorBase+i.val*(n*n)) n=S i
  zero : val F canonical q.WS τ 0=0
  input : τ.inp=σ.inp
  output : τ.out=σ.out

/-- The literal dimension-uniform closure loop, starting from the actual
compressed identity seed, stores the full generated algebra after n²+1 rounds. -/
theorem closure_run {B Sn n m : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hn : σ.vars sizeReg=n) (hm : σ.vars generatorCount=m) (hmB : m+1 < B)
    (S : Fin m→Matrix (Fin n) (Fin n) K)
    (hc : σ.vars basisCount=(basisTable S 0).length)
    (hv : basisTable S 0=chosenOf (val F canonical q.WS σ) (n*n) (σ.vars basisCount))
    (hg : ∀i:Fin m,slotMatrix F q.WS σ (σ.vars generatorBase+i.val*(n*n)) n=S i)
    (hz : val F canonical q.WS σ 0=0) :
    ∃τ,Run B closure σ τ (cost F n m) ∧ Ready F B Sn τ ∧
      τ.vars basisCount=(basisTable S (n*n+1)).length ∧
      basisTable S (n*n+1)=chosenOf (val F canonical q.WS τ) (n*n) (τ.vars basisCount) ∧
      τ.vars sizeReg=n ∧ τ.vars generatorCount=m ∧
      (∀i:Fin m,slotMatrix F q.WS τ (τ.vars generatorBase+i.val*(n*n)) n=S i) ∧
      val F canonical q.WS τ 0=0 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hN:σ.vars q.N=n*n:=by rw [h.dim,hn]
  have hNB:n*n+1 < B:=by
    have hr:=h.right_before; have ho:=h.output_before; have hf:=h.fit
    have hb:=h.slots.slots_word
    rw [hN] at hr
    omega
  have eN : (Expr.add (.var q.N) (.lit 1)).evalB B (σ.setVar stage 0)=some (n*n+1):=by
    have he : (Expr.add (.var q.N) (.lit 1)).evalB B σ=some (n*n+1):=
      evalB_bin (by rw [←hN]; exact evalB_var (by rw [hN]; omega)) (evalB_lit (by omega)) hNB
    simpa [Expr.evalB,q,stage] using he
  let ζ:=(σ.setVar stage 0).setVar stageLimit (n*n+1)
  have hζS:Slots F canonical q.WS Sn B ζ:=
    Slots.setVar F canonical (Slots.setVar F canonical h.slots (by decide) (by decide) _)
      (by decide) (by decide) _
  have hfixζ : ∀x∈controls,ζ.vars x=σ.vars x:=by
    intro x hx
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ζ,stage,stageLimit,canonical,q,sizeReg,basisCount,generatorCount,generatorBase,rightReg,outputReg,scratchReg]
  have hvalζ : val F canonical q.WS ζ=val F canonical q.WS σ:=by
    funext s
    dsimp [ζ]
    rw [val_setVar F canonical (show stageLimit≠q.WS by decide),
      val_setVar F canonical (show stage≠q.WS by decide)]
  have hI0:Invariant_m0848 F (B:=B) (Sn:=Sn) S σ ζ:=by
    refine ⟨ready_transport F h hζS rfl hfixζ,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
    · simpa [ζ,stage,stageLimit,sizeReg] using hn
    · simpa [ζ,stage,stageLimit,generatorCount] using hm
    · simp [ζ,stage,stageLimit]
    · simp [ζ]
    · simpa [ζ,stage,stageLimit,basisCount] using hc
    · rw [hvalζ]; simpa [ζ,stage,stageLimit,basisCount] using hv
    · intro i
      simpa [ζ,stage,stageLimit,generatorBase,slotMatrix_setVar,q] using hg i
    · simpa [ζ,stage,stageLimit,val_setVar,q] using hz
  have hdef : ∀τ,Invariant_m0848 F (B:=B) (Sn:=Sn) S σ τ →
      ∃v,(Cond.lt (.var stage) (.var stageLimit)).evalB B τ=some v:=by
    intro τ ht
    exact evalB_condLt_vars (by have hh:=ht.stage_le; omega) (by rw [ht.limit_eq]; exact hNB)
  have hstep : ∀τ,Invariant_m0848 F (B:=B) (Sn:=Sn) S σ τ →
      (Cond.lt (.var stage) (.var stageLimit)).evalB B τ=some true →
      ∃τ',Run B body τ τ' (Problem18IMPAlgebraRound20261002.budget F n m+4) ∧
        Invariant_m0848 F (B:=B) (Sn:=Sn) S σ τ' ∧
        (n*n+1)-τ'.vars stage < (n*n+1)-τ.vars stage:=by
    intro τ ht hcond
    have hle:=ht.stage_le
    have hk:τ.vars stage < n*n+1:=by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [ht.limit_eq]; exact hNB))] at hcond
      simpa [ht.limit_eq] using hcond
    obtain ⟨ρ,hr,hρ,hbasis,hrank,hgen,hzero,hctrl,hin,hout⟩:=
      Problem18IMPAlgebraRound20261002.round_run F ht.ready ht.size ht.generators hmB S
        (basisTable S (τ.vars stage)) ht.rank (by simpa only [ht.rank] using ht.basis) ht.matrices ht.zero
    have hstage:ρ.vars stage=τ.vars stage:=(run_frame hr).1 _ (by decide)
    have hlimit:ρ.vars stageLimit=τ.vars stageLimit:=(run_frame hr).1 _ (by decide)
    have hsize:ρ.vars sizeReg=n:=(hctrl _ (by simp [controls]) (by decide)).trans ht.size
    have hcount:ρ.vars generatorCount=m:=(hctrl _ (by simp [controls]) (by decide)).trans ht.generators
    have hbase:ρ.vars generatorBase=τ.vars generatorBase:=hctrl _ (by simp [controls]) (by decide)
    have eplus : (Expr.add (.var stage) (.lit 1)).evalB B ρ=some (τ.vars stage+1):=
      evalB_bin (by rw [←hstage]; exact evalB_var (by rw [hstage]; omega)) (evalB_lit (by omega))
        (by change τ.vars stage+1 < B; omega)
    have hbody:Run B body τ (ρ.setVar stage (τ.vars stage+1))
        (Problem18IMPAlgebraRound20261002.budget F n m+4):=
      (hr.mono (Problem18IMPAlgebraRound20261002.cost_le F (basisTable_length S _))).seq (Run.assign eplus)
    have hfixed : ∀x∈controls,(ρ.setVar stage (τ.vars stage+1)).vars x=ρ.vars x:=by
      intro x hx
      simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [stage,canonical,q,sizeReg,basisCount,generatorCount,generatorBase,rightReg,outputReg,scratchReg]
    have hvalρ:val F canonical q.WS (ρ.setVar stage (τ.vars stage+1))=val F canonical q.WS ρ:=by
      funext s; exact val_setVar F canonical (show stage≠q.WS by decide) ρ (τ.vars stage+1) s
    refine ⟨_,hbody,⟨ready_transport F hρ (Slots.setVar F canonical hρ.slots (by decide) (by decide) _) rfl hfixed,
      ?_,?_,by simp; omega,by simpa [stage,stageLimit] using hlimit.trans ht.limit_eq,
      ?_,?_,?_,?_,hin.trans ht.input,hout.trans ht.output⟩,by simp; omega⟩
    · simpa [stage,sizeReg] using hsize
    · simpa [stage,generatorCount] using hcount
    · simpa [stage,basisCount,basisTable] using hrank
    · rw [hvalρ]; simpa [stage,basisCount,basisTable] using hbasis
    · intro i
      have hg' : slotMatrix F q.WS ρ (ρ.vars generatorBase+i.val*(n*n)) n=S i:=by
        simpa only [hbase] using hgen i
      simpa [stage,generatorBase,slotMatrix_setVar,q] using hg'
    · simpa [val_setVar,stage,q] using hzero
  obtain ⟨τ,hloop,ht,hfalse⟩:=Run.while_count
    (Invariant_m0848 F (B:=B) (Sn:=Sn) S σ) (fun τ=>(n*n+1)-τ.vars stage)
    (Problem18IMPAlgebraRound20261002.budget F n m+4) hdef hstep hI0
  have hend:τ.vars stage=n*n+1:=by
    have hle:=ht.stage_le
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [ht.limit_eq]; exact hNB))] at hfalse
    simp only [Option.some.injEq,decide_eq_false_iff_not,not_lt] at hfalse
    rw [ht.limit_eq] at hfalse
    omega
  have hall:=(Run.assign (x:=stage) (evalB_lit (show 0 < B by omega))).seq
    ((Run.assign (x:=stageLimit) eN).seq hloop)
  refine ⟨τ,hall.mono ?_,ht.ready,by simpa only [hend] using ht.rank,
    by simpa only [hend] using ht.basis,ht.size,ht.generators,ht.matrices,ht.zero,ht.input,ht.output⟩
  simp [cost,Expr.size,ζ,stage,stageLimit]
  have hh:=Nat.mul_le_mul_right (n*n+1)
    (show 4+(Problem18IMPAlgebraRound20261002.budget F n m+4) ≤
      Problem18IMPAlgebraRound20261002.budget F n m+10 by omega)
  omega

/-- The actual closure controller's literal result agrees with the exact
functional generated-algebra recognizer, for every dimension and field. -/
theorem generation_run {B Sn n m : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hn : σ.vars sizeReg=n) (hm : σ.vars generatorCount=m) (hmB : m+1 < B)
    (S : Fin m→Matrix (Fin n) (Fin n) K)
    (hc : σ.vars basisCount=(basisTable S 0).length)
    (hv : basisTable S 0=chosenOf (val F canonical q.WS σ) (n*n) (σ.vars basisCount))
    (hg : ∀i:Fin m,slotMatrix F q.WS σ (σ.vars generatorBase+i.val*(n*n)) n=S i)
    (hz : val F canonical q.WS σ 0=0) :
    ∃τ,Run B program σ τ (cost F n m+6) ∧ Slots F canonical q.WS Sn B τ ∧
      τ.vars result=(if Problem18ExecutableAlgebra20261001.generationCheck S then 1 else 0) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hrank,hbasis,hsize,hcount,hgen,hzero,hin,hout⟩:=closure_run F h hn hm hmB S hc hv hg hz
  have hN:ξ.vars q.N=n*n:=by rw [hξ.dim,hsize]
  have hNB:n*n < B:=by
    have hi:=hξ.right_before; have hj:=hξ.output_before; have hk:=hξ.fit
    have hs:=hξ.slots.slots_word
    rw [hN] at hi; omega
  have hcB:ξ.vars basisCount < B:=lt_of_le_of_lt (by simpa only [hN] using hξ.basis_le) hNB
  have eh:(Cond.eq (.var basisCount) (.var q.N)).evalB B ξ=
      some (Problem18ExecutableAlgebra20261001.generationCheck S):=by
    rw [evalB_condEq (evalB_var hcB) (evalB_var (by rw [hN]; exact hNB))]
    rw [hrank,hN,←rankCheck_eq]
    simp only [rankCheck,pow_two,Bool.beq_eq_decide_eq]
  have hB:1 < B:=by have hh:=hξ.fit; have hs:=hξ.slots.slots_word; omega
  cases he:Problem18ExecutableAlgebra20261001.generationCheck S with
  | false =>
    have hf:=Run.ite_false (c:=.assign result (.lit 1)) (by simpa only [he] using eh)
      (Run.assign (x:=result) (evalB_lit (show 0 < B by omega)))
    refine ⟨ξ.setVar result 0,(hr.seq hf).mono ?_,Slots.setVar F canonical hξ.slots (by decide) (by decide) _,?_,hin,hout⟩
    · simp only [Cond.size,Expr.size]; omega
    · simp [he]
  | true =>
    have hf:=Run.ite_true (d:=.assign result (.lit 0)) (by simpa only [he] using eh)
      (Run.assign (x:=result) (evalB_lit hB))
    refine ⟨ξ.setVar result 1,(hr.seq hf).mono ?_,Slots.setVar F canonical hξ.slots (by decide) (by decide) _,?_,hin,hout⟩
    · simp only [Cond.size,Expr.size]; omega
    · simp [he]

end
end Mathproof.Problem18IMPAlgebraGeneration20261002
end

-- Module 850/1686: Mathproof.Meta.Problem18IMPAlgebraDenseGeneration20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPAlgebraDenseGeneration20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18IMPAlgebraSlotProduct20261002 Problem18IMPAlgebraProductCall20261002
open Problem18IMPAlgebraProductAppend20261002 Problem18IMPAlgebraCandidateStep20261002
open Problem18IMPAlgebraFlatStep20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- One literal program for arbitrary runtime matrix size and family length. -/
def program : Com := .seq Problem18IMPAlgebraInitialization20261002.program
  Problem18IMPAlgebraGeneration20261002.program

def budget (n m : ℕ) : ℕ := Problem18IMPAlgebraInitialization20261002.budget F n+
  (Problem18IMPAlgebraGeneration20261002.cost F n m+6)

/-- Dense generators are the entire semantic input. No initial basis, promised
closure procedure, or supplied execution trace appears in the hypotheses. -/
theorem dense_generation_run {B Sn n m : ℕ} {σ : Env} (h : Ready F B Sn σ)
    (hn : σ.vars sizeReg=n) (hm : σ.vars generatorCount=m) (hmB : m+1 < B)
    (S : Fin m→Matrix (Fin n) (Fin n) K)
    (hg : ∀i:Fin m,slotMatrix F q.WS σ (σ.vars generatorBase+i.val*(n*n)) n=S i) :
    ∃τ,Run B program σ τ (budget F n m) ∧ Slots F canonical q.WS Sn B τ ∧
      τ.vars Problem18IMPAlgebraGeneration20261002.result=
        (if Problem18ExecutableAlgebra20261001.generationCheck S then 1 else 0) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hi,hξ,hc,hbasis,hn',hm',hg',hz,hin,hout⟩:=
    Problem18IMPAlgebraInitialization20261002.initialize_run F h hn hm S hg
  obtain ⟨τ,hr,hτ,he,hin',hout'⟩:=Problem18IMPAlgebraGeneration20261002.generation_run
    F hξ hn' hm' hmB S hc hbasis hg' hz
  exact ⟨τ,hi.seq hr,hτ,he,hin'.trans hin,hout'.trans hout⟩

end
end Mathproof.Problem18IMPAlgebraDenseGeneration20261002
end

-- Module 851/1686: Mathproof.Meta.Problem18ConcreteSlotTransport20261002
section
/-!
# Transport lemmas for concrete field workspaces

The bounded solver repeatedly runs fixed programs in the canonical field
workspace and restores that workspace from a private array bank. These lemmas
isolate the two routine facts needed by that composition: a slot invariant may
be restricted to a prefix, and it may be transported across a state with the
same field-layout registers and field arrays.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ConcreteSlotTransport20261002

open Lax13Proofs.Imp
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeIMPSlots20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {F : FieldPresentation K} {r : FieldNames}

/-- A valid workspace remains valid when only a prefix is exposed. -/
theorem Slots.prefix {WS : String} {S T B : Nat} {σ : Env}
    (hS : Slots F r WS S B σ) (hTS : T ≤ S) : Slots F r WS T B σ := by
  refine ⟨hS.base, hS.ws_reg, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right F.e hTS) _) hS.fit
  · rcases hS.modulus_apart with h | h
    · exact Or.inl h
    · exact Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_right F.e hTS) _).trans h)
  · intro s hs
    exact hS.canon s (hs.trans_le hTS)
  · exact lt_of_le_of_lt hTS hS.slots_word

/-- The field-macro base predicate depends only on the four layout registers
and the two field arrays. -/
theorem Base.transport {B : Nat} {σ τ : Env} (h : Base F r B σ)
    (he : τ.vars r.e = σ.vars r.e) (hp : τ.vars r.p = σ.vars r.p)
    (hm : τ.vars r.modBase = σ.vars r.modBase) (hx : τ.vars r.exp = σ.vars r.exp)
    (hmem : τ.arrs r.mem = σ.arrs r.mem)
    (hscratch : τ.arrs r.scratch = σ.arrs r.scratch) : Base F r B τ := by
  refine ⟨h.names, ?_, ?_, h.arithmetic_word, h.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_, h.priv⟩
  · rw [he]; exact h.degree
  · rw [hp]; exact h.prime
  · rw [hmem]; exact h.memory_word
  · rw [hscratch]; exact h.scratch_word
  · rw [hscratch]; exact h.scratch_fit
  · rw [hm, hmem]; exact h.modulus_fit
  · intro i
    rw [hmem, hm]
    exact h.modulus_value i
  · rw [hx]; exact h.exp_word

/-- Restoring the field arrays and layout registers restores the complete slot
invariant, including all canonical decoded cells. -/
theorem Slots.transport {WS : String} {S B : Nat} {σ τ : Env}
    (h : Slots F r WS S B σ)
    (he : τ.vars r.e = σ.vars r.e) (hp : τ.vars r.p = σ.vars r.p)
    (hm : τ.vars r.modBase = σ.vars r.modBase) (hx : τ.vars r.exp = σ.vars r.exp)
    (hWS : τ.vars WS = σ.vars WS)
    (hmem : τ.arrs r.mem = σ.arrs r.mem)
    (hscratch : τ.arrs r.scratch = σ.arrs r.scratch) : Slots F r WS S B τ := by
  refine ⟨Base.transport h.base he hp hm hx hmem hscratch, h.ws_reg, ?_, ?_, ?_, h.slots_word⟩
  · rw [hWS, hmem]
    exact h.fit
  · rw [hWS, hm]
    exact h.modulus_apart
  · intro s hs
    unfold Canonical slice
    rw [hmem, hWS]
    exact h.canon s hs

/-- Variant used around an actual memory-copy run: scratch bounds come from a
pre-copy state while field memory and layout come from the saved reference
state. -/
theorem Slots.restoreMemoryFrom {WS : String} {S B : Nat} {ρ σ τ : Env}
    (href : Slots F r WS S B ρ) (hscratchBase : Base F r B σ)
    (he : τ.vars r.e = ρ.vars r.e) (hp : τ.vars r.p = ρ.vars r.p)
    (hm : τ.vars r.modBase = ρ.vars r.modBase) (hx : τ.vars r.exp = ρ.vars r.exp)
    (hWS : τ.vars WS = ρ.vars WS)
    (hmem : τ.arrs r.mem = ρ.arrs r.mem)
    (hscratch : τ.arrs r.scratch = σ.arrs r.scratch) : Slots F r WS S B τ := by
  have hbase : Base F r B τ := by
    refine ⟨href.base.names, ?_, ?_, href.base.arithmetic_word, href.base.inverse_word,
      ?_, ?_, ?_, ?_, ?_, ?_, href.base.priv⟩
    · rw [he]; exact href.base.degree
    · rw [hp]; exact href.base.prime
    · rw [hmem]; exact href.base.memory_word
    · rw [hscratch]; exact hscratchBase.scratch_word
    · rw [hscratch]; exact hscratchBase.scratch_fit
    · rw [hm, hmem]; exact href.base.modulus_fit
    · intro i
      rw [hmem, hm]
      exact href.base.modulus_value i
    · rw [hx]; exact href.base.exp_word
  refine ⟨hbase, href.ws_reg, ?_, ?_, ?_, href.slots_word⟩
  · rw [hWS, hmem]
    exact href.fit
  · rw [hWS, hm]
    exact href.modulus_apart
  · intro s hs
    unfold Canonical slice
    rw [hmem, hWS]
    exact href.canon s hs

end Mathproof.Problem18ConcreteSlotTransport20261002
end

-- Module 852/1686: Mathproof.Meta.Problem18P36LargeAlgebraController20261003
section
/-!
# P36 runtime-dimension algebra result controller

The dense algebra generator from P33 already reads both matrix size and family
length from registers.  This module appends the missing concrete result write and
connects its field-valued `generationCheck` to the coefficient-level `rankCheck`
used by the encoded large-source predicate.  The program contains no dimension,
family, field, or callback parameter.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace Mathproof.Problem18P36LargeAlgebraController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001
open Problem18IMPAlgebraDenseGeneration20261002
open Problem18IMPAlgebraFlatStep20261002 Problem18IMPAlgebraSlotProduct20261002
open Problem18IMPAlgebraProductAppend20261002
open Problem18CoordinateArithmetic20261002 Problem18CoordinateAlgebra20261002

/-- One fixed program: construct the generated algebra at runtime, then write its
literal Boolean result.  All dimensions remain register values. -/
noncomputable def program : Com :=
  .seq Problem18IMPAlgebraDenseGeneration20261002.program
    (.write (.var Problem18IMPAlgebraGeneration20261002.result))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

/-- Exact execution cost, inherited wholesale from P33 plus one scalar write. -/
noncomputable def cost (n m : Nat) : Nat :=
  Problem18IMPAlgebraDenseGeneration20261002.budget F n m + 2

/-- The coefficient algorithm and the field-valued P33 predicate are the same
Boolean on every canonical power-basis presentation. -/
theorem generationCheck_eq_rankCheck {n m : Nat}
    (S : Fin m → Mat F.e n n) :
    Problem18ExecutableAlgebra20261001.generationCheck
        (fun i => decodeMatrix F (S i)) =
      rankCheck F.p (modulusVector F) S := by
  apply Bool.eq_iff_iff.mpr
  exact (Problem18ExecutableAlgebra20261001.generationCheck_correct
    (fun i => decodeMatrix F (S i))).trans
      (rankCheck_correct F S).symm

/-- Concrete runtime-dimension run and result contract.  The matrices are loaded
in the existing canonical slot layout; no branch function, oracle, or supplied
execution trace occurs. -/
theorem program_run {B Sn n m : Nat} {sigma : Env}
    (hready : Problem18IMPAlgebraFlatStep20261002.Ready F B Sn sigma)
    (hn : sigma.vars Problem18IMPAlgebraProductCall20261002.sizeReg = n)
    (hm : sigma.vars Problem18IMPAlgebraCandidateStep20261002.generatorCount = m)
    (hmB : m + 1 < B)
    (S : Fin m → Mat F.e n n)
    (hloaded : ∀ i : Fin m,
      Problem18IMPAlgebraSlotProduct20261002.slotMatrix F Problem18IMPAlgebraProductAppend20261002.q.WS sigma
          (sigma.vars Problem18IMPAlgebraCandidateStep20261002.generatorBase + i.val * (n*n)) n =
        decodeMatrix F (S i)) :
    ∃ tau, Run B program sigma tau (cost F n m) ∧
      Slots F canonical Problem18IMPAlgebraProductAppend20261002.q.WS Sn B tau ∧
      tau.out = sigma.out ++ [if rankCheck F.p (modulusVector F) S then 1 else 0] ∧
      tau.inp = sigma.inp := by
  obtain ⟨rho, hr, hslots, hresult, hin, hout⟩ :=
    dense_generation_run F hready hn hm hmB
      (fun i => decodeMatrix F (S i)) hloaded
  have hresultB : rho.vars Problem18IMPAlgebraGeneration20261002.result < B := by
    rw [hresult]
    split <;> omega
  have hw := Run.write (σ := rho) (evalB_var hresultB)
  let tau : Env := {rho with
    out := rho.out ++ [rho.vars Problem18IMPAlgebraGeneration20261002.result]}
  refine ⟨tau, ?_, ?_, ?_, ?_⟩
  · simpa [program, cost, Expr.size] using hr.seq hw
  · apply Problem18ConcreteSlotTransport20261002.Slots.transport hslots <;> rfl
  · dsimp only [tau]
    rw [hout, hresult, generationCheck_eq_rankCheck F S]
  · simpa only [tau] using hin

end Mathproof.Problem18P36LargeAlgebraController20261003
end

-- Module 856/1686: Mathproof.Meta.Problem18ConcreteArrayCopy20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18ConcreteArrayCopy20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Problem18IMPFieldLayout20261001

def body (src dst idx : String) : Com :=
  .seq (.store dst (.var idx) (.get src (.var idx)))
    (.assign idx (.bin .add (.var idx) (.lit 1)))
def program (src dst idx count : String) : Com :=
  .seq (.assign idx (.lit 0)) (.while (.lt (.var idx) (.var count)) (body src dst idx))

/-- Concrete bank copy, including a linear native instruction bound. The untouched
suffix permits the same routine to reload caller data or a complete workspace. -/
theorem run (src dst idx count : String) (hne : src ≠ dst) (hnames : idx ≠ count)
    (B n : Nat) (σ : Env) (hn : n<B) (hcount : σ.vars count=n)
    (hsrc : n ≤ (σ.arrs src).length) (hdst : n ≤ (σ.arrs dst).length)
    (hword : ∀ k (hk:k<n),(σ.arrs src)[k]'(by omega)<B) :
    ∃τ,Run B (program src dst idx count) σ τ (12*n+6) ∧
      (∀k<n,(τ.arrs dst)[k]?=(σ.arrs src)[k]?) ∧
      (∀k,n ≤ k → (τ.arrs dst)[k]?=(σ.arrs dst)[k]?) ∧
      (∀a,a ≠ dst → τ.arrs a=σ.arrs a) ∧
      (∀x,x ≠ idx → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let I : Env→Prop:=fun ρ=>ρ.vars idx ≤ n ∧ ρ.vars count=n ∧
    ρ.arrs src=σ.arrs src ∧ (ρ.arrs dst).length=(σ.arrs dst).length ∧
    (∀k<ρ.vars idx,(ρ.arrs dst)[k]?=(σ.arrs src)[k]?) ∧
    (∀k,ρ.vars idx ≤ k → (ρ.arrs dst)[k]?=(σ.arrs dst)[k]?)
  let V : Env→Nat:=fun ρ=>n-ρ.vars idx
  have hdef : ∀ρ,I ρ → ∃v,(Cond.lt (.var idx) (.var count)).evalB B ρ=some v := by
    intro ρ h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.1];exact hn)
  have hstep : ∀ρ,I ρ → (Cond.lt (.var idx) (.var count)).evalB B ρ=some true →
      ∃τ,Run B (body src dst idx) ρ τ 8 ∧ I τ ∧ V τ<V ρ := by
    intro ρ h hc
    have htest:=evalB_condLt (evalB_var (by have:=h.1;omega : ρ.vars idx<B))
      (evalB_var (by rw [h.2.1];exact hn : ρ.vars count<B))
    rw [hc,h.2.1] at htest
    have hi:ρ.vars idx<n:=by simpa using htest.symm
    let v:Nat:=(σ.arrs src)[ρ.vars idx]'(by omega)
    have hv:v<B:=hword _ hi
    have hget:(ρ.arrs src)[ρ.vars idx]?=some v:=by
      rw [h.2.2.1];exact List.getElem?_eq_getElem (by omega)
    have hr1:=Run.store (a:=dst) (evalB_var (by omega : ρ.vars idx<B))
      (evalB_get (evalB_var (by omega : ρ.vars idx<B)) hget hv)
      (by rw [h.2.2.2.1];omega)
    let ρ1:=ρ.setArr dst (ρ.vars idx) v
    let τ:=ρ1.setVar idx (ρ.vars idx+1)
    have he:(Expr.bin .add (.var idx) (.lit 1)).evalB B ρ1=some (ρ.vars idx+1):=
      evalB_bin (evalB_var (by change ρ.vars idx<B;omega)) (evalB_lit (by omega)) (by change ρ.vars idx+1<B;omega)
    refine ⟨τ,?_,?_,?_⟩
    · simpa only [body,ρ1,τ,Expr.size,Nat.reduceAdd] using hr1.seq (Run.assign (x:=idx) he)
    · refine ⟨by dsimp [τ];simp;omega,?_,?_,?_,?_,?_⟩
      · simpa [τ,ρ1,hnames.symm] using h.2.1
      · simpa [τ,ρ1,hne] using h.2.2.1
      · simpa [τ,ρ1] using h.2.2.2.1
      · intro k hk
        have hk':k<ρ.vars idx+1:=by simpa [τ] using hk
        by_cases heq:ρ.vars idx=k
        · subst k
          simp only [τ,ρ1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [List.getElem?_set_self (by rw [h.2.2.2.1];omega)]
          exact (List.getElem?_eq_getElem (by omega)).symm
        · simpa [τ,ρ1,heq] using h.2.2.2.2.1 k (by omega)
      · intro k hk
        have hk':ρ.vars idx+1 ≤ k:=by simpa [τ] using hk
        have heq:ρ.vars idx ≠ k:=by omega
        simpa [τ,ρ1,heq] using h.2.2.2.2.2 k (by omega)
    · dsimp [V,τ];simp;omega
  have hI : I (σ.setVar idx 0) := by
    refine ⟨by simp,?_,rfl,rfl,by simp,fun _ _=>rfl⟩
    simpa [hnames.symm] using hcount
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V 8 hdef hstep hI
  have ht:=evalB_condLt (evalB_var (by have:=hτ.1;omega : τ.vars idx<B))
    (evalB_var (by rw [hτ.2.1];exact hn : τ.vars count<B))
  rw [hfalse,hτ.2.1] at ht
  have hi:τ.vars idx=n:=by
    have hh:¬τ.vars idx<n:=by simpa using ht.symm
    have hle:=hτ.1
    omega
  have hrun:Run B (program src dst idx count) σ τ (12*n+6) := by
    have hh:=(Run.assign (σ:=σ) (x:=idx) (evalB_lit (by omega : 0<B))).seq hr
    convert hh using 1 <;> simp only [program,V,vars_setVar,if_pos rfl,ite_true,Nat.sub_zero,Cond.size,Expr.size] <;> omega
  refine ⟨τ,hrun,?_,?_,?_,?_,?_,?_⟩
  · intro k hk;exact hτ.2.2.2.2.1 k (by omega)
  · intro k hk;exact hτ.2.2.2.2.2 k (by omega)
  · intro a ha;apply (run_frame hrun).2.1 a;simp [program,body,arrayWrites,ha]
  · intro x hx;apply (run_frame hrun).1 x;simp [program,body,scalarWrites,hx]
  · exact (run_frame hrun).2.2.2.1 (by simp [program,body,noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [program,body,Com.NoWrite])

end Mathproof.Problem18ConcreteArrayCopy20261002
end

-- Module 857/1686: Mathproof.Meta.Problem18CFirstGenerated20261002
/- Generated from the restricted C pilot. No algorithm-correctness claim.
Normalized UTF-8 source SHA256: 8a327e625f24d594894266851a2a44c6c0b14282836396c6866491ddc86f61e0
C agreement requires disjoint arrays, in-bounds accesses, no uint64 overflow.
The translator is unverified; final proofs target these actual IMP terms. -/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CFirstGenerated20261002
open Lax13Proofs.Imp
set_option autoImplicit false

def block_copy : Com :=
  (.seq (.assign "idx" (.lit 0))
    (.while (.lt (.var "idx") (.var "count"))
    (.seq (.store "dst" (.bin .add (.var "dest") (.var "idx")) (.get "src" (.bin .add (.var "source") (.var "idx"))))
    (.assign "idx" (.bin .add (.var "idx") (.lit 1))))))

def transpose : Com :=
  (.seq (.assign "i" (.lit 0))
    (.while (.lt (.var "i") (.var "rows"))
    (.seq (.assign "j" (.lit 0))
    (.seq (.while (.lt (.var "j") (.var "cols"))
    (.seq (.store "dst" (.bin .add (.bin .mul (.var "j") (.var "rows")) (.var "i")) (.get "src" (.bin .add (.bin .mul (.var "i") (.var "cols")) (.var "j"))))
    (.assign "j" (.bin .add (.var "j") (.lit 1)))))
    (.assign "i" (.bin .add (.var "i") (.lit 1)))))))

def gather : Com :=
  (.seq (.assign "at" (.lit 0))
    (.seq (.assign "i" (.lit 0))
    (.while (.lt (.var "i") (.var "a"))
    (.seq (.assign "j" (.lit 0))
    (.seq (.while (.lt (.var "j") (.var "b"))
    (.seq (.assign "k" (.lit 0))
    (.seq (.while (.lt (.var "k") (.var "c"))
    (.seq (.assign "e" (.lit 0))
    (.seq (.while (.lt (.var "e") (.var "degree"))
    (.seq (.store "dst" (.var "at") (.get "src" (.bin .add (.bin .mul (.bin .add (.bin .add (.bin .mul (.var "i") (.var "stride_a")) (.bin .mul (.var "j") (.var "stride_b"))) (.bin .mul (.var "k") (.var "stride_c"))) (.var "degree")) (.var "e"))))
    (.seq (.assign "at" (.bin .add (.var "at") (.lit 1)))
    (.assign "e" (.bin .add (.var "e") (.lit 1))))))
    (.assign "k" (.bin .add (.var "k") (.lit 1))))))
    (.assign "j" (.bin .add (.var "j") (.lit 1))))))
    (.assign "i" (.bin .add (.var "i") (.lit 1))))))))

end Mathproof.Problem18CFirstGenerated20261002
end

-- Module 858/1686: Mathproof.Meta.Problem18RecursiveBlockCopy20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The C block-copy loop with arbitrary runtime offsets. This copies only the
selected digits; every other destination cell and every other array is framed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18RecursiveBlockCopy20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Problem18IMPFieldLayout20261001

def body (src dst idx source dest : String) : Com :=
  .seq (.store dst (.bin .add (.var dest) (.var idx))
    (.get src (.bin .add (.var source) (.var idx))))
    (.assign idx (.bin .add (.var idx) (.lit 1)))
def program (src dst idx count source dest : String) : Com :=
  .seq (.assign idx (.lit 0))
    (.while (.lt (.var idx) (.var count)) (body src dst idx source dest))

theorem c_code : program "src" "dst" "idx" "count" "source" "dest" =
    Problem18CFirstGenerated20261002.block_copy := rfl

theorem run (src dst idx count source dest : String) (hne : src ≠ dst)
    (hic : idx ≠ count) (his : idx ≠ source) (hid : idx ≠ dest)
    (B n s d : Nat) (σ : Env) (hn : n < B) (hs : s+n < B) (hd : d+n < B)
    (hc : σ.vars count=n) (hsource : σ.vars source=s) (hdest : σ.vars dest=d)
    (hsrc : s+n ≤ (σ.arrs src).length) (hdst : d+n ≤ (σ.arrs dst).length)
    (hword : ∀ k, k < n → (σ.arrs src).getD (s+k) 0 < B) :
    ∃ τ, Run B (program src dst idx count source dest) σ τ (16*n+6) ∧
      (∀ k, k < n → (τ.arrs dst).getD (d+k) 0 = (σ.arrs src).getD (s+k) 0) ∧
      (∀ k, k < d ∨ d+n ≤ k → (τ.arrs dst).getD k 0 = (σ.arrs dst).getD k 0) ∧
      (∀ a, a ≠ dst → τ.arrs a = σ.arrs a) ∧
      (∀ x, x ≠ idx → τ.vars x = σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let I : Env → Prop := fun ρ => ρ.vars idx ≤ n ∧ ρ.vars count=n ∧
    ρ.vars source=s ∧ ρ.vars dest=d ∧ ρ.arrs src=σ.arrs src ∧
    (ρ.arrs dst).length=(σ.arrs dst).length ∧
    (∀ k, k < ρ.vars idx → (ρ.arrs dst).getD (d+k) 0=(σ.arrs src).getD (s+k) 0) ∧
    (∀ k, k < d ∨ d+ρ.vars idx ≤ k → (ρ.arrs dst).getD k 0=(σ.arrs dst).getD k 0)
  let V : Env → Nat := fun ρ => n-ρ.vars idx
  have hdef : ∀ ρ, I ρ → ∃ v, (Cond.lt (.var idx) (.var count)).evalB B ρ=some v := by
    intro ρ h
    exact evalB_condLt_vars (by have := h.1; omega) (by rw [h.2.1]; exact hn)
  have hstep : ∀ ρ, I ρ → (Cond.lt (.var idx) (.var count)).evalB B ρ=some true →
      ∃ τ, Run B (body src dst idx source dest) ρ τ 12 ∧ I τ ∧ V τ < V ρ := by
    intro ρ h ht
    obtain ⟨hi,hc,hsr,hdr,ha,hl,hpre,hout⟩ := h
    have htest := evalB_condLt (evalB_var (by omega : ρ.vars idx < B))
      (evalB_var (by omega : ρ.vars count < B))
    rw [ht,hc] at htest
    have hlt : ρ.vars idx < n := by simpa using htest.symm
    let v := (σ.arrs src).getD (s+ρ.vars idx) 0
    have hv : v < B := hword _ hlt
    have hget : (ρ.arrs src)[s+ρ.vars idx]?=some v := by
      rw [ha]
      simp only [v, List.getD, List.getElem?_eq_getElem (by omega : s+ρ.vars idx < (σ.arrs src).length), Option.getD_some]
    have heS : (Expr.bin .add (.var source) (.var idx)).evalB B ρ=some (s+ρ.vars idx) := by
      simpa only [hsr, Bop.apply] using evalB_bin (evalB_var (by omega : ρ.vars source < B))
        (evalB_var (by omega : ρ.vars idx < B)) (by change ρ.vars source+ρ.vars idx < B; omega)
    have heD : (Expr.bin .add (.var dest) (.var idx)).evalB B ρ=some (d+ρ.vars idx) := by
      simpa only [hdr, Bop.apply] using evalB_bin (evalB_var (by omega : ρ.vars dest < B))
        (evalB_var (by omega : ρ.vars idx < B)) (by change ρ.vars dest+ρ.vars idx < B; omega)
    let ρ1 := ρ.setArr dst (d+ρ.vars idx) v
    let τ := ρ1.setVar idx (ρ.vars idx+1)
    have hr1 := Run.store (a:=dst) heD (evalB_get heS hget hv) (by omega)
    have he : (Expr.bin .add (.var idx) (.lit 1)).evalB B ρ1=some (ρ.vars idx+1) :=
      evalB_bin (evalB_var (by change ρ.vars idx < B; omega)) (evalB_lit (by omega))
        (by change ρ.vars idx+1 < B; omega)
    refine ⟨τ, ?_, ?_, ?_⟩
    · simpa only [body, ρ1, τ, Expr.size, Nat.reduceAdd] using hr1.seq (Run.assign (x:=idx) he)
    · refine ⟨by simp [τ]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [τ, ρ1, hic.symm] using hc
      · simpa [τ, ρ1, his.symm] using hsr
      · simpa [τ, ρ1, hid.symm] using hdr
      · simpa [τ, ρ1, hne] using ha
      · simpa [τ, ρ1] using hl
      · intro k hk
        have hk' : k < ρ.vars idx+1 := by simpa [τ] using hk
        by_cases heq : ρ.vars idx=k
        · subst k
          simp only [τ, ρ1, arrs_setVar, arrs_setArr, if_pos rfl]
          simp [List.getD, List.getElem?_set_self (by omega : d+ρ.vars idx < (ρ.arrs dst).length), v]
        · have hneq : d+ρ.vars idx ≠ d+k := by omega
          simpa [τ, ρ1, List.getD, hneq, heq] using hpre k (by omega)
      · intro k hk
        have hk' : k < d ∨ d+(ρ.vars idx+1) ≤ k := by simpa [τ] using hk
        have hneq : d+ρ.vars idx ≠ k := by omega
        simpa [τ, ρ1, List.getD, hneq] using hout k (by omega)
    · simp [V, τ]; omega
  have hI : I (σ.setVar idx 0) := by
    refine ⟨by simp, ?_, ?_, ?_, rfl, rfl, by simp, fun _ _ => rfl⟩
    · simpa [hic.symm] using hc
    · simpa [his.symm] using hsource
    · simpa [hid.symm] using hdest
  obtain ⟨τ,hr,hτ,hfalse⟩ := Run.while_count I V 12 hdef hstep hI
  have ht := evalB_condLt (evalB_var (by have := hτ.1; omega : τ.vars idx < B))
    (evalB_var (by rw [hτ.2.1]; exact hn : τ.vars count < B))
  rw [hfalse,hτ.2.1] at ht
  have hi : τ.vars idx=n := by
    have hh : ¬τ.vars idx<n := by simpa using ht.symm
    have := hτ.1
    omega
  have hrun : Run B (program src dst idx count source dest) σ τ (16*n+6) := by
    have hh := (Run.assign (σ:=σ) (x:=idx) (evalB_lit (by omega : 0 < B))).seq hr
    convert hh using 1 <;> simp only [program,V,vars_setVar,if_pos rfl,ite_true,Nat.sub_zero,Cond.size,Expr.size] <;> omega
  refine ⟨τ,hrun,?_,?_,?_,?_,?_,?_⟩
  · intro k hk; exact hτ.2.2.2.2.2.2.1 k (by omega)
  · intro k hk; exact hτ.2.2.2.2.2.2.2 k (by omega)
  · intro a ha; apply (run_frame hrun).2.1 a; simp [program,body,arrayWrites,ha]
  · intro x hx; apply (run_frame hrun).1 x; simp [program,body,scalarWrites,hx]
  · exact (run_frame hrun).2.2.2.1 (by simp [program,body,noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [program,body,Com.NoWrite])
end Mathproof.Problem18RecursiveBlockCopy20261002
end

-- Module 870/1686: Mathproof.Meta.Problem18ConcreteSolverLayout20261002
section
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18ConcreteSolverLayout20261002
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

/-- All addresses are static for a fixed format, independent of field elements.
The reserve parameter permits subsequent Gaussian workspace below the source rows. -/
def certificateRows (n d count : Nat) := count*lenM n (eliminantShift n d)+eliminantDegree n d
def source (n d count reserve : Nat) :=
  max reserve (rowStart (lenL n d (eliminantShift n d)+certificateRows n d count)
    (certificateRows n d count))
def query (n d count reserve : Nat) :=
  source n d count reserve+certificateRows n d count*lenL n d (eliminantShift n d)
def coefficients (n d count reserve : Nat) := query n d count reserve+lenL n d (eliminantShift n d)
def residueBase (n d count reserve : Nat) := coefficients n d count reserve+certificateRows n d count+5
def rowLength (n d : Nat) := (boundedExponents n (frobeniusDegree n d)).length
def temp1 (n d count reserve : Nat) := residueBase n d count reserve+6*eliminantDegree n d
def temp2 (n d count reserve : Nat) := temp1 n d count reserve+1
def system (n d count reserve : Nat) := temp2 n d count reserve+1
def output (n d count reserve i : Nat) := system n d count reserve+(count+i)*rowLength n d
def original (n d count reserve : Nat) := system n d count reserve+(count+n)*rowLength n d
def slots (n d count reserve : Nat) := original n d count reserve+count*lenD n d+1

theorem certificate_order (n d count reserve : Nat) :
    rowStart (lenL n d (eliminantShift n d)+certificateRows n d count)
      (certificateRows n d count) ≤ source n d count reserve ∧
    source n d count reserve+certificateRows n d count*lenL n d (eliminantShift n d)
      ≤ query n d count reserve ∧
    query n d count reserve+lenL n d (eliminantShift n d) ≤ coefficients n d count reserve ∧
    coefficients n d count reserve+certificateRows n d count ≤ original n d count reserve ∧
    original n d count reserve+count*lenD n d ≤ slots n d count reserve := by
  refine ⟨le_max_right _ _,le_rfl,le_rfl,?_,?_⟩
  · unfold original system temp2 temp1 residueBase; omega
  · unfold slots; omega

theorem frobenius_order (n d count reserve i : Nat) (hi : i < n) :
    coefficients n d count reserve+count*lenM n (eliminantShift n d)+eliminantDegree n d
      ≤ residueBase n d count reserve ∧
    5 ≤ residueBase n d count reserve ∧
    residueBase n d count reserve+6*eliminantDegree n d ≤ output n d count reserve i ∧
    1 ≤ temp1 n d count reserve ∧
    temp1 n d count reserve < temp2 n d count reserve ∧
    temp2 n d count reserve < output n d count reserve i ∧
    output n d count reserve i+rowLength n d ≤ original n d count reserve := by
  have hm := Nat.mul_le_mul_right (rowLength n d) (show count+i+1 ≤ count+n by omega)
  simp only [coefficients, residueBase, certificateRows, temp1, temp2, output, original, system] at *
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · nlinarith

end Mathproof.Problem18ConcreteSolverLayout20261002
end

-- Module 871/1686: Mathproof.Meta.Problem18ConcreteSolverControl20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18ConcreteSolverControl20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning

/-- A bounded native execution preserves a previously bounded register. -/
theorem bigStep_var_lt {B k : Nat} {c : Com} {σ τ : Env} (h : BigStepB B c σ τ k)
    (x : String) : σ.InpBounded B → σ.vars x < B → τ.vars x < B := by
  induction h with
  | skip => exact fun _ hx => hx
  | @assign σ y e v he =>
    intro _ hx
    have hv := Expr.lt_of_evalB he
    by_cases hxy : x = y
    · simpa [hxy] using hv
    · simpa [hxy] using hx
  | store _ _ _ => exact fun _ hx => hx
  | seq h1 _ ih1 ih2 =>
    intro hi hx
    exact ih2 (h1.inpBounded hi) (ih1 hi hx)
  | ite_true _ _ ih => exact ih
  | ite_false _ _ ih => exact ih
  | while_true _ h1 _ ih1 ih2 =>
    intro hi hx
    exact ih2 (h1.inpBounded hi) (ih1 hi hx)
  | while_false _ => exact fun _ hx => hx
  | @read σ y v rest hh =>
    intro hi hx
    have hv : v < B := hi v (by rw [hh]; simp)
    by_cases hxy : x = y
    · simpa [hxy] using hv
    · simpa [hxy] using hx
  | write _ => exact fun _ hx => hx

theorem run_var_lt {B k : Nat} {c : Com} {σ τ : Env} (h : Run B c σ τ k)
    (x : String) (hi : σ.InpBounded B) (hx : σ.vars x < B) : τ.vars x < B := by
  obtain ⟨_,_,hr⟩ := h
  exact bigStep_var_lt hr x hi hx

/-- Zero means all coordinate certificates seen so far succeeded. -/
def accumulate (flag result : String) : Com :=
  .ite (.eq (.var result) (.lit 0)) .skip (.assign flag (.lit 1))

theorem accumulate_run (flag result : String) {B : Nat} {σ : Env}
    (hB : 1 < B) (hr : σ.vars result < B) :
    ∃ τ, Run B (accumulate flag result) σ τ 6 ∧
      (τ.vars flag = 0 ↔ σ.vars flag = 0 ∧ σ.vars result = 0) ∧
      (∀ x, x ≠ flag → τ.vars x = σ.vars x) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := evalB_condEq (evalB_var hr) (evalB_lit (σ:=σ) (show 0 < B by omega))
  by_cases hz : σ.vars result = 0
  · have hc : (Cond.eq (.var result) (.lit 0)).evalB B σ = some true := by
      simpa [hz] using he
    refine ⟨σ,?_,by simp [hz],fun _ _ => rfl,rfl,rfl,rfl⟩
    exact (Run.ite_true (d:=.assign flag (.lit 1)) hc Run.skip).mono (by simp [Cond.size,Expr.size])
  · have hc : (Cond.eq (.var result) (.lit 0)).evalB B σ = some false := by
      simpa [hz] using he
    refine ⟨σ.setVar flag 1,?_,by simp [hz],?_,rfl,rfl,rfl⟩
    · exact Run.ite_false (c:=.skip) hc (Run.assign (evalB_lit hB))
    · intro x hx
      simp [hx]

end Mathproof.Problem18ConcreteSolverControl20261002
end

-- Module 872/1686: Mathproof.Meta.Problem18ConcreteSolverCoordinates20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverCoordinates20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ArrayElimination20260929 Problem18EffectiveEliminationBackend20261001
open Problem18MacaulayAlgorithm20260930 Problem18FiniteParameterDecision20261001
open Problem18FiniteLocusRecognition20260930 Problem18DenseMonomialEnumeration20260930
open Problem18ClaudeIMPFrobenius20261001
open Problem18ConcreteSolverFrobenius20261002 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverControl20261002
noncomputable section

structure Names where
  q : RNames
  mn : MNames
  an : ANames
  fn : FNames
  qr : String
  flag : String

def Names.Stable (a : Names) (x : String) : Prop :=
  x ∉ regNames canonical ∧ x ∉ certMoving a.q a.an ∧ x ≠ a.mn.t ∧
  x ≠ a.q.j ∧ x ≠ a.q.N ∧ x ∉ a.fn.list

def Names.parameters (a : Names) : List String :=
  [a.mn.R,a.mn.inB,a.mn.oB,a.an.c,a.an.m,a.an.sB,a.an.xB,a.an.oB,a.qr]

structure Names.Valid (a : Names) : Prop where
  q : a.q.Valid canonical
  mn : a.mn.Valid canonical a.q
  an : a.an.Valid canonical a.q
  ant : ∀ x ∈ a.an.list, x ≠ a.mn.t
  fn : a.fn.Valid canonical a.q
  qr : a.Stable a.qr
  z : a.an.z ∉ regNames canonical ∧ a.an.z ≠ a.q.j ∧
    a.an.z ≠ a.q.N ∧ a.an.z ∉ a.fn.list
  params : ∀ x ∈ a.parameters, a.Stable x ∧ x ≠ a.flag
  flag : a.Stable a.flag
  flagWS : a.flag ≠ a.q.WS
  flagZ : a.flag ≠ a.an.z

/-- The layout is fixed by the format, never by field coefficients. -/
def region (n d count reserve i : Nat) : Region where
  cv := residueBase n d count reserve
  xv := residueBase n d count reserve + eliminantDegree n d
  av := residueBase n d count reserve + 2*eliminantDegree n d
  s0 := residueBase n d count reserve + 3*eliminantDegree n d
  x1 := residueBase n d count reserve + 4*eliminantDegree n d
  x2 := residueBase n d count reserve + 5*eliminantDegree n d
  out := output n d count reserve i
  t1 := temp1 n d count reserve
  t2 := temp2 n d count reserve

theorem region_order (n d count reserve i : Nat) (hi : i < n) :
    (region n d count reserve i).Order (eliminantDegree n d)
      (coefficients n d count reserve + count*lenM n (eliminantShift n d))
      (rowLength n d) (original n d count reserve) := by
  have h := frobenius_order n d count reserve i hi
  dsimp only [Region.Order, region]
  refine ⟨h.1,h.2.1,le_rfl,?_,?_,?_,?_,?_,h.2.2.2.1,h.2.2.2.2.1,
    h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩ <;> omega

def bindings (a : Names) (n d count reserve Q : Nat) : List (String × Nat) :=
  [(a.mn.R,count),(a.mn.inB,original n d count reserve),
   (a.mn.oB,source n d count reserve),(a.an.c,lenL n d (eliminantShift n d)),
   (a.an.m,certificateRows n d count),(a.an.sB,source n d count reserve),
   (a.an.xB,query n d count reserve),(a.an.oB,coefficients n d count reserve),(a.qr,Q)]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Physical memory and scalar registers required by each coordinate call. -/
structure Loaded (a : Names) (n d reserve Q B : Nat)
    (vs : List (DenseInput n d K)) (σ : Env) : Prop where
  slots : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ
  zero : val F canonical a.q.WS σ 0 = 0
  params : ∀ p ∈ bindings a n d vs.length reserve Q, σ.vars p.1 = p.2
  input : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
    val F canonical a.q.WS σ (original n d vs.length reserve+u*lenD n d+k) = read vs[u] ⟨k,hk⟩
  count_word : vs.length < B
  monomial_word : lenM n (eliminantShift n d) < B
  degree_word : lenD n d < B
  cardinal_word : Q < B
  flag_word : σ.vars a.an.z < B
  tape_word : σ.InpBounded B

def step (a : Names) (n d count reserve : Nat) (i : Fin n) : Com :=
  .seq (Problem18ConcreteSolverFrobenius20261002.program a.q a.mn a.an a.fn a.qr
    (region n d count reserve i.val) n d count (coefficients n d count reserve) i)
    (accumulate a.flag a.an.z)

def stepCost (a : Names) (n d count reserve Q i : Nat) : Nat :=
  Problem18ConcreteSolverCertificate20261001.cost F a.q a.mn a.an n d
    (eliminantShift n d) (eliminantDegree n d) count +
  frobCost F a.q (region n d count reserve i) n d
    (coefficients n d count reserve+count*lenM n (eliminantShift n d)) Q + 6

theorem bindings_parameter (a : Names) (n d count reserve Q : Nat)
    (p : String × Nat) (hp : p ∈ bindings a n d count reserve Q) :
    p.1 ∈ a.parameters := by
  simp only [bindings,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Names.parameters]

theorem Loaded.setFlag {a : Names} (ha : a.Valid) {n d reserve Q B : Nat}
    {vs : List (DenseInput n d K)} {σ : Env} (h : Loaded F a n d reserve Q B vs σ) (v : Nat) :
    Loaded F a n d reserve Q B vs (σ.setVar a.flag v) := by
  refine ⟨h.slots.setVar _ _ ha.flag.1 ha.flagWS v,?_,?_,?_,h.count_word,
    h.monomial_word,h.degree_word,h.cardinal_word,?_,h.tape_word⟩
  · rw [val_setVar F canonical ha.flagWS]; exact h.zero
  · intro p hp
    have hn := (ha.params p.1 (bindings_parameter a n d vs.length reserve Q p hp)).2
    simpa only [vars_setVar,if_neg hn] using h.params p hp
  · intro u hu k hk
    rw [val_setVar F canonical ha.flagWS]
    exact h.input u hu k hk
  · simpa only [vars_setVar,if_neg (Ne.symm ha.flagZ)] using h.flag_word

theorem accumulate_loaded {a : Names} (ha : a.Valid) {n d reserve Q B : Nat}
    {vs : List (DenseInput n d K)} {σ : Env} (h : Loaded F a n d reserve Q B vs σ)
    (hB : 1 < B) :
    ∃ τ, Run B (accumulate a.flag a.an.z) σ τ 6 ∧ Loaded F a n d reserve Q B vs τ ∧
      (τ.vars a.flag=0 ↔ σ.vars a.flag=0 ∧ σ.vars a.an.z=0) ∧
      (∀ s, val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      (∀ x, x ≠ a.flag → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have he := evalB_condEq (evalB_var h.flag_word) (evalB_lit (σ:=σ) (show 0 < B by omega))
  by_cases hz : σ.vars a.an.z=0
  · have hc : (Cond.eq (.var a.an.z) (.lit 0)).evalB B σ=some true := by simpa [hz] using he
    refine ⟨σ,?_,h,by simp [hz],fun _=>rfl,fun _ _=>rfl,rfl,rfl⟩
    exact (Run.ite_true (d:=.assign a.flag (.lit 1)) hc Run.skip).mono (by simp [Cond.size,Expr.size])
  · have hc : (Cond.eq (.var a.an.z) (.lit 0)).evalB B σ=some false := by simpa [hz] using he
    refine ⟨σ.setVar a.flag 1,?_,h.setFlag F ha 1,by simp [hz],?_,?_,rfl,rfl⟩
    · exact Run.ite_false (c:=.skip) hc (Run.assign (evalB_lit hB))
    · intro s; exact val_setVar F canonical ha.flagWS σ 1 s
    · intro x hx; simp [hx]

/-- The concrete coordinate call restores all physical preconditions for the
next call and accumulates its actual certificate flag. -/
theorem step_run_loaded (a : Names) (ha : a.Valid) (n d reserve Q B : Nat)
    (vs : List (DenseInput n d K)) (i : Fin n) (σ : Env)
    (h : Loaded F a n d reserve Q B vs σ) :
    ∃ τ, Run B (step a n d vs.length reserve i) σ τ
        (stepCost F a n d vs.length reserve Q i.val) ∧
      Loaded F a n d reserve Q B vs τ ∧
      (τ.vars a.flag=0 ↔ σ.vars a.flag=0 ∧ (eliminantCertificate d vs i).member=true) ∧
      (∀ j : Fin (rowLength n d), val F canonical a.q.WS τ
        (output n d vs.length reserve i.val+j.val)=read (coordinateStep Q d vs i).2.1 j) ∧
      (∀ s < slots n d vs.length reserve,
        (s=0 ∨ output n d vs.length reserve i.val+rowLength n d ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      (∀ x, a.Stable x → x ≠ a.flag → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have ho := certificate_order n d vs.length reserve
  have hf := (frobenius_order n d vs.length reserve i.val i.isLt).2.2.2.2.2.2
  have hfit := ho.2.2.2.2
  have hSB := h.slots.slots_word
  have hSn : 0 < slots n d vs.length reserve := by unfold slots; omega
  have hB : 1 < B := by
    have hx := (frobenius_order n d vs.length reserve i.val i.isLt).2.2.2.1
    have hy := (frobenius_order n d vs.length reserve i.val i.isLt).2.2.2.2.1
    have hz := (frobenius_order n d vs.length reserve i.val i.isLt).2.2.2.2.2.1
    omega
  obtain ⟨σ1,hr1,hS1,hflag1,hrow1,hframe1,hreg1,hi1,ho1⟩ :=
    Problem18ConcreteSolverFrobenius20261002.step_run F a.q ha.q a.mn ha.mn a.an ha.an ha.ant
      n d vs i h.slots h.zero
      (h.params (a.mn.R,vs.length) (by simp [bindings]))
      (h.params (a.mn.inB,original n d vs.length reserve) (by simp [bindings]))
      (h.params (a.mn.oB,source n d vs.length reserve) (by simp [bindings]))
      (h.params (a.an.c,lenL n d (eliminantShift n d)) (by simp [bindings]))
      (h.params (a.an.m,certificateRows n d vs.length) (by simp [bindings]))
      (h.params (a.an.sB,source n d vs.length reserve) (by simp [bindings]))
      (h.params (a.an.xB,query n d vs.length reserve) (by simp [bindings]))
      (h.params (a.an.oB,coefficients n d vs.length reserve) (by simp [bindings]))
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 hfit h.count_word h.monomial_word h.degree_word h.input
      a.fn ha.fn a.qr ⟨ha.qr.1,ha.qr.2.2.2.1,ha.qr.2.2.2.2.1,ha.qr.2.2.2.2.2⟩
      ha.qr.2.1 ha.qr.2.2.1 ha.z (region n d vs.length reserve i.val) Q
      (h.params (a.qr,Q) (by simp [bindings])) h.cardinal_word (region_order n d vs.length reserve i.val i.isLt)
  have hreg (x : String) (hx : a.Stable x) : σ1.vars x=σ.vars x :=
    hreg1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
  have hL1 : Loaded F a n d reserve Q B vs σ1 := by
    refine ⟨hS1,?_,?_,?_,h.count_word,h.monomial_word,h.degree_word,h.cardinal_word,
      run_var_lt hr1 a.an.z h.tape_word h.flag_word,?_⟩
    · exact (hframe1 0 (by omega) (Or.inl rfl)).trans h.zero
    · intro p hp
      exact (hreg p.1 (ha.params p.1 (bindings_parameter a n d vs.length reserve Q p hp)).1).trans (h.params p hp)
    · intro u hu k hk
      have hmul := Nat.mul_le_mul_right (lenD n d) (Nat.succ_le_of_lt hu)
      rw [Nat.succ_mul] at hmul
      rw [hframe1 _ (by omega) (Or.inr (by change output n d vs.length reserve i.val+rowLength n d ≤ _; omega))]
      exact h.input u hu k hk
    · simpa only [Env.InpBounded,hi1] using h.tape_word
  obtain ⟨τ,hr2,hL2,hflag2,hval2,hreg2,hi2,ho2⟩ := accumulate_loaded F ha hL1 hB
  refine ⟨τ,hr1.seq hr2,hL2,?_,?_,?_,?_,hi2.trans hi1,ho2.trans ho1⟩
  · rw [hflag2,hreg a.flag ha.flag,hflag1]
  · intro j; rw [hval2]; exact hrow1 j
  · intro s hs hf; rw [hval2]; exact hframe1 s hs hf
  · intro x hx hxf; exact (hreg2 x hxf).trans (hreg x hx)

end
end Mathproof.Problem18ConcreteSolverCoordinates20261002
end

