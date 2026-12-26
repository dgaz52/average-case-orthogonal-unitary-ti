/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import Mathlib

@[expose] public section
set_option linter.all false

-- Module 9/1686: Mathproof.Meta.Problem18Recovery20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Rank-free recovery for Problem 1.8

Equal kernels of two flattenings give a canonical linear equivalence of their
images. Equality of pulled-back forms makes this equivalence form preserving.
No full-row-rank hypothesis is used.
-/

namespace Problem18Recovery20260929

variable {K M V : Type*} [Field K]
  [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V]

/-- A common kernel determines the only possible map between two flattening
images. This statement does not require either flattening to be surjective. -/
theorem exists_range_equiv_of_ker_eq
    (C D : M →ₗ[K] V) (hker : LinearMap.ker C = LinearMap.ker D) :
    ∃ e : LinearMap.range C ≃ₗ[K] LinearMap.range D,
      ∀ x : M, e ⟨C x, LinearMap.mem_range_self C x⟩ =
        ⟨D x, LinearMap.mem_range_self D x⟩ := by
  let e : LinearMap.range C ≃ₗ[K] LinearMap.range D :=
    (C.quotKerEquivRange.symm.trans
      (Submodule.quotEquivOfEq (LinearMap.ker C) (LinearMap.ker D) hker)).trans
      D.quotKerEquivRange
  refine ⟨e, ?_⟩
  intro x
  apply Subtype.ext
  simp [e, LinearMap.quotKerEquivRange_symm_apply_image,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]

end Problem18Recovery20260929
end

-- Module 10/1686: Mathproof.Meta.Problem18GeneralPairingRecovery20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Pairing-generic recovery for Problem 1.8

These results use only the values of a pairing, not bilinearity. They therefore
apply to symmetric, alternating, and Hermitian pairings with the same proof.
-/

namespace Problem18GeneralPairingRecovery20260929

variable {K M V S : Type*} [Field K]
  [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V]

theorem exists_range_equiv_preserving_pairing
    (C D : M →ₗ[K] V) (P : V → V → S)
    (hker : LinearMap.ker C = LinearMap.ker D)
    (hpair : ∀ x y : M, P (C x) (C y) = P (D x) (D y)) :
    ∃ e : LinearMap.range C ≃ₗ[K] LinearMap.range D,
      (∀ x : M, e ⟨C x, LinearMap.mem_range_self C x⟩ =
        ⟨D x, LinearMap.mem_range_self D x⟩) ∧
      (∀ u v : LinearMap.range C,
        P u.1 v.1 = P (e u).1 (e v).1) := by
  obtain ⟨e, he⟩ :=
    Problem18Recovery20260929.exists_range_equiv_of_ker_eq C D hker
  refine ⟨e, he, ?_⟩
  intro u v
  rcases u with ⟨_, ⟨x, rfl⟩⟩
  rcases v with ⟨_, ⟨y, rfl⟩⟩
  simpa only [he] using hpair x y

section Complements

variable [AddCommGroup S]

end Complements

end Problem18GeneralPairingRecovery20260929
end

-- Module 11/1686: Mathproof.Meta.Problem18HermitianWitt20260929
-- Third-party (see NOTICE B12): Contains portions (the orthogonal-basis induction, hermitian_exists_anisotropic and following lemmas) adapted from CFSG (https://github.com/Qiuzhen-CFSG/CFSG, BenderSuzuki), Copyright (c) the Qiuzhen-CFSG/CFSG contributors, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Finite-field Hermitian Witt extension for Problem 1.8

This file builds the missing arbitrary-subspace extension theorem for a
quadratic finite-field involution. The first lemmas construct isotropic
partners without excluding characteristic two.
-/

namespace Problem18HermitianWitt20260929

open Module LinearMap

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]
  [AddCommGroup V] [Module K V] [Finite V]

private theorem quadratic_trace_m0010
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + star x := by
  have hd : Module.finrank F K = 2 := by
    apply Nat.pow_right_injective (show 2 ≤ Nat.card F from Finite.one_lt_card)
    change Nat.card F ^ Module.finrank F K = Nat.card F ^ 2
    rw [← Module.natCard_eq_pow_finrank, hcard]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hd]
  simp [Finset.sum_range_succ, hstar]

private theorem finite_field_trace_nonzero_m0010
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    ∃ a : K, a + star a ≠ 0 := by
  by_contra h
  push Not at h
  apply one_ne_zero (α := K)
  apply (traceForm_nondegenerate F K).1 1
  intro y
  apply (algebraMap F K).injective
  rw [Algebra.traceForm_apply, one_mul, quadratic_trace_m0010 hcard hstar, map_zero]
  exact h y
/-- In a quadratic finite field, Frobenius conjugation realizes the field norm. -/
theorem quadratic_norm {F : Type*} [Field F] [Finite F] [Finite K]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (x : K) :
    algebraMap F K (Algebra.norm F x) = star x * x := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hexp : (Nat.card K - 1) / (Nat.card F - 1) = Nat.card F + 1 := by
    rw [hcard]
    have hprod : Nat.card F ^ 2 - 1 =
        (Nat.card F + 1) * (Nat.card F - 1) := by
      have hsub : Nat.card F - 1 + 1 = Nat.card F := Nat.sub_add_cancel (by omega)
      have hsq : Nat.card F ^ 2 - 1 + 1 = Nat.card F ^ 2 :=
        Nat.sub_add_cancel (by nlinarith)
      nlinarith
    rw [hprod, Nat.mul_div_cancel _ (by omega : 0 < Nat.card F - 1)]
  rw [FiniteField.algebraMap_norm_eq_pow, hexp, pow_succ, hstar]

/-- A scalar fixed by finite-field conjugation belongs to the ground field. -/
theorem fixed_scalar_descends {F : Type*} [Field F] [Fintype F] [Finite K]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (x : K) (hx : star x = x) :
    ∃ d : F, algebraMap F K d = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).2 σ
  have hf : FiniteField.frobeniusAlgEquivOfAlgebraic F K x = x := by
    change x ^ Fintype.card F = x
    rw [Fintype.card_eq_nat_card, ← hstar x]
    exact hx
  have hp : ∀ m : ℕ, (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ m) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hf, ih]
  exact hp j.val

/-! ## Orthonormal coordinates and restricted row-Gram mixing

The orthogonal-basis induction is adapted from the BenderSuzuki
formalization of Huppert II.10.2. All dependencies here are in Mathlib.
-/
theorem hermitian_exists_anisotropic
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    [Nontrivial V] (sigma : K ≃+* K)
    (B : V →ₛₗ[(sigma : K →+* K)] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (htrace : ∃ a : K, a + sigma a ≠ 0) :
    ∃ x : V, B x x ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hnotall : ¬ ∀ w : V, B u w = 0 := fun h => hu (hsep u h)
  push Not at hnotall
  obtain ⟨w, hw⟩ := hnotall
  let z := (B u w)⁻¹ • w
  have huz : B u z = 1 := by simp [z, hw]
  have hzu : B z u = 1 := by rw [← hB.eq, huz, map_one]
  rcases htrace with ⟨a, ha⟩
  by_contra hall
  push Not at hall
  have hu0 := hall u
  have hz0 := hall z
  have hsum := hall (u + a • z)
  simp [map_add, map_smul, map_smulₛₗ, hu0, hz0, huz, hzu] at hsum
  exact ha (by simpa [add_comm] using hsum)

theorem hermitian_isCompl_span_singleton_orthogonal
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (sigma : K ≃+* K)
    (B : V →ₛₗ[(sigma : K →+* K)] V →ₗ[K] K)
    {x : V} (hx : B x x ≠ 0) :
    IsCompl (K ∙ x) ((K ∙ x).orthogonalBilin B) := by
  refine
    { disjoint := disjoint_iff.2 <|
        LinearMap.span_singleton_inf_orthogonal_eq_bot B x hx
      codisjoint := codisjoint_iff.2 ?_ }
  rw [eq_top_iff]
  intro y _
  have hxx : B x x ≠ 0 := hx
  have hbase : B x (y + (-B x y / B x x) • x) = 0 := by
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxx, add_neg_cancel]
  have hyorth :
      y + (-B x y / B x x) • x ∈
        (K ∙ x).orthogonalBilin B := by
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smulₛₗ]
    change sigma c * B x (y + (-B x y / B x x) • x) = 0
    rw [hbase, mul_zero]
  have hxspan :
      (B x y / B x x) • x ∈ (K ∙ x) :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hxspanSup :
      (B x y / B x x) • x ∈
        (K ∙ x) ⊔ (K ∙ x).orthogonalBilin B :=
    (show (K ∙ x) ≤
      (K ∙ x) ⊔ (K ∙ x).orthogonalBilin B from le_sup_left) hxspan
  have hyorthSup :
      y + (-B x y / B x x) • x ∈
        (K ∙ x) ⊔ (K ∙ x).orthogonalBilin B :=
    (show (K ∙ x).orthogonalBilin B ≤
      (K ∙ x) ⊔ (K ∙ x).orthogonalBilin B from le_sup_right) hyorth
  have hadd := Submodule.add_mem _ hxspanSup hyorthSup
  simpa [neg_div, add_comm, add_left_comm, add_assoc] using hadd

theorem hermitian_orthogonal_restrict_separatingLeft
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (sigma : K ≃+* K)
    (B : V →ₛₗ[(sigma : K →+* K)] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    {x : V} (hx : B x x ≠ 0) :
    (B.domRestrict₁₂
      ((K ∙ x).orthogonalBilin B)
      ((K ∙ x).orthogonalBilin B)).SeparatingLeft := by
  let N := (K ∙ x).orthogonalBilin B
  intro z hz
  apply Subtype.ext
  apply hsep z.1
  intro y
  have hxx : B x x ≠ 0 := hx
  have hybase : B x (y + (-B x y / B x x) • x) = 0 := by
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxx, add_neg_cancel]
  have hyN : y + (-B x y / B x x) • x ∈ N := by
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smulₛₗ]
    change sigma c * B x (y + (-B x y / B x x) • x) = 0
    rw [hybase, mul_zero]
  let y0 : N := ⟨y + (-B x y / B x x) • x, hyN⟩
  have hxz : B x z.1 = 0 :=
    z.2 x (Submodule.mem_span_singleton_self x)
  have hzx : B z.1 x = 0 := hB.isRefl.eq_zero hxz
  have hzy0 : B z.1 y0.1 = 0 := by
    simpa [N, y0, LinearMap.domRestrict₁₂_apply] using hz y0
  have hydecomp : y = (B x y / B x x) • x + y0.1 := by
    simp [y0, neg_div, add_left_comm]
  rw [hydecomp, map_add, map_smul, smul_eq_mul, hzx, hzy0, mul_zero, zero_add]

theorem hermitian_exists_orthogonal_basis
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (sigma : K ≃+* K)
    (B : V →ₛₗ[(sigma : K →+* K)] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (htrace : ∃ a : K, a + sigma a ≠ 0)
    (d : ℕ) (hd : Module.finrank K V = d) :
    ∃ b : Module.Basis (Fin d) K V, B.IsOrthoᵢ b := by
  induction d generalizing V with
  | zero =>
      exact ⟨basisOfFinrankZero hd, fun _ _ _ => map_zero _⟩
  | succ d ih =>
      let : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hd
      obtain ⟨x, hx⟩ := hermitian_exists_anisotropic sigma B hB hsep htrace
      let N := (K ∙ x).orthogonalBilin B
      have hcompl : IsCompl (K ∙ x) N :=
        hermitian_isCompl_span_singleton_orthogonal sigma B hx
      rw [← Submodule.finrank_add_eq_of_isCompl hcompl.symm,
        finrank_span_singleton (ne_zero_of_map hx)] at hd
      let B' := B.domRestrict₁₂ N N
      have hB' : B'.IsSymm := hB.domRestrict N
      have hsep' : B'.SeparatingLeft :=
        hermitian_orthogonal_restrict_separatingLeft sigma B hB hsep hx
      obtain ⟨b', hb'⟩ := ih B' hB' hsep' (Nat.succ.inj hd)
      let b :=
        Module.Basis.mkFinCons x b'
          (by
            rintro c y hy hc
            rw [add_eq_zero_iff_neg_eq] at hc
            rw [← hc, Submodule.neg_mem_iff] at hy
            have hdisj := hcompl.disjoint
            rw [Submodule.disjoint_def] at hdisj
            have hzero := hdisj (c • x)
              (Submodule.smul_mem _ _ <| Submodule.mem_span_singleton_self _) hy
            exact (smul_eq_zero.1 hzero).resolve_right
              (fun h => hx <| h.symm ▸ map_zero _))
          (by
            intro y
            refine ⟨-B x y / B x x, ?_⟩
            intro z hz
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
            have hxx : B x x ≠ 0 := hx
            rw [map_smulₛₗ]
            change sigma c * B x (y + (-B x y / B x x) • x) = 0
            rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxx,
              add_neg_cancel, mul_zero])
      refine ⟨b, ?_⟩
      rw [Module.Basis.coe_mkFinCons]
      intro j i
      refine Fin.cases ?_ (fun i => ?_) i <;>
        refine Fin.cases ?_ (fun j => ?_) j <;> intro hij <;>
        simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      · exact (hij rfl).elim
      · rw [← hB.eq]
        have hxo : B x (b' j) = 0 :=
          (b' j).prop _ (Submodule.mem_span_singleton_self x)
        rw [hxo, map_zero]
      · exact (b' i).prop _ (Submodule.mem_span_singleton_self x)
      · exact hb' (ne_of_apply_ne _ hij)

/-- Every nonzero fixed scalar admits a unit that normalizes it to one. -/
theorem hermitian_scalar_normalizer
    {F : Type*} [Field F] [Fintype F] [Finite K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (x : K) (hx : x ≠ 0) (hs : star x = x) :
    ∃ a : Kˣ, star (a : K) * (a : K) * x = 1 := by
  obtain ⟨d, hd⟩ := fixed_scalar_descends hstar x hs
  have hd0 : d ≠ 0 := by
    intro hz
    apply hx
    rw [← hd, hz, map_zero]
  obtain ⟨a, ha⟩ := FiniteField.norm_surjective F K d⁻¹
  have hn : star a * a * x = 1 := by
    rw [← hd, ← quadratic_norm hcard hstar, ha, ← map_mul, inv_mul_cancel₀ hd0, map_one]
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at hn
  exact ⟨Units.mk0 a ha0, hn⟩

/-- Every nondegenerate Hermitian space over a quadratic finite field has an
orthonormal basis; there is no odd-characteristic hypothesis. -/
theorem hermitian_exists_orthonormal_basis
    {F V : Type*} [Field F] [Fintype F] [Finite K] [Algebra F K] [StarRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨b, hb⟩ := hermitian_exists_orthogonal_basis (starRingAut : K ≃+* K) B hB hsep
    (finite_field_trace_nonzero_m0010 hcard hstar) (Module.finrank K V) rfl
  have hs (i : Fin (Module.finrank K V)) : star (B (b i) (b i)) = B (b i) (b i) :=
    hB.eq (b i) (b i)
  have hn (i : Fin (Module.finrank K V)) :
      ∃ a : Kˣ, star (a : K) * (a : K) * B (b i) (b i) = 1 :=
    hermitian_scalar_normalizer hcard hstar _ (hb.not_isOrtho_basis_self_of_separatingLeft hsep i) (hs i)
  choose a ha using hn
  refine ⟨b.unitsSMul a, ?_⟩
  intro i j
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  change (a j : K) * (star (a i : K) * B (b i) (b j)) = if i = j then 1 else 0
  by_cases hij : i = j
  · subst j
    simpa [mul_assoc, mul_left_comm] using ha i
  · have hz : B (b i) (b j) = 0 := hb hij
    rw [if_neg hij, hz, mul_zero, mul_zero]

/-- An orthonormal basis gives the exact coordinate identity used by the
row-Gram sampler. -/
theorem orthonormal_basis_coordinates
    {V ι : Type*} [StarRing K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (b : Module.Basis ι K V)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x y : ι → K) :
    B (b.equivFun.symm x) (b.equivFun.symm y) = ∑ i, star (x i) * y i := by
  classical
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp [hb, mul_comm, starRingEnd_apply]

theorem exists_star_add_eq
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    {z : K} (hz : star z = z) : ∃ c : K, c + star c = z := by
  obtain ⟨a, ha⟩ := finite_field_trace_nonzero_m0010 (K := K) hcard hstar
  let t := a + star a
  have ht : t ≠ 0 := ha
  have htf : star t = t := by simp [t, add_comm]
  refine ⟨(z / t) * a, ?_⟩
  have hdiv : star (z / t) = z / t := by
    rw [star_div₀, hz, htf]
  rw [star_mul, hdiv]
  field_simp
  simp [t]

end Problem18HermitianWitt20260929
end

-- Module 12/1686: Mathproof.Meta.Problem18HermitianRegularWitt20260929
-- End of third-party portion.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18HermitianRegularWitt20260929

open Module LinearMap
open Problem18HermitianWitt20260929

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A subspace on which a nonsingular Hermitian form remains nonsingular is
complementary to its Hermitian orthogonal complement. -/
theorem regular_isCompl
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (U : Submodule K V)
    (hU : (B.domRestrict₁₂ U U).SeparatingLeft) :
    IsCompl U (U.orthogonalBilin B) := by
  classical
  obtain ⟨b, hb⟩ := hermitian_exists_orthonormal_basis hcard hstar
    (B.domRestrict₁₂ U U) (hB.domRestrict U) hU
  let p : V →ₗ[K] U :=
    { toFun := fun v => ∑ i, B (b i).val v • b i
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_eq_mul, mul_smul] }
  have hres (v : V) : v - (p v).val ∈ U.orthogonalBilin B := by
    intro u hu
    let u' : U := ⟨u, hu⟩
    have hu_repr : u = ∑ i, (b.repr u') i • (b i).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr u').symm
    rw [hu_repr]
    simp only [map_sum, map_smulₛₗ, map_sub, p, Submodule.coe_sum,
      Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hb' (i j) : B (b i).val (b j).val = if i = j then 1 else 0 := hb i j
    simp [hb', mul_comm, mul_left_comm, mul_assoc]
  refine
    { disjoint := disjoint_iff.mpr ?_
      codisjoint := codisjoint_iff.mpr ?_ }
  · rw [eq_bot_iff]
    intro x hx
    have hx0 : (⟨x, hx.1⟩ : U) = 0 := by
      apply hU
      intro y
      change B x y.val = 0
      exact hB.isRefl.eq_zero (hx.2 y.val y.property)
    simpa only [Submodule.mem_bot, Submodule.mk_eq_zero] using hx0
  · rw [eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨(p v).val, (p v).property, v - (p v).val, hres v, ?_⟩
    abel

/-- Nonsingular Hermitian spaces of the same finite dimension are linearly
isometric over a quadratic finite field. -/
theorem exists_isometry_equiv_of_finrank_eq
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B₁ : V₁ →ₛₗ[starRingEnd K] V₁ →ₗ[K] K)
    (B₂ : V₂ →ₛₗ[starRingEnd K] V₂ →ₗ[K] K)
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hsep₁ : B₁.SeparatingLeft) (hsep₂ : B₂.SeparatingLeft)
    (hdim : Module.finrank K V₁ = Module.finrank K V₂) :
    ∃ e : V₁ ≃ₗ[K] V₂, ∀ x y, B₂ (e x) (e y) = B₁ x y := by
  classical
  obtain ⟨b₁, hb₁⟩ := hermitian_exists_orthonormal_basis hcard hstar B₁ hB₁ hsep₁
  obtain ⟨b₂, hb₂⟩ := hermitian_exists_orthonormal_basis hcard hstar B₂ hB₂ hsep₂
  let b₂' : Module.Basis (Fin (Module.finrank K V₁)) K V₂ :=
    b₂.reindex (finCongr hdim.symm)
  have hb₂' : ∀ i j, B₂ (b₂' i) (b₂' j) = if i = j then 1 else 0 := by
    intro i j
    simp [b₂', hb₂]
  let e : V₁ ≃ₗ[K] V₂ := b₁.equivFun.trans b₂'.equivFun.symm
  refine ⟨e, fun x y => ?_⟩
  let a := b₁.equivFun x
  let c := b₁.equivFun y
  have hx : x = b₁.equivFun.symm a := (b₁.equivFun.symm_apply_apply x).symm
  have hy : y = b₁.equivFun.symm c := (b₁.equivFun.symm_apply_apply y).symm
  change B₂ (b₂'.equivFun.symm a) (b₂'.equivFun.symm c) = B₁ x y
  rw [orthonormal_basis_coordinates B₂ b₂' hb₂' a c, hx, hy,
    orthonormal_basis_coordinates B₁ b₁ hb₁ a c]

/-- The orthogonal complement of a regular subspace remains nonsingular. -/
theorem orthogonal_restrict_separatingLeft
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (U : Submodule K V) (hcompl : IsCompl U (U.orthogonalBilin B)) :
    (B.domRestrict₁₂ (U.orthogonalBilin B)
      (U.orthogonalBilin B)).SeparatingLeft := by
  intro z hz
  apply Subtype.ext
  apply hsep z.val
  intro y
  have hy : y ∈ U ⊔ U.orthogonalBilin B := by
    rw [hcompl.codisjoint.eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.mp hy
  have hzu : B z.val u = 0 := hB.isRefl.eq_zero (z.property u hu)
  have hzn : B z.val n = 0 := by
    simpa only [LinearMap.domRestrict₁₂_apply] using hz ⟨n, hn⟩
  simp [map_add, hzu, hzn]

end Problem18HermitianRegularWitt20260929
end

-- Module 13/1686: Mathproof.Meta.Problem18HermitianRankOne20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Rank-one Hermitian Witt step

The generic one-vector step in Witt's lemma is an explicit rank-one
transformation. This module isolates that construction from the remaining
isotropic transvection case.
-/

namespace Problem18HermitianRankOne20260929

variable {K V : Type*} [Field K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def rankOneMap
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (d : V) (β : K) : V →ₗ[K] V :=
  LinearMap.id + (B d).smulRight (β⁻¹ • d)

@[simp] theorem rankOneMap_apply
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (d x : V) (β : K) :
    rankOneMap B d β x = x + (B d x / β) • d := by
  simp [rankOneMap, div_eq_mul_inv, mul_smul]

theorem rankOneMap_preserves
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (hB : B.IsSymm)
    (d : V) {β : K} (hβ : β ≠ 0) (hrel : β + star β + B d d = 0) :
    ∀ x y, B (rankOneMap B d β x) (rankOneMap B d β y) = B x y := by
  intro x y
  have hsx : star (B d x) = B x d := hB.eq d x
  have hsβ : star β ≠ 0 := star_ne_zero.mpr hβ
  have hc : (star β)⁻¹ + β⁻¹ + (star β)⁻¹ * β⁻¹ * B d d = 0 := by
    field_simp [hβ, hsβ]
    simpa [add_comm, add_left_comm, add_assoc] using hrel
  simp only [rankOneMap_apply, map_add, map_smul, map_smulₛₗ,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
    map_div₀, div_eq_mul_inv]
  rw [star_mul, star_inv₀, hsx]
  linear_combination B x d * B d y * hc

theorem rankOneMap_injective
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (hsep : B.SeparatingLeft)
    (d : V) {β : K} (hβ : β ≠ 0) (hrel : β + star β + B d d = 0)
    (hB : B.IsSymm) :
    Function.Injective (rankOneMap B d β) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hsep (x - y)
  intro z
  have hp := rankOneMap_preserves B hB d hβ hrel (x - y) z
  rw [map_sub, hxy, sub_self, map_zero] at hp
  exact hp.symm

noncomputable def rankOneEquiv
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (hB : B.IsSymm)
    (hsep : B.SeparatingLeft) (d : V) (β : K) (hβ : β ≠ 0)
    (hrel : β + star β + B d d = 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofInjectiveEndo (rankOneMap B d β)
    (rankOneMap_injective B hsep d hβ hrel hB)

@[simp] theorem rankOneEquiv_apply
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (hB : B.IsSymm)
    (hsep : B.SeparatingLeft) (d x : V) (β : K) (hβ : β ≠ 0)
    (hrel : β + star β + B d d = 0) :
    rankOneEquiv B hB hsep d β hβ hrel x = x + (B d x / β) • d := by
  simp [rankOneEquiv, LinearEquiv.coe_ofInjectiveEndo, rankOneMap_apply]

/-- Generic one-vector Witt step. The exceptional case is exactly
`B (b-a) a = 0`, where the isotropic transvection construction is needed. -/
theorem exists_isometry_sending_of_pairing_ne_zero
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    {a b : V} (hnorm : B a a = B b b)
    (hβ : B (b - a) a ≠ 0) :
    ∃ Q : V ≃ₗ[K] V,
      (∀ x y, B (Q x) (Q y) = B x y) ∧ Q a = b ∧
      ∀ x, B (b - a) x = 0 → Q x = x := by
  let d := b - a
  let β := B d a
  have hrel : β + star β + B d d = 0 := by
    change B d a + star (B d a) + B d d = 0
    calc
      B d a + star (B d a) + B d d = B d a + B a d + B d d := by
        have hsym : star (B d a) = B a d := by
          simpa only [starRingEnd_apply] using hB.eq d a
        rw [hsym]
      _ = B b b - B a a := by
        rw [show b = a + d by simp [d]]
        simp only [map_add, LinearMap.add_apply]
        ring
      _ = 0 := by rw [← hnorm, sub_self]
  refine ⟨rankOneEquiv B hB hsep d β hβ hrel, ?_, ?_, ?_⟩
  · exact rankOneMap_preserves B hB d hβ hrel
  · rw [rankOneEquiv_apply]
    change a + (B d a / β) • d = b
    rw [show B d a = β by rfl, div_self hβ, one_smul]
    simp [d]
  · intro x hx
    rw [rankOneEquiv_apply]
    change x + (B d x / β) • d = x
    rw [hx, zero_div, zero_smul, add_zero]

/-- Unitary Eichler transvection along an isotropic vector. -/
def transvectionMap
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (d z : V) (c : K) : V →ₗ[K] V :=
  LinearMap.id + (B d).smulRight z -
    (B z).smulRight d - (B d).smulRight (c • d)

@[simp] theorem transvectionMap_apply
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (d z x : V) (c : K) :
    transvectionMap B d z c x =
      x + B d x • z - B z x • d - (c * B d x) • d := by
  simp [transvectionMap, smul_smul, mul_comm]

theorem transvectionMap_preserves
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (hB : B.IsSymm)
    {d z : V} {c : K}
    (hdd : B d d = 0) (hdz : B d z = 0)
    (hzz : B z z = c + star c) :
    ∀ x y, B (transvectionMap B d z c x)
      (transvectionMap B d z c y) = B x y := by
  intro x y
  have hzd : B z d = 0 := hB.isRefl.eq_zero hdz
  have hxd : B x d = star (B d x) := by
    simpa only [starRingEnd_apply] using (hB.eq d x).symm
  have hxz : B x z = star (B z x) := by
    simpa only [starRingEnd_apply] using (hB.eq z x).symm
  simp only [transvectionMap_apply, map_add, map_sub, map_smul, map_smulₛₗ,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    starRingEnd_apply, star_mul]
  rw [hdd, hdz, hzd, hzz, hxd, hxz]
  ring

theorem transvectionMap_injective
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    {d z : V} {c : K}
    (hdd : B d d = 0) (hdz : B d z = 0)
    (hzz : B z z = c + star c) :
    Function.Injective (transvectionMap B d z c) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hsep (x - y)
  intro w
  have hp := transvectionMap_preserves B hB hdd hdz hzz (x - y) w
  rw [map_sub, hxy, sub_self, map_zero] at hp
  exact hp.symm

noncomputable def transvectionEquiv
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (d z : V) (c : K)
    (hdd : B d d = 0) (hdz : B d z = 0)
    (hzz : B z z = c + star c) : V ≃ₗ[K] V :=
  LinearEquiv.ofInjectiveEndo (transvectionMap B d z c)
    (transvectionMap_injective B hB hsep hdd hdz hzz)

@[simp] theorem transvectionEquiv_apply
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (d z x : V) (c : K)
    (hdd : B d d = 0) (hdz : B d z = 0)
    (hzz : B z z = c + star c) :
    transvectionEquiv B hB hsep d z c hdd hdz hzz x =
      x + B d x • z - B z x • d - (c * B d x) • d := by
  simp [transvectionEquiv, LinearEquiv.coe_ofInjectiveEndo,
    transvectionMap_apply]

/-- Exceptional isotropic one-vector step, given the required dual vector.
The next geometric lemma constructs such a vector in the orthogonal complement
of the already-fixed hyperplane. -/
theorem exists_isometry_sending_of_isotropic_dual
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    {a b z : V}
    (hdd : B (b - a) (b - a) = 0)
    (hda : B (b - a) a = 0)
    (hdz : B (b - a) z = 0)
    (hza : B z a = -1) :
    ∃ Q : V ≃ₗ[K] V,
      (∀ x y, B (Q x) (Q y) = B x y) ∧ Q a = b ∧
      ∀ x, B (b - a) x = 0 → B z x = 0 → Q x = x := by
  have hfix : star (B z z) = B z z := by
    simpa only [starRingEnd_apply] using hB.eq z z
  obtain ⟨c, hc⟩ :=
    Problem18HermitianWitt20260929.exists_star_add_eq hcard hstar hfix
  have hzz : B z z = c + star c := hc.symm
  let Q := transvectionEquiv B hB hsep (b - a) z c hdd hdz hzz
  refine ⟨Q, transvectionMap_preserves B hB hdd hdz hzz, ?_, ?_⟩
  · rw [transvectionEquiv_apply]
    rw [hda, hza]
    simp
  · intro x hdx hzx
    rw [transvectionEquiv_apply, hdx, hzx]
    simp

/-- Nonsingularity of a finite-field Hermitian form makes pairing in the first
slot surjective onto the ordinary linear dual. -/
theorem exists_vector_pairing_eq
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (l : Module.Dual K V) :
    ∃ z : V, ∀ x : V, B z x = l x := by
  classical
  obtain ⟨b, hb⟩ :=
    Problem18HermitianWitt20260929.hermitian_exists_orthonormal_basis
      hcard hstar B hB hsep
  let u : Fin (Module.finrank K V) → K := fun i => star (l (b i))
  let z := b.equivFun.symm u
  refine ⟨z, ?_⟩
  intro x
  have hcoord :=
    Problem18HermitianWitt20260929.orthonormal_basis_coordinates
      B b hb u (b.equivFun x)
  have hx : b.equivFun.symm (b.equivFun x) = x := b.equivFun.symm_apply_apply x
  rw [hx] at hcoord
  rw [hcoord]
  simp only [u, star_star]
  have hxsum : (∑ i, (b.equivFun x i) • b i) = x := by
    simpa only [Module.Basis.equivFun_apply] using b.sum_repr x
  calc
    (∑ i, l (b i) * b.equivFun x i) =
        ∑ i, (b.equivFun x i) • l (b i) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [smul_eq_mul, mul_comm]
    _ = l (∑ i, (b.equivFun x i) • b i) := by
      symm
      rw [map_sum]
      simp only [map_smul]
    _ = l x := by rw [hxsum]

/-- Prescribe one nonzero pairing while forcing orthogonality to a subspace
and an additional direction. -/
theorem exists_dual_vector_orthogonal
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (H : Submodule K V) {a d : V}
    (ha : a ∉ H ⊔ K ∙ d) :
    ∃ z : V, B z a = -1 ∧ B d z = 0 ∧
      ∀ h : H, B z h.val = 0 := by
  let S := H ⊔ K ∙ d
  have haS : a ∉ S := ha
  obtain ⟨l, hl, hla⟩ :=
    (0 : S →ₗ[K] K).exists_extend_of_notMem haS (-1)
  obtain ⟨z, hz⟩ := exists_vector_pairing_eq hcard hstar B hB hsep l
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hz, hla]
  · apply hB.isRefl.eq_zero
    rw [hz]
    have hdS : d ∈ S :=
      (show K ∙ d ≤ S from le_sup_right) (Submodule.mem_span_singleton_self d)
    have hd0 := LinearMap.congr_fun hl (⟨d, hdS⟩ : S)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] using hd0
  · intro h
    rw [hz]
    have hhS : h.val ∈ S := (show H ≤ S from le_sup_left) h.property
    have hh0 := LinearMap.congr_fun hl (⟨h.val, hhS⟩ : S)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] using hh0

/-- The exceptional one-vector Witt step when the new source direction is
independent from the old hyperplane together with the isotropic difference. -/
theorem exists_isometry_sending_isotropic_independent
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (H : Submodule K V) {a b : V}
    (hnorm : B a a = B b b)
    (hpair : ∀ h : H, B a h.val = B b h.val)
    (hda : B (b - a) a = 0)
    (ha : a ∉ H ⊔ K ∙ (b - a)) :
    ∃ Q : V ≃ₗ[K] V,
      (∀ x y, B (Q x) (Q y) = B x y) ∧ Q a = b ∧
      ∀ h : H, Q h.val = h.val := by
  have hdh (h : H) : B (b - a) h.val = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (hpair h).symm
  have hdd : B (b - a) (b - a) = 0 := by
    have hrel : B (b - a) a + star (B (b - a) a) +
        B (b - a) (b - a) = 0 := by
      have hsym : star (B (b - a) a) = B a (b - a) := by
        simpa only [starRingEnd_apply] using hB.eq (b - a) a
      calc
        B (b - a) a + star (B (b - a) a) + B (b - a) (b - a) =
            B (b - a) a + B a (b - a) + B (b - a) (b - a) := by rw [hsym]
        _ = B (a + (b - a)) (a + (b - a)) - B a a := by
          simp only [map_add, LinearMap.add_apply]
          ring
        _ = B b b - B a a := by rw [show a + (b - a) = b by abel]
        _ = 0 := by rw [← hnorm, sub_self]
    simpa only [hda, star_zero, zero_add] using hrel
  obtain ⟨z, hza, hdz, hzh⟩ :=
    exists_dual_vector_orthogonal hcard hstar B hB hsep H ha
  obtain ⟨Q, hQ, hQa, hfix⟩ :=
    exists_isometry_sending_of_isotropic_dual hcard hstar B hB hsep
      hdd hda hdz hza
  refine ⟨Q, hQ, hQa, ?_⟩
  intro h
  exact hfix h.val (hdh h) (hzh h)

/-- Dilation of a hyperbolic pair: `d` is scaled by `lam` and its mate by
`(star lam)⁻¹`, while their common orthogonal complement is fixed. -/
def hyperbolicDilationMap
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (d z : V) (lam : K) : V →ₗ[K] V :=
  LinearMap.id +
    (B z).smulRight ((lam - 1) • d) +
    (B d).smulRight (((star lam)⁻¹ - 1) • z)

@[simp] theorem hyperbolicDilationMap_apply
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (d z x : V) (lam : K) :
    hyperbolicDilationMap B d z lam x =
      x + ((lam - 1) * B z x) • d +
        (((star lam)⁻¹ - 1) * B d x) • z := by
  simp [hyperbolicDilationMap, smul_smul, mul_comm]

theorem hyperbolicDilationMap_preserves
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K) (hB : B.IsSymm)
    {d z : V} {lam : K} (hlam : lam ≠ 0)
    (hdd : B d d = 0) (hzz : B z z = 0) (hdz : B d z = 1) :
    ∀ x y, B (hyperbolicDilationMap B d z lam x)
      (hyperbolicDilationMap B d z lam y) = B x y := by
  intro x y
  have hzd : B z d = 1 := by
    have h := hB.eq d z
    simpa only [hdz, map_one, starRingEnd_apply] using h.symm
  have hxd : B x d = star (B d x) := by
    simpa only [starRingEnd_apply] using (hB.eq d x).symm
  have hxz : B x z = star (B z x) := by
    simpa only [starRingEnd_apply] using (hB.eq z x).symm
  have hslam : star lam ≠ 0 := star_ne_zero.mpr hlam
  simp only [hyperbolicDilationMap_apply, map_add, map_smul, map_smulₛₗ,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
    star_mul, star_sub, star_inv₀, star_one, star_star]
  rw [hdd, hzz, hdz, hzd, hxd, hxz]
  field_simp [hlam, hslam]
  ring

theorem hyperbolicDilationMap_injective
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    {d z : V} {lam : K} (hlam : lam ≠ 0)
    (hdd : B d d = 0) (hzz : B z z = 0) (hdz : B d z = 1) :
    Function.Injective (hyperbolicDilationMap B d z lam) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hsep (x - y)
  intro w
  have hp := hyperbolicDilationMap_preserves B hB hlam hdd hzz hdz (x - y) w
  rw [map_sub, hxy, sub_self, map_zero] at hp
  exact hp.symm

noncomputable def hyperbolicDilationEquiv
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (d z : V) (lam : K) (hlam : lam ≠ 0)
    (hdd : B d d = 0) (hzz : B z z = 0) (hdz : B d z = 1) :
    V ≃ₗ[K] V :=
  LinearEquiv.ofInjectiveEndo (hyperbolicDilationMap B d z lam)
    (hyperbolicDilationMap_injective B hB hsep hlam hdd hzz hdz)

@[simp] theorem hyperbolicDilationEquiv_apply
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (d z x : V) (lam : K) (hlam : lam ≠ 0)
    (hdd : B d d = 0) (hzz : B z z = 0) (hdz : B d z = 1) :
    hyperbolicDilationEquiv B hB hsep d z lam hlam hdd hzz hdz x =
      x + ((lam - 1) * B z x) • d +
        (((star lam)⁻¹ - 1) * B d x) • z := by
  simp [hyperbolicDilationEquiv, LinearEquiv.coe_ofInjectiveEndo,
    hyperbolicDilationMap_apply]

/-- A nonzero isotropic direction outside `H` has an isotropic hyperbolic
mate orthogonal to `H`. -/
theorem exists_hyperbolic_partner_orthogonal
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (H : Submodule K V) {d : V}
    (hdd : B d d = 0) (hdH : ∀ h : H, B d h.val = 0)
    (hd : d ∉ H) :
    ∃ z : V, B d z = 1 ∧ B z z = 0 ∧
      ∀ h : H, B z h.val = 0 := by
  obtain ⟨l, hl, hld⟩ :=
    (0 : H →ₗ[K] K).exists_extend_of_notMem hd 1
  obtain ⟨z₀, hz₀⟩ := exists_vector_pairing_eq hcard hstar B hB hsep l
  have hz₀d : B z₀ d = 1 := by rw [hz₀, hld]
  have hdz₀ : B d z₀ = 1 := by
    have h := hB.eq z₀ d
    simpa only [hz₀d, map_one, starRingEnd_apply] using h.symm
  have hfix : star (B z₀ z₀) = B z₀ z₀ := by
    simpa only [starRingEnd_apply] using hB.eq z₀ z₀
  obtain ⟨c, hc⟩ :=
    Problem18HermitianWitt20260929.exists_star_add_eq hcard hstar hfix
  let z := z₀ - c • d
  refine ⟨z, ?_, ?_, ?_⟩
  · simp [z, hdd, hdz₀]
  · simp only [z, map_sub, map_smul, map_smulₛₗ, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply]
    rw [hdd, hdz₀, hz₀d, ← hc]
    ring
  · intro h
    simp only [z, map_sub, map_smulₛₗ, LinearMap.sub_apply,
      LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul]
    have hz₀h : B z₀ h.val = 0 := by
      rw [hz₀]
      have hh0 := LinearMap.congr_fun hl h
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.zero_apply] using hh0
    rw [hz₀h, hdH h, mul_zero, sub_zero]

/-- The remaining exceptional one-vector Witt step: the source vector lies in
\``H\`` together with the isotropic difference direction. Hyperbolic dilation
scales that direction by the unique factor carrying \``a\`` to \``b\``. -/
theorem exists_isometry_sending_isotropic_dependent
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (H : Submodule K V) {a b : V}
    (hnorm : B a a = B b b)
    (hpair : ∀ h : H, B a h.val = B b h.val)
    (hda : B (b - a) a = 0)
    (ha_dep : a ∈ H ⊔ K ∙ (b - a))
    (haH : a ∉ H) (hbH : b ∉ H) :
    ∃ Q : V ≃ₗ[K] V,
      (∀ x y, B (Q x) (Q y) = B x y) ∧ Q a = b ∧
      ∀ h : H, Q h.val = h.val := by
  let d := b - a
  have hdh (h : H) : B d h.val = 0 := by
    simp only [d, map_sub]
    exact sub_eq_zero.mpr (hpair h).symm
  have hdd : B d d = 0 := by
    have hrel : B d a + star (B d a) + B d d = 0 := by
      have hsym : star (B d a) = B a d := by
        simpa only [starRingEnd_apply] using hB.eq d a
      calc
        B d a + star (B d a) + B d d =
            B d a + B a d + B d d := by rw [hsym]
        _ = B (a + d) (a + d) - B a a := by
          simp only [map_add, LinearMap.add_apply]
          ring
        _ = B b b - B a a := by rw [show a + d = b by simp [d]]
        _ = 0 := by rw [← hnorm, sub_self]
    simpa only [d, hda, star_zero, zero_add] using hrel
  obtain ⟨h, hh, v, hv, hav⟩ := Submodule.mem_sup.mp ha_dep
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv
  have ha_eq : a = h + t • d := by
    rw [← hav, ht]
  have hdH : d ∉ H := by
    intro hd
    apply haH
    rw [ha_eq]
    exact H.add_mem hh (H.smul_mem t hd)
  have ht0 : t ≠ 0 := by
    intro htzero
    apply haH
    rw [ha_eq, htzero, zero_smul, add_zero]
    exact hh
  have hb_eq : b = h + (t + 1) • d := by
    calc
      b = a + d := by simp [d]
      _ = (h + t • d) + d := by rw [ha_eq]
      _ = h + (t + 1) • d := by
        rw [add_smul, one_smul]
        abel
  have ht1 : t + 1 ≠ 0 := by
    intro htone
    apply hbH
    rw [hb_eq, htone, zero_smul, add_zero]
    exact hh
  obtain ⟨z, hdz, hzz, hzh⟩ :=
    exists_hyperbolic_partner_orthogonal
      hcard hstar B hB hsep H hdd hdh hdH
  have hzd : B z d = 1 := by
    have hs := hB.eq d z
    simpa only [hdz, map_one, starRingEnd_apply] using hs.symm
  let lam : K := (t + 1) / t
  have hlam : lam ≠ 0 := div_ne_zero ht1 ht0
  let Q : V ≃ₗ[K] V :=
    hyperbolicDilationEquiv B hB hsep d z lam hlam hdd hzz hdz
  have hQd : Q d = lam • d := by
    rw [show Q d = d + ((lam - 1) * B z d) • d +
        (((star lam)⁻¹ - 1) * B d d) • z by
      exact hyperbolicDilationEquiv_apply B hB hsep d z d lam hlam hdd hzz hdz]
    rw [hzd, hdd]
    module
  have hQh (x : H) : Q x.val = x.val := by
    rw [show Q x.val = x.val + ((lam - 1) * B z x.val) • d +
        (((star lam)⁻¹ - 1) * B d x.val) • z by
      exact hyperbolicDilationEquiv_apply B hB hsep d z x.val lam hlam hdd hzz hdz]
    rw [hzh x, hdh x]
    simp
  refine ⟨Q, ?_, ?_, hQh⟩
  · exact hyperbolicDilationMap_preserves B hB hlam hdd hzz hdz
  · rw [ha_eq, hb_eq, map_add, map_smul, hQh ⟨h, hh⟩, hQd]
    simp only [smul_smul, lam]
    congr 1
    field_simp [ht0]

/-- Complete one-vector Hermitian Witt step, fixing a prescribed subspace
pointwise. -/
theorem exists_isometry_sending_fixing_subspace
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (H : Submodule K V) {a b : V}
    (hnorm : B a a = B b b)
    (hpair : ∀ h : H, B a h.val = B b h.val)
    (haH : a ∉ H) (hbH : b ∉ H) :
    ∃ Q : V ≃ₗ[K] V,
      (∀ x y, B (Q x) (Q y) = B x y) ∧ Q a = b ∧
      ∀ h : H, Q h.val = h.val := by
  by_cases hβ : B (b - a) a = 0
  · by_cases hdep : a ∈ H ⊔ K ∙ (b - a)
    · exact exists_isometry_sending_isotropic_dependent
        hcard hstar B hB hsep H hnorm hpair hβ hdep haH hbH
    · exact exists_isometry_sending_isotropic_independent
        hcard hstar B hB hsep H hnorm hpair hβ hdep
  · obtain ⟨Q, hQ, hQa, hfix⟩ :=
      exists_isometry_sending_of_pairing_ne_zero B hB hsep hnorm hβ
    refine ⟨Q, hQ, hQa, ?_⟩
    intro h
    apply hfix h.val
    simp only [map_sub]
    exact sub_eq_zero.mpr (hpair h).symm

end Problem18HermitianRankOne20260929
end

-- Module 14/1686: Mathproof.Meta.Problem18HermitianFullWitt20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Full finite-field Hermitian Witt extension and recovery

The rank-one, transvection, and hyperbolic-dilation steps are assembled by
induction on the source subspace.
-/

namespace Problem18HermitianFullWitt20260930

open Problem18HermitianRankOne20260929

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Full Witt extension for arbitrary, possibly degenerate, subspaces of a
nonsingular Hermitian space over a quadratic finite field. -/
theorem hermitian_witt_extension
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (U : Submodule K V) (f : U →ₗ[K] V) (hf : Function.Injective f)
    (hiso : ∀ u v : U, B (f u) (f v) = B u.val v.val) :
    ∃ Q : V ≃ₗ[K] V, (∀ x y, B (Q x) (Q y) = B x y) ∧
      ∀ u : U, Q u.val = f u := by
  classical
  suffices h : ∀ n (U : Submodule K V) (f : U →ₗ[K] V),
      Function.Injective f →
      (∀ u v : U, B (f u) (f v) = B u.val v.val) →
      Module.finrank K U = n →
      ∃ Q : V ≃ₗ[K] V, (∀ x y, B (Q x) (Q y) = B x y) ∧
        ∀ u : U, Q u.val = f u from h _ U f hf hiso rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U f hf hiso hn
    by_cases hU : U = ⊥
    · refine ⟨LinearEquiv.refl K V, ?_, ?_⟩
      · intro x y
        rfl
      · intro u
        have huval : u.val = 0 := by
          have huBot : u.val ∈ (⊥ : Submodule K V) := hU ▸ u.property
          simpa only [Submodule.mem_bot] using huBot
        have hu0 : u = 0 := Subtype.ext huval
        simpa [hu0]
    · obtain ⟨uv, huv, huv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      let u : U := ⟨uv, huv⟩
      have hu0 : u ≠ 0 := by
        intro hu
        apply huv0
        exact congrArg Subtype.val hu
      have hu_bot : u ∉ (⊥ : Submodule K U) := by
        simpa only [Submodule.mem_bot] using hu0
      obtain ⟨l, -, hlu⟩ :=
        (0 : (⊥ : Submodule K U) →ₗ[K] K).exists_extend_of_notMem hu_bot 1
      let H₀ : Submodule K U := LinearMap.ker l
      let H : Submodule K V := H₀.map U.subtype
      have hHU : H ≤ U := by
        intro x hx
        obtain ⟨w, -, rfl⟩ := hx
        exact w.property
      have huH : u.val ∉ H := by
        intro humem
        obtain ⟨w, hwH₀, hwu⟩ := humem
        have hwu' : w = u := by
          apply Subtype.ext
          exact hwu
        have hw0 : l w = 0 := hwH₀
        rw [hwu', hlu] at hw0
        exact one_ne_zero hw0
      have hHltU : H < U := by
        have hne : H ≠ U := by
          intro hEq
          apply huH
          rw [hEq]
          exact u.property
        exact lt_of_le_of_ne hHU hne
      have hdim : Module.finrank K H < n := by
        rw [← hn]
        exact Submodule.finrank_lt_finrank_of_lt hHltU
      let fH : H →ₗ[K] V := f.comp (Submodule.inclusion hHU)
      have hfH : Function.Injective fH :=
        hf.comp (Submodule.inclusion_injective hHU)
      have hisoH : ∀ x y : H, B (fH x) (fH y) = B x.val y.val := by
        intro x y
        exact hiso (Submodule.inclusion hHU x) (Submodule.inclusion hHU y)
      obtain ⟨Q₀, hQ₀, hQ₀H⟩ := ih _ hdim H fH hfH hisoH rfl
      let S : Submodule K V := LinearMap.range fH
      let a : V := Q₀ u.val
      let b : V := f u
      have hnorm : B a a = B b b := by
        rw [show B a a = B u.val u.val by exact hQ₀ u.val u.val]
        exact (hiso u u).symm
      have hpair : ∀ s : S, B a s.val = B b s.val := by
        intro s
        obtain ⟨x, hx⟩ := s.property
        have hsQ : s.val = Q₀ x.val := by
          rw [← hx]
          exact (hQ₀H x).symm
        have hsf : s.val = f (Submodule.inclusion hHU x) := by
          rw [← hx]
          rfl
        calc
          B a s.val = B (Q₀ u.val) (Q₀ x.val) := by rw [hsQ]
          _ = B u.val x.val := hQ₀ u.val x.val
          _ = B (f u) (f (Submodule.inclusion hHU x)) :=
            (hiso u (Submodule.inclusion hHU x)).symm
          _ = B b s.val := by rw [hsf]
      have haS : a ∉ S := by
        intro ha
        obtain ⟨x, hx⟩ := ha
        have hqx : Q₀ u.val = Q₀ x.val := by
          change a = Q₀ x.val
          exact hx.symm.trans (hQ₀H x).symm
        have hux : u.val = x.val := Q₀.injective hqx
        exact huH (hux ▸ x.property)
      have hbS : b ∉ S := by
        intro hb
        obtain ⟨x, hx⟩ := hb
        have hfx : f u = f (Submodule.inclusion hHU x) := by
          change b = f (Submodule.inclusion hHU x)
          exact hx.symm.trans rfl
        have hux : u = Submodule.inclusion hHU x := hf hfx
        exact huH (congrArg Subtype.val hux ▸ x.property)
      obtain ⟨Q₁, hQ₁, hQ₁a, hQ₁S⟩ :=
        exists_isometry_sending_fixing_subspace
          hcard hstar B hB hsep S hnorm hpair haS hbS
      let Q : V ≃ₗ[K] V := Q₀.trans Q₁
      refine ⟨Q, ?_, ?_⟩
      · intro x y
        exact (hQ₁ (Q₀ x) (Q₀ y)).trans (hQ₀ x y)
      · intro w
        let w₀ : U := w - (l w) • u
        have hw₀ker : w₀ ∈ H₀ := by
          change l w₀ = 0
          simp [w₀, hlu]
        have hw₀H : w₀.val ∈ H := by
          exact ⟨w₀, hw₀ker, rfl⟩
        let x : H := ⟨w₀.val, hw₀H⟩
        have hwdecomp : w.val = x.val + (l w) • u.val := by
          simp [x, w₀]
        have hwU : w = (Submodule.inclusion hHU x) + (l w) • u := by
          apply Subtype.ext
          exact hwdecomp
        have hfx : f w = fH x + (l w) • f u := by
          calc
            f w = f ((Submodule.inclusion hHU x) + (l w) • u) :=
              congrArg f hwU
            _ = fH x + (l w) • f u := by
              rw [map_add, map_smul]
              rfl
        change Q₁ (Q₀ w.val) = f w
        rw [hwdecomp, map_add, map_smul, hQ₀H x]
        rw [map_add, map_smul]
        rw [show Q₀ u.val = a by rfl, hQ₁a]
        have hmem : fH x ∈ S := LinearMap.mem_range_self fH x
        rw [hQ₁S ⟨fH x, hmem⟩]
        simpa only [b] using hfx.symm

/-- Equality of kernels and pulled-back Hermitian forms exactly characterizes
ambient unitary transport, without a regularity promise on either image. -/
theorem hermitian_recovery_iff
    {X : Type*} [AddCommGroup X] [Module K X]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (B : V →ₛₗ[starRingEnd K] V →ₗ[K] K)
    (hB : B.IsSymm) (hsep : B.SeparatingLeft)
    (C D : X →ₗ[K] V) :
    (∃ Q : V ≃ₗ[K] V,
      (∀ x, Q (C x) = D x) ∧ (∀ v w, B (Q v) (Q w) = B v w)) ↔
      LinearMap.ker C = LinearMap.ker D ∧
        ∀ x y, B (C x) (C y) = B (D x) (D y) := by
  constructor
  · rintro ⟨Q, hQ, hpres⟩
    constructor
    · ext x
      simp only [LinearMap.mem_ker]
      rw [← hQ x]
      exact Q.map_eq_zero_iff.symm
    · intro x y
      rw [← hQ x, ← hQ y, hpres]
  · rintro ⟨hker, hgram⟩
    obtain ⟨e, he, hiso⟩ :=
      Problem18GeneralPairingRecovery20260929.exists_range_equiv_preserving_pairing
        C D (fun v w => B v w) hker hgram
    let f := D.range.subtype.comp e.toLinearMap
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    obtain ⟨Q, hQ, hext⟩ :=
      hermitian_witt_extension hcard hstar B hB hsep C.range f hf
        (fun u v => (hiso u v).symm)
    refine ⟨Q, ?_, hQ⟩
    intro x
    have hx := hext ⟨C x, LinearMap.mem_range_self C x⟩
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, he x,
      Submodule.subtype_apply] using hx

end Problem18HermitianFullWitt20260930
end

-- Module 15/1686: Mathproof.Meta.Problem18Assembly20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Rectangular unitary tensor recovery for Problem 1.8

For an arbitrary rectangular tensor whose middle flattening has full row rank,
a single Gram test exactly decides whether two specified outer unitary factors
extend to an isomorphism. This generalizes the earlier cubic criterion without
importing the large historical TI module. Rank-free recovery and source-density
remain separate formalization targets.
-/

namespace Problem18Assembly

open Matrix
variable {K : Type*} [Field K] [StarRing K]
variable {a b c : ℕ}

def IsUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) : Prop := Pᴴ * P = 1

private theorem unitary_mul_conjTranspose_m0014 {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n K} (hP : IsUnitary P) : P * Pᴴ = 1 :=
  mul_eq_one_comm.mp hP

private theorem unitary_transpose_m0014 {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hP : IsUnitary P) :
    IsUnitary P.transpose := by
  have h := congrArg Matrix.transpose (unitary_mul_conjTranspose_m0014 hP)
  simpa [IsUnitary, Matrix.transpose_mul, Matrix.conjTranspose,
    Matrix.transpose_map] using h

private theorem unitary_kronecker_m0014 {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m K) (Q : Matrix n n K)
    (hP : IsUnitary P) (hQ : IsUnitary Q) :
    IsUnitary (Matrix.kronecker P Q) := by
  unfold IsUnitary at *
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hP, hQ, Matrix.one_kronecker_one]

private theorem matrix_rightInverse_exists_m0014
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (X : Matrix i j K) (hX : X.rank = Fintype.card i) :
    ∃ E : Matrix j i K, X * E = 1 := by
  have hr : (Matrix.toLin' X).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply']
    change X.rank = Module.finrank K (i → K)
    simpa only [Module.finrank_pi] using hX
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' X) hr
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

private theorem gram_recovery_from_source_m0014
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (X Y : Matrix i j K) (E : Matrix j i K)
    (hE : X * E = 1) (hg : Xᴴ * X = Yᴴ * Y) :
    IsUnitary (Y * E) ∧ (Y * E) * X = Y := by
  have hQ : (Y * E)ᴴ * (Y * E) = 1 := by
    calc
      (Y * E)ᴴ * (Y * E) = Eᴴ * (Yᴴ * Y) * E := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Eᴴ * (Xᴴ * X) * E := by rw [hg]
      _ = (X * E)ᴴ * (X * E) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE]; simp
  have hF : Y * (E * (Y * E)ᴴ) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hQ
  have hFy : (E * (Y * E)ᴴ)ᴴ * Yᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_one]
  have hy : Y = (E * (Y * E)ᴴ)ᴴ * (Xᴴ * X) := by
    rw [hg, ← Matrix.mul_assoc, hFy, Matrix.one_mul]
  refine ⟨hQ, ?_⟩
  calc
    (Y * E) * X = (((E * (Y * E)ᴴ)ᴴ * (Xᴴ * X)) * E) * X := by rw [← hy]
    _ = (E * (Y * E)ᴴ)ᴴ * Xᴴ * (X * E) * X := by
      simp only [Matrix.mul_assoc]
    _ = (E * (Y * E)ᴴ)ᴴ * (Xᴴ * X) := by
      rw [hE, Matrix.mul_one, Matrix.mul_assoc]
    _ = Y := hy.symm

abbrev RectTensor (a b c : ℕ) (K : Type*) :=
  Matrix (Fin c) (Fin a × Fin b) K

def rectAction (P : Matrix (Fin a) (Fin a) K)
    (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K)
    (A : RectTensor a b c K) : RectTensor a b c K :=
  R * A * (Matrix.kronecker P Q).transpose

def RectUnitaryEquivalent (A B : RectTensor a b c K) : Prop :=
  ∃ (P : Matrix (Fin a) (Fin a) K)
    (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K),
    IsUnitary P ∧ IsUnitary Q ∧ IsUnitary R ∧ rectAction P Q R A = B

end Problem18Assembly
end

-- Module 16/1686: Mathproof.Meta.Problem18UnitaryFinalFactor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Rank-free unitary matrix recovery from the existing finite Hermitian Witt theorem.
These are exact algebraic criteria; no runtime bound is asserted. -/
namespace Mathproof.Problem18UnitaryFinalFactor20260930
open Matrix
open Problem18Assembly
variable {K : Type*} [Field K] [Fintype K] [StarRing K]

noncomputable def standardHermitian (n : ℕ) :
    (Fin n → K) →ₛₗ[starRingEnd K] (Fin n → K) →ₗ[K] K :=
  (1 : Matrix (Fin n) (Fin n) K).toLinearMap₂'Aux (starRingEnd K) (RingHom.id K)

theorem standardHermitian_apply {n : ℕ} (x y : Fin n → K) :
    standardHermitian n x y = star x ⬝ᵥ y := by
  simp [standardHermitian, Matrix.toLinearMap₂'Aux, LinearMap.mk₂'ₛₗ_apply,
    Matrix.one_apply, dotProduct, mul_comm, starRingEnd_apply]

theorem standardHermitian_symm (n : ℕ) : (standardHermitian (K := K) n).IsSymm := by
  constructor
  intro x y
  simp only [standardHermitian_apply, starRingEnd_apply]
  exact (Matrix.star_dotProduct y x).symm

theorem standardHermitian_separating (n : ℕ) :
    (standardHermitian (K := K) n).SeparatingLeft := by
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  simpa [standardHermitian_apply] using h

theorem standardHermitian_pullback {n : ℕ} {ι : Type*} [Fintype ι]
    (C : Matrix (Fin n) ι K) (x y : ι → K) :
    standardHermitian n (C *ᵥ x) (C *ᵥ y) = star x ⬝ᵥ ((Cᴴ*C) *ᵥ y) := by
  rw [standardHermitian_apply, Matrix.star_mulVec]
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

theorem gram_eq_iff_pairing_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C D : Matrix (Fin n) ι K) :
    (∀ x y, standardHermitian n (C *ᵥ x) (C *ᵥ y) =
      standardHermitian n (D *ᵥ x) (D *ᵥ y)) ↔ Cᴴ*C=Dᴴ*D := by
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rw [standardHermitian_pullback, standardHermitian_pullback] at hij
    simpa using hij
  · intro h x y
    simp only [standardHermitian_pullback, h]

noncomputable def unitaryEquiv {n : ℕ} (R : Matrix (Fin n) (Fin n) K)
    (hR : IsUnitary R) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  { R.toLin' with
    invFun := Rᴴ.toLin'
    left_inv := by
      intro x
      change Rᴴ *ᵥ (R *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, (show Rᴴ * R = 1 from hR), Matrix.one_mulVec]
    right_inv := by
      intro x
      change R *ᵥ (Rᴴ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, (show R * Rᴴ = 1 from mul_eq_one_comm.mp hR), Matrix.one_mulVec] }

theorem unitaryEquiv_preserves {n : ℕ} (R : Matrix (Fin n) (Fin n) K)
    (hR : IsUnitary R) (x y : Fin n → K) :
    standardHermitian n (unitaryEquiv R hR x) (unitaryEquiv R hR y) =
      standardHermitian n x y := by
  change standardHermitian n (R *ᵥ x) (R *ᵥ y) = _
  rw [standardHermitian_pullback, (show Rᴴ * R = 1 from hR),
    Matrix.one_mulVec, standardHermitian_apply]

variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

/-- No regularity or full-row-rank promise is needed. -/
theorem final_unitary_factor_iff
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C D : Matrix (Fin n) ι K) :
    (∃ R : Matrix (Fin n) (Fin n) K, IsUnitary R ∧ R*C = D) ↔
      LinearMap.ker C.toLin' = LinearMap.ker D.toLin' ∧ Cᴴ*C=Dᴴ*D := by
  have hw := Problem18HermitianFullWitt20260930.hermitian_recovery_iff
    hcard hstar (standardHermitian n) (standardHermitian_symm n)
      (standardHermitian_separating n) C.toLin' D.toLin'
  have hg := gram_eq_iff_pairing_eq C D
  change (∀ x y, standardHermitian n (C.toLin' x) (C.toLin' y) =
    standardHermitian n (D.toLin' x) (D.toLin' y)) ↔ _ at hg
  rw [hg] at hw
  rw [← hw]
  constructor
  · rintro ⟨R, hR, hRD⟩
    refine ⟨unitaryEquiv R hR, ?_, unitaryEquiv_preserves R hR⟩
    intro x
    change R *ᵥ (C *ᵥ x) = D *ᵥ x
    rw [Matrix.mulVec_mulVec, hRD]
  · rintro ⟨Q, hQ, hform⟩
    let R := Q.toLinearMap.toMatrix'
    have hRx (x : Fin n → K) : R *ᵥ x = Q x := by
      change (Matrix.toLin' Q.toLinearMap.toMatrix') x = Q x
      rw [Matrix.toLin'_toMatrix']
      rfl
    have hR : IsUnitary R := by
      have hg := (gram_eq_iff_pairing_eq R (1 : Matrix (Fin n) (Fin n) K)).mp
        (by
          intro x y
          simpa only [hRx, Matrix.one_mulVec] using hform x y)
      simpa [IsUnitary] using hg
    refine ⟨R, hR, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    change (Matrix.toLin' Q.toLinearMap.toMatrix').comp C.toLin' = D.toLin'
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact hQ x

end Mathproof.Problem18UnitaryFinalFactor20260930
end

