/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0009

@[expose] public section
set_option linter.all false

-- Module 17/1686: Mathproof.Meta.Problem18FiniteIrreducibleAlgebra20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# The finite irreducible algebra dependency for Problem 1.8
Reuse Schur, Jacobson density and Wedderburn's little theorem from Mathlib.
The scalar field is the actual commutant, not an assumed algebraic closure.
-/
namespace Problem18FiniteIrreducibleAlgebra20260929

universe u v

variable (A : Type u) (V : Type v) [Ring A] [AddCommGroup V] [Module A V]
  [Finite V] [IsSimpleModule A V]

@[instance_reducible] noncomputable def commutantField : Field (Module.End A V) := by
  classical
  let : Finite (Module.End A V) := Finite.of_injective
    (fun f : Module.End A V => (f : V → V)) DFunLike.coe_injective
  exact littleWedderburn _

theorem commutant_mul_comm (f g : Module.End A V) : f * g = g * f := by
  let := commutantField A V
  exact mul_comm f g

theorem finite_density :
    Function.Surjective (Module.toModuleEnd (Module.End A V) (S := A) V) := by
  exact Module.Finite.toModuleEnd_moduleEnd_surjective

noncomputable def faithfulActionEquiv [FaithfulSMul A V] :
    A ≃+* Module.End (Module.End A V) V :=
  RingEquiv.ofBijective (Module.toModuleEnd (Module.End A V) (S := A) V)
    ⟨fun _ _ h => eq_of_smul_eq_smul fun v => DFunLike.congr_fun h v,
      finite_density A V⟩

@[simp] theorem faithfulActionEquiv_apply [FaithfulSMul A V] (a : A) (v : V) :
    faithfulActionEquiv A V a v = a • v := rfl

end Problem18FiniteIrreducibleAlgebra20260929
end

-- Module 18/1686: Mathproof.Meta.Problem18MatrixAlgebraClassification20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Finite matrix-algebra classification interfaces for Problem 1.8

The direct route is Section 7 of Kravchenko--Mazur--Petrenko,
arXiv:1001.2873. All subalgebras are unital over the displayed base field.
-/
namespace Problem18MatrixAlgebraClassification20260929

universe u v
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The full algebra preserving a specified subspace. -/
def stabilizerAlgebra (W : Submodule K V) : Subalgebra K (Module.End K V) where
  carrier := {f | ∀ x ∈ W, f x ∈ W}
  zero_mem' := by intro x hx; exact W.zero_mem
  one_mem' := by intro x hx; exact hx
  add_mem' := by intro f g hf hg x hx; exact W.add_mem (hf x hx) (hg x hx)
  mul_mem' := by intro f g hf hg x hx; exact hf (g x) (hg x hx)
  algebraMap_mem' := by intro a x hx; exact W.smul_mem a hx

theorem stabilizerAlgebra_ne_top [Nontrivial V] (W : Submodule K V)
    (hW : W ≠ ⊥) (hW' : W ≠ ⊤) : stabilizerAlgebra W ≠ ⊤ := by
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.mp hW
  obtain ⟨y, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hW')
  obtain ⟨f, hf⟩ := IsSimpleModule.toSpanSingleton_surjective
    (Module.End K V) hx0 y
  intro h
  have hm : f ∈ stabilizerAlgebra W := h.symm ▸ Algebra.mem_top
  exact hy.2 (hf ▸ hm x hx)

/-- An endomorphism commuting with B is automatically linear over B. -/
def commutantEquiv (B : Subalgebra K (Module.End K V)) :
    Module.End B V ≃+* Subalgebra.centralizer K (B : Set (Module.End K V)) where
  toFun f := ⟨f.restrictScalars K, by
    intro b hb
    ext x
    exact (f.map_smul (⟨b, hb⟩ : B) x).symm⟩
  invFun f := {
    toFun := f.1
    map_add' := f.1.map_add
    map_smul' := fun b x => by
      exact (LinearMap.congr_fun (f.2 b.1 b.2) x).symm }
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_mul' f g := by ext x; rfl
  map_add' f g := by ext x; rfl

/-- Finite Jacobson density in the ambient base-field endomorphism algebra. -/
theorem bicentralizer_eq [Finite V] (B : Subalgebra K (Module.End K V))
    [IsSimpleModule B V] :
    Subalgebra.centralizer K
      (Subalgebra.centralizer K (B : Set (Module.End K V)) :
        Set (Module.End K V)) = B := by
  apply le_antisymm
  · intro f hf
    let g : Module.End (Module.End B V) V := {
      toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        exact (LinearMap.congr_fun (hf _ (commutantEquiv B c).2) x).symm }
    obtain ⟨b, hb⟩ := Problem18FiniteIrreducibleAlgebra20260929.finite_density B V g
    have heq : (b : Module.End K V) = f := by
      ext x
      exact LinearMap.congr_fun hb x
    exact heq ▸ b.property
  · exact Subalgebra.le_centralizer_centralizer K

/-- A finite irreducible algebra with only scalar commuting maps is the full
endomorphism algebra. This is a sufficient generation criterion. -/
theorem eq_top_of_irreducible_scalar_commutant [Finite V]
    (B : Subalgebra K (Module.End K V)) [IsSimpleModule B V]
    (h : Subalgebra.centralizer K (B : Set (Module.End K V)) = ⊥) : B = ⊤ := by
  rw [← bicentralizer_eq B, h]
  apply top_unique
  intro f hf g hg
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp hg
  exact Algebra.commutes a f

theorem isSimple_of_no_invariant [Nontrivial V]
    (B : Subalgebra K (Module.End K V))
    (h : ∀ W : Submodule K V, B ≤ stabilizerAlgebra W → W = ⊥ ∨ W = ⊤) :
    IsSimpleModule B V where
  eq_bot_or_eq_top W := by
    have hw := h (W.restrictScalars K) (by
      intro b hb x hx
      exact W.smul_mem (⟨b, hb⟩ : B) hx)
    rcases hw with hw | hw
    · left
      ext x
      exact SetLike.ext_iff.mp hw x
    · right
      ext x
      exact SetLike.ext_iff.mp hw x

/-- Any reducible maximal algebra is exactly a full subspace stabilizer. -/
theorem maximal_reducible_stabilizer [Nontrivial V]
    (B : Subalgebra K (Module.End K V)) (hB : IsCoatom B)
    (h : ¬ IsSimpleModule B V) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ B = stabilizerAlgebra W := by
  by_contra hn
  apply h
  apply isSimple_of_no_invariant B
  intro W hW
  by_cases hw : W = ⊥
  · exact Or.inl hw
  · right
    by_contra hw'
    have heq := (hB.le_iff_eq (stabilizerAlgebra_ne_top W hw hw')).mp hW
    exact hn ⟨W, hw, hw', heq.symm⟩

theorem centralizer_adjoin_pair (f g h : Module.End K V) :
    h ∈ Subalgebra.centralizer K
      (Algebra.adjoin K ({f, g} : Set (Module.End K V)) : Set (Module.End K V)) ↔
      Commute h f ∧ Commute h g := by
  constructor
  · intro hh
    constructor
    · exact (hh f (Algebra.subset_adjoin (by simp))).symm
    · exact (hh g (Algebra.subset_adjoin (by simp))).symm
  · rintro ⟨hf, hg⟩
    have hab : Algebra.adjoin K ({f, g} : Set (Module.End K V)) ≤
        Subalgebra.centralizer K ({h} : Set (Module.End K V)) := by
      apply Algebra.adjoin_le
      intro a ha
      rcases ha with rfl | ha
      · intro b hb
        have : b = h := Set.mem_singleton_iff.mp hb
        subst b
        exact hf
      · have : a = g := Set.mem_singleton_iff.mp ha
        subst a
        intro b hb
        have : b = h := Set.mem_singleton_iff.mp hb
        subst b
        exact hg
    intro a ha
    exact (hab ha h (by simp)).symm

/-- Embed the actual commutant without changing the underlying functions. -/
def commutantAlgHom (B : Subalgebra K (Module.End K V)) :
    Module.End B V →ₐ[K] Module.End K V where
  toRingHom := (Subalgebra.val _).toRingHom.comp (commutantEquiv B).toRingHom
  commutes' a := by ext x; rfl

theorem commutantAlgHom_injective (B : Subalgebra K (Module.End K V)) :
    Function.Injective (commutantAlgHom B) := by
  intro f g h
  ext x
  exact LinearMap.congr_fun h x

theorem centralizer_singleton_ne_top (f : Module.End K V)
    (hf : ∀ a : K, f ≠ algebraMap K (Module.End K V) a) :
    Subalgebra.centralizer K ({f} : Set (Module.End K V)) ≠ ⊤ := by
  intro h
  have hc : f ∈ Subalgebra.center K (Module.End K V) :=
    (Subalgebra.centralizer_eq_top_iff_subset K).mp h (by simp)
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff K).mp hc
  exact hf a ha

/-- For a maximal algebra, any nonscalar element of its commutant already
cuts out the algebra exactly. -/
theorem maximal_eq_centralizer (B : Subalgebra K (Module.End K V))
    (hB : IsCoatom B) (f : Module.End K V)
    (hf : f ∈ Subalgebra.centralizer K (B : Set (Module.End K V)))
    (hscalar : ∀ a : K, f ≠ algebraMap K (Module.End K V) a) :
    B = Subalgebra.centralizer K ({f} : Set (Module.End K V)) := by
  apply ((hB.le_iff_eq (centralizer_singleton_ne_top f hscalar)).mp ?_).symm
  intro b hb a ha
  have : a = f := Set.mem_singleton_iff.mp ha
  subst a
  exact (hf b hb).symm

/-- The density equivalence also respects the original base field. -/
noncomputable def commutantActionAlgEquiv [Finite V]
    (B : Subalgebra K (Module.End K V)) [IsSimpleModule B V] :
    B ≃ₐ[K] Module.End (Module.End B V) V := {
  Problem18FiniteIrreducibleAlgebra20260929.faithfulActionEquiv B V with
  commutes' a := by ext x; rfl }

/-- Exact dimension identity used to count the extension-field family. -/
theorem irreducible_dimension_identity [Finite V]
    (B : Subalgebra K (Module.End K V)) [IsSimpleModule B V] :
    Module.finrank K (Module.End B V) * Module.finrank K B =
      Module.finrank K V ^ 2 := by
  let := Problem18FiniteIrreducibleAlgebra20260929.commutantField B V
  let : Finite (Module.End B V) := Finite.of_injective
    (fun g : Module.End B V => (g : V → V)) DFunLike.coe_injective
  have hB : Module.finrank K B =
      Module.finrank (Module.End B V) V * Module.finrank K V :=
    (commutantActionAlgEquiv B).toLinearEquiv.finrank_eq.trans
      (Module.finrank_linearMap (Module.End B V) K V V)
  rw [hB, ← mul_assoc, Module.finrank_mul_finrank K (Module.End B V) V, pow_two]

/-- The extension-field degree divides the original vector-space dimension. -/
theorem commutant_degree_dvd [Finite V]
    (B : Subalgebra K (Module.End K V)) [IsSimpleModule B V] :
    Module.finrank K (Module.End B V) ∣ Module.finrank K V := by
  let := Problem18FiniteIrreducibleAlgebra20260929.commutantField B V
  exact Module.finrank_dvd_finrank_right K (Module.End B V) V

/-- A proper irreducible algebra has a genuinely larger scalar field. -/
theorem commutant_degree_ne_one [Finite V]
    (B : Subalgebra K (Module.End K V)) [IsSimpleModule B V] (hB : B ≠ ⊤) :
    Module.finrank K (Module.End B V) ≠ 1 := by
  let := Problem18FiniteIrreducibleAlgebra20260929.commutantField B V
  let : Finite (Module.End B V) := Finite.of_injective
    (fun g : Module.End B V => (g : V → V)) DFunLike.coe_injective
  intro hd
  apply hB
  apply eq_top_of_irreducible_scalar_commutant B
  apply le_antisymm
  · intro f hf
    let g := (commutantEquiv B).symm ⟨f, hf⟩
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Module.End B V) one_ne_zero).mp hd g
    apply Algebra.mem_bot.mpr
    refine ⟨a, ?_⟩
    ext x
    exact congrArg (fun e : Module.End B V => e x) ha
  · exact bot_le

end Problem18MatrixAlgebraClassification20260929
end

-- Module 19/1686: Mathproof.Meta.Problem18GenerationCounting20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The finite counting step of Sercombe--Shalev, Section 3, Equation (4).
This establishes the actual cover of all nongenerating pairs and its cardinal
bound; the numerical estimate of the maximal-subalgebra sum is separate. -/
namespace Problem18GenerationCounting20260929
open scoped BigOperators
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

instance [Finite V] : Finite (Module.End K V) :=
  Finite.of_injective (fun f : Module.End K V => (f : V → V)) DFunLike.coe_injective

instance [Finite V] : Finite (Subalgebra K (Module.End K V)) :=
  Finite.of_injective (fun B : Subalgebra K (Module.End K V) =>
    (B : Set (Module.End K V))) SetLike.coe_injective

variable {K V}

end Problem18GenerationCounting20260929
end

-- Module 20/1686: Mathproof.Meta.Problem18StabilizerCounting20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18StabilizerCounting20260929
open Problem18MatrixAlgebraClassification20260929
def obstruction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) :
    Module.End K V →ₗ[K] (W →ₗ[K] V ⧸ W) where
  toFun f := W.mkQ.comp (f.comp W.subtype)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp
theorem problem18_obstruction_kernel : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V), LinearMap.ker (Problem18StabilizerCounting20260929.obstruction W) = (Problem18MatrixAlgebraClassification20260929.stabilizerAlgebra W).toSubmodule := by
  intro K V _ _ _ W
  ext f
  change (Problem18StabilizerCounting20260929.obstruction W) f = 0 ↔ ∀ x ∈ W, f x ∈ W
  constructor
  · intro h x hx
    have hh := LinearMap.congr_fun h (⟨x, hx⟩ : W)
    exact (Submodule.Quotient.mk_eq_zero W).mp hh
  · intro h
    ext x
    exact (Submodule.Quotient.mk_eq_zero W).mpr (h x x.property)

theorem problem18_obstruction_surjective : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V), Function.Surjective (Problem18StabilizerCounting20260929.obstruction W) := by
  intro K V _ _ _ W g
  obtain ⟨r, hr⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  obtain ⟨f, hf⟩ := (r.comp g).exists_extend
  refine ⟨f, ?_⟩
  change W.mkQ.comp (f.comp W.subtype) = g
  rw [hf, ← LinearMap.comp_assoc, hr, LinearMap.id_comp]

/-- Exact codimension of the algebra preserving a subspace. -/
theorem stabilizer_dimension {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) :
    Module.finrank K (stabilizerAlgebra W) +
      Module.finrank K W * (Module.finrank K V - Module.finrank K W) =
      Module.finrank K V ^ 2 := by
  have h := (obstruction W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (problem18_obstruction_surjective W),
    finrank_top, problem18_obstruction_kernel,
    Subalgebra.finrank_toSubmodule, Module.finrank_linearMap,
    Module.finrank_linearMap, Submodule.finrank_quotient] at h
  simpa [pow_two, add_comm] using h

/-- The full stabilizer has q^(n^2-k(n-k)) elements. -/
theorem stabilizer_cardinality {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) :
    Nat.card (stabilizerAlgebra W) =
      Nat.card K ^ (Module.finrank K V ^ 2 -
        Module.finrank K W * (Module.finrank K V - Module.finrank K W)) := by
  rw [Module.natCard_eq_pow_finrank (K := K)]
  exact congrArg (fun n => Nat.card K ^ n)
    (Nat.eq_sub_of_add_eq (stabilizer_dimension W))

end Problem18StabilizerCounting20260929
end

-- Module 21/1686: Mathproof.Meta.Problem18SubspaceCountNarrow20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact proof lift from FiniteFieldOrthogonalUnitaryTI.lean lines 6717–6787,
with only import and namespace changes. -/

namespace Mathproof.Problem18SubspaceCountNarrow20260929

variable {K : Type*} [Field K]
/-- Independent tuples are partitioned by their spans. -/
def independentSpan {V : Type*} [AddCommGroup V] [Module K V] (k : ℕ) :
    {v : Fin k → V // LinearIndependent K v} →
      {W : Submodule K V // Module.finrank K W = k} :=
  fun v => ⟨Submodule.span K (Set.range v.val), by
    rw [finrank_span_eq_card v.property, Fintype.card_fin]⟩

/-- A span fiber is exactly the independent tuples in that subspace. -/
noncomputable def independentSpanFiberEquiv {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (k : ℕ)
    (W : {W : Submodule K V // Module.finrank K W = k}) :
    {v : {v : Fin k → V // LinearIndependent K v} // independentSpan k v = W} ≃
      {v : Fin k → W.val // LinearIndependent K v} := by
  let e : {v : Fin k → W.val // LinearIndependent K (Subtype.val ∘ v)} ≃
      {v : Fin k → W.val // LinearIndependent K v} :=
    Equiv.subtypeEquivRight fun v => ⟨fun h => LinearIndependent.of_comp W.val.subtype h,
      fun h => h.map' W.val.subtype (Submodule.ker_subtype W.val)⟩
  refine (Equiv.ofBijective ?_ ⟨?_, ?_⟩).trans e
  · rintro ⟨⟨v, hv⟩, hvW⟩
    have heq : Submodule.span K (Set.range v) = W.val := congrArg Subtype.val hvW
    refine ⟨fun i => ⟨v i, ?_⟩, hv⟩
    rw [← heq]
    exact Submodule.subset_span (Set.mem_range_self i)
  · rintro ⟨⟨v, hv⟩, hvW⟩ ⟨⟨w, hw⟩, hwW⟩ heq
    simp only [Subtype.mk.injEq] at heq ⊢
    funext i
    exact congrArg Subtype.val (congrFun heq i)
  · rintro ⟨w, hw⟩
    let v : Fin k → V := Subtype.val ∘ w
    have hv : LinearIndependent K v := hw
    have hs : Submodule.span K (Set.range v) = W.val := by
      have hl : Submodule.span K (Set.range v) ≤ W.val := by
        apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        exact (w i).property
      apply Submodule.eq_of_le_of_finrank_eq hl
      rw [finrank_span_eq_card hv, Fintype.card_fin, W.property]
    refine ⟨⟨⟨v, hv⟩, Subtype.ext hs⟩, ?_⟩
    apply Subtype.ext
    funext i
    rfl

/-- Exact basis multiplicity in every span fiber. -/
theorem independentSpan_fiber_card {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] [Fintype K] (k : ℕ)
    (W : {W : Submodule K V // Module.finrank K W = k}) :
    Nat.card {v : {v : Fin k → V // LinearIndependent K v} // independentSpan k v = W} =
      ∏ a : Fin k, (Fintype.card K ^ k - Fintype.card K ^ a.val) := by
  have : Finite V := Module.finite_of_finite (R := K) (M := V)
  rw [Nat.card_congr (independentSpanFiberEquiv k W)]
  simpa only [W.property] using
    (card_linearIndependent (K := K) (V := W.val) (by rw [W.property]))

/-- Exact finite Grassmannian count, without introducing q-binomial notation. -/
theorem subspace_card_mul_bases [Fintype K] {n k : ℕ} (hk : k ≤ n) :
    Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = k} *
      (∏ a : Fin k, (Fintype.card K ^ k - Fintype.card K ^ a.val)) =
      ∏ a : Fin k, (Fintype.card K ^ n - Fintype.card K ^ a.val) := by
  classical
  let f := independentSpan (K := K) (V := Fin n → K) k
  have he := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  have hf (W : {W : Submodule K (Fin n → K) // Module.finrank K W = k}) :=
    independentSpan_fiber_card k W
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma] at he hf
  dsimp only [f] at he
  simp_rw [hf] at he
  have hc := card_linearIndependent (K := K) (V := Fin n → K)
    (show k ≤ Module.finrank K (Fin n → K) by simpa using hk)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Nat.card_eq_fintype_card] at hc
  simpa [f, Finset.sum_const] using he.trans hc

end Mathproof.Problem18SubspaceCountNarrow20260929
end

-- Module 22/1686: Mathproof.Meta.Problem18FiniteProducts20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform elementary product bounds for the normalized orders of general
linear groups over finite fields. These estimates are sufficient arithmetic
inputs for a proposed nondegenerate-image density argument; no classical-group
order or orbit formula is assumed here. -/

namespace Mathproof.Problem18FiniteProducts20260929

open Finset

noncomputable def glFactor (q : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - (q⁻¹) ^ (i + 1))

private theorem product_quarter_succ_aux
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (n : ℕ) :
    1 / 4 + t ^ (n + 2) ≤
      ∏ i ∈ range (n + 1), (1 - t ^ (i + 1)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_succ, pow_zero, one_mul, prod_range_succ,
      prod_range_zero, one_mul]
    have hsq : t ^ 2 ≤ t / 2 := by
      have h := mul_nonneg ht0 (show 0 ≤ 1 / 2 - t by linarith)
      nlinarith
    nlinarith
  | succ n ih =>
    have ht1 : t ≤ 1 := by linarith
    have hx0 : 0 ≤ t ^ (n + 2) := pow_nonneg ht0 _
    have hx1 : t ^ (n + 2) ≤ 1 / 4 := by
      calc
        t ^ (n + 2) = t ^ n * t ^ 2 := by rw [pow_add]
        _ ≤ 1 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) (pow_nonneg ht0 _)
        _ ≤ 1 / 4 := by
          have h := mul_nonneg (show 0 ≤ 1 / 2 - t by linarith)
            (show 0 ≤ 1 / 2 + t by linarith)
          nlinarith
    have hfactor : 0 ≤ 1 - t ^ (n + 2) := by linarith
    have haux : 0 ≤ t ^ (n + 2) *
        (3 / 4 - t - t ^ (n + 2)) := by
      apply mul_nonneg hx0
      linarith
    have hstep : 1 / 4 + t ^ (n + 3) ≤
        (1 / 4 + t ^ (n + 2)) * (1 - t ^ (n + 2)) := by
      have hpow : t ^ (n + 3) = t ^ (n + 2) * t := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
      rw [hpow]
      nlinarith [haux]
    calc
      _ ≤ (1 / 4 + t ^ (n + 2)) * (1 - t ^ (n + 2)) := hstep
      _ ≤ (∏ i ∈ range (n + 1), (1 - t ^ (i + 1))) *
          (1 - t ^ (n + 2)) :=
        mul_le_mul_of_nonneg_right ih hfactor
      _ = _ := by simp [prod_range_succ, add_assoc]

/-- Every field size at least two gives a uniform one-quarter lower bound
for the normalized full-rank square-matrix product. -/
theorem glFactor_lower_quarter (q : ℝ) (hq : 2 ≤ q) (m : ℕ) :
    1 / 4 ≤ glFactor q m := by
  cases m with
  | zero =>
    norm_num [glFactor]
  | succ n =>
    have hq0 : q ≠ 0 := by linarith
    have ht0 : 0 ≤ q⁻¹ := by positivity
    have ht : q⁻¹ ≤ 1 / 2 := by
      have hmul : 0 ≤ (q - 2) * q⁻¹ := mul_nonneg (by linarith) ht0
      have hcancel : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
      nlinarith
    have hp := product_quarter_succ_aux q⁻¹ ht0 ht n
    have hpow : 0 ≤ (q⁻¹) ^ (n + 2) := pow_nonneg ht0 _
    unfold glFactor
    linarith

end Mathproof.Problem18FiniteProducts20260929
end

-- Module 23/1686: Mathproof.Meta.Problem18RankDensity20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A narrow source for exact full-row-rank probability and its uniform
finite-product lower bound. The count uses Mathlib's cardinality of independent
tuples and does not import the large historical tensor module. -/

namespace Mathproof.Problem18RankDensity20260929

open Finset
open Mathproof.Problem18FiniteProducts20260929

variable {K : Type*} [Field K] [Fintype K]

set_option backward.isDefEq.respectTransparency false in
private theorem full_row_rank_iff_independent_m0022 {d n : ℕ}
    (M : Matrix (Fin d) (Fin n) K) :
    M.rank = d ↔ LinearIndependent K M := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_fin, Set.finrank]
  change M.rank = d ↔ d = Module.finrank K (Submodule.span K (Set.range M.row))
  rw [← Matrix.rank_eq_finrank_span_row]
  exact eq_comm

/-- Exact full-row-rank count over a finite field. -/
theorem fullRowRank_card {d n : ℕ} (hd : d ≤ n) :
    Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} =
      ∏ a : Fin d, (Fintype.card K ^ n - Fintype.card K ^ a.val) := by
  let e : {M : Matrix (Fin d) (Fin n) K // M.rank = d} ≃
      {M : Fin d → Fin n → K // LinearIndependent K M} :=
    Equiv.subtypeEquivRight (fun M => full_row_rank_iff_independent_m0022 M)
  rw [Nat.card_congr e]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    (card_linearIndependent (K := K) (V := Fin n → K)
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hd))

/-- Exact probability as a product of row-extension success factors. -/
theorem fullRowRank_probability {d n : ℕ} (hd : d ≤ n) :
    (Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} : ℝ) /
      Nat.card (Matrix (Fin d) (Fin n) K) =
      ∏ a : Fin d,
        (1 - (Fintype.card K : ℝ) ^ a.val / (Fintype.card K : ℝ) ^ n) := by
  rw [fullRowRank_card hd]
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn (a : Fin d) : Fintype.card K ^ a.val ≤ Fintype.card K ^ n := by
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt a.isLt |>.trans hd)
  have hcard : Nat.card (Matrix (Fin d) (Fin n) K) =
      Fintype.card K ^ (d * n) := by
    simp [Matrix, Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm]
  rw [hcard, Nat.cast_prod, Nat.cast_pow]
  have he : (Fintype.card K : ℝ) ^ (d * n) =
      ∏ _a : Fin d, (Fintype.card K : ℝ) ^ n := by
    simp [← pow_mul, Nat.mul_comm]
  rw [he, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [Nat.cast_sub (hn a), Nat.cast_pow, Nat.cast_pow]
  field_simp

private theorem glFactor_eq_squareProduct
    (q : ℝ) (hq : 0 < q) (d : ℕ) :
    glFactor q d = ∏ a : Fin d, (1 - q ^ a.val / q ^ d) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  unfold glFactor
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => 1 - q ^ j / q ^ d) d]
  rw [← Finset.prod_range_reflect (fun j : ℕ => 1 - q ^ j / q ^ d) d]
  apply Finset.prod_congr rfl
  intro j hj
  have hjd : j < d := Finset.mem_range.mp hj
  have hle : d - 1 - j ≤ d := by omega
  have hsub : d - (d - 1 - j) = j + 1 := by omega
  rw [← hsub, inv_pow_sub₀ hq0 hle]
  ring

/-- The exact full-row-rank source fraction for every rectangular d-by-n
matrix is at least the square GL normalization product. -/
theorem fullRowRank_density_ge_glFactor {d n : ℕ} (hd : d ≤ n) :
    glFactor (Fintype.card K : ℝ) d ≤
      (Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} : ℝ) /
        Nat.card (Matrix (Fin d) (Fin n) K) := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : 1 ≤ q := by
    dsimp [q]
    have h : (1 : ℝ) < Fintype.card K := by
      exact_mod_cast Fintype.one_lt_card (α := K)
    exact h.le
  rw [glFactor_eq_squareProduct q hq]
  rw [fullRowRank_probability hd]
  apply Finset.prod_le_prod₀
  · intro a _
    have hpow : q ^ a.val ≤ q ^ d :=
      pow_le_pow_right₀ hq1 (Nat.le_of_lt a.isLt)
    have hqpow : 0 < q ^ d := pow_pos hq _
    have hdiv : q ^ a.val / q ^ d ≤ 1 := (div_le_one hqpow).2 hpow
    linarith
  · intro a _
    have hpow : q ^ d ≤ q ^ n := pow_le_pow_right₀ hq1 hd
    have hdiv : q ^ a.val / q ^ n ≤ q ^ a.val / q ^ d :=
      div_le_div_of_nonneg_left (pow_nonneg hq.le _) (pow_pos hq _) hpow
    linarith

/-- Absolute full-row-rank density over every finite field, including
characteristic two. -/
theorem fullRowRank_density_ge_quarter {d n : ℕ} (hd : d ≤ n) :
    (1 / 4 : ℝ) ≤
      (Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} : ℝ) /
        Nat.card (Matrix (Fin d) (Fin n) K) := by
  have hq : (2 : ℝ) ≤ Fintype.card K := by
    have hn : 2 ≤ Fintype.card K := by
      have h := Fintype.one_lt_card (α := K)
      omega
    exact_mod_cast hn
  exact (glFactor_lower_quarter _ hq d).trans
    (fullRowRank_density_ge_glFactor hd)

end Mathproof.Problem18RankDensity20260929
end

-- Module 24/1686: Mathproof.Meta.Problem18Grassmann20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A field-uniform Grassmannian count for the random-annihilator intersection tail. -/

namespace Mathproof.Problem18Grassmann20260929

open Mathproof.Problem18SubspaceCountNarrow20260929
open Mathproof.Problem18RankDensity20260929

variable {K : Type*} [Field K] [Fintype K]

/-- Every finite-field Grassmannian has at most four times its leading q-power,
including the binary field. -/
theorem subspace_card_bound (n k : ℕ) (hk : k ≤ n) :
    (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = k} : ℝ) ≤
      4 * (Fintype.card K : ℝ) ^ (k * (n - k)) := by
  classical
  let S := {W : Submodule K (Fin n → K) // Module.finrank K W = k}
  let B := {M : Matrix (Fin k) (Fin k) K // M.rank = k}
  let R := {M : Matrix (Fin k) (Fin n) K // M.rank = k}
  have he : Nat.card S * Nat.card B = Nat.card R := by
    dsimp only [S, B, R]
    rw [Mathproof.Problem18RankDensity20260929.fullRowRank_card (Nat.le_refl k),
      Mathproof.Problem18RankDensity20260929.fullRowRank_card hk]
    exact subspace_card_mul_bases hk
  have htotal (a b : ℕ) : Nat.card (Matrix (Fin a) (Fin b) K) =
      Fintype.card K ^ (a * b) := by
    simp [Matrix, Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm]
  have hr : Nat.card R ≤ Fintype.card K ^ (k * n) := by
    rw [← htotal k n]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hb : (1 / 4 : ℝ) * (Fintype.card K : ℝ) ^ (k * k) ≤ Nat.card B := by
    have hP := fullRowRank_density_ge_quarter (K := K) (d := k) (n := k) (Nat.le_refl k)
    rw [htotal k k, Nat.cast_pow] at hP
    exact (le_div_iff₀ (by positivity)).mp hP
  have her : (Nat.card S : ℝ) * Nat.card B = (Nat.card R : ℝ) := by
    exact_mod_cast he
  have hrr : (Nat.card R : ℝ) ≤ (Fintype.card K : ℝ) ^ (k * n) := by
    exact_mod_cast hr
  have hh : (Nat.card S : ℝ) * ((1 / 4 : ℝ) * (Fintype.card K : ℝ) ^ (k * k)) ≤
      (Fintype.card K : ℝ) ^ (k * n) := by
    calc
      _ ≤ (Nat.card S : ℝ) * Nat.card B :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := her
      _ ≤ _ := hrr
  have hepow : (Fintype.card K : ℝ) ^ (k * n) =
      (Fintype.card K : ℝ) ^ (k * (n - k)) *
        (Fintype.card K : ℝ) ^ (k * k) := by
    rw [← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  calc
    _ ≤ (Fintype.card K : ℝ) ^ (k * n) /
        ((1 / 4 : ℝ) * (Fintype.card K : ℝ) ^ (k * k)) :=
      (le_div_iff₀ (by positivity)).2 hh
    _ = _ := by
      have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
      rw [hepow]
      field_simp

end Mathproof.Problem18Grassmann20260929
end

-- Module 25/1686: Mathproof.Meta.Problem18FourGeneratorDensity20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Problem18FourGeneratorDensity20260929
open Problem18MatrixAlgebraClassification20260929
open scoped BigOperators

theorem problem18_irreducible_four_power_bound :
    ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V] (B : Subalgebra K (Module.End K V)) [IsSimpleModule B V], B ≠ ⊤ → Nat.card B ^ 4 ≤ Nat.card K ^ (2 * Module.finrank K V ^ 2) := by
  intro K V _ _ _ _ _ B _ hB
  letI : Finite K := Finite.of_injective _ (algebraMap K (Module.End K V)).injective
  have hid := Problem18MatrixAlgebraClassification20260929.irreducible_dimension_identity B
  have hne := Problem18MatrixAlgebraClassification20260929.commutant_degree_ne_one B hB
  have hn : 0 < Module.finrank K V ^ 2 := pow_pos Module.finrank_pos 2
  have hd : 2 ≤ Module.finrank K (Module.End B V) := by
    have hz : Module.finrank K (Module.End B V) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hid
      omega
    omega
  have he : 4 * Module.finrank K B ≤ 2 * Module.finrank K V ^ 2 := by nlinarith
  rw [Module.natCard_eq_pow_finrank (K := K) (V := B), ← pow_mul]
  apply Nat.pow_le_pow_right
  · exact Nat.card_pos
  · simpa [Nat.mul_comm] using he

theorem problem18_maximal_irreducible_encoding :
    ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V], ∃ encode : {B : Subalgebra K (Module.End K V) // IsCoatom B ∧ IsSimpleModule B V} → Module.End K V, Function.Injective encode := by
  intro K V _ _ _ _ _
  classical
  have hw (B : {B : Subalgebra K (Module.End K V) // IsCoatom B ∧ IsSimpleModule B V}) : ∃ f : Module.End K V, B.1 = Subalgebra.centralizer K ({f} : Set (Module.End K V)) := by
    letI := B.2.2
    have hc : Subalgebra.centralizer K (B.1 : Set (Module.End K V)) ≠ ⊥ := by
      intro hc
      exact B.2.1.ne_top (Problem18MatrixAlgebraClassification20260929.eq_top_of_irreducible_scalar_commutant B.1 hc)
    obtain ⟨f, hf, hfnot⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hc)
    refine ⟨f, Problem18MatrixAlgebraClassification20260929.maximal_eq_centralizer B.1 B.2.1 f hf ?_⟩
    intro a ha
    exact hfnot (Algebra.mem_bot.mpr ⟨a, ha.symm⟩)
  choose encode hencode using hw
  refine ⟨encode, fun B C h => ?_⟩
  apply Subtype.ext
  rw [hencode B, hencode C, h]

abbrev IrreducibleMaximal (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {B : Subalgebra K (Module.End K V) // IsCoatom B ∧ IsSimpleModule B V}

abbrev DimensionSubspace (K : Type*) [Field K] (n k : ℕ) :=
  {W : Submodule K (Fin n → K) // Module.finrank K W = k}

abbrev ProperSubspaceIndex (K : Type*) [Field K] (n : ℕ) :=
  Σ k : Fin (n - 1), DimensionSubspace K n (k.val + 1)

variable {K : Type*} [Field K] [Fintype K]

noncomputable instance (n k : ℕ) : Fintype (DimensionSubspace K n k) := Fintype.ofFinite _

noncomputable instance (n : ℕ) : Fintype (IrreducibleMaximal K (Fin n → K)) := Fintype.ofFinite _

theorem irreducible_maximal_card_le {V : Type*} [AddCommGroup V] [Module K V]
    [Finite V] [Nontrivial V] :
    Nat.card (IrreducibleMaximal K V) ≤ Nat.card (Module.End K V) := by
  obtain ⟨f, hf⟩ := problem18_maximal_irreducible_encoding (K := K) (V := V)
  exact Nat.card_le_card_of_injective f hf

theorem not_generating_of_mem {V : Type*} [AddCommGroup V] [Module K V]
    (B : Subalgebra K (Module.End K V)) (hB : B ≠ ⊤)
    (p : Fin 4 → Module.End K V) (hp : ∀ i, p i ∈ B) :
    Algebra.adjoin K (Set.range p) ≠ ⊤ := by
  intro h
  have hle : Algebra.adjoin K (Set.range p) ≤ B :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hp i)
  exact hB (top_unique (h ▸ hle))

theorem indexed_stabilizer_proper (n : ℕ) (W : ProperSubspaceIndex K n) :
    stabilizerAlgebra W.2.val ≠ ⊤ := by
  have hk := W.1.isLt
  have hw := W.2.property
  have hn : 0 < n := by omega
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  apply stabilizerAlgebra_ne_top
  · intro h
    rw [h] at hw
    have : Module.finrank K (⊥ : Submodule K (Fin n → K)) = 0 := by simp
    omega
  · intro h
    rw [h] at hw
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hw
    omega

/-- Cover all failed quadruples by actual proper invariant subspaces or
maximal irreducible algebras. -/
theorem nongenerating_four_cover (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {p : Fin 4 → Module.End K (Fin n → K) //
      Algebra.adjoin K (Set.range p) ≠ ⊤} ≤
      (∑ W : ProperSubspaceIndex K n, Nat.card (stabilizerAlgebra W.2.val) ^ 4) +
      ∑ B : IrreducibleMaximal K (Fin n → K), Nat.card B.1 ^ 4 := by
  classical
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let V := Fin n → K
  let Bad := {p : Fin 4 → Module.End K V // Algebra.adjoin K (Set.range p) ≠ ⊤}
  let Cover := (Σ W : ProperSubspaceIndex K n, Fin 4 → stabilizerAlgebra W.2.val) ⊕
    (Σ B : IrreducibleMaximal K V, Fin 4 → B.1)
  let cover : Cover → Bad := fun z => match z with
    | Sum.inl ⟨W, p⟩ => ⟨fun i => (p i).val,
        not_generating_of_mem _ (indexed_stabilizer_proper n W) _ (fun i => (p i).property)⟩
    | Sum.inr ⟨B, p⟩ => ⟨fun i => (p i).val,
        not_generating_of_mem _ B.2.1.ne_top _ (fun i => (p i).property)⟩
  have hs : Function.Surjective cover := by
    intro p
    obtain ⟨B, hB, hle⟩ :=
      (eq_top_or_exists_le_coatom (Algebra.adjoin K (Set.range p.val))).resolve_left p.property
    have hp (i : Fin 4) : p.val i ∈ B := hle (Algebra.subset_adjoin (Set.mem_range_self i))
    by_cases hi : IsSimpleModule B V
    · exact ⟨Sum.inr ⟨⟨B, hB, hi⟩, fun i => ⟨p.val i, hp i⟩⟩, rfl⟩
    · obtain ⟨W, hW, hW', he⟩ := maximal_reducible_stabilizer B hB hi
      have hd0 : Module.finrank K W ≠ 0 := fun h => hW (Submodule.finrank_eq_zero.mp h)
      have hdn : Module.finrank K W < n := by
        simpa only [V, Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_lt hW'
      let j : Fin (n - 1) := ⟨Module.finrank K W - 1, by omega⟩
      let W' : ProperSubspaceIndex K n := ⟨j, ⟨W, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd0)).symm⟩⟩
      refine ⟨Sum.inl ⟨W', fun i => ⟨p.val i, ?_⟩⟩, rfl⟩
      simpa only [he] using hp i
  have hc := Nat.card_le_card_of_surjective cover hs
  simpa only [Cover, Nat.card_sum, Nat.card_sigma, Nat.card_fun, Nat.card_fin] using hc

/-- The irreducible contribution for quadruples costs at most one factor of
|End(V)| in failure probability, with no normalizer theorem required. -/
theorem irreducible_four_sum_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ B : IrreducibleMaximal K (Fin n → K), Nat.card B.1 ^ 4) ≤
      Nat.card (Module.End K (Fin n → K)) ^ 3 := by
  classical
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hb (B : IrreducibleMaximal K (Fin n → K)) :
      Nat.card B.1 ^ 4 ≤ Nat.card (Module.End K (Fin n → K)) ^ 2 := by
    letI := B.2.2
    have h := problem18_irreducible_four_power_bound B.1 B.2.1.ne_top
    rw [Module.natCard_eq_pow_finrank (K := K) (V := Module.End K (Fin n → K)), ← pow_mul, Module.finrank_linearMap]
    simpa only [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  calc
    _ ≤ ∑ _B : IrreducibleMaximal K (Fin n → K),
        Nat.card (Module.End K (Fin n → K)) ^ 2 := Finset.sum_le_sum (fun B _ => hb B)
    _ = Nat.card (IrreducibleMaximal K (Fin n → K)) *
        Nat.card (Module.End K (Fin n → K)) ^ 2 := by simp [Nat.card_eq_fintype_card]
    _ ≤ Nat.card (Module.End K (Fin n → K)) *
        Nat.card (Module.End K (Fin n → K)) ^ 2 :=
      Nat.mul_le_mul_right _ irreducible_maximal_card_le
    _ = _ := by ring

lemma end_card (n : ℕ) : Nat.card (Module.End K (Fin n → K)) =
    Fintype.card K ^ (n ^ 2) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]
  simp [Module.finrank_pi, Nat.card_eq_fintype_card, pow_two]

lemma reducible_four_sum_eq (n : ℕ) :
    (∑ W : ProperSubspaceIndex K n, Nat.card (stabilizerAlgebra W.2.val) ^ 4) =
      ∑ j : Fin (n - 1), Nat.card (DimensionSubspace K n (j.val + 1)) *
        (Fintype.card K ^ (n ^ 2 - (j.val + 1) * (n - (j.val + 1)))) ^ 4 := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have hw (W : DimensionSubspace K n (j.val + 1)) :
      Nat.card (stabilizerAlgebra W.val) =
        Fintype.card K ^ (n ^ 2 - (j.val + 1) * (n - (j.val + 1))) := by
    rw [Problem18StabilizerCounting20260929.stabilizer_cardinality, W.property]
    simp [Module.finrank_pi, Nat.card_eq_fintype_card]
  simp_rw [hw]
  simp [Nat.card_eq_fintype_card]

lemma eight_mul_le_cube_power (q : ℝ) (hq : 2 ≤ q) (t : ℕ) (ht : 1 ≤ t) :
    8 * (t : ℝ) ≤ q ^ (3 * t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num; nlinarith [sq_nonneg (q - 2)]
  | succ t ht ih =>
    have hq3 : 8 ≤ q ^ 3 := by nlinarith [sq_nonneg (q - 2)]
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hp : (0 : ℝ) ≤ q ^ (3 * t) := by positivity
    rw [Nat.mul_succ, pow_add]
    push_cast
    nlinarith

lemma reducible_term_bound (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (Nat.card (DimensionSubspace K n k) : ℝ) *
      ((Fintype.card K : ℝ) ^ (n ^ 2 - k * (n - k))) ^ 4 ≤
      4 * ((Fintype.card K : ℝ) ^ (n ^ 2)) ^ 4 /
        (Fintype.card K : ℝ) ^ (3 * (n - 1)) := by
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hp : (0 : ℝ) < Fintype.card K := by linarith
  have hk' : k ≤ n := Nat.le_of_lt hkn
  have he : k * (n - k) ≤ n ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hk' (Nat.sub_le n k)
  have hn : n - k + k = n := Nat.sub_add_cancel hk'
  have hlow : n - 1 ≤ k * (n - k) := by
    have : 1 ≤ n - k := by omega
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hr1 : n - k - 1 + 1 = n - k := Nat.sub_add_cancel this
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    nlinarith [Nat.zero_le ((k - 1) * (n - k - 1))]
  have hc := Mathproof.Problem18Grassmann20260929.subspace_card_bound (K := K) n k hk'
  have hprod : (Fintype.card K : ℝ) ^ (k * (n - k)) *
      ((Fintype.card K : ℝ) ^ (n ^ 2 - k * (n - k))) ^ 4 *
      (Fintype.card K : ℝ) ^ (3 * (k * (n - k))) =
      ((Fintype.card K : ℝ) ^ (n ^ 2)) ^ 4 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    congr 1
    omega
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  calc
    _ ≤ (4 * (Fintype.card K : ℝ) ^ (k * (n - k))) *
        ((Fintype.card K : ℝ) ^ (n ^ 2 - k * (n - k))) ^ 4 *
        (Fintype.card K : ℝ) ^ (3 * (n - 1)) := by gcongr
    _ ≤ (4 * (Fintype.card K : ℝ) ^ (k * (n - k))) *
        ((Fintype.card K : ℝ) ^ (n ^ 2 - k * (n - k))) ^ 4 *
        (Fintype.card K : ℝ) ^ (3 * (k * (n - k))) := by
      gcongr
      linarith
    _ = _ := by nlinarith [hprod]

lemma reducible_four_sum_le (n : ℕ) (hn : 2 ≤ n) :
    ((∑ W : ProperSubspaceIndex K n, Nat.card (stabilizerAlgebra W.2.val) ^ 4 : ℕ) : ℝ) ≤
      (Nat.card (Module.End K (Fin n → K)) : ℝ) ^ 4 / 2 := by
  classical
  rw [reducible_four_sum_eq]
  push_cast
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hp : (0 : ℝ) < Fintype.card K := by linarith
  have hs : (∑ j : Fin (n - 1),
      (Nat.card (DimensionSubspace K n (j.val + 1)) : ℝ) *
        ((Fintype.card K : ℝ) ^ (n ^ 2 - (j.val + 1) * (n - (j.val + 1)))) ^ 4) ≤
      (n - 1 : ℕ) * (4 * ((Fintype.card K : ℝ) ^ (n ^ 2)) ^ 4 /
        (Fintype.card K : ℝ) ^ (3 * (n - 1))) := by
    calc
      _ ≤ ∑ _j : Fin (n - 1),
          4 * ((Fintype.card K : ℝ) ^ (n ^ 2)) ^ 4 /
            (Fintype.card K : ℝ) ^ (3 * (n - 1)) := by
        apply Finset.sum_le_sum
        intro j _
        exact reducible_term_bound n (j.val + 1) (by omega) (by have := j.isLt; omega)
      _ = _ := by simp
  apply le_trans hs
  rw [end_card, Nat.cast_pow]
  simp only [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  have h := eight_mul_le_cube_power (Fintype.card K : ℝ) hq (n - 1) (by omega)
  have hm := mul_le_mul_of_nonneg_right h
    (show (0 : ℝ) ≤ ((Fintype.card K : ℝ) ^ (n ^ 2)) ^ 4 by positivity)
  nlinarith

/-- Four independent uniform endomorphisms generate with probability at least
7/16 over every finite field in every dimension at least two. -/
theorem four_generator_density_seven_sixteenths (n : ℕ) (hn : 2 ≤ n) :
    7 * Nat.card (Module.End K (Fin n → K)) ^ 4 ≤
      16 * Nat.card {p : Fin 4 → Module.End K (Fin n → K) //
        Algebra.adjoin K (Set.range p) = ⊤} := by
  classical
  let A := Module.End K (Fin n → K)
  let Good := {p : Fin 4 → A // Algebra.adjoin K (Set.range p) = ⊤}
  let Bad := {p : Fin 4 → A // Algebra.adjoin K (Set.range p) ≠ ⊤}
  have ht : Nat.card Good + Nat.card Bad = Nat.card A ^ 4 := by
    simpa only [Good, Bad, Nat.card_sum, Nat.card_fun, Nat.card_fin] using
      Nat.card_congr (Equiv.sumCompl (fun p : Fin 4 → A => Algebra.adjoin K (Set.range p) = ⊤))
  have hb : (Nat.card Bad : ℝ) ≤
      ((∑ W : ProperSubspaceIndex K n, Nat.card (stabilizerAlgebra W.2.val) ^ 4 : ℕ) : ℝ) +
        (Nat.card A : ℝ) ^ 3 := by
    exact_mod_cast (nongenerating_four_cover (K := K) n hn).trans
      (Nat.add_le_add_left (irreducible_four_sum_le (K := K) n hn) _)
  have hr := reducible_four_sum_le (K := K) n hn
  have hq : (2 : ℕ) ≤ Fintype.card K := Fintype.one_lt_card
  have ha : 16 ≤ Nat.card A := by
    rw [show Nat.card A = Fintype.card K ^ (n ^ 2) from end_card n]
    calc
      16 = 2 ^ 4 := by norm_num
      _ ≤ Fintype.card K ^ 4 := Nat.pow_le_pow_left hq 4
      _ ≤ Fintype.card K ^ (n ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have har : (16 : ℝ) ≤ Nat.card A := by exact_mod_cast ha
  have ht' : (Nat.card Good : ℝ) + (Nat.card Bad : ℝ) = (Nat.card A : ℝ) ^ 4 := by
    exact_mod_cast ht
  have hc : (Nat.card A : ℝ) ^ 3 ≤ (Nat.card A : ℝ) ^ 4 / 16 := by
    have hm := mul_le_mul_of_nonneg_right har
      (show (0 : ℝ) ≤ (Nat.card A : ℝ) ^ 3 by positivity)
    nlinarith
  have h : (7 : ℝ) * (Nat.card A : ℝ) ^ 4 ≤ 16 * (Nat.card Good : ℝ) := by
    change _ ≤ (Nat.card A : ℝ) ^ 4 / 2 at hr
    nlinarith
  exact_mod_cast h

/-- The fixed four-generator theorem replacing the sharp two-generator
citation in the five-slice tensor argument. -/
theorem four_generator_density (n : ℕ) (hn : 2 ≤ n) :
    3 * Nat.card (Module.End K (Fin n → K)) ^ 4 ≤
      8 * Nat.card {p : Fin 4 → Module.End K (Fin n → K) //
        Algebra.adjoin K (Set.range p) = ⊤} := by
  have h := four_generator_density_seven_sixteenths (K := K) n hn
  omega
end Problem18FourGeneratorDensity20260929
end

-- Module 26/1686: Mathproof.Meta.Problem18FiveSliceDensity20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A concrete five-slice replacement for the two-generator citation:
one full-rank anchor and four independently sampled cross-Grams. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Problem18FiveSliceDensity20260929
open scoped BigOperators

section Fibers
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

noncomputable def preimageEquiv (f : M →+ N) (hf : Function.Surjective f)
    (P : N → Prop) : {x : M // P (f x)} ≃ {y : N // P y} × f.ker := by
  classical
  choose s hs using hf
  exact {
    toFun := fun x => (⟨f x, x.property⟩, ⟨x.val - s (f x), by
      change f (x.val - s (f x)) = 0
      simp [map_sub, hs]⟩)
    invFun := fun y => ⟨s y.1.val + y.2.val, by
      have hz : f y.2.val = 0 := y.2.property
      simpa [map_add, hs, hz] using y.1.property⟩
    left_inv := fun x => by
      apply Subtype.ext
      change s (f x.val) + (x.val - s (f x.val)) = x.val
      abel
    right_inv := fun y => by
      have hz : f y.2.val = 0 := y.2.property
      apply Prod.ext
      · apply Subtype.ext
        change f (s y.1.val + y.2.val) = y.1.val
        simp [map_add, hs, hz]
      · apply Subtype.ext
        change s y.1.val + y.2.val - s (f (s y.1.val + y.2.val)) = y.2.val
        simp [map_add, hs, hz] }

theorem preimage_card_mul [Finite M] [Finite N]
    (f : M →+ N) (hf : Function.Surjective f) (P : N → Prop) :
    Nat.card {x : M // P (f x)} * Nat.card N =
      Nat.card {y : N // P y} * Nat.card M := by
  have hp := Nat.card_congr (preimageEquiv f hf P)
  rw [Nat.card_prod] at hp
  have ht := Nat.card_congr (preimageEquiv f hf (fun _ => True))
  simp only [Nat.card_prod, Nat.card_subtype_true] at ht
  rw [hp, ht]
  ring
end Fibers

variable {K : Type*} [Field K] [Fintype K] [StarRing K]
variable {a c : ℕ}

abbrev Slice (K : Type*) (a c : ℕ) := Matrix (Fin a) (Fin c) K

def crossMap (X : Slice K a c) : Slice K a c →+ Module.End K (Fin a → K) where
  toFun Y := Matrix.toLinAlgEquiv' (X * Y.conjTranspose)
  map_zero' := by simp
  map_add' Y Z := by simp [Matrix.mul_add]

theorem crossMap_surjective (X : Slice K a c) (hX : X.rank = a) :
    Function.Surjective (crossMap X) := by
  have hr : (Matrix.toLin' X).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply']
    change X.rank = Module.finrank K (Fin a → K)
    simpa using hX
  obtain ⟨g, hg⟩ := (Matrix.toLin' X).exists_rightInverse_of_surjective hr
  let E := LinearMap.toMatrix' g
  have hE : X * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hg
  intro y
  refine ⟨(E * LinearMap.toMatrixAlgEquiv' y).conjTranspose, ?_⟩
  change Matrix.toLinAlgEquiv' (X * _) = y
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hE, Matrix.one_mul]
  exact Matrix.toLinAlgEquiv'.apply_symm_apply y

def crossFourMap (X : Slice K a c) :
    (Fin 4 → Slice K a c) →+ (Fin 4 → Module.End K (Fin a → K)) where
  toFun Y i := crossMap X (Y i)
  map_zero' := by funext i; exact map_zero (crossMap X)
  map_add' Y Z := by funext i; exact map_add (crossMap X) (Y i) (Z i)

theorem crossFourMap_surjective (X : Slice K a c) (hX : X.rank = a) :
    Function.Surjective (crossFourMap X) := by
  intro y
  choose z hz using fun i => crossMap_surjective X hX (y i)
  exact ⟨z, funext hz⟩

/-- Conditional on any fixed full-rank anchor, at least a 3/8 fraction of
quadruples generate through their actual cross-Grams. -/
theorem cross_four_density (ha : 2 ≤ a) (X : Slice K a c) (hX : X.rank = a) :
    3 * Nat.card (Slice K a c) ^ 4 ≤
      8 * Nat.card {Y : Fin 4 → Slice K a c //
        Algebra.adjoin K (Set.range (crossFourMap X Y)) = ⊤} := by
  let A := Module.End K (Fin a → K)
  have hf := preimage_card_mul (crossFourMap X) (crossFourMap_surjective X hX)
    (fun y : Fin 4 → A => Algebra.adjoin K (Set.range y) = ⊤)
  simp only [Nat.card_fun, Nat.card_fin] at hf
  have hg := Problem18FourGeneratorDensity20260929.four_generator_density (K := K) a ha
  have hm := Nat.mul_le_mul_right (Nat.card (Slice K a c) ^ 4) hg
  have hp : 0 < Nat.card A ^ 4 := pow_pos Nat.card_pos 4
  have hc : (3 * Nat.card (Slice K a c) ^ 4) * Nat.card A ^ 4 ≤
      (8 * Nat.card {Y : Fin 4 → Slice K a c //
        Algebra.adjoin K (Set.range (crossFourMap X Y)) = ⊤}) * Nat.card A ^ 4 := by
    nlinarith [hf]
  exact le_of_mul_le_mul_right hc hp

abbrev FiveSample (K : Type*) (a c : ℕ) := Slice K a c × (Fin 4 → Slice K a c)

def FiveGood (p : FiveSample K a c) : Prop :=
  p.1.rank = a ∧ Algebra.adjoin K (Set.range (crossFourMap p.1 p.2)) = ⊤

noncomputable instance : Fintype {X : Slice K a c // X.rank = a} := Fintype.ofFinite _

noncomputable def fiveGoodEquiv :
    {p : FiveSample K a c // FiveGood p} ≃
      Σ X : {X : Slice K a c // X.rank = a},
        {Y : Fin 4 → Slice K a c //
          Algebra.adjoin K (Set.range (crossFourMap X.val Y)) = ⊤} where
  toFun p := ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩⟩
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv p := rfl
  right_inv p := rfl

/-- A five-slice block has success probability at least 3/32 over every
finite field, for both transpose and conjugate-transpose cross-Grams. -/
theorem five_slice_density (ha : 2 ≤ a) (hac : a ≤ c) :
    3 * Nat.card (FiveSample K a c) ≤
      32 * Nat.card {p : FiveSample K a c // FiveGood p} := by
  classical
  let R := {X : Slice K a c // X.rank = a}
  let G := {p : FiveSample K a c // FiveGood p}
  have hg : Nat.card G =
      ∑ X : R, Nat.card {Y : Fin 4 → Slice K a c //
        Algebra.adjoin K (Set.range (crossFourMap X.val Y)) = ⊤} := by
    rw [Nat.card_congr fiveGoodEquiv, Nat.card_sigma]
  have hr : Nat.card (Slice K a c) ≤ 4 * Nat.card R := by
    have h := Mathproof.Problem18RankDensity20260929.fullRowRank_density_ge_quarter (K := K) hac
    have hp : (0 : ℝ) < Nat.card (Slice K a c) := by exact_mod_cast Nat.card_pos
    have hm := (le_div_iff₀ hp).mp h
    have hc : (Nat.card (Slice K a c) : ℝ) ≤ 4 * Nat.card R := by linarith
    exact_mod_cast hc
  have hs : 3 * Nat.card R * Nat.card (Slice K a c) ^ 4 ≤ 8 * Nat.card G := by
    rw [hg]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset R))
      (fun X _ => cross_four_density ha X.val X.property)
    simpa [Finset.mul_sum, Nat.card_eq_fintype_card, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using h
  have hm := Nat.mul_le_mul_right (Nat.card (Slice K a c) ^ 4) hr
  have hcard : Nat.card (FiveSample K a c) =
      Nat.card (Slice K a c) * Nat.card (Slice K a c) ^ 4 := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [hcard]
  change _ ≤ 32 * Nat.card G
  nlinarith

/-- Successful anchor cross-Grams are a subset of the full ordered cross-Gram
family of these actual five slices, so the entire family generates. -/
theorem five_good_full_cross (p : FiveSample K a c) (hp : FiveGood p) :
    let slices : Fin 5 → Slice K a c := Fin.cases p.1 p.2
    Algebra.adjoin K (Set.range (fun ij : Fin 5 × Fin 5 =>
      Matrix.toLinAlgEquiv' (slices ij.1 * (slices ij.2).conjTranspose))) = ⊤ := by
  dsimp only
  apply top_unique
  rw [← hp.2]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨(0, i.succ), rfl⟩

noncomputable def noGoodEquiv (t : ℕ) :
    {p : Fin t → FiveSample K a c // ∀ i, ¬ FiveGood (p i)} ≃
      (Fin t → {s : FiveSample K a c // ¬ FiveGood s}) where
  toFun p i := ⟨p.val i, p.property i⟩
  invFun p := ⟨fun i => (p i).val, fun i => (p i).property⟩
  left_inv p := rfl
  right_inv p := rfl

/-- Exact product-space bound: the chance that every disjoint five-slice
block fails is at most (29/32)^t. -/
theorem independent_blocks_failure (ha : 2 ≤ a) (hac : a ≤ c) (t : ℕ) :
    32 ^ t * Nat.card {p : Fin t → FiveSample K a c // ∀ i, ¬ FiveGood (p i)} ≤
      29 ^ t * Nat.card (Fin t → FiveSample K a c) := by
  classical
  have h := five_slice_density (K := K) ha hac
  have ht := Nat.card_congr (Equiv.sumCompl (FiveGood (K := K) (a := a) (c := c)))
  rw [Nat.card_sum] at ht
  have hb : 32 * Nat.card {s : FiveSample K a c // ¬ FiveGood s} ≤
      29 * Nat.card (FiveSample K a c) := by omega
  have hp := Nat.pow_le_pow_left hb t
  rw [Nat.card_congr (noGoodEquiv t), Nat.card_fun, Nat.card_fin,
    Nat.card_fun, Nat.card_fin]
  simpa only [mul_pow] using hp

def blockSlices {t : ℕ} (p : Fin t → FiveSample K a c) :
    Fin t × Fin 5 → Slice K a c := fun i => Fin.cases (p i.1).1 (p i.1).2 i.2

def FullCross {ι : Type*} (s : ι → Slice K a c) : Prop :=
  Algebra.adjoin K (Set.range (fun ij : ι × ι =>
    Matrix.toLinAlgEquiv' (s ij.1 * (s ij.2).conjTranspose))) = ⊤

theorem good_block_full_cross {t : ℕ} (p : Fin t → FiveSample K a c)
    (i : Fin t) (hi : FiveGood (p i)) : FullCross (blockSlices p) := by
  unfold FullCross
  apply top_unique
  rw [← five_good_full_cross (p i) hi]
  apply Algebra.adjoin_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨((i, j.1), (i, j.2)), rfl⟩

/-- The full ordered cross-Gram algebra of actual disjoint blocks fails with
probability at most (29/32)^t, without any conditioning on recovered factors. -/
theorem full_cross_blocks_failure (ha : 2 ≤ a) (hac : a ≤ c) (t : ℕ) :
    32 ^ t * Nat.card {p : Fin t → FiveSample K a c // ¬ FullCross (blockSlices p)} ≤
      29 ^ t * Nat.card (Fin t → FiveSample K a c) := by
  let f : {p : Fin t → FiveSample K a c // ¬ FullCross (blockSlices p)} →
      {p : Fin t → FiveSample K a c // ∀ i, ¬ FiveGood (p i)} :=
    fun p => ⟨p.val, fun i hi => p.property (good_block_full_cross p.val i hi)⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    change (f p).val = (f q).val
    exact congrArg Subtype.val h
  exact (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f hf)).trans
    (independent_blocks_failure ha hac t)

def sliceBundle : (Fin 5 → Slice K a c) ≃ FiveSample K a c where
  toFun s := (s 0, fun i => s i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv s := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := rfl

def indexPartition (b : ℕ) : (Fin (b / 5) × Fin 5) ⊕ Fin (b % 5) ≃ Fin b :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

def partitionSamples (b : ℕ) : (Fin b → Slice K a c) ≃
    (Fin (b / 5) → FiveSample K a c) × (Fin (b % 5) → Slice K a c) :=
  (Equiv.arrowCongr (indexPartition b).symm (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr
        ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) sliceBundle))
        (Equiv.refl _)))

theorem partitionSamples_blocks (b : ℕ) (s : Fin b → Slice K a c) :
    blockSlices (partitionSamples b s).1 =
      fun j => s (indexPartition b (Sum.inl j)) := by
  funext j
  rcases j with ⟨j, i⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Adding unused slices cannot destroy generation of the ordered cross-Grams. -/
theorem full_cross_of_restrict {ι κ : Type*} (f : ι → κ) (s : κ → Slice K a c)
    (h : FullCross (s ∘ f)) : FullCross s := by
  unfold FullCross at *
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨(f j.1, f j.2), rfl⟩

/-- Uniform small-factor source-density theorem for every number of raw slices,
including leftover slices. This discharges the generation probability citation
in the tensor-specific cross-Gram stage. -/
theorem full_cross_failure_all_shapes (ha : 2 ≤ a) (hac : a ≤ c) (b : ℕ) :
    32 ^ (b / 5) * Nat.card {s : Fin b → Slice K a c // ¬ FullCross s} ≤
      29 ^ (b / 5) * Nat.card (Fin b → Slice K a c) := by
  let f : {s : Fin b → Slice K a c // ¬ FullCross s} →
      {p : Fin (b / 5) → FiveSample K a c // ¬ FullCross (blockSlices p)} ×
        (Fin (b % 5) → Slice K a c) := fun s =>
    (⟨(partitionSamples b s.val).1, fun h => s.property (by
      rw [partitionSamples_blocks] at h
      exact full_cross_of_restrict (fun j => indexPartition b (Sum.inl j)) s.val h)⟩,
      (partitionSamples b s.val).2)
  have hf : Function.Injective f := by
    intro s u h
    apply Subtype.ext
    apply (partitionSamples b).injective
    apply Prod.ext
    · exact congrArg (fun p => p.1.val) h
    · change (f s).2 = (f u).2
      exact congrArg Prod.snd h
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at hc
  have hb := Nat.mul_le_mul_right (Nat.card (Fin (b % 5) → Slice K a c))
    (full_cross_blocks_failure (K := K) ha hac (b / 5))
  have ht := Nat.card_congr (partitionSamples (K := K) (a := a) (c := c) b)
  rw [Nat.card_prod] at ht
  calc
    _ ≤ 32 ^ (b / 5) *
        (Nat.card {p : Fin (b / 5) → FiveSample K a c // ¬ FullCross (blockSlices p)} *
          Nat.card (Fin (b % 5) → Slice K a c)) := Nat.mul_le_mul_left _ hc
    _ ≤ 29 ^ (b / 5) * (Nat.card (Fin (b / 5) → FiveSample K a c) *
        Nat.card (Fin (b % 5) → Slice K a c)) := by simpa only [Nat.mul_assoc] using hb
    _ = _ := by rw [← ht]

end Problem18FiveSliceDensity20260929
end

-- Module 27/1686: Mathproof.Meta.Problem18FiniteAlternatingWitt20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite-field alternating Witt extension by extending a partial isometry
one vector at a time. No characteristic restriction or Artin--Schreier
surjectivity is assumed. -/
namespace Problem18FiniteAlternatingWitt20260929

/-- Finite fiber matching extends a prescribed injective partial matching
by any point outside its domain. -/
theorem finite_fiber_extension {U V T : Type*} [Finite U] [Finite V]
    (i j : U → V) (hi : Function.Injective i) (hj : Function.Injective j)
    (L M : V → T) (hcompat : ∀ u, M (j u) = L (i u))
    (hfiber : ∀ t, Nat.card {v // L v = t} = Nat.card {v // M v = t})
    (x : V) (hx : x ∉ Set.range i) :
    ∃ y, y ∉ Set.range j ∧ M y = L x := by
  classical
  let A := {u : U // L (i u) = L x}
  let S := {v : V // L v = L x}
  let R := {v : V // M v = L x}
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype R := Fintype.ofFinite _
  let f : A → S := fun u => ⟨i u.val, u.property⟩
  let g : A → R := fun u => ⟨j u.val, (hcompat u.val).trans u.property⟩
  have hfi : Function.Injective f := by
    intro u v h
    exact Subtype.ext (hi (congrArg Subtype.val h))
  have hm : (⟨x, rfl⟩ : S) ∉ Set.range f := by
    rintro ⟨u, hu⟩
    exact hx ⟨u.val, congrArg Subtype.val hu⟩
  have hlt := Fintype.card_lt_of_injective_of_notMem f hfi hm
  by_contra hn
  have hgs : Function.Surjective g := by
    intro y
    have hy : y.val ∈ Set.range j := by
      by_contra h
      exact hn ⟨y.val, h, y.property⟩
    obtain ⟨u, hu⟩ := hy
    refine ⟨⟨u, ?_⟩, ?_⟩
    · rw [← hcompat u, hu]
      exact y.property
    · exact Subtype.ext hu
  have hle := Fintype.card_le_of_surjective g hgs
  have he := hfiber (L x)
  change Nat.card S = Nat.card R at he
  simp only [Nat.card_eq_fintype_card] at he
  omega

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
  [Module K V] [Finite V]

/-- Pairing against an injectively embedded space is a surjective map onto
its full dual. -/
def restrictedPairing (B : LinearMap.BilinForm K V)
    {U : Type*} [AddCommGroup U] [Module K U] (f : U →ₗ[K] V) :
    V →ₗ[K] Module.Dual K U where
  toFun y := (B y).comp f
  map_add' x y := by ext u; simp
  map_smul' a y := by ext u; simp

theorem restrictedPairing_surjective (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) {U : Type*} [AddCommGroup U] [Module K U]
    (f : U →ₗ[K] V) (hf : Function.Injective f) :
    Function.Surjective (restrictedPairing B f) := by
  intro l
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨g, hg⟩ := (l.comp e.symm.toLinearMap).exists_extend
  refine ⟨(B.toDual hB).symm g, ?_⟩
  ext u
  change B ((B.toDual hB).symm g) (f u) = l u
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  have h := LinearMap.congr_fun hg (e u)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply,
    LinearEquiv.coe_coe, e.symm_apply_apply] at h
  simpa only [e, LinearEquiv.ofInjective_apply] using h

/-- The new image vector can match all prescribed pairings and remain
outside the old image; this is the sufficient extension step. -/
theorem exists_new_image (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (U : Submodule K V) (f : U →ₗ[K] V) (hf : Function.Injective f)
    (hiso : ∀ u v : U, B (f u) (f v) = B u.val v.val)
    (x : V) (hx : x ∉ U) :
    ∃ y, y ∉ LinearMap.range f ∧ ∀ u : U, B y (f u) = B x u.val := by
  letI : Finite (Module.Dual K U) := Finite.of_injective
    (fun l : Module.Dual K U => (l : U → K)) DFunLike.coe_injective
  let L := restrictedPairing B U.subtype
  let M := restrictedPairing B f
  have hL := restrictedPairing_surjective B hB U.subtype Subtype.val_injective
  have hM := restrictedPairing_surjective B hB f hf
  have hcompat (u : U) : M (f u) = L u.val := by
    ext v
    exact hiso u v
  have hfiber (t : Module.Dual K U) :
      Nat.card {v // L v = t} = Nat.card {v // M v = t} := by
    have hl := Problem18FiveSliceDensity20260929.preimage_card_mul L.toAddMonoidHom hL (fun z => z = t)
    have hm := Problem18FiveSliceDensity20260929.preimage_card_mul M.toAddMonoidHom hM (fun z => z = t)
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hl.trans hm.symm)
  obtain ⟨y, hy, he⟩ := finite_fiber_extension U.subtype f Subtype.val_injective hf
    L M hcompat hfiber x (by rintro ⟨u, rfl⟩; exact hx u.property)
  refine ⟨y, hy, fun u => ?_⟩
  exact LinearMap.congr_fun he u

end Problem18FiniteAlternatingWitt20260929
end

-- Module 28/1686: Mathproof.Meta.Problem18MarkedRecovery20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Marked-vector recovery for Problem 1.8

The canonical-vector test in characteristic-two nonalternating orthogonal
geometry is encoded by augmenting each flattening with the same marked
vector. Any ambient extension of the augmented range map fixes that vector.
-/

namespace Problem18MarkedRecovery20260929

variable {K M V : Type*} [Field K]
  [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V]

def augment (C : M →ₗ[K] V) (e : V) : (M × K) →ₗ[K] V :=
  C.coprod ((LinearMap.id : K →ₗ[K] K).smulRight e)

@[simp]
theorem augment_apply (C : M →ₗ[K] V) (e : V) (x : M × K) :
    augment C e x = C x.1 + x.2 • e := by
  simp [augment, LinearMap.smulRight_apply]

end Problem18MarkedRecovery20260929
end

-- Module 29/1686: Mathproof.Meta.Problem18CharTwoMarkedWitt20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18CharTwoMarkedWitt20260929
open Problem18FiniteAlternatingWitt20260929
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
  [Module K V] [Finite V]

theorem marked_extend_partial_step (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (e : V) (hdiag : ∀ x, B x x = B x e ^ 2)
    (U : Submodule K V) (f : U →ₗ[K] V) (hf : Function.Injective f)
    (hiso : ∀ u v : U, B (f u) (f v) = B u.val v.val)
    (he : e ∈ U) (hfe : f ⟨e, he⟩ = e)
    (x : V) (hx : x ∉ U) :
    ∃ (W : Submodule K V) (hUW : U ≤ W) (g : W →ₗ[K] V),
      Module.finrank K U < Module.finrank K W ∧ Function.Injective g ∧
      (∀ u v : W, B (g u) (g v) = B u.val v.val) ∧
      (∀ u : U, g ⟨u.val, hUW u.property⟩ = f u) := by
  obtain ⟨y, hy, hyp⟩ := exists_new_image B hB U f hf hiso x hx
  have hyy : B y y = B x x := by
    rw [hdiag y, hdiag x]
    have hp := hyp ⟨e, he⟩
    rw [hfe] at hp
    exact congrArg (fun z : K => z ^ 2) hp
  obtain ⟨g, hgf, hgx⟩ := f.exists_extend_of_notMem hx y
  let W := U ⊔ K ∙ x
  have hUW : U ≤ W := le_sup_left
  have hlt : U < W := by
    apply lt_of_le_of_ne hUW
    intro he
    apply hx
    rw [he]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hformula (u : U) (t : K) : g (u.val + t • x) = f u + t • y := by
    rw [map_add, map_smul, hgx]
    exact congrArg (fun z => z + t • y) (LinearMap.congr_fun hgf u)
  let g' : W →ₗ[K] V := g.comp W.subtype
  have hi : Function.Injective g' := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.property
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hz' : f ⟨u, hu⟩ + t • y = 0 := by
      rw [← hformula]
      exact huv ▸ hz
    have ht : t = 0 := by
      by_contra ht
      apply hy
      apply (f.range.smul_mem_iff ht).mp
      have he : t • y = - f ⟨u, hu⟩ := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hz')
      rw [he]
      exact f.range.neg_mem (LinearMap.mem_range_self f ⟨u, hu⟩)
    rw [ht, zero_smul, add_zero] at hz'
    have hu0 : (⟨u, hu⟩ : U) = 0 := hf (by simpa using hz')
    apply Subtype.ext
    change z.val = 0
    rw [← huv, ht, zero_smul, add_zero]
    exact congrArg Subtype.val hu0
  refine ⟨W, hUW, g', Submodule.finrank_lt_finrank_of_lt hlt, hi, ?_, ?_⟩
  · intro z w
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.property
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨u', hu', v', hv', huv'⟩ := Submodule.mem_sup.mp w.property
    obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.mp hv'
    have hyp' (u : U) : B (f u) y = B u.val x := by
      rw [hsym.eq (f u) y, hyp, hsym.eq x u.val]
    change B (g z.val) (g w.val) = B z.val w.val
    rw [← huv, ← huv', hformula ⟨u, hu⟩, hformula ⟨u', hu'⟩]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hiso, hyp', hyp, hyy]
  · intro u
    exact LinearMap.congr_fun hgf u

/-- A partial symmetric isometry fixing a vector that controls every diagonal
extends to the full finite space. Source subspaces may be degenerate. -/
theorem marked_witt_extension (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (e : V) (hdiag : ∀ x, B x x = B x e ^ 2)
    (U : Submodule K V) (f : U →ₗ[K] V) (hf : Function.Injective f)
    (hiso : ∀ u v : U, B (f u) (f v) = B u.val v.val)
    (he : e ∈ U) (hfe : f ⟨e, he⟩ = e) :
    ∃ Q : V ≃ₗ[K] V, (∀ x y, B (Q x) (Q y) = B x y) ∧
      ∀ u : U, Q u.val = f u := by
  suffices h : ∀ m (U : Submodule K V) (f : U →ₗ[K] V),
      Function.Injective f → (∀ u v : U, B (f u) (f v) = B u.val v.val) →
      ∀ (he : e ∈ U), f ⟨e, he⟩ = e →
      Module.finrank K V - Module.finrank K U = m →
      ∃ Q : V ≃ₗ[K] V, (∀ x y, B (Q x) (Q y) = B x y) ∧
        ∀ u : U, Q u.val = f u from h _ U f hf hiso he hfe rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U f hf hiso he hfe hm
    by_cases hU : U = ⊤
    · let eqTop := LinearEquiv.ofTop U hU
      let g := f.comp eqTop.symm.toLinearMap
      let Q := LinearEquiv.ofInjectiveEndo g (hf.comp eqTop.symm.injective)
      refine ⟨Q, ?_, ?_⟩
      · intro x y
        change B (f (eqTop.symm x)) (f (eqTop.symm y)) = B x y
        have hx : (eqTop.symm x).val = x := eqTop.apply_symm_apply x
        have hy : (eqTop.symm y).val = y := eqTop.apply_symm_apply y
        rw [hiso, hx, hy]
      · intro u
        change f (eqTop.symm u.val) = f u
        exact congrArg f (eqTop.symm_apply_apply u)
    · obtain ⟨x, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hU)
      obtain ⟨W, hUW, g, hdim, hg, hgi, hext⟩ :=
        marked_extend_partial_step B hB hsym e hdiag U f hf hiso he hfe x hx.2
      have hlt : Module.finrank K V - Module.finrank K W < m := by
        have hw := Submodule.finrank_le W
        omega
      obtain ⟨Q, hQ, hQg⟩ := ih _ hlt W g hg hgi (hUW he) ((hext ⟨e, he⟩).trans hfe) rfl
      exact ⟨Q, hQ, fun u => (hQg ⟨u.val, hUW u.property⟩).trans (hext u)⟩

section CharacteristicTwo
variable [CharP K 2]

/-- The inverse Frobenius of the diagonal is a linear functional. -/
noncomputable def diagonalFunctional (B : LinearMap.BilinForm K V) (hsym : B.IsSymm) :
    V →ₗ[K] K where
  toFun x := (frobeniusEquiv K 2).symm (B x x)
  map_add' x y := by
    apply (frobeniusEquiv K 2).injective
    simp only [map_add, RingEquiv.apply_symm_apply, LinearMap.add_apply]
    rw [hsym.eq y x]
    linear_combination (B x y) * (CharP.cast_eq_zero K 2)
  map_smul' a x := by
    apply (frobeniusEquiv K 2).injective
    change (frobeniusEquiv K 2) ((frobeniusEquiv K 2).symm (B (a • x) (a • x))) =
      (frobeniusEquiv K 2) (a * (frobeniusEquiv K 2).symm (B x x))
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp [map_smul, LinearMap.smul_apply, smul_eq_mul, frobenius_def, pow_two, mul_assoc]

noncomputable def canonicalVector (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hsym : B.IsSymm) : V :=
  (B.flip.toDual hB.flip).symm (diagonalFunctional B hsym)

theorem canonicalVector_diagonal (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hsym : B.IsSymm) (x : V) :
    B x x = B x (canonicalVector B hB hsym) ^ 2 := by
  have he : B x (canonicalVector B hB hsym) = diagonalFunctional B hsym x :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B := B.flip) (hB := hB.flip) (diagonalFunctional B hsym) x
  rw [he]
  exact (frobeniusEquiv_symm_pow_p K 2 (B x x)).symm

theorem isometry_fixes_marker (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (e : V) (hdiag : ∀ x, B x x = B x e ^ 2)
    (Q : V ≃ₗ[K] V) (hQ : ∀ x y, B (Q x) (Q y) = B x y) : Q e = e := by
  apply sub_eq_zero.mp
  apply hB.2
  intro v
  obtain ⟨x, rfl⟩ := Q.surjective v
  have hx : B (Q x) e = B x e := by
    apply frobenius_inj K 2
    change B (Q x) e ^ 2 = B x e ^ 2
    rw [← hdiag, hQ, hdiag]
  rw [map_sub, hQ, hx, sub_self]

/-- The augmented kernel-and-Gram test is necessary and sufficient for
all nonsingular symmetric forms in characteristic two, using the actual
canonical vector constructed from inverse Frobenius and the dual pairing. -/
theorem characteristic_two_recovery_iff {M : Type*} [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (C D : M →ₗ[K] V) :
    (∃ Q : V ≃ₗ[K] V, (∀ x, Q (C x) = D x) ∧
      (∀ v w, B (Q v) (Q w) = B v w)) ↔
    let e := canonicalVector B hB hsym
    LinearMap.ker (Problem18MarkedRecovery20260929.augment C e) =
      LinearMap.ker (Problem18MarkedRecovery20260929.augment D e) ∧
    ∀ x y : M × K,
      B (Problem18MarkedRecovery20260929.augment C e x)
        (Problem18MarkedRecovery20260929.augment C e y) =
      B (Problem18MarkedRecovery20260929.augment D e x)
        (Problem18MarkedRecovery20260929.augment D e y) := by
  let e := canonicalVector B hB hsym
  let C' := Problem18MarkedRecovery20260929.augment C e
  let D' := Problem18MarkedRecovery20260929.augment D e
  have hd := canonicalVector_diagonal B hB hsym
  change _ ↔ LinearMap.ker C' = LinearMap.ker D' ∧ ∀ x y, B (C' x) (C' y) = B (D' x) (D' y)
  constructor
  · rintro ⟨Q, hQ, hiso⟩
    have he := isometry_fixes_marker B hB e hd Q hiso
    have hQD (x : M × K) : Q (C' x) = D' x := by
      simp [C', D', Problem18MarkedRecovery20260929.augment_apply, map_add, map_smul, hQ, he]
    constructor
    · ext x
      simp only [LinearMap.mem_ker]
      rw [← hQD x]
      exact Q.map_eq_zero_iff.symm
    · intro x y
      rw [← hQD x, ← hQD y, hiso]
  · rintro ⟨hker, hgram⟩
    obtain ⟨eqv, heqv, heqiso⟩ :=
      Problem18GeneralPairingRecovery20260929.exists_range_equiv_preserving_pairing
        C' D' (fun v w => B v w) hker hgram
    let f := D'.range.subtype.comp eqv.toLinearMap
    have hf : Function.Injective f := Subtype.val_injective.comp eqv.injective
    have heC : e ∈ C'.range := ⟨(0, 1), by simp [C']⟩
    have hfe : f ⟨e, heC⟩ = e := by
      have h := congrArg Subtype.val (heqv (0, 1))
      simpa [f, C', D'] using h
    obtain ⟨Q, hQ, hext⟩ := marked_witt_extension B hB hsym e hd C'.range f hf
      (fun u v => (heqiso u v).symm) heC hfe
    refine ⟨Q, ?_, hQ⟩
    intro x
    have h := hext ⟨C' (x, 0), LinearMap.mem_range_self C' (x, 0)⟩
    have hf' := congrArg Subtype.val (heqv (x, 0))
    change Q (C' (x, 0)) = _ at h
    change f ⟨C' (x, 0), _⟩ = D' (x, 0) at hf'
    rw [hf'] at h
    simpa [C', D'] using h
end CharacteristicTwo

end Problem18CharTwoMarkedWitt20260929
end

-- Module 30/1686: Mathproof.Meta.Problem18OwnWitt20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Witt's extension theorem (in-house proof)

Let `B` be a nondegenerate symmetric bilinear form on a finite-dimensional
space `V` over a field with `2 ≠ 0`. Every isometry `U ≃ W` between arbitrary
subspaces (possibly degenerate) extends to an isometry of `V`.

Proof: induction along a basis of `U`. The one-step extension fixes a subspace
`S` and sends `a ∉ S` to `b ∉ S`, where `B a a = B b b` and `a - b ⊥ S`. With
`z = a - b`:
* `B z z ≠ 0`: the reflection in `z`;
* `B z z = 0`, `a ∉ S + Kz`: an Eichler transvection `E_{z,w}`;
* `B z z = 0`, `a ∈ S + Kz`: a hyperbolic scaling `z ↦ λ z`, `w ↦ λ⁻¹ w`.

Written from the standard textbook argument using Mathlib only.
-/

namespace Problem18OwnWitt20261004

open Submodule

variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

/-- Reflection in `z`. -/
def refl (B : LinearMap.BilinForm K V) (z : V) : V →ₗ[K] V :=
  LinearMap.id - ((2 / B z z) • B z).smulRight z

/-- Eichler transvection `E_{z,w}`. -/
def eichler (B : LinearMap.BilinForm K V) (z w : V) : V →ₗ[K] V :=
  LinearMap.id + (B z).smulRight w - (B w).smulRight z - ((B w w / 2) • B z).smulRight z

/-- Hyperbolic scaling on the pair `(z, w)`. -/
def scaling (B : LinearMap.BilinForm K V) (z w : V) (c : K) : V →ₗ[K] V :=
  LinearMap.id + ((c - 1) • B w).smulRight z + ((c⁻¹ - 1) • B z).smulRight w

omit [NeZero (2 : K)] in
lemma refl_apply (B : LinearMap.BilinForm K V) (z v : V) :
    refl B z v = v - (2 / B z z * B z v) • z := by
  simp [refl]

omit [NeZero (2 : K)] in
lemma eichler_apply (B : LinearMap.BilinForm K V) (z w v : V) :
    eichler B z w v = v + B z v • w - B w v • z - (B w w / 2 * B z v) • z := by
  simp [eichler]

omit [NeZero (2 : K)] in
lemma scaling_apply (B : LinearMap.BilinForm K V) (z w v : V) (c : K) :
    scaling B z w c v = v + ((c - 1) * B w v) • z + ((c⁻¹ - 1) * B z v) • w := by
  simp [scaling]

section Maps

variable (B : LinearMap.BilinForm K V) (hsym : ∀ x y, B x y = B y x)
include hsym

omit [NeZero (2 : K)] in
/-- Reflection in an anisotropic vector `z`. -/
lemma reflection_isom (z : V) (hz : B z z ≠ 0) :
    ∀ v w, B (refl B z v) (refl B z w) = B v w := by
  intro v w
  simp only [refl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  simp only [hsym v z]
  field_simp
  ring

/-- Eichler transvection for isotropic `z` and `w ⊥ z`. -/
lemma eichler_isom (z w : V) (hzz : B z z = 0) (hzw : B z w = 0) :
    ∀ v u,
      B (eichler B z w v) (eichler B z w u) = B v u := by
  intro v u
  have hwz : B w z = 0 := by rw [hsym]; exact hzw
  simp only [eichler_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [hsym v z, hsym v w, hzz, hzw, hwz]
  have h2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  linear_combination (-(B z v * B z u * B w w)) * h2

omit [NeZero (2 : K)] in
/-- Hyperbolic scaling `z ↦ λ z`, `w ↦ λ⁻¹ w` on a hyperbolic pair. -/
lemma scaling_isom (z w : V) (c : K) (hc : c ≠ 0) (hzz : B z z = 0) (hww : B w w = 0)
    (hzw : B z w = 1) :
    ∀ v u,
      B (scaling B z w c v) (scaling B z w c u) = B v u := by
  intro v u
  have hwz : B w z = 1 := by rw [hsym]; exact hzw
  simp only [scaling_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  simp only [hsym v z, hsym v w, hzz, hzw, hwz, hww]
  have : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (B z u * B w v + B z v * B w u) * this

end Maps

variable {B : LinearMap.BilinForm K V}

omit [NeZero (2 : K)] in
/-- An isometric endomorphism of a right-separating form is injective. -/
lemma injective_of_isom (hR : ∀ v, (∀ w, B w v = 0) → v = 0) {f : V →ₗ[K] V}
    (hf : ∀ v w, B (f v) (f w) = B v w) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  apply hR v
  intro w
  rw [← hf w v, LinearMap.mem_ker.1 hv, map_zero]

variable [FiniteDimensional K V]

omit [NeZero (2 : K)] in
/-- Separation: for `a ∉ T` there is `w ⊥ T` with `B w a = 1`. -/
lemma exists_sep (hnd : B.Nondegenerate) {T : Submodule K V} {a : V} (ha : a ∉ T) :
    ∃ w : V, (∀ t ∈ T, B w t = 0) ∧ B w a = 1 := by
  obtain ⟨f, hfa, hfT⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem ha (Module.Projective.of_free)
  refine ⟨(B.toDual hnd).symm ((f a)⁻¹ • f), ?_, ?_⟩
  · intro t ht
    rw [LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.smul_apply]
    have : f t ∈ T.map f := Submodule.mem_map_of_mem ht
    rw [hfT, Submodule.mem_bot] at this
    rw [this, smul_zero]
  · rw [LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ hfa]

/-- The one-step extension. -/
lemma step (hsym : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate)
    (S : Submodule K V) (a b : V) (ha : a ∉ S) (hb : b ∉ S) (hq : B a a = B b b)
    (hS : ∀ s ∈ S, B a s = B b s) :
    ∃ τ : V →ₗ[K] V, (∀ v w, B (τ v) (τ w) = B v w) ∧ (∀ s ∈ S, τ s = s) ∧ τ a = b := by
  set z := a - b with hzdef
  have hzS : ∀ s ∈ S, B z s = 0 := by
    intro s hs
    rw [hzdef, map_sub, LinearMap.sub_apply, hS s hs, sub_self]
  have hza : 2 * B z a = B z z := by
    simp only [hzdef, map_sub, LinearMap.sub_apply]
    rw [hsym a b]
    linear_combination hq
  have hb' : b = a - z := by rw [hzdef]; abel
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hzz : B z z ≠ 0
  · refine ⟨_, reflection_isom B hsym z hzz, ?_, ?_⟩
    · intro s hs
      simp [refl_apply, hzS s hs]
    · rw [refl_apply]
      have hza' : B z a ≠ 0 := by
        intro h; apply hzz; rw [← hza, h, mul_zero]
      have : 2 / B z z * B z a = 1 := by
        rw [← hza]; field_simp
      rw [this, one_smul, hb']
  rw [ne_eq, not_not] at hzz
  have hza0 : B z a = 0 := by
    have := hza; rw [hzz] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  by_cases hmem : a ∈ S ⊔ K ∙ z
  · obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    have hc0 : c ≠ 0 := by
      rintro rfl; apply ha; rw [← hst, zero_smul, add_zero]; exact hs
    have hc1 : c - 1 ≠ 0 := by
      intro h
      have : c = 1 := sub_eq_zero.1 h
      apply hb
      rw [hb', ← hst, this, one_smul, add_sub_cancel_right]; exact hs
    have hzS' : z ∉ S := by
      intro hz; apply ha; rw [← hst]; exact S.add_mem hs (S.smul_mem c hz)
    obtain ⟨w₀, hw₀S, hw₀z⟩ := exists_sep hnd hzS'
    set w := w₀ - (B w₀ w₀ / 2) • z with hwdef
    have hwS : ∀ s ∈ S, B w s = 0 := by
      intro s hs
      rw [hwdef, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw₀S s hs,
        hzS s hs, smul_zero, sub_zero]
    have hzw : B z w = 1 := by
      rw [hwdef, map_sub, map_smul, hsym z w₀, hw₀z, hzz]; simp
    have hww : B w w = 0 := by
      simp only [hwdef, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [hsym z w₀, hw₀z, hzz]
      field_simp
      ring
    have hwz : B w z = 1 := by rw [hsym]; exact hzw
    have hlam : (c - 1) / c ≠ 0 := div_ne_zero hc1 hc0
    refine ⟨_, scaling_isom B hsym z w ((c - 1) / c) hlam hzz hww hzw, ?_, ?_⟩
    · intro s' hs'
      simp [scaling_apply, hwS s' hs', hzS s' hs']
    · rw [hb', ← hst]
      simp only [scaling_apply, map_add, map_smul, hwS s hs, hzS s hs, hwz, hzz]
      simp only [mul_zero, zero_smul, add_zero, mul_one]
      have : c * ((c - 1) / c - 1) = -1 := by field_simp; ring
      rw [smul_add, smul_smul, this]
      module
  · obtain ⟨w, hwT, hwa⟩ := exists_sep hnd hmem
    have hwS : ∀ s ∈ S, B w s = 0 := fun s hs =>
      hwT s (Submodule.mem_sup_left hs)
    have hwz : B w z = 0 :=
      hwT z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    have hzw : B z w = 0 := by rw [hsym]; exact hwz
    refine ⟨_, eichler_isom B hsym z w hzz hzw, ?_, ?_⟩
    · intro s hs
      simp [eichler_apply, hwS s hs, hzS s hs]
    · simp only [eichler_apply, hza0, hwa]
      rw [hb']
      simp

/-- Extension along linearly independent families with equal Gram matrices. -/
theorem extend_family (hsym : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate)
    (hR : ∀ v, (∀ w, B w v = 0) → v = 0) :
    ∀ (n : ℕ) (x y : Fin n → V), LinearIndependent K x → LinearIndependent K y →
      (∀ i j, B (x i) (x j) = B (y i) (y j)) →
      ∃ Q : V →ₗ[K] V, (∀ v w, B (Q v) (Q w) = B v w) ∧ ∀ i, Q (x i) = y i := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ _
    exact ⟨LinearMap.id, fun _ _ => rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro x y hx hy hg
    have hx' := (linearIndependent_finCons (x := x 0) (v := Fin.tail x)).1
      (by rwa [Fin.cons_self_tail])
    have hy' := (linearIndependent_finCons (x := y 0) (v := Fin.tail y)).1
      (by rwa [Fin.cons_self_tail])
    obtain ⟨ρ, hρ, hρx⟩ := ih (Fin.tail x) (Fin.tail y) hx'.1 hy'.1
      (fun i j => hg i.succ j.succ)
    have hρinj := injective_of_isom hR hρ
    set S := span K (Set.range (Fin.tail y)) with hSdef
    have hSeq : S = (span K (Set.range (Fin.tail x))).map ρ := by
      have hfun : (ρ ∘ Fin.tail x) = Fin.tail y := funext hρx
      rw [Submodule.map_span, ← Set.range_comp, hfun]
    have ha : ρ (x 0) ∉ S := by
      rw [hSeq]
      rintro ⟨v, hv, hve⟩
      exact hx'.2 (hρinj hve ▸ hv)
    have hq : B (ρ (x 0)) (ρ (x 0)) = B (y 0) (y 0) := by rw [hρ]; exact hg 0 0
    have hS : ∀ s ∈ S, B (ρ (x 0)) s = B (y 0) s := by
      have hle : S ≤ LinearMap.ker (B (ρ (x 0)) - B (y 0)) := by
        rw [hSdef, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply]
        rw [sub_eq_zero]
        conv_lhs => rw [← hρx i, hρ]
        exact hg 0 i.succ
      intro s hs
      exact sub_eq_zero.1 (LinearMap.mem_ker.1 (hle hs))
    obtain ⟨τ, hτ, hτS, hτa⟩ := step hsym hnd S _ _ ha hy'.2 hq hS
    refine ⟨τ ∘ₗ ρ, fun v w => by simp only [LinearMap.comp_apply, hτ, hρ], ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hτa
    · simp only [LinearMap.comp_apply]
      have := hρx i
      simp only [Fin.tail] at this
      rw [this]
      exact hτS _ (subset_span ⟨i, rfl⟩)

/-- **Witt's extension theorem.** `B` symmetric with trivial radical on a
finite-dimensional space, char `≠ 2`; `U`, `W` arbitrary subspaces. The second
radical hypothesis duplicates the first; it is kept so existing call sites
(`... hsym horth horth U W e hiso`) work unchanged. -/
theorem witt_extension (B : LinearMap.BilinForm K V) (hsym : ∀ x y, B x y = B y x)
    (hrad : B.orthogonal ⊤ = ⊥) (_hrad' : B.orthogonal ⊤ = ⊥)
    (U W : Submodule K V) (e : U ≃ₗ[K] W)
    (he : ∀ u v : U, B (e u) (e v) = B u v) :
    ∃ Q : V ≃ₗ[K] V, (∀ v w, B (Q v) (Q w) = B v w) ∧ ∀ u : U, Q u = e u := by
  have hR : ∀ v, (∀ w, B w v = 0) → v = 0 := by
    intro v hv
    have : v ∈ B.orthogonal ⊤ := fun n _ => hv n
    rw [hrad] at this
    exact (Submodule.mem_bot K).1 this
  have hnd : B.Nondegenerate :=
    ⟨fun v hv => hR v (fun w => by rw [hsym]; exact hv w), fun v hv => hR v hv⟩
  let b := Module.finBasis K U
  have hx : LinearIndependent K (fun i => (b i : V)) :=
    b.linearIndependent.map' U.subtype U.ker_subtype
  have hy : LinearIndependent K (fun i => (e (b i) : V)) :=
    (b.linearIndependent.map' e.toLinearMap e.ker).map' W.subtype W.ker_subtype
  obtain ⟨Q₀, hQ₀, hQx⟩ := extend_family hsym hnd hR _ _ _ hx hy
    (fun i j => (he (b i) (b j)).symm)
  refine ⟨LinearEquiv.ofInjectiveEndo Q₀ (injective_of_isom hR hQ₀), hQ₀, ?_⟩
  have hcomp : Q₀ ∘ₗ U.subtype = W.subtype ∘ₗ e.toLinearMap :=
    b.ext (fun i => hQx i)
  intro u
  exact LinearMap.congr_fun hcomp u

end Problem18OwnWitt20261004
end

-- Module 31/1686: Mathproof.Meta.Problem18FullOddWittRecovery20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Complete odd-characteristic symmetric recovery

The ambient form is nonsingular, but the images of C and D may be degenerate
and neither map need be surjective. The extension is obtained from the in-house
Witt extension theorem `Problem18OwnWitt20261004.witt_extension`, not assumed.
-/
namespace Problem18FullOddWittRecovery20260929

variable {K M V : Type*} [Field K] [NeZero (2 : K)]
  [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem ambient_isometry_of_kernel_and_gram
    (B : LinearMap.BilinForm K V)
    (hsym : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate)
    (C D : M →ₗ[K] V)
    (hker : LinearMap.ker C = LinearMap.ker D)
    (hgram : ∀ x y, B (C x) (C y) = B (D x) (D y)) :
    ∃ Q : V ≃ₗ[K] V,
      (∀ x, Q (C x) = D x) ∧ (∀ v w, B (Q v) (Q w) = B v w) := by
  obtain ⟨e, he, hiso⟩ :=
    Problem18GeneralPairingRecovery20260929.exists_range_equiv_preserving_pairing
      C D (fun v w => B v w) hker hgram
  have horth : B.orthogonal ⊤ = ⊥ := B.orthogonal_top_eq_bot hnd
  obtain ⟨Q, hQ, hext⟩ :=
    Problem18OwnWitt20261004.witt_extension B hsym horth horth
      (LinearMap.range C) (LinearMap.range D) e (fun u v => (hiso u v).symm)
  refine ⟨Q, ?_, hQ⟩
  intro x
  have hx := hext ⟨C x, LinearMap.mem_range_self C x⟩
  simpa only [he x] using hx

/-- An exact criterion, valid even for singular pullback Grams. -/
theorem exists_ambient_isometry_iff_kernel_and_gram
    (B : LinearMap.BilinForm K V)
    (hsym : ∀ x y, B x y = B y x) (hnd : B.Nondegenerate)
    (C D : M →ₗ[K] V) :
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
      exact (Q.map_eq_zero_iff).symm
    · intro x y
      rw [← hQ x, ← hQ y, hpres]
  · rintro ⟨hker, hgram⟩
    exact ambient_isometry_of_kernel_and_gram B hsym hnd C D hker hgram

end Problem18FullOddWittRecovery20260929
end

-- Module 32/1686: Mathproof.Meta.Problem18FiniteSymmetricRecovery20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact final-factor recovery for every finite-field nonsingular symmetric
bilinear form. Only the kernel test is augmented in characteristic two;
the original Gram equality already determines all added pairings. -/
namespace Problem18FiniteSymmetricRecovery20260929
open Problem18CharTwoMarkedWitt20260929 Problem18MarkedRecovery20260929
variable {K M V : Type*} [Field K] [Fintype K]
  [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V] [Finite V]

/-- A source-independent marker: canonical in characteristic two, zero otherwise. -/
noncomputable def recoveryMarker (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hsym : B.IsSymm) : V := by
  classical
  exact if h : (2 : K) = 0 then
    letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).mpr h
    canonicalVector B hB hsym
  else 0

/-- In characteristic two, the original Gram equality determines all
pairings with the canonical marker, including for degenerate images. -/
theorem augmented_gram_of_gram [CharP K 2]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (C D : M →ₗ[K] V)
    (hgram : ∀ x y, B (C x) (C y) = B (D x) (D y)) :
    ∀ x y : M × K,
      B (augment C (canonicalVector B hB hsym) x)
        (augment C (canonicalVector B hB hsym) y) =
      B (augment D (canonicalVector B hB hsym) x)
        (augment D (canonicalVector B hB hsym) y) := by
  let e := canonicalVector B hB hsym
  have hmarker (x : M) : B (C x) e = B (D x) e := by
    apply frobenius_inj K 2
    change B (C x) e ^ 2 = B (D x) e ^ 2
    rw [← canonicalVector_diagonal B hB hsym, ← canonicalVector_diagonal B hB hsym]
    exact hgram x x
  have hmarker' (x : M) : B e (C x) = B e (D x) := by
    rw [hsym.eq e (C x), hmarker, hsym.eq (D x) e]
  intro x y
  change B (C x.1 + x.2 • e) (C y.1 + y.2 • e) =
    B (D x.1 + x.2 • e) (D y.1 + y.2 • e)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hgram, hmarker, hmarker']

theorem augment_zero_ker_iff (C D : M →ₗ[K] V) :
    LinearMap.ker (augment C 0) = LinearMap.ker (augment D 0) ↔
      LinearMap.ker C = LinearMap.ker D := by
  constructor
  · intro h
    ext x
    have hx := SetLike.ext_iff.mp h (x, 0)
    simpa using hx
  · intro h
    ext x
    have hx := SetLike.ext_iff.mp h x.1
    simpa using hx

/-- Universal exact recovery criterion for nonsingular symmetric bilinear
forms over finite fields, with arbitrary source and target maps. -/
theorem finite_symmetric_recovery_iff
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (C D : M →ₗ[K] V) :
    (∃ Q : V ≃ₗ[K] V, (∀ x, Q (C x) = D x) ∧
      (∀ v w, B (Q v) (Q w) = B v w)) ↔
    LinearMap.ker (augment C (recoveryMarker B hB hsym)) =
      LinearMap.ker (augment D (recoveryMarker B hB hsym)) ∧
    ∀ x y, B (C x) (C y) = B (D x) (D y) := by
  classical
  by_cases htwo : (2 : K) = 0
  · letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).mpr htwo
    simp only [recoveryMarker, dif_pos htwo]
    rw [characteristic_two_recovery_iff B hB hsym C D]
    dsimp only
    constructor
    · rintro ⟨hker, hgram⟩
      exact ⟨hker, fun x y => by simpa using hgram (x, 0) (y, 0)⟩
    · rintro ⟨hker, hgram⟩
      exact ⟨hker, augmented_gram_of_gram B hB hsym C D hgram⟩
  · letI : NeZero (2 : K) := ⟨htwo⟩
    simp only [recoveryMarker, dif_neg htwo, augment_zero_ker_iff]
    exact Problem18FullOddWittRecovery20260929.exists_ambient_isometry_iff_kernel_and_gram
      B hsym.eq hB C D

end Problem18FiniteSymmetricRecovery20260929
end

