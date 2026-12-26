/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0582

@[expose] public section
set_option linter.all false

-- Module 450/1686: Mathproof.Meta.Problem18FixedFieldAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18FixedFieldAnchor20260930
open scoped BigOperators Matrix
set_option maxHeartbeats 800000
open Mathproof.Problem18ExtensionSubspaceFraction20260930
open Mathproof.Problem18UniformFiberProbability20260930
open Mathproof.Problem18GramImageUniformity20260930
open Mathproof.Problem18AnchorGramRankTail20260930
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E]
  [Algebra K E] [FiniteDimensional K E]

/-- The extension-stable image fraction in every high-rank stratum. -/
theorem stable_fraction_high_rank {n r s : ℕ}
    [Module E (Fin n → K)] [IsScalarTower K E (Fin n → K)]
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n) (hrs : r ≤ 2*s) (hsr : s ≤ r) :
    (Nat.card {W : Submodule K (Fin n → K) //
      Module.finrank K W=s ∧ ExtensionStable (E := E) W} : ℝ) /
      Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W=s} ≤
    16*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  classical
  letI : FiniteDimensional E (Fin n → K) :=
    Module.Finite.of_restrictScalars_finite K E _
  by_cases hne : Nonempty {W : Submodule K (Fin n → K) //
      Module.finrank K W=s ∧ ExtensionStable (E := E) W}
  · let W := hne.some
    let U := extendStable W.val W.property.2
    let e := Module.finrank K E
    let d := Module.finrank E (Fin n → K)
    let t := Module.finrank E U
    have hs : s=e*t := W.property.1.symm.trans (stable_finrank W.val W.property.2)
    have hn : n=e*d := by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        (Module.finrank_mul_finrank K E (Fin n → K)).symm
    have ht : t ≤ d := U.finrank_le
    have hb := stable_subspace_fraction_le (K := K) (E := E) (V := Fin n → K) t ht
    have hc : Nat.card {W : Submodule K (Fin n → K) //
        Module.finrank K W=s ∧ ExtensionStable (E := E) W} =
      Nat.card {W : Submodule K (Fin n → K) //
        ExtensionStable (E := E) W ∧ Module.finrank K W=e*t} := by
      apply Nat.card_congr (Equiv.subtypeEquivRight _)
      intro W
      rw [hs, and_comm]
    rw [hc, hs]
    apply hb.trans
    have hns : n-s=e*(d-t) := by rw [hn, hs, Nat.mul_sub_left_distrib]
    have h1 : n ≤ 2*(n-s) := by omega
    have hm := Nat.mul_le_mul h1 hrs
    have h2 : e ≤ 2*(e-1) := by dsimp [e]; omega
    have hp := Nat.mul_le_mul_right (e*t*(d-t)) h2
    have hexp : n*r/8 ≤ e*(e-1)*t*(d-t) := by
      apply Nat.div_le_of_le_mul
      have hh : s*(n-s) ≤ 2*(e*(e-1)*t*(d-t)) := by
        rw [hns,hs]
        nlinarith only [hp]
      nlinarith only [hm,hh]
    have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Nat.one_le_of_lt Fintype.one_lt_card)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq hexp)
  · letI : IsEmpty {W : Submodule K (Fin n → K) //
      Module.finrank K W=s ∧ ExtensionStable (E := E) W} := not_nonempty_iff.mp hne
    simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, zero_div]
    positivity

noncomputable def eventFibersEquiv {Ω I : Type*} (f : Ω → I) (P : Ω → Prop) :
    {x : Ω // P x} ≃ ((i : I) × {x : Ω // f x=i ∧ P x}) where
  toFun x := ⟨f x.val, ⟨x.val, rfl, x.property⟩⟩
  invFun z := ⟨z.2.val, z.2.property.2⟩
  left_inv x := rfl
  right_inv z := by rcases z with ⟨i,⟨x,hx,hP⟩⟩; subst i; rfl

open Classical in
theorem event_card_sum {Ω I : Type*} [Finite Ω] [Fintype I]
    (f : Ω → I) (P : Ω → Prop) :
    (Nat.card {x : Ω // P x} : ℝ) = ∑ i : I, (Nat.card {x : Ω // f x=i ∧ P x} : ℝ) := by
  rw [Nat.card_congr (eventFibersEquiv f P), Nat.card_sigma, Nat.cast_sum]

/-- Summing the actual conditional image law introduces no factor for the number of ranks. -/
theorem high_rank_stable_card_le {n r : ℕ}
    [Module E (Fin n → K)] [IsScalarTower K E (Fin n → K)]
    {Ω : Type*} [Fintype Ω] (f : Ω → Submodule K (Fin n → K))
    (hrank : ∀ x, Module.finrank K (f x) ≤ r)
    (hf : ∀ W W' : Submodule K (Fin n → K), Module.finrank K W=Module.finrank K W' →
      Nat.card {x : Ω // f x=W}=Nat.card {x : Ω // f x=W'})
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n) :
    (Nat.card {x : Ω // r ≤ 2*Module.finrank K (f x) ∧ ExtensionStable (E := E) (f x)} : ℝ) ≤
      16*((Fintype.card K : ℝ)^(n*r/8))⁻¹*Fintype.card Ω := by
  classical
  let d : Ω → Fin (r+1) := fun x => ⟨Module.finrank K (f x), by have := hrank x; omega⟩
  let P : Ω → Prop := fun x => r ≤ 2*Module.finrank K (f x) ∧ ExtensionStable (E := E) (f x)
  let ε : ℝ := 16*((Fintype.card K : ℝ)^(n*r/8))⁻¹
  have hterm (i : Fin (r+1)) :
      (Nat.card {x : Ω // d x=i ∧ P x} : ℝ) ≤ ε*Nat.card {x : Ω // d x=i} := by
    by_cases hi : r ≤ 2*i.val
    · have heq : Nat.card {x : Ω // d x=i ∧ P x} =
        Nat.card {x : Ω // Module.finrank K (f x)=i.val ∧ ExtensionStable (E := E) (f x)} := by
        apply Nat.card_congr (Equiv.subtypeEquivRight _)
        intro x
        simp only [P, d, Fin.ext_iff]
        constructor
        · intro h; exact ⟨h.1,h.2.2⟩
        · intro h; exact ⟨h.1,by omega,h.2⟩
      rw [heq, stratum_event_card_factor f (fun W => Module.finrank K W=i.val)
        (ExtensionStable (E := E)) (fun W W' hW hW' => hf W W' (hW.trans hW'.symm))]
      have hb := stable_fraction_high_rank (K := K) (E := E) he hrn hi (Nat.le_of_lt_succ i.isLt)
      have hc : Nat.card {x : Ω // Module.finrank K (f x)=i.val} = Nat.card {x : Ω // d x=i} := by
        apply Nat.card_congr (Equiv.subtypeEquivRight _)
        intro x
        change (d x).val=i.val ↔ d x=i
        exact Fin.ext_iff.symm
      rw [hc, mul_comm]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    · have hz : IsEmpty {x : Ω // d x=i ∧ P x} := ⟨fun x => by
        have hd : Module.finrank K (f x.val)=i.val := congrArg Fin.val x.property.1
        exact hi (by rw [← hd]; exact x.property.2.1)⟩
      letI := hz
      simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
      positivity
  rw [event_card_sum d P]
  calc
    _ ≤ ∑ i : Fin (r+1), ε*Nat.card {x : Ω // d x=i} := Finset.sum_le_sum (fun i _ => hterm i)
    _ = ε*(Fintype.card Ω) := by
      rw [← Finset.mul_sum]
      have hc := event_card_sum d (fun _ => True)
      simp only [and_true, Nat.card_eq_fintype_card, Fintype.card_subtype_true] at hc
      simpa only [Nat.card_eq_fintype_card] using congrArg (fun z : ℝ => ε*z) hc.symm

/-- Transfer of the proved low-rank tail through the proved high-rank image law. -/
theorem stable_image_probability_le {n r : ℕ}
    [Module E (Fin n → K)] [IsScalarTower K E (Fin n → K)]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → Submodule K (Fin n → K))
    (hrank : ∀ x, Module.finrank K (f x) ≤ r)
    (hf : ∀ W W' : Submodule K (Fin n → K), Module.finrank K W=Module.finrank K W' →
      Nat.card {x : Ω // f x=W}=Nat.card {x : Ω // f x=W'})
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n) (L : ℝ)
    (hL : (Nat.card {x : Ω // 2*Module.finrank K (f x)< r} : ℝ)/Fintype.card Ω ≤ L) :
    (Nat.card {x : Ω // ExtensionStable (E := E) (f x)} : ℝ)/Fintype.card Ω ≤
      L + 16*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  classical
  have hsub : Finset.univ.filter (fun x : Ω => ExtensionStable (E := E) (f x)) ⊆
      Finset.univ.filter (fun x : Ω => 2*Module.finrank K (f x)< r) ∪
        Finset.univ.filter (fun x : Ω => r ≤ 2*Module.finrank K (f x) ∧ ExtensionStable (E := E) (f x)) := by
    intro x hx
    have hs := (Finset.mem_filter.mp hx).2
    by_cases hl : 2*Module.finrank K (f x)< r <;> simp_all
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcr : (Nat.card {x : Ω // ExtensionStable (E := E) (f x)} : ℝ) ≤
      Nat.card {x : Ω // 2*Module.finrank K (f x)< r} +
      (Nat.card {x : Ω // r ≤ 2*Module.finrank K (f x) ∧ ExtensionStable (E := E) (f x)} : ℝ) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast hc
  have hh := high_rank_stable_card_le f hrank hf he hrn
  have hp : (0 : ℝ)<Fintype.card Ω := by positivity
  calc
    _ ≤ ((Nat.card {x : Ω // 2*Module.finrank K (f x)< r} : ℝ)+
      Nat.card {x : Ω // r ≤ 2*Module.finrank K (f x) ∧ ExtensionStable (E := E) (f x)}) /
        Fintype.card Ω := div_le_div_of_nonneg_right hcr hp.le
    _ = _ := add_div _ _ _
    _ ≤ L + 16*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
      apply add_le_add hL
      exact (div_le_iff₀ hp).mpr hh

/-- A commuting operator's actual image is an extension-field subspace. -/
theorem commuting_range_stable {n : ℕ}
    [Module E (Fin n → K)] [IsScalarTower K E (Fin n → K)]
    (T : Module.End K (Fin n → K)) (hT : ∀ a : E, ∀ x, T (a•x)=a•T x) :
    ExtensionStable (E := E) (LinearMap.range T) := by
  intro a y hy
  obtain ⟨x,rfl⟩ := hy
  exact ⟨a•x,hT a x⟩

/-- Actual fixed-field bilinear Gram image tail for every nonsingular anchor metric. -/
theorem gram_stable_image_probability_le {n r : ℕ}
    [Module E (Fin n → K)] [IsScalarTower K E (Fin n → K)]
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n)
    (J : Matrix (Fin r) (Fin r) K) (hJ : J.det≠0) :
    (Nat.card {X : Matrix (Fin n) (Fin r) K //
      ExtensionStable (E := E) (LinearMap.range (X*J*X.transpose).mulVecLin)} : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+5)*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  classical
  have h := stable_image_probability_le (E := E)
    (fun X : Matrix (Fin n) (Fin r) K => LinearMap.range (X*J*X.transpose).mulVecLin)
    (fun X => (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (by simpa using X.rank_le_card_width)))
    (fun W W' h => gram_image_fiber_card_eq J W W' h) he hrn
    (4*(r+1)*((Fintype.card K : ℝ)^(n*r/8))⁻¹)
    (by
      have hb := gram_low_rank_probability_le (K := K) n r hrn J hJ
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      convert hb using 1
      congr 2)
  convert h using 1 <;> push_cast <;> ring

/-- The identical fixed-field image tail for Hermitian Gram anchors. -/
theorem hermitian_gram_stable_image_probability_le [StarRing K] {n r : ℕ}
    [Module E (Fin n → K)] [IsScalarTower K E (Fin n → K)]
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n)
    (J : Matrix (Fin r) (Fin r) K) (hJ : J.det≠0) :
    (Nat.card {X : Matrix (Fin n) (Fin r) K //
      ExtensionStable (E := E) (LinearMap.range (X*J*Xᴴ).mulVecLin)} : ℝ) /
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+5)*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  classical
  have h := stable_image_probability_le (E := E)
    (fun X : Matrix (Fin n) (Fin r) K => LinearMap.range (X*J*Xᴴ).mulVecLin)
    (fun X => (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (by simpa using X.rank_le_card_width)))
    (fun W W' h => hermitian_gram_image_fiber_card_eq J W W' h) he hrn
    (4*(r+1)*((Fintype.card K : ℝ)^(n*r/8))⁻¹)
    (by
      have hb := hermitian_gram_low_rank_probability_le (K := K) n r hrn J hJ
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      convert hb using 1
      congr 2)
  convert h using 1 <;> push_cast <;> ring

end Mathproof.Problem18FixedFieldAnchor20260930
end

-- Module 451/1686: Mathproof.Meta.Problem18FormOrbitDensity20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform concrete orbit denominator for the extension-field double count. -/
namespace Mathproof.Problem18FormOrbitDensity20260930
open Mathproof.Problem18FormOrbitCount20260930
open Mathproof.Problem18RankDensity20260929
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

theorem linearEquiv_card_eq_fullRank :
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) =
      Nat.card {M : Matrix (Fin n) (Fin n) K // M.rank = n} := by
  classical
  let e : Matrix.GeneralLinearGroup (Fin n) K ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))
  calc
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) =
        Nat.card (Matrix.GeneralLinearGroup (Fin n) K) := Nat.card_congr e.toEquiv.symm
    _ = Nat.card {M : Matrix (Fin n) (Fin n) K // M.rank = n} := by
      rw [Matrix.card_GL_field, fullRowRank_card le_rfl]

theorem linearEquiv_card_ge_quarter :
    (1 / 4 : ℝ) * (Fintype.card K : ℝ) ^ (n * n) ≤
      Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) := by
  have h := fullRowRank_density_ge_quarter (K := K) (d := n) (n := n) le_rfl
  have hc : Nat.card (Matrix (Fin n) (Fin n) K) = Fintype.card K ^ (n * n) := by
    simp [Matrix, Nat.card_eq_fintype_card, ← pow_mul]
  rw [hc, Nat.cast_pow] at h
  have hp : (0 : ℝ) < (Fintype.card K : ℝ) ^ (n * n) := by positivity
  have h' := (le_div_iff₀ hp).mp h
  rw [linearEquiv_card_eq_fullRank]
  exact h'

theorem choose_pair_sum (n : ℕ) : n * n = (n + 1).choose 2 + n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h1 : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.add_comm _ _
      have h2 : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.add_comm _ _
      change (n + 1) * (n + 1) = (n + 1 + 1).choose 2 + (n + 1).choose 2
      nlinarith

/-- Includes orthogonal, alternating, and Hermitian forms in every characteristic. -/
theorem formOrbit_card_ge_quarter (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) :
    (1 / 4 : ℝ) * (Fintype.card K : ℝ) ^ (n.choose 2) ≤ Nat.card (FormOrbit σ B) := by
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  apply (mul_le_mul_iff_left₀ (pow_pos hq ((n + 1).choose 2))).mp
  calc
    (1 / 4 * (Fintype.card K : ℝ) ^ (n.choose 2)) *
        (Fintype.card K : ℝ) ^ ((n + 1).choose 2) =
        1 / 4 * (Fintype.card K : ℝ) ^ (n * n) := by
      rw [mul_assoc, ← pow_add, choose_pair_sum, Nat.add_comm (n.choose 2)]
    _ ≤ Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) := linearEquiv_card_ge_quarter
    _ ≤ (Nat.card (FormOrbit σ B) : ℝ) * (Fintype.card K : ℝ) ^ ((n + 1).choose 2) := by
      exact_mod_cast linearEquiv_card_le_orbit_mul σ B hB

end Mathproof.Problem18FormOrbitDensity20260930
end

-- Module 452/1686: Mathproof.Meta.Problem18FieldEmbeddingBound20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The concrete extension-field embedding bound in division-free form. -/
namespace Mathproof.Problem18FieldEmbeddingBound20260930
open Mathproof.Problem18FieldEmbeddingConjugacy20260930
open Mathproof.Problem18FieldEmbeddingCount20260930
open Mathproof.Problem18FormOrbitDensity20260930

theorem automorphism_card_congr {R U W : Type*} [Field R]
    [AddCommGroup U] [AddCommGroup W] [Module R U] [Module R W]
    (e : U ≃ₗ[R] W) : Nat.card (U ≃ₗ[R] U) = Nat.card (W ≃ₗ[R] W) := by
  exact Nat.card_congr
    (((LinearMap.GeneralLinearGroup.generalLinearEquiv R U).symm.trans
      ((LinearMap.GeneralLinearGroup.congrLinearEquiv e).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv R W))).toEquiv)

theorem automorphism_card_ge_quarter {R U : Type*} [Field R] [Fintype R]
    [AddCommGroup U] [Module R U] [FiniteDimensional R U] :
    (1 / 4 : ℝ) * (Fintype.card R : ℝ) ^ (Module.finrank R U * Module.finrank R U) ≤
      Nat.card (U ≃ₗ[R] U) := by
  rw [automorphism_card_congr (Module.finBasis R U).equivFun]
  exact linearEquiv_card_ge_quarter

theorem coordinate_automorphism_card_le {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) ≤ Fintype.card K ^ (n * n) := by
  rw [linearEquiv_card_eq_fullRank]
  have h := Nat.card_le_card_of_injective
    (fun M : {M : Matrix (Fin n) (Fin n) K // M.rank = n} => M.1)
    Subtype.val_injective
  simpa [Matrix, Nat.card_eq_fintype_card, ← pow_mul] using h

theorem embedding_card_scaled_bound {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Fintype K] [Fintype E] [FiniteDimensional K E]
    {n : ℕ} (ρ : E →ₐ[K] Module.End K (Fin n → K)) :
    (Nat.card (E →ₐ[K] Module.End K (Fin n → K)) : ℝ) *
        (Fintype.card E : ℝ) ^
          (Module.finrank E (ActionSpace ρ) * Module.finrank E (ActionSpace ρ)) ≤
      4 * (Fintype.card K : ℝ) ^ (n * n) := by
  have heq :
      (Nat.card (E →ₐ[K] Module.End K (Fin n → K)) : ℝ) *
          Nat.card (ActionSpace ρ ≃ₗ[E] ActionSpace ρ) =
        Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) := by
    exact_mod_cast embedding_card_mul_extensionAut ρ
  have hlo := automorphism_card_ge_quarter (R := E) (U := ActionSpace ρ)
  have hup : (Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) : ℝ) ≤
      (Fintype.card K : ℝ) ^ (n * n) := by
    exact_mod_cast coordinate_automorphism_card_le (K := K) n
  calc
    (Nat.card (E →ₐ[K] Module.End K (Fin n → K)) : ℝ) *
        (Fintype.card E : ℝ) ^
          (Module.finrank E (ActionSpace ρ) * Module.finrank E (ActionSpace ρ)) =
        4 * ((Nat.card (E →ₐ[K] Module.End K (Fin n → K)) : ℝ) *
          ((1 / 4 : ℝ) * (Fintype.card E : ℝ) ^
            (Module.finrank E (ActionSpace ρ) * Module.finrank E (ActionSpace ρ)))) := by ring
    _ ≤ 4 * ((Nat.card (E →ₐ[K] Module.End K (Fin n → K)) : ℝ) *
          Nat.card (ActionSpace ρ ≃ₗ[E] ActionSpace ρ)) := by
      gcongr
    _ = 4 * Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) := by rw [heq]
    _ ≤ 4 * (Fintype.card K : ℝ) ^ (n * n) := by gcongr

end Mathproof.Problem18FieldEmbeddingBound20260930
end

-- Module 453/1686: Mathproof.Meta.Problem18CompatibleEmbeddingBound20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CompatibleEmbeddingBound20260930
open Mathproof.Problem18FieldEmbeddingConjugacy20260930
open Mathproof.Problem18CompatibleFormCard20260930
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18FormOrbitCount20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] [FiniteDimensional K E] [Algebra.IsSeparable K E] {n : ℕ}

theorem action_finrank_eq (ρ η : E →ₐ[K] Module.End K (Fin n → K)) :
    Module.finrank E (ActionSpace ρ) = Module.finrank E (ActionSpace η) := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := E))
  rw [Module.finrank_mul_finrank K E (ActionSpace ρ),
    Module.finrank_mul_finrank K E (ActionSpace η)]
  exact (forgetAction ρ).finrank_eq.trans (forgetAction η).finrank_eq.symm

/-- The compatible-form count applied to every actual field embedding. -/
theorem incidence_card_le (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (ρ₀ : E →ₐ[K] Module.End K (Fin n → K)) :
    Nat.card (Incidence (n := n) τ σ eps) ≤
      Nat.card (E →ₐ[K] Module.End K (Fin n → K)) *
        Nat.card E ^ ((Module.finrank E (ActionSpace ρ₀) + 1).choose 2) := by
  classical
  letI : Finite ((Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K) :=
    Finite.of_injective
      (fun C : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K =>
        fun x y => C x y) (by
          intro B C h
          apply LinearMap.ext
          intro x
          apply LinearMap.ext
          intro y
          exact congrFun (congrFun h x) y)
  letI : Fintype (E →ₐ[K] Module.End K (Fin n → K)) := Fintype.ofFinite _
  change Nat.card ((ρ : E →ₐ[K] Module.End K (Fin n → K)) × _) ≤ _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ρ : E →ₐ[K] Module.End K (Fin n → K),
        Nat.card E ^ ((Module.finrank E (ActionSpace ρ₀) + 1).choose 2) := by
      apply Finset.sum_le_sum
      intro ρ _
      have h := compatible_forms_card_le (Module.finBasis E (ActionSpace ρ))
        τ σ hcompat hσ eps
      change Nat.card (CompatibleForms (U := ActionSpace ρ) τ σ eps) ≤ _
      simpa only [action_finrank_eq ρ ρ₀] using h
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Concrete double-counting estimate, uniformly including twisted forms. -/
theorem compatible_embedding_card_mul_orbit_le_power
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (ρ₀ : E →ₐ[K] Module.End K (Fin n → K))
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hsym : ∀ x y, B y x = eps * τ (B x y)) :
    Nat.card (CompatibleEmbedding σ (fun x y => B x y)) * Nat.card (FormOrbit τ B) ≤
      Nat.card (E →ₐ[K] Module.End K (Fin n → K)) *
        Nat.card E ^ ((Module.finrank E (ActionSpace ρ₀) + 1).choose 2) :=
  (compatible_embedding_card_mul_orbit_le τ σ eps B hsym).trans
    (incidence_card_le τ σ eps hcompat hσ ρ₀)

end Mathproof.Problem18CompatibleEmbeddingBound20260930
end

-- Module 454/1686: Mathproof.Meta.Problem18CompatibleCommutingCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual compatible commuting operators inject into compatible forms.
The count uses only the established trace lift and upper-triangle encoding. -/
namespace Mathproof.Problem18CompatibleCommutingCount20260930
open Mathproof.Problem18FieldEmbeddingConjugacy20260930
open Mathproof.Problem18CompatibleFormCard20260930
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18CompatibleEmbeddingBound20260930
open Mathproof.Problem18FieldEmbeddingBound20260930
open Mathproof.Problem18FormOrbitCount20260930
open Mathproof.Problem18FormOrbitDensity20260930
open scoped BigOperators

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  {n : ℕ}

abbrev CommutingSelfAdjoint (τ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (ρ : E →ₐ[K] Module.End K (Fin n → K)) :=
  {T : Module.End K (Fin n → K) //
    (∀ x y, B (T x) y = B x (T y)) ∧
    ∀ a x, T (ρ a x) = ρ a (T x)}

noncomputable def commutingToForm (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hsym : ∀ x y, B y x = eps * τ (B x y))
    (ρ : CompatibleEmbedding σ (fun x y => B x y))
    (T : CommutingSelfAdjoint τ B ρ.1) :
    CompatibleForms (U := ActionSpace ρ.1) τ σ eps := by
  refine ⟨B.compl₂ T.1, ?_, ?_⟩
  · intro a x y
    change Fin n → K at x y
    change B (ρ.1 a x) (T.1 y) = B x (T.1 (ρ.1 (σ a) y))
    calc
      _ = B x (ρ.1 (σ a) (T.1 y)) := ρ.2 a x (T.1 y)
      _ = _ := congrArg (fun v => B x v) (T.2.2 (σ a) y).symm
  · intro x y
    change Fin n → K at x y
    change B y (T.1 x) = eps * τ (B x (T.1 y))
    rw [hsym, T.2.1]

theorem commutingToForm_injective (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y))
    (ρ : CompatibleEmbedding σ (fun x y => B x y)) :
    Function.Injective (commutingToForm τ σ eps B hsym ρ) := by
  intro T U h
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply hB.2
  intro x
  rw [map_sub]
  apply sub_eq_zero.mpr
  exact congrArg (fun C : CompatibleForms (U := ActionSpace ρ.1) τ σ eps => C.1 x y) h

/-- Concrete commuting-operator count, uniformly in the base involution. -/
theorem commutingSelfAdjoint_card_le (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y))
    (ρ : CompatibleEmbedding σ (fun x y => B x y)) :
    Nat.card (CommutingSelfAdjoint τ B ρ.1) ≤
      Nat.card E ^ ((Module.finrank E (ActionSpace ρ.1) + 1).choose 2) := by
  letI : Fintype (ActionSpace ρ.1) :=
    Fintype.ofEquiv (Fin n → K) (forgetAction ρ.1).symm.toEquiv
  letI : Finite (CompatibleForms (U := ActionSpace ρ.1) τ σ eps) :=
    Finite.of_injective (fun C : CompatibleForms (U := ActionSpace ρ.1) τ σ eps =>
      fun x y => C.1 x y) (by
        intro C D h
        apply Subtype.ext
        ext x y
        exact congrFun (congrFun h x) y)
  exact (Nat.card_le_card_of_injective _
    (commutingToForm_injective τ σ eps B hB hsym ρ)).trans
    (compatible_forms_card_le (Module.finBasis E (ActionSpace ρ.1))
      τ σ hcompat hσ eps)

/-- Actual incidence, orbit, and extension automorphism counts assembled
without an unknown classical-group-order hypothesis. -/
theorem compatible_embedding_scaled_bound
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (ρ₀ : E →ₐ[K] Module.End K (Fin n → K))
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y)) :
    (Nat.card (CompatibleEmbedding σ (fun x y => B x y)) : ℝ) *
      (Fintype.card K : ℝ)^(n.choose 2) *
      (Fintype.card E : ℝ)^(Module.finrank E (ActionSpace ρ₀) *
        Module.finrank E (ActionSpace ρ₀)) ≤
    16 * (Fintype.card K : ℝ)^(n*n) *
      (Fintype.card E : ℝ)^((Module.finrank E (ActionSpace ρ₀)+1).choose 2) := by
  let N : ℝ := Nat.card (CompatibleEmbedding σ (fun x y => B x y))
  let I : ℝ := Nat.card (E →ₐ[K] Module.End K (Fin n → K))
  let O : ℝ := Nat.card (FormOrbit τ B)
  let q : ℝ := Fintype.card K
  let Q : ℝ := Fintype.card E
  let d := Module.finrank E (ActionSpace ρ₀)
  have hi : N * O ≤ I * Q^((d+1).choose 2) := by
    dsimp [N, O, I, Q, d]
    simp only [← Nat.card_eq_fintype_card]
    exact_mod_cast compatible_embedding_card_mul_orbit_le_power
      τ σ eps hcompat hσ ρ₀ B hsym
  have ho : (1/4 : ℝ)*q^(n.choose 2) ≤ O := formOrbit_card_ge_quarter τ B hB
  have he : I * Q^(d*d) ≤ 4*q^(n*n) := embedding_card_scaled_bound ρ₀
  have hn : 0 ≤ N := by dsimp [N]; positivity
  change N * q^(n.choose 2) * Q^(d*d) ≤ 16*q^(n*n)*Q^((d+1).choose 2)
  calc
    _ = 4*(N*((1/4 : ℝ)*q^(n.choose 2)))*Q^(d*d) := by ring
    _ ≤ 4*(N*O)*Q^(d*d) := by gcongr
    _ ≤ 4*(I*Q^((d+1).choose 2))*Q^(d*d) := by gcongr
    _ = 4*(I*Q^(d*d))*Q^((d+1).choose 2) := by ring
    _ ≤ 4*(4*q^(n*n))*Q^((d+1).choose 2) := by gcongr
    _ = _ := by ring

abbrev CompatiblePair (τ : K ≃+* K) (σ : E ≃+* E)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K) :=
  (ρ : CompatibleEmbedding σ (fun x y => B x y)) × CommutingSelfAdjoint τ B ρ.1

/-- Count pairs of an actual compatible field embedding and an actual
commuting self-adjoint endomorphism. No abstract weighted count is assumed. -/
theorem compatiblePair_card_le
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (ρ₀ : E →ₐ[K] Module.End K (Fin n → K))
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y)) :
    (Nat.card (CompatiblePair τ σ B) : ℝ) ≤
      16 * (Fintype.card K : ℝ)^((n+1).choose 2+n) := by
  classical
  let d := Module.finrank E (ActionSpace ρ₀)
  let q : ℝ := Fintype.card K
  let Q : ℝ := Fintype.card E
  let N : ℝ := Nat.card (CompatibleEmbedding σ (fun x y => B x y))
  let P : ℝ := Nat.card (CompatiblePair τ σ B)
  have hq : 0 < q := by dsimp [q]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  letI : Finite (Module.End K (Fin n → K)) :=
    Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _))
      DFunLike.coe_injective
  letI : Fintype (CompatibleEmbedding σ (fun x y => B x y)) := Fintype.ofFinite _
  have hpNat : Nat.card (CompatiblePair τ σ B) ≤
      Nat.card (CompatibleEmbedding σ (fun x y => B x y)) *
        Nat.card E ^ ((d+1).choose 2) := by
    change Nat.card ((ρ : CompatibleEmbedding σ (fun x y => B x y)) × _) ≤ _
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ρ : CompatibleEmbedding σ (fun x y => B x y),
          Nat.card E ^ ((d+1).choose 2) := by
        apply Finset.sum_le_sum
        intro ρ _
        have h := commutingSelfAdjoint_card_le τ σ eps hcompat hσ B hB hsym ρ
        simpa only [action_finrank_eq ρ.1 ρ₀] using h
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have hp : P ≤ N * Q^((d+1).choose 2) := by
    dsimp [P, N, Q]
    simp only [← Nat.card_eq_fintype_card]
    exact_mod_cast hpNat
  have hscaled := compatible_embedding_scaled_bound τ σ eps hcompat hσ ρ₀ B hB hsym
  change N*q^(n.choose 2)*Q^(d*d) ≤ 16*q^(n*n)*Q^((d+1).choose 2) at hscaled
  have hdim : Module.finrank K E * d = n := by
    have h := Module.finrank_mul_finrank K E (ActionSpace ρ₀)
    rw [(forgetAction ρ₀).finrank_eq] at h
    simpa [d] using h
  have hcard : Q^d = q^n := by
    have hc := Module.card_eq_pow_finrank (K := K) (V := E)
    have hn : Fintype.card E ^ d = Fintype.card K ^ n := by
      rw [hc, ← pow_mul, hdim]
    dsimp [Q, q]
    exact_mod_cast hn
  have htri : 2*((d+1).choose 2) = d*d+d := by
    have h1 := choose_pair_sum d
    have h2 : (d+1).choose 2 = d.choose 2+d := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    omega
  have hs : P*q^(n.choose 2)*Q^(d*d) ≤
      (16*q^(n*n)*q^n)*Q^(d*d) := by
    calc
      _ ≤ (N*Q^((d+1).choose 2))*q^(n.choose 2)*Q^(d*d) := by gcongr
      _ = (N*q^(n.choose 2)*Q^(d*d))*Q^((d+1).choose 2) := by ring
      _ ≤ (16*q^(n*n)*Q^((d+1).choose 2))*Q^((d+1).choose 2) := by gcongr
      _ = (16*q^(n*n)*q^n)*Q^(d*d) := by
        rw [mul_assoc (16*q^(n*n)), ← pow_add]
        rw [← two_mul, htri, pow_add, hcard]
        ring
  have hs' : P*q^(n.choose 2) ≤ 16*q^(n*n)*q^n :=
    (mul_le_mul_iff_left₀ (pow_pos hQ _)).mp hs
  apply (mul_le_mul_iff_left₀ (pow_pos hq (n.choose 2))).mp
  change P*q^(n.choose 2) ≤ (16*q^((n+1).choose 2+n))*q^(n.choose 2)
  calc
    _ ≤ 16*q^(n*n)*q^n := hs'
    _ = _ := by
      rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add]
      congr 2
      rw [choose_pair_sum]
      omega

/-- The universal weighted incidence estimate in base-field cardinality Q.
The normalizer Q^(n choose 2) is valid for every ambient self-adjoint space
whose size is at least this value, including the alternating comparison. -/
theorem compatiblePair_normalized_le
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (ρ₀ : E →ₐ[K] Module.End K (Fin n → K))
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y)) :
    (Nat.card (CompatiblePair τ σ B) : ℝ) /
      (Fintype.card K : ℝ)^(n.choose 2) ≤
      16 * (Fintype.card K : ℝ)^(2*n) := by
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  calc
    _ ≤ 16 * (Fintype.card K : ℝ)^((n+1).choose 2+n) :=
      compatiblePair_card_le τ σ eps hcompat hσ ρ₀ B hB hsym
    _ = _ := by
      rw [mul_assoc, ← pow_add]
      congr 2
      have h : (n+1).choose 2 = n.choose 2+n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      omega

end Mathproof.Problem18CompatibleCommutingCount20260930
end

-- Module 455/1686: Mathproof.Meta.Problem18WeightedCommutant20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Weighted commuting probabilities for actual finite operator samples. -/
namespace Mathproof.Problem18WeightedCommutant20260930
open scoped BigOperators
open Mathproof.Problem18FieldEmbeddingConjugacy20260930
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18CompatibleCommutingCount20260930

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype K] [Fintype E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  {n : ℕ}

/-- Summing probabilities of commuting with compatible labeled embeddings is
bounded for every injectively sampled self-adjoint operator family of the
required size. No uniformity across embeddings or field-isometry count is assumed. -/
theorem weighted_commuting_probability_le
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (ρ₀ : E →ₐ[K] Module.End K (Fin n → K))
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y))
    {S : Type*} [Fintype S]
    (sample : S → Module.End K (Fin n → K)) (hsample : Function.Injective sample)
    (hself : ∀ s x y, B (sample s x) y = B x (sample s y))
    (hsize : (Fintype.card K : ℝ)^(n.choose 2) ≤ Fintype.card S) :
    letI := Fintype.ofFinite (CompatibleEmbedding σ (fun x y => B x y))
    (∑ ρ : CompatibleEmbedding σ (fun x y => B x y),
      (Nat.card {s : S // ∀ a x, sample s (ρ.1 a x) = ρ.1 a (sample s x)} : ℝ) /
        Fintype.card S) ≤ 16 * (Fintype.card K : ℝ)^(2*n) := by
  classical
  letI : Fintype (CompatibleEmbedding σ (fun x y => B x y)) := Fintype.ofFinite _
  letI : Finite (Module.End K (Fin n → K)) :=
    Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _))
      DFunLike.coe_injective
  let Fiber := fun ρ : CompatibleEmbedding σ (fun x y => B x y) =>
    {s : S // ∀ a x, sample s (ρ.1 a x) = ρ.1 a (sample s x)}
  have hf (ρ : CompatibleEmbedding σ (fun x y => B x y)) :
      Nat.card (Fiber ρ) ≤ Nat.card (CommutingSelfAdjoint τ B ρ.1) := by
    let f : Fiber ρ → CommutingSelfAdjoint τ B ρ.1 := fun s =>
      ⟨sample s.1, hself s.1, s.2⟩
    apply Nat.card_le_card_of_injective f
    intro s t h
    apply Subtype.ext
    apply hsample
    exact congrArg Subtype.val h
  have hsum : (∑ ρ : CompatibleEmbedding σ (fun x y => B x y),
      (Nat.card (Fiber ρ) : ℝ)) ≤ Nat.card (CompatiblePair τ σ B) := by
    have hnat : (∑ ρ : CompatibleEmbedding σ (fun x y => B x y),
        Nat.card (Fiber ρ)) ≤ Nat.card (CompatiblePair τ σ B) := by
      change _ ≤ Nat.card ((ρ : CompatibleEmbedding σ (fun x y => B x y)) × _)
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum (fun ρ _ => hf ρ)
    exact_mod_cast hnat
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  change (∑ ρ : CompatibleEmbedding σ (fun x y => B x y),
    (Nat.card (Fiber ρ) : ℝ) / Fintype.card S) ≤ _
  rw [← Finset.sum_div]
  calc
    _ ≤ (Nat.card (CompatiblePair τ σ B) : ℝ) / Fintype.card S :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (Nat.card (CompatiblePair τ σ B) : ℝ) /
        (Fintype.card K : ℝ)^(n.choose 2) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hq _) hsize
    _ ≤ _ := compatiblePair_normalized_le τ σ eps hcompat hσ ρ₀ B hB hsym

/-- The same bound without assuming any field embedding exists. Empty
embedding families contribute zero. -/
theorem weighted_commuting_probability_bound
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E))
    (hσ : Function.Involutive σ)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = eps * τ (B x y))
    {S : Type*} [Fintype S]
    (sample : S → Module.End K (Fin n → K)) (hsample : Function.Injective sample)
    (hself : ∀ s x y, B (sample s x) y = B x (sample s y))
    (hsize : (Fintype.card K : ℝ)^(n.choose 2) ≤ Fintype.card S) :
    letI := Fintype.ofFinite (CompatibleEmbedding σ (fun x y => B x y))
    (∑ ρ : CompatibleEmbedding σ (fun x y => B x y),
      (Nat.card {s : S // ∀ a x, sample s (ρ.1 a x) = ρ.1 a (sample s x)} : ℝ) /
        Fintype.card S) ≤ 16 * (Fintype.card K : ℝ)^(2*n) := by
  classical
  by_cases he : Nonempty (E →ₐ[K] Module.End K (Fin n → K))
  · exact weighted_commuting_probability_le τ σ eps hcompat hσ he.some
      B hB hsym sample hsample hself hsize
  · letI : IsEmpty (E →ₐ[K] Module.End K (Fin n → K)) := not_nonempty_iff.mp he
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity

end Mathproof.Problem18WeightedCommutant20260930
end

-- Module 456/1686: Mathproof.Meta.Problem18EmbeddedFieldUnion20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual existential compatible-field event on the independent product sample.
This bounds that event; full-commutant coverage is a separate algebraic theorem. -/
namespace Mathproof.Problem18EmbeddedFieldUnion20260930
open scoped BigOperators Matrix
open Mathproof.Problem18FixedFieldAnchor20260930
open Mathproof.Problem18WeightedCommutant20260930
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18ProbabilityAssembly20260930
open Mathproof.Problem18GramImageUniformity20260930
open Mathproof.Problem18ExtensionSubspaceFraction20260930
set_option maxHeartbeats 800000

/-- Weighted union over independent product events. -/
theorem product_exists_probability_le {S Ω I : Type*}
    [Fintype S] [Nonempty S] [Fintype Ω] [Nonempty Ω] [Fintype I]
    (A : I → S → Prop) (B : I → Ω → Prop) (C ε : ℝ)
    (hε : 0 ≤ ε)
    (hA : (∑ i : I, (Nat.card {s : S // A i s} : ℝ)/Fintype.card S) ≤ C)
    (hB : ∀ i, (Nat.card {x : Ω // B i x} : ℝ)/Fintype.card Ω ≤ ε) :
    (Nat.card {z : S×Ω // ∃ i, A i z.1 ∧ B i z.2} : ℝ)/Fintype.card (S×Ω) ≤ C*ε := by
  classical
  let E : I → Finset (S×Ω) := fun i =>
    (Finset.univ.filter (A i)) ×ˢ (Finset.univ.filter (B i))
  have heq : Finset.univ.filter (fun z : S×Ω => ∃ i, A i z.1 ∧ B i z.2) =
      Finset.univ.biUnion E := by ext z; simp [E]
  have hc (i : I) : ((E i).card : ℝ)/Fintype.card (S×Ω) =
      ((Nat.card {s : S // A i s} : ℝ)/Fintype.card S) *
      ((Nat.card {x : Ω // B i x} : ℝ)/Fintype.card Ω) := by
    simp only [E,Finset.card_product,Fintype.card_prod,Nat.cast_mul,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
    ring
  calc
    _ = ((Finset.univ.biUnion E).card : ℝ)/Fintype.card (S×Ω) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,heq]
    _ ≤ ∑ i : I, ((E i).card : ℝ)/Fintype.card (S×Ω) := family_union_probability_le E
    _ ≤ ∑ i : I, ((Nat.card {s : S // A i s} : ℝ)/Fintype.card S)*ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hB i) (by positivity)
    _ = (∑ i : I, (Nat.card {s : S // A i s} : ℝ)/Fintype.card S)*ε :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ C*ε := mul_le_mul_of_nonneg_right hA hε

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E]
  [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] {n r : ℕ}

/-- Fixed-field tail stated directly for each algebra embedding. -/
theorem embedding_gram_commuting_probability_le
    (ρ : E →ₐ[K] Module.End K (Fin n → K))
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n)
    (J : Matrix (Fin r) (Fin r) K) (hJ : J.det≠0)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0) :
    (Nat.card {X : Matrix (Fin n) (Fin r) K // ∀ a x,
      (X*J*X.transpose*G).mulVecLin (ρ a x)=ρ a ((X*J*X.transpose*G).mulVecLin x)} : ℝ)/
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+5)*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  letI : Module E (Fin n → K) := Module.compHom _ ρ.toRingHom
  letI : IsScalarTower K E (Fin n → K) := ⟨by
    intro k a x
    change ρ (k•a) x = k•ρ a x
    rw [map_smul]
    rfl⟩
  have hGi := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)
  apply le_trans _ (gram_stable_image_probability_le (E := E) he hrn J hJ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := Nat.card_le_card_of_injective
    (fun X : {X : Matrix (Fin n) (Fin r) K // ∀ a x,
      (X*J*X.transpose*G).mulVecLin (ρ a x)=ρ a ((X*J*X.transpose*G).mulVecLin x)} =>
      (⟨X.val, by
        have hs := commuting_range_stable (X.val*J*X.val.transpose*G).mulVecLin X.property
        rw [range_mul_right_inverse _ _ _ hGi] at hs
        exact hs⟩ : {X : Matrix (Fin n) (Fin r) K //
        ExtensionStable (E := E) (LinearMap.range (X*J*X.transpose).mulVecLin)}))
    (by intro X Y h; have hh := congrArg Subtype.val h; exact Subtype.ext hh)
  exact_mod_cast hc

theorem embedding_hermitian_gram_commuting_probability_le [StarRing K]
    (ρ : E →ₐ[K] Module.End K (Fin n → K))
    (he : 2 ≤ Module.finrank K E) (hrn : 2*r ≤ n)
    (J : Matrix (Fin r) (Fin r) K) (hJ : J.det≠0)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0) :
    (Nat.card {X : Matrix (Fin n) (Fin r) K // ∀ a x,
      (X*J*Xᴴ*G).mulVecLin (ρ a x)=ρ a ((X*J*Xᴴ*G).mulVecLin x)} : ℝ)/
      Fintype.card (Matrix (Fin n) (Fin r) K) ≤
      4*(r+5)*((Fintype.card K : ℝ)^(n*r/8))⁻¹ := by
  letI : Module E (Fin n → K) := Module.compHom _ ρ.toRingHom
  letI : IsScalarTower K E (Fin n → K) := ⟨by
    intro k a x
    change ρ (k•a) x = k•ρ a x
    rw [map_smul]
    rfl⟩
  have hGi := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)
  apply le_trans _ (hermitian_gram_stable_image_probability_le (E := E) he hrn J hJ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := Nat.card_le_card_of_injective
    (fun X : {X : Matrix (Fin n) (Fin r) K // ∀ a x,
      (X*J*Xᴴ*G).mulVecLin (ρ a x)=ρ a ((X*J*Xᴴ*G).mulVecLin x)} =>
      (⟨X.val, by
        have hs := commuting_range_stable (X.val*J*X.valᴴ*G).mulVecLin X.property
        rw [range_mul_right_inverse _ _ _ hGi] at hs
        exact hs⟩ : {X : Matrix (Fin n) (Fin r) K //
        ExtensionStable (E := E) (LinearMap.range (X*J*Xᴴ).mulVecLin)}))
    (by intro X Y h; have hh := congrArg Subtype.val h; exact Subtype.ext hh)
  exact_mod_cast hc

end Mathproof.Problem18EmbeddedFieldUnion20260930
end

-- Module 457/1686: Mathproof.Meta.Problem18HyperbolicGramCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18HyperbolicGramCoordinates20260930
open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorTarget20260930
variable {K : Type*} [Field K]

/-- The same hyperbolic sample, packed as all rectangular matrices. -/
def packed {n m : ℕ} (u : Fin m → (Fin n → K)×(Fin n → K)) :
    Matrix (Fin n) (Fin (m+m)) K :=
  (Matrix.fromCols (fun i j => (u j).1 i) (fun i j => (u j).2 i)).submatrix
    id finSumFinEquiv.symm

noncomputable def packedEquiv (n m : ℕ) :
    (Fin m → (Fin n → K)×(Fin n → K)) ≃ Matrix (Fin n) (Fin (m+m)) K where
  toFun := packed
  invFun X j := (fun i => X i (finSumFinEquiv (Sum.inl j)),
    fun i => X i (finSumFinEquiv (Sum.inr j)))
  left_inv u := by funext j; apply Prod.ext <;> funext i <;> simp only [packed, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromCols] <;> rfl
  right_inv X := by
    funext i c
    obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective c
    cases c <;> simp only [packed, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromCols] <;> rfl

def metricBlocks (m : ℕ) (eps : K) : Matrix (Fin m⊕Fin m) (Fin m⊕Fin m) K :=
  Matrix.fromBlocks 0 1 (eps • 1) 0

def hyperbolicMetric (m : ℕ) (eps : K) : Matrix (Fin (m+m)) (Fin (m+m)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (metricBlocks m eps)

theorem metricBlocks_square (m : ℕ) (eps : K) :
    metricBlocks m eps * metricBlocks m eps = eps • 1 := by
  rw [metricBlocks, Matrix.fromBlocks_multiply]
  simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]

/-- The hyperbolic column metric is nonsingular in every characteristic. -/
theorem hyperbolicMetric_det_ne_zero (m : ℕ) (eps : K) (heps : eps≠0) :
    (hyperbolicMetric m eps).det≠0 := by
  rw [hyperbolicMetric, Matrix.det_reindex_self]
  intro hz
  have h := congrArg Matrix.det (metricBlocks_square m eps)
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one] at h
  exact (pow_ne_zero _ heps) h.symm

theorem packed_gram {n m : ℕ} (u : Fin m → (Fin n → K)×(Fin n → K)) (eps : K) :
    packed u * hyperbolicMetric m eps * (packed u).transpose =
      ∑ j, (Matrix.vecMulVec (u j).1 (u j).2 +
        eps • Matrix.vecMulVec (u j).2 (u j).1) := by
  change ((Matrix.fromCols (fun i j => (u j).1 i) (fun i j => (u j).2 i)).submatrix
    id finSumFinEquiv.symm) * ((metricBlocks m eps).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm) *
    ((Matrix.fromCols (fun i j => (u j).1 i) (fun i j => (u j).2 i)).transpose.submatrix
    finSumFinEquiv.symm id) = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  ext i k
  simp [Matrix.submatrix_apply,metricBlocks,Matrix.mul_apply,Matrix.fromCols,Function.swap,
    Matrix.fromBlocks,Matrix.one_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum,
    mul_comm,mul_left_comm,mul_assoc,add_comm]

theorem packed_hermitian_gram [StarRing K] {n m : ℕ}
    (u : Fin m → (Fin n → K)×(Fin n → K)) :
    packed u * hyperbolicMetric m (1:K) * (packed u)ᴴ =
      ∑ j, (Matrix.vecMulVec (u j).1 (star (u j).2) +
        Matrix.vecMulVec (u j).2 (star (u j).1)) := by
  change ((Matrix.fromCols (fun i j => (u j).1 i) (fun i j => (u j).2 i)).submatrix
    id finSumFinEquiv.symm) * ((metricBlocks m (1:K)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm) *
    ((Matrix.fromCols (fun i j => (u j).1 i) (fun i j => (u j).2 i))ᴴ.submatrix
    finSumFinEquiv.symm id) = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  ext i k
  simp [Matrix.submatrix_apply,metricBlocks,Matrix.mul_apply,Matrix.fromCols,Function.swap,
    Matrix.fromBlocks,Matrix.one_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,Finset.sum_add_distrib,
    mul_comm,mul_left_comm,mul_assoc,add_comm]

/-- Exact bilinear anchor operator, including its ambient form matrix. -/
theorem packed_gram_operator {n m : ℕ}
    (u : Fin m → (Fin n → K)×(Fin n → K)) (eps : K)
    (G : Matrix (Fin n) (Fin n) K) :
    (packed u*hyperbolicMetric m eps*(packed u).transpose*G).mulVecLin =
      ∑ j, anchorPair G.toBilin' eps (u j).1 (u j).2 := by
  rw [packed_gram]
  apply LinearMap.ext
  intro v
  ext i
  simp only [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,Matrix.sum_mulVec,
    Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,
    LinearMap.coe_sum,Finset.sum_apply,anchorPair,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.toBilin'_apply',Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [op_smul_eq_smul,smul_eq_mul] <;> ring

noncomputable def matrixHermitianForm [StarRing K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) : HermitianForm (K := K) (V := Fin n → K) :=
  Matrix.toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) G

theorem matrixHermitianForm_apply [StarRing K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    matrixHermitianForm G x y = star x ⬝ᵥ G*ᵥy := by
  simp only [matrixHermitianForm,Matrix.toLinearMapₛₗ₂'_apply,dotProduct,Matrix.mulVec,
    RingHom.id_apply,starRingEnd_apply,Pi.star_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Exact Hermitian anchor operator in the same packed sample coordinates. -/
theorem packed_hermitian_gram_operator [StarRing K] {n m : ℕ}
    (u : Fin m → (Fin n → K)×(Fin n → K))
    (G : Matrix (Fin n) (Fin n) K) :
    (packed u*hyperbolicMetric m (1:K)*(packed u)ᴴ*G).mulVecLin =
      ∑ j, hermitianAnchorPair (matrixHermitianForm G) (u j).1 (u j).2 := by
  rw [packed_hermitian_gram]
  apply LinearMap.ext
  intro v
  ext i
  simp only [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,Matrix.sum_mulVec,
    Matrix.add_mulVec,Matrix.vecMulVec_mulVec,LinearMap.coe_sum,Finset.sum_apply,
    hermitianAnchorPair,LinearMap.add_apply,LinearMap.smulRight_apply,
    matrixHermitianForm_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [op_smul_eq_smul,smul_eq_mul] <;> ring

/-- Equality of the actual uniform laws, for every event on bilinear anchor operators. -/
theorem paired_gram_event_probability [Fintype K] {n m : ℕ} (eps : K)
    (G : Matrix (Fin n) (Fin n) K) (P : Module.End K (Fin n → K) → Prop) :
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      P (∑ j, anchorPair G.toBilin' eps (u j).1 (u j).2)} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) =
    (Nat.card {X : Matrix (Fin n) (Fin (m+m)) K //
      P ((X*hyperbolicMetric m eps*X.transpose*G).mulVecLin)} : ℝ)/
      Fintype.card (Matrix (Fin n) (Fin (m+m)) K) := by
  let e := Equiv.subtypeEquiv (packedEquiv (K := K) n m)
    (p := fun u => P (∑ j, anchorPair G.toBilin' eps (u j).1 (u j).2))
    (q := fun X => P (X*hyperbolicMetric m eps*X.transpose*G).mulVecLin)
    (fun u => by
      change P (∑ j, anchorPair G.toBilin' eps (u j).1 (u j).2) ↔
        P (packed u*hyperbolicMetric m eps*(packed u).transpose*G).mulVecLin
      rw [packed_gram_operator])
  rw [Nat.card_congr e,Fintype.card_congr (packedEquiv (K := K) n m)]

/-- Equality of the actual uniform laws for Hermitian anchors. -/
theorem paired_hermitian_gram_event_probability [Fintype K] [StarRing K] {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (P : Module.End K (Fin n → K) → Prop) :
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      P (∑ j, hermitianAnchorPair (matrixHermitianForm G) (u j).1 (u j).2)} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) =
    (Nat.card {X : Matrix (Fin n) (Fin (m+m)) K //
      P ((X*hyperbolicMetric m (1:K)*Xᴴ*G).mulVecLin)} : ℝ)/
      Fintype.card (Matrix (Fin n) (Fin (m+m)) K) := by
  let e := Equiv.subtypeEquiv (packedEquiv (K := K) n m)
    (p := fun u => P (∑ j, hermitianAnchorPair (matrixHermitianForm G) (u j).1 (u j).2))
    (q := fun X => P (X*hyperbolicMetric m (1:K)*Xᴴ*G).mulVecLin)
    (fun u => by
      change P (∑ j, hermitianAnchorPair (matrixHermitianForm G) (u j).1 (u j).2) ↔
        P (packed u*hyperbolicMetric m (1:K)*(packed u)ᴴ*G).mulVecLin
      rw [packed_hermitian_gram_operator])
  rw [Nat.card_congr e,Fintype.card_congr (packedEquiv (K := K) n m)]

end Mathproof.Problem18HyperbolicGramCoordinates20260930
end

-- Module 458/1686: Mathproof.Meta.Problem18RootComplementModels20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootComplementModels20261001
open scoped Matrix
open Classical
open Problem18RootComplementNormalForms20261001 Problem18HyperbolicGramCoordinates20260930
variable {K : Type*} [Field K] [Fintype K] {m : Nat}

/-- The actual packed hyperbolic matrix is alternating, in every characteristic. -/
theorem hyperbolic_alternating (m : Nat) :
    (hyperbolicMetric m (-1:K)).toBilin'.IsAlt := by
  apply Problem18AlternatingCoordinateModel20260930.toBilin_isAlt
    ⟨hyperbolicMetric m (-1:K), ?_⟩
  constructor
  · intro i
    obtain ⟨i,rfl⟩:=finSumFinEquiv.surjective i
    simp only [hyperbolicMetric,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    cases i <;> simp [metricBlocks,Matrix.fromBlocks]
  · intro i j
    obtain ⟨i,rfl⟩:=finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective j
    simp only [hyperbolicMetric,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    cases i <;> cases j <;>
      simp [metricBlocks,Matrix.fromBlocks,Matrix.one_apply,eq_comm]

/-- Actual hyperbolic coordinates of an arbitrary alternating complement. -/
theorem alternating_normal_form (J : Matrix (Fin (m+m)) (Fin (m+m)) K)
    (hn : J.det ≠ 0) (ha : J.toBilin'.IsAlt) :
    ∃ R : (Matrix (Fin (m+m)) (Fin (m+m)) K)ˣ,
      R.valᵀ*J*R.val=hyperbolicMetric m (-1:K) := by
  obtain ⟨e,he⟩:=Problem18AlternatingClassification20260930.alternating_isometry_of_finrank_eq
    (hyperbolicMetric m (-1:K)).toBilin' J.toBilin' (hyperbolic_alternating m) ha
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      (hyperbolicMetric_det_ne_zero m (-1:K) (neg_ne_zero.mpr one_ne_zero)))
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hn) rfl
  exact ⟨matrixUnit e,matrixUnit_congruence e J _ he⟩

/-- Hermitian normal coordinates produced from the actual complement, with no
normalization premise and no square-root algorithm. -/
theorem hermitian_normal_form [StarRing K] {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ x : K,star x=x^Nat.card F)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsHermitian) (hn : J.det ≠ 0) :
    ∃ R : (Matrix (Fin m) (Fin m) K)ˣ,R.valᴴ*J*R.val=1 := by
  obtain ⟨P,hP,hg⟩:=Problem18ClassicalOrbitBoundary20260930.exists_gram_factor hcard hstar J hJ hn
  obtain ⟨u,rfl⟩:=(Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
  refine ⟨u⁻¹,?_⟩
  rw [←hg]
  calc
    (u⁻¹).valᴴ*(u.valᴴ*u.val)*(u⁻¹).val=(u.val*(u⁻¹).val)ᴴ*(u.val*(u⁻¹).val) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _=1 := by simp

end Mathproof.Problem18RootComplementModels20261001
end

-- Module 459/1686: Mathproof.Meta.Problem18AveragedQuadraticConstraint20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AveragedQuadraticConstraint20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18QuadraticPhase20260930
open Mathproof.Problem18QuadraticRestriction20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype V]

/-- Actual restricted quadratic phases, in every characteristic. -/
theorem constrained_quadratic_moment_le (Q : QuadraticForm K V)
    {d : ℕ} (g : (Fin d → K) →ₗ[K] Module.Dual K V)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) :
    (‖(∑ x : constraintKernel g, ψ (Q x.val)) /
      (Fintype.card (constraintKernel g) : ℂ)‖^2)^m ≤
    (((Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin) -
      2*Module.finrank K ↥(LinearMap.range g ⊓ LinearMap.range Q.polarBilin)))⁻¹)^m := by
  have ht := quadratic_twist_dichotomy (Q.comp (constraintKernel g).subtype) ψ hψ 1
  simp only [AddChar.one_apply,mul_one,QuadraticMap.comp_apply,Submodule.subtype_apply] at ht
  have hr := polar_restriction_rank_loss Q (constraintKernel g)
  rw [constraintKernel_annihilator,inf_comm] at hr
  have he : Module.finrank K (LinearMap.range Q.polarBilin) -
      2*Module.finrank K ↥(LinearMap.range g ⊓ LinearMap.range Q.polarBilin) ≤
      Module.finrank K (LinearMap.range (Q.comp (constraintKernel g).subtype).polarBilin) := Nat.sub_le_iff_le_add.mpr hr
  apply pow_le_pow_left₀ (by positivity)
  rcases ht with ht | ht
  · rw [ht]; positivity
  · rw [ht]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀
      (by exact_mod_cast Fintype.card_pos (α := K)) he)

/-- Uniform independent constraints: no assumed distribution or restriction-rank bound. -/
theorem averaged_quadratic_moment_le (Q : QuadraticForm K V)
    (d : ℕ) (hd : d ≤ Module.finrank K V)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) :
    (∑ g : InjectiveSample K (Module.Dual K V) d,
      (‖(∑ x : constraintKernel g.val, ψ (Q x.val)) /
        (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^m) /
      Nat.card (InjectiveSample K (Module.Dual K V) d) ≤
    ∑ u : Fin (d+1),
      (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
        ((Fintype.card K : ℝ)^(u.val*(Module.finrank K V-
          Module.finrank K (LinearMap.range Q.polarBilin))))⁻¹) *
      (((Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin)-2*u.val))⁻¹)^m := by
  let U := LinearMap.range Q.polarBilin
  let f : ℕ → ℝ := fun u => (((Fintype.card K : ℝ)^(Module.finrank K U-2*u))⁻¹)^m
  have hb := invariant_intersection_weight_average_le U d
    (by rwa [Subspace.dual_finrank_eq]) f (fun _ => by dsimp [f]; positivity)
  rw [Subspace.dual_finrank_eq] at hb
  apply le_trans ?_ hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro g hg
  exact constrained_quadratic_moment_le Q g.val ψ hψ m

end Mathproof.Problem18AveragedQuadraticConstraint20260930
end

-- Module 460/1686: Mathproof.Meta.Problem18IndependentPhaseProduct20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IndependentPhaseProduct20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18AveragedQuadraticConstraint20260930
open Mathproof.Problem18RandomConstraintMoment20260930

/-- Fourier products for actual independent, not necessarily identically weighted inputs. -/
theorem independent_phase_product {I V F : Type*} [Fintype I] [Fintype V]
    [AddCommGroup F] (ψ : AddChar F ℂ) (Q : I → V → F) :
    (∑x : I → V,ψ (∑i,Q i (x i)))/(Fintype.card (I → V) : ℂ) =
      ∏i,((∑x : V,ψ (Q i x))/(Fintype.card V : ℂ)) := by
  have hs (s : Finset I) (x : I → V) : ψ (∑i∈s,Q i (x i))=∏i∈s,ψ (Q i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih => simp [hi,AddChar.map_add_eq_mul,ih]
  simp_rw [hs]
  rw [←Fintype.prod_sum (fun (i : I) (x : V) => ψ (Q i x))]
  simp only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

theorem independent_phase_norm_sq {I V F : Type*} [Fintype I] [Fintype V]
    [AddCommGroup F] (ψ : AddChar F ℂ) (Q : I → V → F) :
    ‖(∑x : I → V,ψ (∑i,Q i (x i)))/(Fintype.card (I → V) : ℂ)‖^2 =
      ∏i,‖(∑x : V,ψ (Q i x))/(Fintype.card V : ℂ)‖^2 := by
  rw [independent_phase_product,norm_prod,Finset.prod_pow]

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype V]

attribute [local irreducible] Finset.univ

/-- Arbitrary nonzero diagonal sample coefficients preserve the same actual restriction bound. -/
theorem weighted_quadratic_moment_le (Q : QuadraticForm K V) {d m : ℕ}
    (g : (Fin d → K) →ₗ[K] Module.Dual K V)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (w : Fin m → K) (hw : ∀i,w i ≠ 0) :
    ‖(∑x : Fin m → constraintKernel g,ψ (∑i,w i*Q (x i).val)) /
      (Fintype.card (Fin m → constraintKernel g) : ℂ)‖^2 ≤
      (((Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin)-
        2*Module.finrank K ↥(LinearMap.range g ⊓ LinearMap.range Q.polarBilin)))⁻¹)^m := by
  have he := independent_phase_norm_sq ψ (fun (i : Fin m) (x : constraintKernel g) => w i*Q x.val)
  have he' : ‖(∑x : Fin m → constraintKernel g,ψ (∑i,w i*Q (x i).val)) /
      (Fintype.card (Fin m → constraintKernel g) : ℂ)‖^2 =
      ∏i : Fin m,‖(∑x : constraintKernel g,ψ (w i*Q x.val)) /
        (Fintype.card (constraintKernel g) : ℂ)‖^2 := by
    convert! he using 1 <;> congr! (postTransparency := .reducible)
  rw [he']
  have hle (i : Fin m) := constrained_quadratic_moment_le Q g (ψ.mulShift (w i))
    (fun h => hψ ((AddChar.mulShift_unit_eq_one_iff ψ (isUnit_iff_ne_zero.mpr (hw i))).mp h)) 1
  simp only [pow_one,AddChar.mulShift_apply] at hle
  calc
    _ ≤ ∏_i : Fin m,((Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin)-
        2*Module.finrank K ↥(LinearMap.range g ⊓ LinearMap.range Q.polarBilin)))⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => hle i)
    _ = _ := by simp

open Mathproof.Problem18InvariantIntersectionAverage20260930
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype

/-- Averaged constraints with arbitrary nonzero sample weights. -/
theorem weighted_average_le (Q : QuadraticForm K V)
    (d : ℕ) (hd : d ≤ Module.finrank K V)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {m : ℕ}
    (w : Fin m → K) (hw : ∀i,w i ≠ 0) :
    (∑g : InjectiveSample K (Module.Dual K V) d,
      ‖(∑x : Fin m → constraintKernel g.val,ψ (∑i,w i*Q (x i).val)) /
        (Fintype.card (Fin m → constraintKernel g.val) : ℂ)‖^2) /
      Nat.card (InjectiveSample K (Module.Dual K V) d) ≤
    ∑u : Fin (d+1),
      (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
        ((Fintype.card K : ℝ)^(u.val*(Module.finrank K V-
          Module.finrank K (LinearMap.range Q.polarBilin))))⁻¹) *
      (((Fintype.card K : ℝ)^(Module.finrank K (LinearMap.range Q.polarBilin)-2*u.val))⁻¹)^m := by
  let U := LinearMap.range Q.polarBilin
  let f : ℕ → ℝ := fun u => (((Fintype.card K : ℝ)^(Module.finrank K U-2*u))⁻¹)^m
  have hb := invariant_intersection_weight_average_le U d
    (by rwa [Subspace.dual_finrank_eq]) f (fun _ => by dsimp [f]; positivity)
  rw [Subspace.dual_finrank_eq] at hb
  apply le_trans ?_ hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun g _ => weighted_quadratic_moment_le Q g.val ψ hψ w hw)

end Mathproof.Problem18IndependentPhaseProduct20260930
end

-- Module 461/1686: Mathproof.Meta.Problem18SymmetricConditionedWeights20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18SymmetricConditionedWeights20260930
open scoped BigOperators
open Mathproof.Problem18FormRankCounts20260930
open Mathproof.Problem18SymmetricEnergy20260930
open Mathproof.Problem18ConditionedEnergy20260930
variable {K : Type*} [Field K] [Fintype K]

noncomputable def rankWeight (q : ℝ) (a b d r : ℕ) : ℝ :=
  ∑ u : Fin (d+1), 16*q^(u.val*(d-u.val)) *
    (q^(u.val*(a*b-a*r)))⁻¹ * (((q^(a*r-2*u.val))⁻¹)^(b-d))

theorem rank_count_weight_bound (q : ℝ) (hq : 0<q)
    (hqcard : q=(Fintype.card K : ℝ)) (a b d r : ℕ) (hr : r≤b) :
    (Nat.card {A : SymMat b K // A.val.rank=r} : ℝ)*rankWeight q a b d r ≤
    ∑u : Fin (d+1), 64*q^(u.val*(d-u.val)+r*(b-r)+(r+1).choose 2)*
      (q^(u.val*(a*b-a*r)+(b-d)*(a*r-2*u.val)))⁻¹ := by
  have hc : (Nat.card {A : SymMat b K // A.val.rank=r} : ℝ) ≤
      4*q^(r*(b-r)+(r+1).choose 2) := by
    rw [hqcard]
    exact symmetric_rank_count_bound b r hr
  unfold rankWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  calc
    _ ≤ (4*q^(r*(b-r)+(r+1).choose 2)) *
        (16*q^(u.val*(d-u.val))*(q^(u.val*(a*b-a*r)))⁻¹*
          (((q^(a*r-2*u.val))⁻¹)^(b-d))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [inv_pow,←pow_mul]
      have hn : q^(r*(b-r)+(r+1).choose 2)*q^(u.val*(d-u.val)) =
          q^(u.val*(d-u.val)+r*(b-r)+(r+1).choose 2) := by
        rw [←pow_add]; congr 1; omega
      have hd : (q^(u.val*(a*b-a*r)))⁻¹*(q^((a*r-2*u.val)*(b-d)))⁻¹ =
          (q^(u.val*(a*b-a*r)+(b-d)*(a*r-2*u.val)))⁻¹ := by
        rw [←mul_inv,←pow_add,Nat.mul_comm (a*r-2*u.val) (b-d)]
      calc
        _ = 64*(q^(r*(b-r)+(r+1).choose 2)*q^(u.val*(d-u.val)))*
          ((q^(u.val*(a*b-a*r)))⁻¹*(q^((a*r-2*u.val)*(b-d)))⁻¹) := by ring
        _ = _ := by rw [hn,hd]

open Classical in
theorem symmetric_weighted_average_bound
    (a b d : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) :
    (∑ A : {A : SymMat b K // A.val.rank ≠ 0},
      rankWeight (Fintype.card K : ℝ) a b d A.val.val.rank) ≤
      64 * (b : ℝ) * (d+1 : ℕ) *
        (((Fintype.card K : ℝ)^(b/4))⁻¹) := by
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  let S := {A : SymMat b K // A.val.rank ≠ 0}
  have hr1 (A : S) : 1 ≤ A.val.val.rank := by
    have h1 := A.property
    omega
  let f : S → Fin b := fun A =>
    ⟨A.val.val.rank - 1, by
      have hr : A.val.val.rank ≤ b := by
        simpa only [Fintype.card_fin] using A.val.val.rank_le_card_width
      have h2 := hr1 A
      omega⟩
  have hfval (A : S) : (f A).val + 1 = A.val.val.rank := by
    dsimp [f]
    have h2 := hr1 A
    omega
  have hc (r : Fin b) :
      Nat.card {A : S // f A = r} ≤
        Nat.card {A : SymMat b K // A.val.rank = r.val+1} := by
    let g : {A : S // f A = r} →
        {A : SymMat b K // A.val.rank = r.val+1} := fun A =>
      ⟨A.val.val, by
        rw [← hfval A.val]
        have hv := congrArg Fin.val A.property
        omega⟩
    exact Nat.card_le_card_of_injective g (by
      intro A B h
      apply Subtype.ext
      apply Subtype.ext
      simpa [g] using congrArg Subtype.val h)
  have he := Fintype.sum_fiberwise' f
    (fun r => rankWeight q a b d (r.val+1))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at he
  change (∑ A : S, rankWeight q a b d A.val.val.rank) ≤ _
  have he' :
      (∑ A : S, rankWeight q a b d A.val.val.rank) =
        ∑ r : Fin b,
          (Nat.card {A : S // f A = r} : ℝ) *
            rankWeight q a b d (r.val+1) := by
    calc
      _ = ∑ A : S, rankWeight q a b d ((f A).val+1) := by
        apply Finset.sum_congr rfl
        intro A _
        rw [hfval]
      _ = _ := he.symm
  rw [he']
  calc
    _ ≤ ∑ r : Fin b, ∑ u : Fin (d+1),
        64 * q^(u.val*(d-u.val) + (r.val+1)*(b-(r.val+1)) +
            (r.val+2).choose 2) *
          (q^(u.val*(a*b-a*(r.val+1)) +
            (b-d)*(a*(r.val+1)-2*u.val)))⁻¹ := by
      apply Finset.sum_le_sum
      intro r _
      calc
        (Nat.card {A : S // f A = r} : ℝ) *
            rankWeight q a b d (r.val+1) ≤
          (Nat.card {A : SymMat b K // A.val.rank = r.val+1} : ℝ) *
            rankWeight q a b d (r.val+1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc r) (by
            unfold rankWeight
            positivity)
        _ ≤ _ := rank_count_weight_bound q (by linarith) (by rfl) a b d
          (r.val+1) (by omega)
    _ ≤ 64 * (b : ℝ) * (d+1 : ℕ) * (q^(b/4))⁻¹ :=
      conditioned_symmetric_energy_sum_bound q hq a b d ha hb hdb

end Mathproof.Problem18SymmetricConditionedWeights20260930
end

-- Module 462/1686: Mathproof.Meta.Problem18OddConditionedQuadratic20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18OddConditionedQuadratic20260930
open scoped BigOperators Matrix
open Classical
open Mathproof.Problem18FormRankCounts20260930
open Mathproof.Problem18AveragedQuadraticConstraint20260930
open Mathproof.Problem18SymmetricConditionedWeights20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18RepeatedQuadratic20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K]

noncomputable def quadratic {n : ℕ} (A : SymMat n K) : QuadraticForm K (Fin n → K) :=
  A.val.toBilin'.toQuadraticMap

theorem symmetric_matrix_form_rank {n : ℕ} (A : SymMat n K) :
    Module.finrank K (LinearMap.range A.val.toBilin')=A.val.rank := by
  let B := A.val.toBilin'
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr A.property
  have hk : LinearMap.ker B=LinearMap.ker A.val.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      funext i
      have hxi : B x (Pi.single i 1)=0 := by
        simpa using LinearMap.congr_fun hx (Pi.single i 1)
      have hix : B (Pi.single i 1) x=0 := (hs.eq _ _).trans hxi
      change A.val.mulVec x i=0
      simpa only [B,Matrix.toBilin'_apply',single_one_dotProduct] using hix
    · intro hx
      apply LinearMap.ext
      intro y
      rw [hs.eq x y]
      simp only [B,Matrix.toBilin'_apply']
      change A.val.mulVec x=0 at hx
      rw [hx]
      exact dotProduct_zero y
  have h1 := B.finrank_range_add_finrank_ker
  have h2 := A.val.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at h1
  change Module.finrank K (LinearMap.range B)=Module.finrank K (LinearMap.range A.val.mulVecLin)
  omega

theorem quadratic_polar_rank {n : ℕ} (h2 : (2 : K)≠0) (A : SymMat n K) :
    Module.finrank K (LinearMap.range (quadratic A).polarBilin)=A.val.rank := by
  let B := A.val.toBilin'
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr A.property
  have hf : B.flip=B := by ext x y; exact hs.eq _ _
  have hp : (quadratic A).polarBilin=(2 : K) • B := by
    rw [quadratic,LinearMap.BilinMap.polarBilin_toQuadraticMap]
    change B+B.flip=(2 : K) • B
    rw [hf,two_smul]
  have hk : LinearMap.ker (quadratic A).polarBilin=LinearMap.ker B := by
    ext x
    simp only [LinearMap.mem_ker,hp,LinearMap.smul_apply,smul_eq_zero,h2,false_or]
  have h1 := (quadratic A).polarBilin.finrank_range_add_finrank_ker
  have h2' := B.finrank_range_add_finrank_ker
  have h3 := symmetric_matrix_form_rank A
  rw [hk] at h1
  dsimp only [B] at h1 h2'
  omega

/-- Actual repeated symmetric block phase, averaged over all independent constraints. -/
theorem repeated_quadratic_average_le (h2 : (2 : K)≠0)
    (a b d : ℕ) (hd : d≤a*b) (A : SymMat b K)
    (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      (‖(∑x : constraintKernel g.val,ψ (∑i,quadratic A (x.val i))) /
        (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^(b-d)) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      rankWeight (Fintype.card K : ℝ) a b d A.val.rank := by
  have hh := averaged_quadratic_moment_le (QuadraticMap.pi (fun _ : Fin a => quadratic A))
    d (by simpa [Module.finrank_pi_fintype] using hd) ψ hψ (b-d)
  rw [pi_polar_rank,quadratic_polar_rank h2] at hh
  simpa only [QuadraticMap.pi_apply,Module.finrank_pi_fintype,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Module.finrank_self,mul_one,rankWeight] using hh

/-- Full positive-rank conditioned symmetric energy, with every sample counted. -/
theorem positive_symmetric_energy_average_le (h2 : (2 : K)≠0)
    (a b d : ℕ) (ha : 2≤a) (hb : 8≤b) (hdb : 64*d≤b)
    (ψ : AddChar K ℂ) (hψ : ψ≠1) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑A : {A : SymMat b K // A.val.rank≠0},
      (‖(∑x : constraintKernel g.val,ψ (∑i,quadratic A.val (x.val i))) /
        (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^(b-d)) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
  apply le_trans ?_ (symmetric_weighted_average_bound (K := K) a b d ha hb hdb)
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_le_sum
  intro A hA
  exact repeated_quadratic_average_le h2 a b d (by nlinarith) A.val ψ hψ

end Mathproof.Problem18OddConditionedQuadratic20260930
end

-- Module 463/1686: Mathproof.Meta.Problem18OrthogonalSecondMoment20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The orthogonal Gram law in odd characteristic, with a field-uniform L2
bound and event transfer. The involution is explicitly trivial. -/
namespace Mathproof.Problem18OrthogonalSecondMoment20260930
open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18FormRankCounts20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K]

noncomputable def symmetricTraceCharacter {n : ℕ} (ψ : AddChar K ℂ)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
    AddChar (selfAdjoint (Matrix (Fin n) (Fin n) K)) ℂ :=
  ψ.compAddMonoidHom {
    toFun := fun B => Matrix.trace (A.val * B.val)
    map_zero' := by simp
    map_add' := by intro B C; simp [Matrix.mul_add] }

theorem symmetricTraceCharacter_eq_one_iff {n : ℕ}
    (h2 : (2 : K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
    symmetricTraceCharacter ψ A = 1 ↔ A = 0 := by
  classical
  constructor
  · intro hh
    apply Subtype.ext
    ext a b
    have hA : A.val.IsSymm := Matrix.isHermitian_iff_isSymm.mp A.property.isHermitian
    have hab : A.val b a = A.val a b := congrFun (congrFun hA.eq a) b
    have hz : ∀ x : K, ψ ((2 * A.val a b) * x) = 1 := by
      intro x
      let C : selfAdjoint (Matrix (Fin n) (Fin n) K) :=
        ⟨Matrix.single a b x + Matrix.single b a x, by
          change (Matrix.single a b x + Matrix.single b a x)ᴴ = _
          simp [Matrix.conjTranspose_single, add_comm]⟩
      have he := congrArg (fun χ => χ C) hh
      change ψ (Matrix.trace (A.val *
        (Matrix.single a b x + Matrix.single b a x))) = 1 at he
      rw [Matrix.trace_mul_comm] at he
      simp only [Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul,
        smul_eq_mul, hab] at he
      convert he using 1 <;> congr 1 <;> ring
    have hn : 2 * A.val a b = 0 :=
      (trace_character_nondegenerate (F := K) ψ hψ (2 * A.val a b)).mp
        (by simpa using hz)
    exact (mul_eq_zero.mp hn).resolve_left h2
  · rintro rfl
    ext B
    simp [symmetricTraceCharacter, AddChar.map_zero_eq_one]

theorem symmetricTraceCharacter_bijective {n : ℕ}
    (h2 : (2 : K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective (symmetricTraceCharacter ψ :
      selfAdjoint (Matrix (Fin n) (Fin n) K) →
        AddChar (selfAdjoint (Matrix (Fin n) (Fin n) K)) ℂ) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp only [AddChar.card_eq]⟩
  intro A B hAB
  have hz : symmetricTraceCharacter ψ (A-B) = 1 := by
    ext C
    change ψ (Matrix.trace ((A.val-B.val) * C.val)) = 1
    rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    have he := congrArg (fun χ => χ C) hAB
    change ψ (Matrix.trace (A.val*C.val)) = ψ (Matrix.trace (B.val*C.val)) at he
    rw [he]
    apply mul_inv_cancel₀
    intro hzero
    have hn := ψ.norm_apply (Matrix.trace (B.val*C.val))
    rw [hzero, norm_zero] at hn
    norm_num at hn
  exact sub_eq_zero.mp ((symmetricTraceCharacter_eq_one_iff h2 ψ hψ (A-B)).mp hz)

theorem symmetricTraceCharacter_rankOne {n : ℕ} (ψ : AddChar K ℂ)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) K)) (x : Fin n → K) :
    symmetricTraceCharacter ψ A (rankOneHermitian x) =
      ψ (x ⬝ᵥ (A.val *ᵥ x)) := by
  change ψ (Matrix.trace (A.val * (rankOneHermitian x).val)) = _
  congr 1
  simp only [rankOneHermitian, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    star_trivial]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b, A.val a b * (x b * x a)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change A.val a b * (x b * x a) = x a * (A.val a b * x b)
  ring

open Classical in
theorem symmetric_rankOne_fourier_exact {n : ℕ}
    (h2 : (2 : K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
    ‖(∑ x, symmetricTraceCharacter ψ A (rankOneHermitian x)) /
        (Fintype.card (Fin n → K) : ℂ)‖ ^ 2 =
      ((Fintype.card K : ℝ) ^ A.val.rank)⁻¹ := by
  classical
  simp_rw [symmetricTraceCharacter_rankOne]
  have hA : A.val.IsSymm := Matrix.isHermitian_iff_isSymm.mp A.property.isHermitian
  have hp : 0 < ringChar K :=
    Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite K)
  have he := trace_matrix_quadratic_fourier (F := K) hp ψ hψ
    ((2 : K) • A.val) (fun x => x ⬝ᵥ (A.val *ᵥ x)) ?_ ?_
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A.val
      (mem_nonZeroDivisors_of_ne_zero h2)] at he
    have hd : instDecidableEqFin n = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    convert! he using 1
    congr 5 <;> exact Subsingleton.elim _ _
  · intro x h
    have hs : h ⬝ᵥ (A.val *ᵥ x) = x ⬝ᵥ (A.val *ᵥ h) := by
      simpa only [hA.eq] using Matrix.dotProduct_transpose_mulVec A.val h x
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      Algebra.trace_self, LinearMap.id_apply, star_trivial, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
    change _ = _ + _ + ∑ j, x j * (2 * (A.val *ᵥ h) j)
    have heq : (∑ j, x j * (2 * (A.val *ᵥ h) j)) =
        2 * (x ⬝ᵥ (A.val *ᵥ h)) := by
      simp only [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, hs]
    ring
  · intro h hh
    rw [Matrix.smul_mulVec] at hh
    have hz : A.val *ᵥ h = 0 := (smul_eq_zero.mp hh).resolve_left h2
    simp [hz]

open Classical in
/-- Odd-characteristic orthogonal Gram laws with at least as many columns as
rows have uniformly bounded second moment relative to all symmetric matrices. -/
theorem orthogonal_gram_density_second_moment_le
    (h2 : (2 : K) ≠ 0) (n m : ℕ) (hm : n ≤ m) :
    (Fintype.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) : ℝ) *
        ∑ y, ‖uniformImageWeight
          (fun x : Fin m → (Fin n → K) =>
            gramHermitian (fun a b => x b a)) y‖ ^ 2 ≤ 12 := by
  obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (AddChar K ℂ) by
      rw [AddChar.card_eq]; exact Fintype.one_lt_card) (1 : AddChar K ℂ)
  have hp := uniform_sum_density_second_moment
    (rankOneHermitian (K := K) (i := Fin n)) m
  simp only [sum_rankOneHermitian_eq_gram] at hp
  let e := Equiv.ofBijective (symmetricTraceCharacter (n := n) ψ)
    (symmetricTraceCharacter_bijective h2 ψ hψ)
  rw [← Equiv.sum_comp e] at hp
  have he (A : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
      (‖(∑ x, e A (rankOneHermitian x)) /
        (Fintype.card (Fin n → K) : ℂ)‖ ^ 2)^m =
      (((Fintype.card K : ℝ)^A.val.rank)⁻¹)^m := by
    rw [show e A = symmetricTraceCharacter ψ A from rfl,
      symmetric_rankOne_fourier_exact h2 ψ hψ]
  simp_rw [he] at hp
  rw [hp]
  let es : selfAdjoint (Matrix (Fin n) (Fin n) K) ≃ SymMat n K :=
    Equiv.subtypeEquivRight (fun A =>
      Matrix.isHermitian_iff_isSelfAdjoint.symm.trans Matrix.isHermitian_iff_isSymm)
  have hs := Mathproof.Problem18SymmetricEnergy20260930.symmetric_rank_energy_le
    (K := K) n m hm
  rw [← Equiv.sum_comp es] at hs
  exact hs

open Classical in
/-- Uniform symmetric exceptional events transfer to every such Gram law with
an explicit square-root loss. -/
theorem orthogonal_gram_event_probability_le
    (h2 : (2 : K) ≠ 0) (n m : ℕ) (hm : n ≤ m)
    (E : Finset (selfAdjoint (Matrix (Fin n) (Fin n) K))) :
    ((Finset.univ.filter (fun x : Fin m → (Fin n → K) =>
      gramHermitian (fun a b => x b a) ∈ E)).card : ℝ) /
        Fintype.card (Fin m → (Fin n → K)) ≤
      Real.sqrt (12 * ((E.card : ℝ) /
        Fintype.card (selfAdjoint (Matrix (Fin n) (Fin n) K)))) := by
  have ht := image_event_probability_le_sqrt
    (fun x : Fin m → (Fin n → K) => gramHermitian (fun a b => x b a))
    E 12 (by norm_num) (orthogonal_gram_density_second_moment_le h2 n m hm)
  convert ht using 1
  congr 2
  apply congrArg Finset.card
  ext x
  simp

end Mathproof.Problem18OrthogonalSecondMoment20260930
end

-- Module 464/1686: Mathproof.Meta.Problem18ConditionedGram20260930
section
namespace Mathproof.Problem18ConditionedGram20260930
open scoped BigOperators Matrix
open Classical
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18AlternatingCounts20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The two existing concrete representations use the same quadratic form,
including its diagonal coefficients, not just the same polar form. -/
theorem canonicalQuadratic_eq_strict {n : ℕ} (A : AltMat n K) :
    canonicalQuadratic A = strictQuadratic (altToStrict A) := by
  ext x
  rw [canonicalQuadratic, LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toBilin'_apply, strictQuadratic_apply]
  simp only [strictUpperMatrix, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
    if ij.1 < ij.2 then x ij.1 * A.val ij.1 ij.2 * x ij.2 else 0)]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 < ij.2)
    _ (by intro p; simp)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [altToStrict]
  ring

open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18PureDiagonalInvariantAverage20260930
open Mathproof.Problem18PositivePolarAverage20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype

set_option maxHeartbeats 100000 in
/-- The actual two contributions in the characteristic-two conditioned
Fourier calculation, both over the same uniform constraint sample. -/
theorem conditioned_completion_energy_average_le
    (a b d : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ((∑ A : {A : AltMat b K // A.val.rank ≠ 0},
        ∑ z : Fin b → K,
          (‖(∑ x : constraintKernel g.val,
              ψ (∑ i, completion (canonicalQuadratic A.val) z (x.val i))) /
            (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^(b-d)) +
      ∑ z : {z : Fin b → K // z ≠ 0},
        constraintDiagonalWeight ψ g.val z.val (b-d))) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      64 * (b-1 : ℕ) * (d+1 : ℕ) * ((Fintype.card K : ℝ)^(2*b/5))⁻¹ +
      4 * (Fintype.card K : ℝ)^(b+d) / (Fintype.card K : ℝ)^(a*b) := by
  have hd : d ≤ a*b := by nlinarith
  have hm : 1 ≤ b-d := by omega
  let i₀ : Fin a := ⟨0, by omega⟩
  rw [Finset.sum_add_distrib, add_div]
  have hp := positive_polar_energy_average_le (K := K) a b d ha hb hdb ψ hψ
  have hz := repeated_pure_diagonal_injective_average_le (K := K) a b d i₀ hd ψ hψ (b-d) hm
  convert add_le_add hp hz using 1 <;> congr! (postTransparency := .reducible) <;> rfl

end Mathproof.Problem18ConditionedGram20260930
end

-- Module 465/1686: Mathproof.Meta.Problem18SelectionSafeAssembly20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Transfer before selection. The event and the input law may both depend on
all anchor coordinates. The proof restricts a nonnegative integral, rather
than asserting independence of anchor and constraint space. -/
namespace Mathproof.Problem18SelectionSafeAssembly20260930
open scoped BigOperators
open Classical
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18FourierVariation20260930
open Mathproof.Problem18AveragedVariation20260930

/-- Averaged replacement for an arbitrary anchor-dependent event. In
particular `S` may be the full-rank anchors and `A x` their failure event. -/
theorem restricted_replacement_le
    {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [Fintype G] [Nonempty G]
    {V : Ω → Type*} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    (P : ∀ x, V x → G) (A : Ω → Finset G) (S : Finset Ω) :
    (∑ x ∈ S, ((Finset.univ.filter (fun y => P x y ∈ A x)).card : ℝ) /
      Fintype.card (V x)) / Fintype.card Ω ≤
    (∑ x, ((A x).card : ℝ) / Fintype.card G) / Fintype.card Ω +
    (∑ x, (∑ y, ‖uniformImageWeight (P x) y -
      (Fintype.card G : ℂ)⁻¹‖) / 2) / Fintype.card Ω := by
  let u : Ω → ℝ := fun x => (A x).card / (Fintype.card G : ℝ)
  let t : Ω → ℝ := fun x =>
    (∑ y, ‖uniformImageWeight (P x) y - (Fintype.card G : ℂ)⁻¹‖) / 2
  have hp (x : Ω) := uniform_image_event_probability_bound (P x) (A x)
  have hnon (x : Ω) : 0 ≤ u x + t x := by dsimp [u, t]; positivity
  have hs : (∑ x ∈ S,
      ((Finset.univ.filter (fun y => P x y ∈ A x)).card : ℝ) /
        Fintype.card (V x)) ≤ ∑ x, (u x + t x) := by
    calc
      _ ≤ ∑ x ∈ S, (u x + t x) := Finset.sum_le_sum (fun x _ => hp x)
      _ ≤ ∑ x, (u x + t x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun x _ _ => hnon x)
  calc
    _ ≤ (∑ x, (u x + t x)) / Fintype.card Ω :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by rw [Finset.sum_add_distrib, add_div]

/-- A bounded average Fourier energy controls every restricted event of the
actual varying-kernel sum law. No independence from the anchor is required. -/
theorem restricted_sum_replacement_le_sqrt
    {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [AddCommGroup G] [Fintype G]
    {V : Ω → Type*} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    (P : ∀ x, V x → G) (m : ℕ) (A : Ω → Finset G) (S : Finset Ω)
    (E : ℝ) (hE : 0 ≤ E)
    (henergy :
      (∑ x, ∑ χ : AddChar G ℂ, if χ = 1 then 0 else
        (‖(∑ y : V x, χ (P x y)) / (Fintype.card (V x) : ℂ)‖^2)^m) /
        (Fintype.card Ω : ℝ) ≤ E) :
    (∑ x ∈ S, ((Finset.univ.filter
        (fun y : Fin m → V x => (∑ j, P x (y j)) ∈ A x)).card : ℝ) /
      Fintype.card (Fin m → V x)) / Fintype.card Ω ≤
    (∑ x, ((A x).card : ℝ) / Fintype.card G) / Fintype.card Ω +
      Real.sqrt (E / 4) := by
  exact (restricted_replacement_le (fun x (y : Fin m → V x) => ∑ j, P x (y j))
    A S).trans (add_le_add_right
      (averaged_uniform_sum_variation_le P m E hE henergy) _)

end Mathproof.Problem18SelectionSafeAssembly20260930
end

-- Module 466/1686: Mathproof.Meta.Problem18ConditionedCharacterAssembly20260930
section
namespace Mathproof.Problem18ConditionedCharacterAssembly20260930
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix
open Classical
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18AlternatingCounts20260930
open Mathproof.Problem18AlternatingEnergy20260930
open Mathproof.Problem18RepeatedDiagonal20260930
open Mathproof.Problem18ConditionedGram20260930
open Mathproof.Problem18PureDiagonalInvariantAverage20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18AveragedVariation20260930
open Mathproof.Problem18SelectionSafeAssembly20260930
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

local instance altZero {b : ℕ} : Zero (AltMat b K) :=
  ⟨⟨0, by simpa using LinearMap.BilinForm.isAlt_zero⟩⟩

@[simp] theorem altZero_val (b : ℕ) : (0 : AltMat b K).val = 0 := rfl

noncomputable def repeatedGram {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (x : E) : SymMat b K :=
  ∑ i, rankOneSymm (x.val i)

noncomputable def completionEnergy {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (ψ : AddChar K ℂ)
    (Q : QuadraticForm K (Fin b → K)) (z : Fin b → K) (m : ℕ) : ℝ :=
  (‖(∑ x : E, ψ (∑ i, completion Q z (x.val i))) /
    (Fintype.card E : ℂ)‖^2)^m

@[simp] theorem upperCharacter_zero (ψ : AddChar K ℂ) (b : ℕ) :
    upperCharacter (n := b) ψ (0,0) = 1 := by
  ext B
  simp [upperCharacter, upperFunctional]

theorem upperCharacter_eq_one {b : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (z : (StrictPair b → K) × (Fin b → K)) :
    upperCharacter ψ z = 1 ↔ z = (0,0) := by
  rw [← upperCharacter_zero ψ b]
  exact (upperCharacter_injective ψ hψ).eq_iff

theorem upperCharacter_repeatedGram {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (ψ : AddChar K ℂ)
    (f : StrictPair b → K) (z : Fin b → K) (x : E) :
    upperCharacter ψ (f,z) (repeatedGram E x) =
      ψ (∑ i, completion (strictQuadratic f) z (x.val i)) := by
  change ψ (upperFunctional f z (∑ i, rankOneSymm (x.val i))) = _
  rw [map_sum]
  simp_rw [upperFunctional_rankOne]
  rfl

private theorem sum_if_zero {X : Type*} [Fintype X] [Zero X] [DecidableEq X]
    (f g : X → ℝ) :
    (∑ x, if x = 0 then f x else g x) = f 0 + ∑ x : {x : X // x ≠ 0}, g x := by
  rw [Finset.sum_ite]
  have hf : (Finset.univ.filter fun x : X => x = 0) = {0} := by ext x; simp
  rw [hf, Finset.sum_singleton]
  congr 1
  exact Finset.sum_subtype (p := fun x : X => x ≠ 0) _ (by intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g

private theorem alt_rank_eq_zero_iff {b : ℕ} (A : AltMat b K) :
    A.val.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact Subtype.ext (matrix_eq_zero_of_rank_eq_zero h)
  · rintro rfl
    exact Matrix.rank_zero

@[simp] theorem canonicalQuadratic_zero (b : ℕ) :
    canonicalQuadratic (0 : AltMat b K) = 0 := by
  rw [canonicalQuadratic_eq_strict]
  simp [altToStrict, strictQuadratic]

/-- The complete nontrivial character energy of the actual restricted repeated
Gram law, reindexed into positive polar rank and nonzero pure diagonals. -/
theorem nontrivial_character_energy_eq {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K))
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) :
    (∑ χ : AddChar (SymMat b K) ℂ, if χ = 1 then 0 else
      (‖(∑ x : E, χ (repeatedGram E x)) / (Fintype.card E : ℂ)‖^2)^m) =
    (∑ A : {A : AltMat b K // A.val.rank ≠ 0},
      ∑ z : Fin b → K, completionEnergy E ψ (canonicalQuadratic A.val) z m) +
    ∑ z : {z : Fin b → K // z ≠ 0}, completionEnergy E ψ 0 z.val m := by
  let e := Equiv.ofBijective (upperCharacter (n := b) ψ)
    (upperCharacter_bijective ψ hψ)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.ofBijective_apply, upperCharacter_eq_one ψ hψ,
    Prod.mk.injEq, upperCharacter_repeatedGram]
  rw [← Equiv.sum_comp (strictAltEquiv (K := K) b).symm]
  have heq (A : AltMat b K) :
      (strictAltEquiv (K := K) b).symm A = 0 ↔ A = 0 := by
    change altToStrict A = 0 ↔ A = 0
    constructor
    · intro h
      apply altToStrict_injective
      exact h.trans (show (0 : StrictPair b → K) = altToStrict (0 : AltMat b K) from rfl)
    · rintro rfl
      rfl
  simp only [heq]
  have hquad (A : AltMat b K) :
      strictQuadratic ((strictAltEquiv (K := K) b).symm A) = canonicalQuadratic A := by
    exact (canonicalQuadratic_eq_strict A).symm
  simp only [hquad]
  change (∑ A : AltMat b K, ∑ z : Fin b → K,
    if A = 0 ∧ z = 0 then 0 else completionEnergy E ψ (canonicalQuadratic A) z m) = _
  have hsplit (A : AltMat b K) :
      (∑ z : Fin b → K, if A = 0 ∧ z = 0 then 0 else
        completionEnergy E ψ (canonicalQuadratic A) z m) =
      if A = 0 then (∑ z : {z : Fin b → K // z ≠ 0}, completionEnergy E ψ 0 z.val m)
      else ∑ z : Fin b → K, completionEnergy E ψ (canonicalQuadratic A) z m := by
    by_cases hA : A = 0
    · subst A
      simp only [true_and, canonicalQuadratic_zero, if_true]
      simpa using sum_if_zero (fun _ : Fin b → K => (0 : ℝ))
        (fun z => completionEnergy E ψ 0 z m)
    · simp [hA]
  simp_rw [hsplit]
  rw [sum_if_zero, add_comm]
  congr 1
  apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun A => not_congr (alt_rank_eq_zero_iff A))).symm
  intro A
  rfl

/-- Actual Fourier energy, with the full character index and no assumed bound. -/
theorem conditioned_character_energy_average_le
    (a b d : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑ χ : AddChar (SymMat b K) ℂ, if χ = 1 then 0 else
        (‖(∑ x : constraintKernel g.val, χ (repeatedGram (constraintKernel g.val) x)) /
          (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^(b-d)) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      64 * (b-1 : ℕ) * (d+1 : ℕ) * ((Fintype.card K : ℝ)^(2*b/5))⁻¹ +
      4 * (Fintype.card K : ℝ)^(b+d) / (Fintype.card K : ℝ)^(a*b) := by
  simp_rw [nontrivial_character_energy_eq _ ψ hψ]
  exact conditioned_completion_energy_average_le a b d ha hb hdb ψ hψ

theorem injectiveSample_nonempty (a b d : ℕ) (hd : d ≤ a*b) :
    Nonempty (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) := by
  have hdim : Module.finrank K (Fin d → K) ≤
      Module.finrank K (Module.Dual K (Fin a → Fin b → K)) := by
    simpa [Subspace.dual_finrank_eq, Module.finrank_pi_fintype] using hd
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hdim
  exact ⟨⟨g,hg⟩⟩

noncomputable def energyBound (K : Type*) [Fintype K] (a b d : ℕ) : ℝ :=
  64 * (b-1 : ℕ) * (d+1 : ℕ) * ((Fintype.card K : ℝ)^(2*b/5))⁻¹ +
    4 * (Fintype.card K : ℝ)^(b+d) / (Fintype.card K : ℝ)^(a*b)

end Mathproof.Problem18ConditionedCharacterAssembly20260930
end

-- Module 467/1686: Mathproof.Meta.Problem18ConditionedGramMoreRows20260930
section
namespace Mathproof.Problem18ConditionedGramMoreRows20260930
open Classical
open scoped BigOperators
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18AveragedVariation20260930
open Mathproof.Problem18SelectionSafeAssembly20260930
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18PureDiagonalInvariantAverage20260930
open Mathproof.Problem18ConditionedCharacterAssembly20260930
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The normalized mean of any character of a genuine finite sample has norm at most one. -/
theorem character_mean_norm_le_one {G V : Type*} [AddCommGroup G] [Fintype G]
    [Fintype V] [Nonempty V] (P : V → G) (χ : AddChar G ℂ) :
    ‖(∑ x : V,χ (P x))/(Fintype.card V : ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_one (by positivity : 0 < (Fintype.card V : ℝ))).mpr
  simpa only [AddChar.norm_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    using (norm_sum_le Finset.univ (fun x : V => χ (P x)))

/-- Jev-selected triangle-then-powers route: additional independent rows only
reduce every actual nontrivial Fourier energy term. -/
theorem character_energy_antitone {G V : Type*} [AddCommGroup G] [Fintype G]
    [Fintype V] [Nonempty V] (P : V → G) (χ : AddChar G ℂ)
    {m n : ℕ} (hmn : m ≤ n) :
    (‖(∑ x : V,χ (P x))/(Fintype.card V : ℂ)‖^2)^n ≤
      (‖(∑ x : V,χ (P x))/(Fintype.card V : ℂ)‖^2)^m := by
  apply pow_le_pow_of_le_one (sq_nonneg _) _ hmn
  have h:=character_mean_norm_le_one P χ
  have h0:=norm_nonneg ((∑ x : V,χ (P x))/(Fintype.card V : ℂ))
  nlinarith

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Actual conditioned Gram energy for every number of rows at least b-d. -/
theorem conditioned_energy_more_rows (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ m) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑ χ : AddChar (SymMat b K) ℂ, if χ=1 then 0 else
        (‖(∑ x : constraintKernel g.val,χ (repeatedGram (constraintKernel g.val) x)) /
          (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^m) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      energyBound K a b d := by
  obtain ⟨ψ,hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (AddChar K ℂ) by
      rw [AddChar.card_eq]; exact Fintype.one_lt_card) (1 : AddChar K ℂ)
  have he := conditioned_character_energy_average_le a b d ha hb hdb ψ hψ
  simp only [Nat.card_eq_fintype_card] at he
  apply le_trans (div_le_div_of_nonneg_right _ (by positivity)) he
  apply Finset.sum_le_sum
  intro g hg
  apply Finset.sum_le_sum
  intro χ hχ
  split_ifs
  · rfl
  · exact character_energy_antitone _ χ hm

/-- The proved averaged variation bound applies to the full c-d row count. -/
theorem conditioned_variation_more_rows (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ m) :
    (∑ g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      (∑ y : SymMat b K, ‖uniformImageWeight
        (fun x : Fin m → constraintKernel g.val =>
          ∑ j,repeatedGram (constraintKernel g.val) (x j)) y -
          (Fintype.card (SymMat b K) : ℂ)⁻¹‖)/2) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      Real.sqrt (energyBound K a b d/4) := by
  letI := injectiveSample_nonempty (K := K) a b d (by nlinarith)
  apply averaged_uniform_sum_variation_le
    (Ω := InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)
    (G := SymMat b K) (V := fun g => constraintKernel g.val)
    (fun g => repeatedGram (constraintKernel g.val)) m (energyBound K a b d)
  · unfold energyBound; positivity
  · exact conditioned_energy_more_rows a b d m ha hb hdb hm

/-- Replacement before any anchor selection remains valid for every m≥b-d. -/
theorem conditioned_replacement_more_rows (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ m)
    (A : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d → Finset (SymMat b K))
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    (∑ g ∈ S, ((Finset.univ.filter
      (fun x : Fin m → constraintKernel g.val =>
        (∑ j,repeatedGram (constraintKernel g.val) (x j)) ∈ A g)).card : ℝ) /
      Fintype.card (Fin m → constraintKernel g.val)) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
    (∑ g,((A g).card : ℝ)/Fintype.card (SymMat b K)) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) +
      Real.sqrt (energyBound K a b d/4) := by
  letI := injectiveSample_nonempty (K := K) a b d (by nlinarith)
  have hp := restricted_replacement_le
    (Ω := InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)
    (G := SymMat b K) (V := fun g => Fin m → constraintKernel g.val)
    (fun g (x : Fin m → constraintKernel g.val) =>
      ∑ j,repeatedGram (constraintKernel g.val) (x j)) A S
  have ht := conditioned_variation_more_rows (K := K) a b d m ha hb hdb hm
  convert hp.trans (add_le_add (le_refl _) ht) using 1 <;>
    congr! (postTransparency := .reducible) <;> rfl

end Mathproof.Problem18ConditionedGramMoreRows20260930
end

-- Module 468/1686: Mathproof.Meta.Problem18OddConditionedGram20260930
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18OddConditionedGram20260930
open scoped BigOperators Matrix
open Classical Matrix
open Mathproof.Problem18FormRankCounts20260930
open Mathproof.Problem18OddConditionedQuadratic20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18OrthogonalSecondMoment20260930
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18AveragedVariation20260930
open Mathproof.Problem18SelectionSafeAssembly20260930
open Mathproof.Problem18ConditionedGramMoreRows20260930 (character_energy_antitone)
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K]

noncomputable def matrixEquiv (b : ℕ) : SymMat b K ≃ selfAdjoint (Matrix (Fin b) (Fin b) K) :=
  (Equiv.subtypeEquivRight (fun A =>
    Matrix.isHermitian_iff_isSelfAdjoint.symm.trans Matrix.isHermitian_iff_isSymm)).symm

noncomputable def repeatedGram {a b : ℕ} (E : Submodule K (Fin a → Fin b → K))
    (x : E) : selfAdjoint (Matrix (Fin b) (Fin b) K) :=
  ∑i,rankOneHermitian (x.val i)

theorem character_repeatedGram {a b : ℕ} (E : Submodule K (Fin a → Fin b → K))
    (ψ : AddChar K ℂ) (A : SymMat b K) (x : E) :
    symmetricTraceCharacter ψ (matrixEquiv b A) (repeatedGram E x)=
      ψ (∑i,quadratic A (x.val i)) := by
  unfold repeatedGram
  generalize (Finset.univ : Finset (Fin a)) = s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,ih,symmetricTraceCharacter_rankOne]
    congr 1
    exact congrArg ψ (Matrix.toBilin'_apply' _ _ _).symm

/-- The actual ordinary trace pairing indexes every nontrivial output character. -/
theorem character_energy_eq {a b : ℕ} (h2 : (2 : K) ≠ 0)
    (E : Submodule K (Fin a → Fin b → K)) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) :
    (∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
      if χ=1 then 0 else
      (‖(∑x : E,χ (repeatedGram E x))/(Fintype.card E : ℂ)‖^2)^m) =
    ∑A : {A : SymMat b K // A.val.rank ≠ 0},
      (‖(∑x : E,ψ (∑i,quadratic A.val (x.val i)))/(Fintype.card E : ℂ)‖^2)^m := by
  let e := (matrixEquiv (K := K) b).trans (Equiv.ofBijective (symmetricTraceCharacter ψ)
    (symmetricTraceCharacter_bijective h2 ψ hψ))
  rw [←Equiv.sum_comp e]
  have hz (A : SymMat b K) : e A=1 ↔ A.val.rank=0 := by
    change symmetricTraceCharacter ψ (matrixEquiv b A)=1 ↔ _
    rw [symmetricTraceCharacter_eq_one_iff h2 ψ hψ]
    constructor
    · intro h
      have hv : A.val=0 := congrArg Subtype.val h
      rw [hv,Matrix.rank_zero]
    · intro h
      apply Subtype.ext
      exact Mathproof.Problem18AlternatingEnergy20260930.matrix_eq_zero_of_rank_eq_zero h
  simp_rw [hz]
  have hp (A : SymMat b K) (x : E) : e A (repeatedGram E x)=ψ (∑i,quadratic A (x.val i)) :=
    character_repeatedGram E ψ A x
  simp_rw [hp]
  rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
  exact Finset.sum_subtype _ (by intro A; simp) _

attribute [local irreducible] Finset.univ

theorem conditioned_energy_more_rows (h2 : (2 : K) ≠ 0) (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b - d ≤ m) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
      if χ=1 then 0 else
      (‖(∑x : constraintKernel g.val,χ (repeatedGram (constraintKernel g.val) x)) /
        (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^m) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)  ≤
    64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
  obtain ⟨ψ,hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1<Fintype.card (AddChar K ℂ) by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
    (1 : AddChar K ℂ)
  have he' :
      (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
        ∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
        if χ=1 then 0 else
        (‖(∑x : constraintKernel g.val,χ (repeatedGram (constraintKernel g.val) x)) /
          (Fintype.card (constraintKernel g.val) : ℂ)‖^2)^(b - d)) /
        Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)  ≤ 64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
    simp_rw [character_energy_eq h2 _ ψ hψ]
    have hp := positive_symmetric_energy_average_le (K := K) h2 a b d ha hb hdb ψ hψ
    simp only [Nat.card_eq_fintype_card] at hp
    convert! hp using 1 <;> congr! (postTransparency := .reducible)
  apply le_trans (div_le_div_of_nonneg_right _ (by positivity)) he'
  apply Finset.sum_le_sum
  intro g hg
  apply Finset.sum_le_sum
  intro χ hχ
  split_ifs
  · rfl
  · exact character_energy_antitone _ χ hm

/-- Actual selection-safe odd-characteristic Gram replacement, all row counts. -/
theorem conditioned_replacement_more_rows (h2 : (2 : K) ≠ 0) (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b - d ≤ m)
    (A : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Finset (selfAdjoint (Matrix (Fin b) (Fin b) K)))
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    (∑g∈S,((Finset.univ.filter (fun x : Fin m → constraintKernel g.val =>
      (∑j,repeatedGram (constraintKernel g.val) (x j))∈A g)).card : ℝ) /
      Fintype.card (Fin m → constraintKernel g.val)) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)  ≤
    (∑g,((A g).card : ℝ)/Fintype.card (selfAdjoint (Matrix (Fin b) (Fin b) K))) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) +
      Real.sqrt ((64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹)/4) := by
  have hdim : Module.finrank K (Fin d → K) ≤
      Module.finrank K (Module.Dual K (Fin a → Fin b → K)) := by
    simpa [Subspace.dual_finrank_eq,Module.finrank_pi_fintype] using
      (show d ≤ a*b by nlinarith)
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hdim
  letI : Nonempty (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) := ⟨⟨g,hg⟩⟩
  have hh := restricted_sum_replacement_le_sqrt
    (Ω := InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)
    (G := selfAdjoint (Matrix (Fin b) (Fin b) K))
    (V := fun g => constraintKernel g.val)
    (fun g => repeatedGram (constraintKernel g.val)) m A S
    (64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹) (by positivity)
    (conditioned_energy_more_rows h2 a b d m ha hb hdb hm)
  convert! hh using 1 <;> congr! (postTransparency := .reducible)

end Mathproof.Problem18OddConditionedGram20260930
end

-- Module 469/1686: Mathproof.Meta.Problem18GeneralImageReplacement20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18GeneralImageReplacement20261001
open scoped BigOperators
open Classical
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18FourierVariation20260930
open Mathproof.Problem18ProbabilityAssembly20260930
open Mathproof.Problem18SelectionSafeAssembly20260930

/-- Character energy controls the actual law of any finite map. -/
theorem image_fourier_energy_bound
    {V G : Type*} [Fintype V] [Nonempty V] [AddCommGroup G] [Fintype G]
    (P : V → G) :
    ((∑y,‖uniformImageWeight P y-(Fintype.card G : ℂ)⁻¹‖)/2)^2 ≤
      (∑χ : AddChar G ℂ,if χ=1 then 0 else
        ‖(∑x,χ (P x))/(Fintype.card V : ℂ)‖^2)/4 := by
  let f := fun y => uniformImageWeight P y-(Fintype.card G : ℂ)⁻¹
  have hz : ∑y,f y=0 := by simp [f,Finset.sum_sub_distrib,uniform_image_total]
  have he (χ : AddChar G ℂ) : ‖∑y,f y*χ y‖^2 =
      if χ=1 then 0 else ‖(∑x,χ (P x))/(Fintype.card V : ℂ)‖^2 := by
    by_cases hχ : χ=1
    · simp [hχ,hz]
    · rw [if_neg hχ]
      congr 2
      simp only [f,sub_mul]
      rw [Finset.sum_sub_distrib,uniform_image_average,←Finset.mul_sum,
        AddChar.sum_eq_zero_of_ne_one hχ,mul_zero,sub_zero]
  have h := finite_fourier_l1_bound f
  simp_rw [he] at h
  change ((∑y,‖f y‖)/2)^2 ≤ _
  nlinarith

/-- Varying actual input spaces and arbitrary maps, including nonidentically weighted samples. -/
theorem averaged_image_variation_le
    {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [AddCommGroup G] [Fintype G]
    {V : Ω → Type*} [∀x,Fintype (V x)] [∀x,Nonempty (V x)]
    (P : ∀x,V x → G) (E : ℝ) (hE : 0 ≤ E)
    (henergy :
      (∑x,∑χ : AddChar G ℂ,if χ=1 then 0 else
        ‖(∑y : V x,χ (P x y))/(Fintype.card (V x) : ℂ)‖^2) /
        (Fintype.card Ω : ℝ) ≤ E) :
    (∑x,(∑y,‖uniformImageWeight (P x) y-(Fintype.card G : ℂ)⁻¹‖)/2) /
      (Fintype.card Ω : ℝ) ≤ Real.sqrt (E/4) := by
  let tv : Ω → ℝ := fun x => (∑y,‖uniformImageWeight (P x) y-(Fintype.card G : ℂ)⁻¹‖)/2
  let en : Ω → ℝ := fun x => ∑χ : AddChar G ℂ,if χ=1 then 0 else
    ‖(∑y : V x,χ (P x y))/(Fintype.card (V x) : ℂ)‖^2
  have hN : 0 < (Fintype.card Ω : ℝ) := by positivity
  have he : (∑x,en x) ≤ E*(Fintype.card Ω : ℝ) := (div_le_iff₀ hN).mp henergy
  have hp (x : Ω) : tv x^2 ≤ en x/4 := image_fourier_energy_bound (P x)
  have hs : (∑x,tv x^2) ≤ (E/4)*(Fintype.card Ω : ℝ) := by
    calc
      _ ≤ ∑x,en x/4 := Finset.sum_le_sum (fun x _ => hp x)
      _ = (∑x,en x)/4 := (Finset.sum_div _ _ _).symm
      _ ≤ _ := by linarith
  have ht := weighted_event_probability_le_sqrt tv Finset.univ (E/4)
    (fun x => by dsimp [tv]; positivity) (by positivity) hs
  simpa only [Finset.card_univ,div_self (ne_of_gt hN),mul_one] using ht

/-- Selection-safe replacement for a completely general finite map family. -/
theorem restricted_image_replacement_le
    {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [AddCommGroup G] [Fintype G]
    {V : Ω → Type*} [∀x,Fintype (V x)] [∀x,Nonempty (V x)]
    (P : ∀x,V x → G) (A : Ω → Finset G) (S : Finset Ω)
    (E : ℝ) (hE : 0 ≤ E)
    (henergy :
      (∑x,∑χ : AddChar G ℂ,if χ=1 then 0 else
        ‖(∑y : V x,χ (P x y))/(Fintype.card (V x) : ℂ)‖^2) /
        (Fintype.card Ω : ℝ) ≤ E) :
    (∑x∈S,((Finset.univ.filter (fun y => P x y∈A x)).card : ℝ) /
      Fintype.card (V x)) / Fintype.card Ω ≤
    (∑x,((A x).card : ℝ)/Fintype.card G)/Fintype.card Ω+Real.sqrt (E/4) :=
  (restricted_replacement_le P A S).trans
    (add_le_add_right (averaged_image_variation_le P E hE henergy) _)

end Mathproof.Problem18GeneralImageReplacement20261001
end

-- Module 470/1686: Mathproof.Meta.Problem18WeightedOrdinaryGram20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18WeightedOrdinaryGram20261001
open scoped BigOperators Matrix
open Matrix Classical
open Mathproof.Problem18OddConditionedGram20260930
open Mathproof.Problem18OddConditionedQuadratic20260930
open Mathproof.Problem18FormRankCounts20260930
open Mathproof.Problem18OrthogonalSecondMoment20260930
open Mathproof.Problem18IndependentPhaseProduct20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18SymmetricConditionedWeights20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K]

noncomputable def weightedGram {a b m : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (w : Fin m → K)
    (x : Fin m → E) : selfAdjoint (Matrix (Fin b) (Fin b) K) :=
  ∑j,w j • repeatedGram E (x j)

theorem character_smul {b : ℕ} (ψ : AddChar K ℂ)
    (A B : selfAdjoint (Matrix (Fin b) (Fin b) K)) (w : K) :
    symmetricTraceCharacter ψ A (w • B) =
      symmetricTraceCharacter (ψ.mulShift w) A B := by
  change ψ (Matrix.trace (A.val*(w • B.val))) = ψ (w*Matrix.trace (A.val*B.val))
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

theorem character_weightedGram {a b m : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (w : Fin m → K)
    (ψ : AddChar K ℂ) (A : SymMat b K) (x : Fin m → E) :
    symmetricTraceCharacter ψ (matrixEquiv b A) (weightedGram E w x) =
      ψ (∑j,w j*(∑i,quadratic A ((x j).val i))) := by
  unfold weightedGram
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,
        AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,ih,character_smul,
        character_repeatedGram]
      rfl

attribute [local irreducible] Finset.univ

private noncomputable def canonicalUniv_m0469 (α : Type*) [Finite α] : Finset α :=
  @Finset.univ α (Fintype.ofFinite α)

private theorem univ_eq_canonical_m0469 (α : Type*) [Finite α] (i : Fintype α) :
    @Finset.univ α i=canonicalUniv_m0469 α :=
  congrArg (@Finset.univ α) (Subsingleton.elim _ _)

set_option maxHeartbeats 800000 in
/-- The genuine weighted output law obeys the same averaged rank estimate. -/
theorem weighted_phase_average_le (h2 : (2 : K) ≠ 0)
    (a b d m : ℕ) (hd : d ≤ a*b) (hm : b-d ≤ m)
    (A : SymMat b K) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (w : Fin m → K) (hw : ∀j,w j ≠ 0) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ‖(∑x : Fin m → constraintKernel g.val,
        ψ (∑j,w j*(∑i,quadratic A ((x j).val i)))) /
          (Fintype.card (Fin m → constraintKernel g.val) : ℂ)‖^2) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      rankWeight (Fintype.card K : ℝ) a b d A.val.rank := by
  have hh := weighted_average_le (QuadraticMap.pi (fun _ : Fin a => quadratic A))
    d (by simpa [Module.finrank_pi_fintype] using hd) ψ hψ w hw
  rw [Mathproof.Problem18RepeatedQuadratic20260930.pi_polar_rank,quadratic_polar_rank h2] at hh
  simp only [QuadraticMap.pi_apply,Module.finrank_pi_fintype,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Module.finrank_self,mul_one] at hh
  have hh' :
      (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
        ‖(∑x : Fin m → constraintKernel g.val,
          ψ (∑j,w j*(∑i,quadratic A ((x j).val i)))) /
            (Fintype.card (Fin m → constraintKernel g.val) : ℂ)‖^2) /
        Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      ∑u : Fin (d+1),
        (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
          ((Fintype.card K : ℝ)^(u.val*(a*b-a*A.val.rank)))⁻¹) *
        (((Fintype.card K : ℝ)^(a*A.val.rank-2*u.val))⁻¹)^m := by
    simpa only [univ_eq_canonical_m0469] using hh
  apply hh'.trans
  unfold rankWeight
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) _ hm
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := K))

theorem weighted_character_energy_eq {a b m : ℕ} (h2 : (2 : K) ≠ 0)
    (E : Submodule K (Fin a → Fin b → K)) (w : Fin m → K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
      if χ=1 then 0 else
      ‖(∑x : Fin m → E,χ (weightedGram E w x))/(Fintype.card (Fin m → E) : ℂ)‖^2) =
    ∑A : {A : SymMat b K // A.val.rank ≠ 0},
      ‖(∑x : Fin m → E,ψ (∑j,w j*(∑i,quadratic A.val ((x j).val i)))) /
        (Fintype.card (Fin m → E) : ℂ)‖^2 := by
  let e := (matrixEquiv (K := K) b).trans (Equiv.ofBijective (symmetricTraceCharacter ψ)
    (symmetricTraceCharacter_bijective h2 ψ hψ))
  rw [←Equiv.sum_comp e]
  have hz (A : SymMat b K) : e A=1 ↔ A.val.rank=0 := by
    change symmetricTraceCharacter ψ (matrixEquiv b A)=1 ↔ _
    rw [symmetricTraceCharacter_eq_one_iff h2 ψ hψ]
    constructor
    · intro h
      have hv : A.val=0 := congrArg Subtype.val h
      rw [hv,Matrix.rank_zero]
    · intro h
      apply Subtype.ext
      exact Mathproof.Problem18AlternatingEnergy20260930.matrix_eq_zero_of_rank_eq_zero h
  simp_rw [hz]
  have hp (A : SymMat b K) (x : Fin m → E) :
      e A (weightedGram E w x)=ψ (∑j,w j*(∑i,quadratic A ((x j).val i))) :=
    character_weightedGram E w ψ A x
  simp_rw [hp]
  rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
  exact Finset.sum_subtype _ (by intro A; simp) _

theorem weighted_conditioned_energy (h2 : (2 : K) ≠ 0) (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ m)
    (w : Fin m → K) (hw : ∀j,w j ≠ 0) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
      if χ=1 then 0 else
      ‖(∑x : Fin m → constraintKernel g.val,χ (weightedGram (constraintKernel g.val) w x)) /
        (Fintype.card (Fin m → constraintKernel g.val) : ℂ)‖^2) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
    64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
  obtain ⟨ψ,hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1<Fintype.card (AddChar K ℂ) by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
    (1 : AddChar K ℂ)
  simp_rw [weighted_character_energy_eq h2 _ w ψ hψ]
  apply le_trans ?_ (symmetric_weighted_average_bound (K := K) a b d ha hb hdb)
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_le_sum
  intro A hA
  have hp := weighted_phase_average_le h2 a b d m (by nlinarith) hm A.val ψ hψ w hw
  simp only [Nat.card_eq_fintype_card] at hp
  convert! hp using 1 <;> congr! (postTransparency := .reducible)

/-- Selection-safe transfer for the actual arbitrary nonsingular diagonal metric. -/
theorem weighted_conditioned_replacement (h2 : (2 : K) ≠ 0) (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ m)
    (w : Fin m → K) (hw : ∀j,w j ≠ 0)
    (A : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Finset (selfAdjoint (Matrix (Fin b) (Fin b) K)))
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    (∑g∈S,((Finset.univ.filter (fun x : Fin m → constraintKernel g.val =>
      weightedGram (constraintKernel g.val) w x∈A g)).card : ℝ) /
      Fintype.card (Fin m → constraintKernel g.val)) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
    (∑g,((A g).card : ℝ)/Fintype.card (selfAdjoint (Matrix (Fin b) (Fin b) K))) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) +
      Real.sqrt ((64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹)/4) := by
  have hdim : Module.finrank K (Fin d → K) ≤
      Module.finrank K (Module.Dual K (Fin a → Fin b → K)) := by
    simpa [Subspace.dual_finrank_eq,Module.finrank_pi_fintype] using
      (show d ≤ a*b by nlinarith)
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hdim
  letI : Nonempty (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) := ⟨⟨g,hg⟩⟩
  have hh := Mathproof.Problem18GeneralImageReplacement20261001.restricted_image_replacement_le
    (Ω := InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)
    (G := selfAdjoint (Matrix (Fin b) (Fin b) K))
    (V := fun g => Fin m → constraintKernel g.val)
    (fun g => weightedGram (constraintKernel g.val) w) A S
    (64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹) (by positivity)
    (weighted_conditioned_energy h2 a b d m ha hb hdb hm w hw)
  convert! (postTransparency := .reducible) hh using 1 <;> congr! (postTransparency := .reducible)

end Mathproof.Problem18WeightedOrdinaryGram20261001
end

-- Module 471/1686: Mathproof.Meta.Problem18BilinearPairFourier20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BilinearPairFourier20261001
open scoped BigOperators
open Classical
open Mathproof.Problem18FourierCore20260930
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Fintype V]
  [Module K V]

/-- Exact Fourier sum of one hyperbolic pair, in every characteristic. -/
theorem bilinear_pair_sum (B : V →ₗ[K] V →ₗ[K] K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑p : V×V,ψ (B p.1 p.2)) =
      (Fintype.card (LinearMap.ker B) : ℂ)*Fintype.card V := by
  have he (x : V) : ψ.compAddMonoidHom (B x).toAddMonoidHom=1 ↔ B x=0 := by
    constructor
    · intro h
      apply (character_detects_linear_map ψ hψ (B x)).mp
      intro y
      exact congrArg (fun χ : AddChar V ℂ => χ y) h
    · intro h
      ext y
      simp [h,AddChar.map_zero_eq_one]
  have hs (x : V) : (∑y : V,ψ (B x y)) =
      if B x=0 then (Fintype.card V : ℂ) else 0 := by
    change (∑y,(ψ.compAddMonoidHom (B x).toAddMonoidHom) y)=_
    rw [AddChar.sum_eq_ite]
    change (if ψ.compAddMonoidHom (B x).toAddMonoidHom=1 then _ else _)=_
    simp only [he]
  rw [Fintype.sum_prod_type]
  simp_rw [hs]
  have hc : (Finset.univ.filter (fun x : V => B x=0)).card =
      Fintype.card (LinearMap.ker B) :=
    (Fintype.card_of_subtype _ (by intro x; simp)).symm
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul]
  rw [hc]

/-- Exact squared coefficient for a hyperbolic pair, hence suitable for
alternating complement metrics rather than only diagonal Gram samples. -/
theorem bilinear_pair_norm_sq (B : V →ₗ[K] V →ₗ[K] K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    ‖(∑p : V×V,ψ (B p.1 p.2))/(Fintype.card (V×V) : ℂ)‖^2 =
      (((Fintype.card K : ℝ)^Module.finrank K (LinearMap.range B))⁻¹)^2 := by
  rw [bilinear_pair_sum B ψ hψ,Fintype.card_prod]
  simp only [Nat.cast_mul,norm_div,norm_mul,Complex.norm_natCast]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hn,linear_kernel_fraction B]

end Mathproof.Problem18BilinearPairFourier20261001
end

-- Module 472/1686: Mathproof.Meta.Problem18ConditionedBilinearPair20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ConditionedBilinearPair20261001
open scoped BigOperators
open Classical Module LinearMap
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18BilinearPairFourier20261001
open Mathproof.Problem18QuadraticRestriction20260930
open Mathproof.Problem18RestrictionRank20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The intersection-sensitive restriction loss for every symmetric bilinear form. -/
theorem bilinear_restriction_rank_loss (B : V →ₗ[K] V →ₗ[K] K)
    (hB : B.IsSymm) (E : Submodule K V) :
    finrank K (LinearMap.range B) ≤
      finrank K (LinearMap.range (E.subtype.dualMap.comp (B.comp E.subtype))) +
        2*finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) := by
  let T := B.comp E.subtype
  have ht : T.flip = E.subtype.dualMap.comp B := by
    ext x y
    exact hB.eq _ _
  have hp : (E.subtype.dualMap.comp (B.comp E.subtype)) = E.subtype.dualMap.comp T := by
    ext x y
    rfl
  have h₁ : finrank K (LinearMap.range (E.subtype.dualMap.comp B)) +
      finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) =
      finrank K (LinearMap.range B) :=
    finrank_comp_add_intersection E.subtype.dualMap B
  have h₂ : finrank K (LinearMap.range (E.subtype.dualMap.comp T)) +
      finrank K ↥(LinearMap.range T ⊓ LinearMap.ker E.subtype.dualMap) =
      finrank K (LinearMap.range T) :=
    finrank_comp_add_intersection E.subtype.dualMap T
  have hle : LinearMap.range T ≤ LinearMap.range B :=
    LinearMap.range_comp_le_range _ _
  have hi : finrank K ↥(LinearMap.range T ⊓ LinearMap.ker E.subtype.dualMap) ≤
      finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) :=
    Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker E.subtype.dualMap) hle)
  have hr : finrank K (LinearMap.range (E.subtype.dualMap.comp B)) =
      finrank K (LinearMap.range T) := by
    rw [← ht]
    exact finrank_range_flip T
  rw [← hp] at h₂
  calc
    _ = finrank K (LinearMap.range (E.subtype.dualMap.comp B)) +
        finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) := h₁.symm
    _ = finrank K (LinearMap.range T) +
        finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) := by rw [hr]
    _ = (finrank K (LinearMap.range (E.subtype.dualMap.comp (B.comp E.subtype))) +
        finrank K ↥(LinearMap.range T ⊓ LinearMap.ker E.subtype.dualMap)) +
        finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) := by rw [h₂]
    _ ≤ (finrank K (LinearMap.range (E.subtype.dualMap.comp (B.comp E.subtype))) +
        finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap)) +
        finrank K ↥(LinearMap.range B ⊓ LinearMap.ker E.subtype.dualMap) :=
      Nat.add_le_add_right (Nat.add_le_add_left hi _) _
    _ = _ := by omega

variable [Fintype K] [Fintype V]

/-- Actual restricted hyperbolic-pair samples, with no assumed distribution. -/
theorem constrained_pair_moment_le (B : V →ₗ[K] V →ₗ[K] K) (hB : B.IsSymm)
    {d : ℕ} (g : (Fin d → K) →ₗ[K] Module.Dual K V)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (s : ℕ) :
    (‖(∑p : constraintKernel g × constraintKernel g,ψ (B p.1.val p.2.val)) /
      (Fintype.card (constraintKernel g × constraintKernel g) : ℂ)‖^2)^s ≤
      (((Fintype.card K : ℝ)^(finrank K (LinearMap.range B)-
        2*finrank K ↥(LinearMap.range g ⊓ LinearMap.range B)))⁻¹)^(2*s) := by
  let E := constraintKernel g
  let C := E.subtype.dualMap.comp (B.comp E.subtype)
  have he := bilinear_pair_norm_sq C ψ hψ
  have hr := bilinear_restriction_rank_loss B hB E
  rw [constraintKernel_annihilator,inf_comm] at hr
  change (‖(∑p : E×E,ψ (C p.1 p.2))/(Fintype.card (E×E) : ℂ)‖^2)^s ≤ _
  rw [he,←pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := K))
  exact Nat.sub_le_iff_le_add.mpr hr

/-- Averaging the true constraint law preserves the doubled hyperbolic exponent. -/
theorem averaged_pair_moment_le (B : V →ₗ[K] V →ₗ[K] K) (hB : B.IsSymm)
    (d : ℕ) (hd : d ≤ finrank K V) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (s : ℕ) :
    (∑g : InjectiveSample K (Module.Dual K V) d,
      (‖(∑p : constraintKernel g.val × constraintKernel g.val,
        ψ (B p.1.val p.2.val)) /
          (Fintype.card (constraintKernel g.val × constraintKernel g.val) : ℂ)‖^2)^s) /
      Nat.card (InjectiveSample K (Module.Dual K V) d) ≤
    ∑u : Fin (d+1),
      (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
        ((Fintype.card K : ℝ)^(u.val*(finrank K V-finrank K (LinearMap.range B))))⁻¹) *
      (((Fintype.card K : ℝ)^(finrank K (LinearMap.range B)-2*u.val))⁻¹)^(2*s) := by
  let U := LinearMap.range B
  let f : ℕ → ℝ := fun u => (((Fintype.card K : ℝ)^(finrank K U-2*u))⁻¹)^(2*s)
  have hb := invariant_intersection_weight_average_le U d
    (by rwa [Subspace.dual_finrank_eq]) f (fun _ => by dsimp [f]; positivity)
  rw [Subspace.dual_finrank_eq] at hb
  apply le_trans ?_ hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun g _ => constrained_pair_moment_le B hB g.val ψ hψ s)

end Mathproof.Problem18ConditionedBilinearPair20261001
end

-- Module 473/1686: Mathproof.Meta.Problem18HermitianSecondMoment20260930
section
/-!
# Hermitian Gram density second moment

This closes the square-case L2 transfer used in Problem 1.8: the density of a
square Hermitian Gram law relative to the uniform Hermitian law has second
moment at most `5/2`, uniformly in the dimension and finite field.
-/

namespace Mathproof.Problem18HermitianSecondMoment20260930

open scoped BigOperators
open Finset Matrix
open FiniteFieldOrthogonalUnitaryTI

/-- Parseval identifies the second moment of an image law with the full
Fourier energy of its normalized character sums. -/
theorem uniform_image_density_second_moment
    {V G : Type*} [Fintype V] [Nonempty V] [AddCommGroup G] [Fintype G]
    (P : V → G) :
    (Fintype.card G : ℝ) * ∑ y, ‖uniformImageWeight P y‖ ^ 2 =
      ∑ χ : AddChar G ℂ,
        ‖(∑ x, χ (P x)) / (Fintype.card V : ℂ)‖ ^ 2 := by
  simpa only [uniform_image_average] using
    (finite_fourier_parseval (uniformImageWeight P)).symm

/-- For a sum of independent images, each squared Fourier coefficient is
the corresponding one-sample squared coefficient raised to the sample count. -/
theorem uniform_sum_density_second_moment
    {V G : Type*} [Fintype V] [Nonempty V] [AddCommGroup G] [Fintype G]
    (P : V → G) (m : ℕ) :
    (Fintype.card G : ℝ) *
        ∑ y, ‖uniformImageWeight (fun x : Fin m → V => ∑ j, P (x j)) y‖ ^ 2 =
      ∑ χ : AddChar G ℂ,
        (‖(∑ x, χ (P x)) / (Fintype.card V : ℂ)‖ ^ 2) ^ m := by
  rw [uniform_image_density_second_moment]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [independent_quadratic_character_sum, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  rw [← div_pow, norm_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]

open Classical in
/-- A bounded image-law second moment transfers every uniform output event
with the sharp square-root loss. -/
theorem image_event_probability_le_sqrt
    {V G : Type*} [Fintype V] [Nonempty V] [AddCommGroup G] [Fintype G]
    (P : V → G) (E : Finset G) (C : ℝ)
    (hC : 0 ≤ C)
    (hsecond :
      (Fintype.card G : ℝ) * ∑ y, ‖uniformImageWeight P y‖ ^ 2 ≤ C) :
    ((Finset.univ.filter (fun x => P x ∈ E)).card : ℝ) / Fintype.card V ≤
      Real.sqrt (C * ((E.card : ℝ) / Fintype.card G)) := by
  let ρ : G → ℝ := fun y => (Fintype.card G : ℝ) * ‖uniformImageWeight P y‖
  have hρ : ∀ y, 0 ≤ ρ y := by
    intro y
    exact mul_nonneg (by positivity) (norm_nonneg _)
  have hρ2 : ∑ y, (ρ y) ^ 2 ≤ C * Fintype.card G := by
    have hm := mul_le_mul_of_nonneg_left hsecond
      (show (0 : ℝ) ≤ Fintype.card G by positivity)
    dsimp only [ρ]
    simp only [mul_pow, ← Finset.mul_sum]
    nlinarith
  have ht :=
    Problem18ProbabilityAssembly20260930.weighted_event_probability_le_sqrt
      ρ E C hρ hC hρ2
  have hmassC := uniform_image_event_mass P E
  have htriangle := norm_sum_le E (uniformImageWeight P)
  rw [hmassC] at htriangle
  have hmass :
      ((Finset.univ.filter (fun x => P x ∈ E)).card : ℝ) /
          Fintype.card V ≤
        ∑ y ∈ E, ‖uniformImageWeight P y‖ := by
    simpa [norm_div, Complex.norm_natCast] using htriangle
  have hcard : (0 : ℝ) < Fintype.card G := by positivity
  dsimp only [ρ] at ht
  rw [← Finset.mul_sum] at ht
  have hcancel :
      ((Fintype.card G : ℝ) *
        ∑ y ∈ E, ‖uniformImageWeight P y‖) / Fintype.card G =
        ∑ y ∈ E, ‖uniformImageWeight P y‖ := by
    field_simp [hcard.ne']
  rw [hcancel] at ht
  exact hmass.trans ht

end Mathproof.Problem18HermitianSecondMoment20260930
end

-- Module 474/1686: Mathproof.Meta.Problem18PfaffianSpectral20260930
section
namespace Mathproof.Problem18PfaffianSpectral20260930

open scoped BigOperators Polynomial
open Finset Matrix
open FiniteFieldOrthogonalUnitaryTI

inductive SpectralForm
  | symmetric | hermitian | pfaffian
  deriving DecidableEq, Repr

noncomputable def simpleFactorWeight
    (form : SpectralForm) (q : ℝ) (d : ℕ) : ℝ :=
  match form with
  | .symmetric => q ^ (-(d : ℤ))
  | .hermitian => (q ^ d - (-1 : ℝ) ^ d)⁻¹
  | .pfaffian => q ^ (-(d : ℤ)) / (1 - q ^ (-(2 * d : ℕ) : ℤ))

@[simp] theorem simpleFactorWeight_symmetric (q : ℝ) (d : ℕ) :
    simpleFactorWeight .symmetric q d = q ^ (-(d : ℤ)) := rfl
@[simp] theorem simpleFactorWeight_hermitian (q : ℝ) (d : ℕ) :
    simpleFactorWeight .hermitian q d = (q ^ d - (-1 : ℝ) ^ d)⁻¹ := rfl
@[simp] theorem simpleFactorWeight_pfaffian (q : ℝ) (d : ℕ) :
    simpleFactorWeight .pfaffian q d =
      q ^ (-(d : ℤ)) / (1 - q ^ (-(2 * d : ℕ) : ℤ)) := rfl

end Mathproof.Problem18PfaffianSpectral20260930
end

-- Module 475/1686: Mathproof.Meta.Problem18PfaffianSpectralScratch20260930
section
namespace Mathproof.Problem18PfaffianSpectral20260930

open scoped BigOperators Matrix
open Finset Matrix
open Mathproof.Problem18AlternatingCounts20260930
open Mathproof.Problem18AlternatingEnergy20260930
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18FourierCore20260930

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def hyperbolicPairStrict {n : ℕ} (x : (Fin n → K) × (Fin n → K)) :
    StrictPair n → K :=
  fun p => x.1 p.1.1 * x.2 p.1.2 + x.1 p.1.2 * x.2 p.1.1

noncomputable def strictPairFunctional {n : ℕ} (z : StrictPair n → K) :
    (StrictPair n → K) →ₗ[K] K where
  toFun A := ∑ p, z p * A p
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    change (∑ p, z p * (c * A p)) = c * ∑ p, z p * A p
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

noncomputable def strictPairCharacter {n : ℕ} (ψ : AddChar K ℂ)
    (z : StrictPair n → K) : AddChar (StrictPair n → K) ℂ :=
  ψ.compAddMonoidHom (strictPairFunctional z).toAddMonoidHom

theorem strictPairFunctional_hyperbolicPairStrict {n : ℕ}
    (z : StrictPair n → K) (x : (Fin n → K) × (Fin n → K)) :
    strictPairFunctional z (hyperbolicPairStrict x) =
      (strictQuadratic z).polarBilin x.1 x.2 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [strictQuadratic_apply, strictPairFunctional, LinearMap.coe_mk,
    AddHom.coe_mk, hyperbolicPairStrict, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [show x.1 p.1.1 * x.2 p.1.2 + x.1 p.1.2 * x.2 p.1.1 =
      (x.1 p.1.1 + x.2 p.1.1) * (x.1 p.1.2 + x.2 p.1.2) -
        x.1 p.1.1 * x.1 p.1.2 - x.2 p.1.1 * x.2 p.1.2 by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have hn (a : K) : -a = a := CharTwo.neg_eq a
    simp only [hn]
    ring_nf
    simp [htwo]]
  ring

theorem strictPairCharacter_injective {n : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Injective (strictPairCharacter (n := n) ψ) := by
  intro z w h
  have hL : strictPairFunctional z = strictPairFunctional w := by
    apply sub_eq_zero.mp
    apply (character_detects_linear_map ψ hψ
      (strictPairFunctional z - strictPairFunctional w)).mp
    intro A
    have heq := congrArg (fun χ : AddChar (StrictPair n → K) ℂ => χ A) h
    change ψ (strictPairFunctional z A) = ψ (strictPairFunctional w A) at heq
    simp only [LinearMap.sub_apply, AddChar.map_sub_eq_div, heq]
    apply div_self
    intro hz
    have hn := ψ.norm_apply (strictPairFunctional w A)
    rw [hz, norm_zero] at hn
    norm_num at hn
  funext p
  have heq := LinearMap.congr_fun hL (Pi.single p 1)
  simpa [strictPairFunctional, Pi.single_apply] using heq

theorem strictPairCharacter_bijective {n : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective (strictPairCharacter (n := n) ψ) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨strictPairCharacter_injective ψ hψ, ?_⟩
  rw [AddChar.card_eq]

end Mathproof.Problem18PfaffianSpectral20260930
end

-- Module 476/1686: Mathproof.Meta.Problem18ConditionedAlternatingGram20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18ConditionedAlternatingGram20261001
open scoped BigOperators Matrix
open Classical Matrix
open Mathproof.Problem18PfaffianSpectral20260930
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18ConditionedBilinearPair20261001
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18RandomConstraintMoment20260930
open Mathproof.Problem18SymmetricConditionedWeights20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def repeatedPair {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (x : E×E) : StrictPair b → K :=
  ∑i,hyperbolicPairStrict (x.1.val i,x.2.val i)

theorem character_repeatedPair {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (ψ : AddChar K ℂ)
    (z : StrictPair b → K) (x : E×E) :
    strictPairCharacter ψ z (repeatedPair E x) =
      ψ ((QuadraticMap.pi (fun _ : Fin a => strictQuadratic z)).polarBilin x.1.val x.2.val) := by
  change ψ (strictPairFunctional z (∑i,hyperbolicPairStrict (x.1.val i,x.2.val i)))=_
  rw [map_sum]
  simp_rw [strictPairFunctional_hyperbolicPairStrict]
  congr 1
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.Ring.polar_pi]

attribute [local irreducible] Finset.univ

private noncomputable def canonicalUniv_m0475 (α : Type*) [Finite α] : Finset α :=
  @Finset.univ α (Fintype.ofFinite α)

private theorem univ_eq_canonical_m0475 (α : Type*) [Finite α] (i : Fintype α) :
    @Finset.univ α i=canonicalUniv_m0475 α :=
  congrArg (@Finset.univ α) (Subsingleton.elim _ _)

/-- The actual alternating-complement pair law has the same conditioned
rank weight when its number of sample coordinates is at least b−d. -/
theorem pair_phase_average_le (a b d m : ℕ) (hd : d ≤ a*b) (hm : b-d ≤ 2*m)
    (z : StrictPair b → K) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      (‖(∑x : constraintKernel g.val × constraintKernel g.val,
        strictPairCharacter ψ z (repeatedPair (constraintKernel g.val) x)) /
          (Fintype.card (constraintKernel g.val × constraintKernel g.val) : ℂ)‖^2)^m) /
      Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      rankWeight (Fintype.card K : ℝ) a b d (polarAlt z).val.rank := by
  simp_rw [character_repeatedPair]
  let Q := QuadraticMap.pi (fun _ : Fin a => strictQuadratic z)
  have hB : Q.polarBilin.IsSymm := ⟨fun x y => QuadraticMap.polar_comm Q x y⟩
  have hh := averaged_pair_moment_le Q.polarBilin hB d
    (by simpa [Module.finrank_pi_fintype] using hd) ψ hψ m
  dsimp only [Q] at hh
  rw [Mathproof.Problem18RepeatedQuadratic20260930.pi_polar_rank,strictQuadratic_polar_rank] at hh
  simp only [Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Module.finrank_self,mul_one] at hh
  have hh' :
      (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
        (‖(∑x : constraintKernel g.val × constraintKernel g.val,
          ψ (Q.polarBilin x.1.val x.2.val)) /
            (Fintype.card (constraintKernel g.val × constraintKernel g.val) : ℂ)‖^2)^m) /
        Nat.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
      ∑u : Fin (d+1),
        (16*(Fintype.card K : ℝ)^(u.val*(d-u.val)) *
          ((Fintype.card K : ℝ)^(u.val*(a*b-a*(polarAlt z).val.rank)))⁻¹) *
        (((Fintype.card K : ℝ)^(a*(polarAlt z).val.rank-2*u.val))⁻¹)^(2*m) := by
    simpa only [univ_eq_canonical_m0475] using hh
  apply hh'.trans
  unfold rankWeight
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) _ hm
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := K))

/-- In characteristic two, the actual alternating rank stratum embeds in the
symmetric rank stratum without altering rank. -/
def positiveAltToSym (b : ℕ) :
    {A : Mathproof.Problem18AlternatingCounts20260930.AltMat b K // A.val.rank ≠ 0} ↪
    {A : Mathproof.Problem18FormRankCounts20260930.SymMat b K // A.val.rank ≠ 0} where
  toFun A := ⟨⟨A.val.val,by
    change A.val.val.transpose=A.val.val
    rw [Mathproof.Problem18AlternatingCounts20260930.alt_transpose_eq_neg]
    ext i j
    exact CharTwo.neg_eq _⟩,A.property⟩
  inj' := by
    intro A B h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X => X.val.val) h

/-- The genuine alternating test ensemble satisfies the same coarse weight bound. -/
theorem alternating_weighted_average_bound (a b d : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) :
    (∑A : {A : Mathproof.Problem18AlternatingCounts20260930.AltMat b K // A.val.rank ≠ 0},
      rankWeight (Fintype.card K : ℝ) a b d A.val.val.rank) ≤
    64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
  let f := positiveAltToSym (K := K) b
  let w := fun A : {A : Mathproof.Problem18FormRankCounts20260930.SymMat b K // A.val.rank ≠ 0} =>
    rankWeight (Fintype.card K : ℝ) a b d A.val.val.rank
  calc
    _ = ∑A∈(Finset.univ.map f),w A := by rw [Finset.sum_map]; rfl
    _ ≤ ∑A,w A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro A hA hn
      dsimp [w]
      unfold rankWeight
      positivity)
    _ ≤ _ := symmetric_weighted_average_bound (K := K) a b d ha hb hdb

open Mathproof.Problem18AlternatingCounts20260930
open Mathproof.Problem18AlternatingEnergy20260930

theorem alternating_character_energy_eq {a b : ℕ}
    (E : Submodule K (Fin a → Fin b → K)) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (m : ℕ) :
    (∑χ : AddChar (StrictPair b → K) ℂ,if χ=1 then 0 else
      (‖(∑x : E×E,χ (repeatedPair E x))/(Fintype.card (E×E) : ℂ)‖^2)^m) =
    ∑A : {A : AltMat b K // A.val.rank ≠ 0},
      (‖(∑x : E×E,strictPairCharacter ψ (altToStrict A.val) (repeatedPair E x)) /
        (Fintype.card (E×E) : ℂ)‖^2)^m := by
  let e := (strictAltEquiv (K := K) b).symm.trans
    (Equiv.ofBijective (strictPairCharacter ψ) (strictPairCharacter_bijective ψ hψ))
  let Z : AltMat b K := ⟨0,by simpa using LinearMap.BilinForm.isAlt_zero⟩
  have hz0 : strictPairCharacter ψ (altToStrict Z)=1 := by
    ext x
    simp [strictPairCharacter,strictPairFunctional,altToStrict,Z,AddChar.map_zero_eq_one]
  have hz (A : AltMat b K) : e A=1 ↔ A.val.rank=0 := by
    change strictPairCharacter ψ (altToStrict A)=1 ↔ _
    constructor
    · intro h
      have hAZ : A=Z := altToStrict_injective
        (strictPairCharacter_injective ψ hψ (h.trans hz0.symm))
      rw [hAZ]
      exact Matrix.rank_zero
    · intro h
      have hAZ : A=Z := Subtype.ext (matrix_eq_zero_of_rank_eq_zero h)
      rw [hAZ]
      exact hz0
  rw [←Equiv.sum_comp e]
  simp_rw [hz]
  rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
  exact Finset.sum_subtype _ (by intro A; simp) _

/-- Actual conditioned alternating output energy, including arbitrary valid
numbers of hyperbolic sample pairs. -/
theorem alternating_conditioned_energy (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ 2*m) :
    (∑g : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d,
      ∑χ : AddChar (StrictPair b → K) ℂ,if χ=1 then 0 else
      (‖(∑x : constraintKernel g.val × constraintKernel g.val,
        χ (repeatedPair (constraintKernel g.val) x)) /
          (Fintype.card (constraintKernel g.val × constraintKernel g.val) : ℂ)‖^2)^m) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
    64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
  obtain ⟨ψ,hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1<Fintype.card (AddChar K ℂ) by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
    (1 : AddChar K ℂ)
  simp_rw [alternating_character_energy_eq _ ψ hψ m]
  apply le_trans ?_ (alternating_weighted_average_bound (K := K) a b d ha hb hdb)
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_le_sum
  intro A hA
  have hp := pair_phase_average_le a b d m (by nlinarith) hm (altToStrict A.val) ψ hψ
  have he : polarAlt (altToStrict A.val)=A.val := (strictAltEquiv b).apply_symm_apply A.val
  rw [he] at hp
  simp only [Nat.card_eq_fintype_card] at hp
  convert! hp using 1 <;> congr! (postTransparency := .reducible)

/-- Selection-safe replacement by uniform alternating matrices, expressed in
the faithful upper-triangle coordinates of the output. -/
theorem alternating_conditioned_replacement (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b-d ≤ 2*m)
    (A : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Finset (StrictPair b → K))
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    (∑g∈S,((Finset.univ.filter (fun x : Fin m → constraintKernel g.val × constraintKernel g.val =>
      (∑j,repeatedPair (constraintKernel g.val) (x j))∈A g)).card : ℝ) /
      Fintype.card (Fin m → constraintKernel g.val × constraintKernel g.val)) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) ≤
    (∑g,((A g).card : ℝ)/Fintype.card (StrictPair b → K)) /
      Fintype.card (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) +
      Real.sqrt ((64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹)/4) := by
  have hdim : Module.finrank K (Fin d → K) ≤
      Module.finrank K (Module.Dual K (Fin a → Fin b → K)) := by
    simpa [Subspace.dual_finrank_eq,Module.finrank_pi_fintype] using
      (show d ≤ a*b by nlinarith)
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hdim
  letI : Nonempty (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d) := ⟨⟨g,hg⟩⟩
  have hh := Mathproof.Problem18SelectionSafeAssembly20260930.restricted_sum_replacement_le_sqrt
    (Ω := InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)
    (G := StrictPair b → K)
    (V := fun g => constraintKernel g.val × constraintKernel g.val)
    (fun g => repeatedPair (constraintKernel g.val)) m A S
    (64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹) (by positivity)
    (alternating_conditioned_energy a b d m ha hb hdb hm)
  convert! (postTransparency := .reducible) hh using 1 <;> congr! (postTransparency := .reducible)

end Mathproof.Problem18ConditionedAlternatingGram20261001
end

-- Module 477/1686: Mathproof.Meta.Problem18HermitianConditionedWeights20260930
section
namespace Mathproof.Problem18HermitianConditionedWeights20260930
open scoped BigOperators
open FiniteFieldOrthogonalUnitaryTI
open Matrix
open Mathproof.Problem18ConditionedEnergy20260930
variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [Algebra F K] [StarRing K]
variable (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x : K, star x=x^Nat.card F)

noncomputable def rankWeight (q : ℝ) (a b d r : ℕ) : ℝ :=
  ∑ u : Fin (d+1), 16*q^(u.val*(d-u.val)) *
    (q^(u.val*(a*b-a*r)))⁻¹ * (((q^(a*r-2*u.val))⁻¹)^(b - d))

include hcard hstar

theorem coarse_rank_count_bound (b r : ℕ) (hr : r ≤ b) :
    (Nat.card {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank=r} : ℝ)  ≤
      4*(Fintype.card K : ℝ)^(r*(b-r)+(r+1).choose 2) := by
  have hh := hermitian_rank_count_bound hcard hstar b r hr
  have hK : (Fintype.card K : ℝ)=(Fintype.card F : ℝ)^2 := by
    exact_mod_cast (show Fintype.card K=Fintype.card F^2 by simpa using hcard)
  have he : 2*b*r-r^2  ≤  2*(r*(b-r)+(r+1).choose 2) := by
    have hrb := Nat.sub_add_cancel hr
    have hc : r^2 ≤ 2*((r+1).choose 2) := by
      rw [Nat.choose_two_right,Nat.add_sub_cancel]
      have hd := Nat.mod_lt ((r+1)*r) (by omega : 0<2)
      have hm := Nat.mod_add_div ((r+1)*r) 2
      have hs : r-1 ≤ r := Nat.sub_le _ _
      by_cases hr0 : r=0
      · subst r; simp
      · have hz := Nat.sub_add_cancel (show 1 ≤ r from by omega)
        nlinarith
    have ht : r^2 ≤ 2*b*r := by nlinarith
    have heq := Nat.sub_add_cancel ht
    nlinarith
  rw [hK,←pow_mul]
  exact hh.trans (mul_le_mul (by norm_num) (pow_le_pow_right₀
    (by exact_mod_cast Fintype.card_pos (α := F)) he) (by positivity) (by norm_num))

theorem rank_count_weight_bound (q : ℝ) (hq : 0<q)
    (hqcard : q=(Fintype.card K : ℝ)) (a b d r : ℕ) (hr : r ≤ b) :
    (Nat.card {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank=r} : ℝ)*rankWeight q a b d r  ≤
    ∑u : Fin (d+1), 64*q^(u.val*(d-u.val)+r*(b-r)+(r+1).choose 2)*
      (q^(u.val*(a*b-a*r)+(b - d)*(a*r-2*u.val)))⁻¹ := by
  have hc : (Nat.card {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank=r} : ℝ)  ≤
      4*q^(r*(b-r)+(r+1).choose 2) := by
    rw [hqcard]
    exact coarse_rank_count_bound hcard hstar b r hr
  unfold rankWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  calc
    _  ≤  (4*q^(r*(b-r)+(r+1).choose 2)) *
        (16*q^(u.val*(d-u.val))*(q^(u.val*(a*b-a*r)))⁻¹*
          (((q^(a*r-2*u.val))⁻¹)^(b - d))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [inv_pow,←pow_mul]
      have hn : q^(r*(b-r)+(r+1).choose 2)*q^(u.val*(d-u.val)) =
          q^(u.val*(d-u.val)+r*(b-r)+(r+1).choose 2) := by
        rw [←pow_add]; congr 1; omega
      have hd : (q^(u.val*(a*b-a*r)))⁻¹*(q^((a*r-2*u.val)*(b - d)))⁻¹ =
          (q^(u.val*(a*b-a*r)+(b - d)*(a*r-2*u.val)))⁻¹ := by
        rw [←mul_inv,←pow_add,Nat.mul_comm (a*r-2*u.val) (b - d)]
      calc
        _ = 64*(q^(r*(b-r)+(r+1).choose 2)*q^(u.val*(d-u.val)))*
          ((q^(u.val*(a*b-a*r)))⁻¹*(q^((a*r-2*u.val)*(b - d)))⁻¹) := by ring
        _ = _ := by rw [hn,hd]

open Classical in
theorem hermitian_weighted_average_bound
    (a b d : ℕ) (ha : 2  ≤  a) (hb : 8  ≤  b) (hdb : 64*d  ≤  b) :
    (∑ A : {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank  ≠  0},
      rankWeight (Fintype.card K : ℝ) a b d A.val.val.rank)  ≤
      64 * (b : ℝ) * (d+1 : ℕ) *
        (((Fintype.card K : ℝ)^(b/4))⁻¹) := by
  let q : ℝ := Fintype.card K
  have hq : 2  ≤  q := by
    dsimp [q]
    exact_mod_cast (show 2  ≤  Fintype.card K from Fintype.one_lt_card)
  let S := {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank  ≠  0}
  have hr1 (A : S) : 1  ≤  A.val.val.rank := by
    have h1 := A.property
    omega
  let f : S → Fin b := fun A =>
    ⟨A.val.val.rank - 1, by
      have hr : A.val.val.rank  ≤  b := by
        simpa only [Fintype.card_fin] using A.val.val.rank_le_card_width
      have h2 := hr1 A
      omega⟩
  have hfval (A : S) : (f A).val + 1 = A.val.val.rank := by
    dsimp [f]
    have h2 := hr1 A
    omega
  have hc (r : Fin b) :
      Nat.card {A : S // f A = r}  ≤
        Nat.card {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank = r.val+1} := by
    let g : {A : S // f A = r} →
        {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank = r.val+1} := fun A =>
      ⟨A.val.val, by
        rw [← hfval A.val]
        have hv := congrArg Fin.val A.property
        omega⟩
    exact Nat.card_le_card_of_injective g (by
      intro A B h
      apply Subtype.ext
      apply Subtype.ext
      simpa [g] using congrArg Subtype.val h)
  have he := Fintype.sum_fiberwise' f
    (fun r => rankWeight q a b d (r.val+1))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at he
  change (∑ A : S, rankWeight q a b d A.val.val.rank)  ≤  _
  have he' :
      (∑ A : S, rankWeight q a b d A.val.val.rank) =
        ∑ r : Fin b,
          (Nat.card {A : S // f A = r} : ℝ) *
            rankWeight q a b d (r.val+1) := by
    calc
      _ = ∑ A : S, rankWeight q a b d ((f A).val+1) := by
        apply Finset.sum_congr rfl
        intro A _
        rw [hfval]
      _ = _ := he.symm
  rw [he']
  calc
    _  ≤  ∑ r : Fin b, ∑ u : Fin (d+1),
        64 * q^(u.val*(d-u.val) + (r.val+1)*(b-(r.val+1)) +
            (r.val+2).choose 2) *
          (q^(u.val*(a*b-a*(r.val+1)) +
            (b - d)*(a*(r.val+1)-2*u.val)))⁻¹ := by
      apply Finset.sum_le_sum
      intro r _
      calc
        (Nat.card {A : S // f A = r} : ℝ) *
            rankWeight q a b d (r.val+1)  ≤
          (Nat.card {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank = r.val+1} : ℝ) *
            rankWeight q a b d (r.val+1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc r) (by
            unfold rankWeight
            positivity)
        _  ≤  _ := rank_count_weight_bound hcard hstar q (by linarith) (by rfl) a b d
          (r.val+1) (by omega)
    _  ≤  64 * (b : ℝ) * (d+1 : ℕ) * (q^(b/4))⁻¹ :=
      conditioned_symmetric_energy_sum_bound q hq a b d ha hb hdb

end Mathproof.Problem18HermitianConditionedWeights20260930
end

-- Module 478/1686: Mathproof.Meta.Problem18HermitianConditionedGram20260930
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18HermitianConditionedGram20260930
open scoped BigOperators Matrix
open Classical Matrix
open Mathproof.Problem18AveragedHermitianConstraint20260930
open Mathproof.Problem18HermitianRepeatedCoordinates20260930
open Mathproof.Problem18HermitianConditionedWeights20260930
open Mathproof.Problem18InvariantIntersectionAverage20260930
open Mathproof.Problem18SelectionSafeAssembly20260930
open Mathproof.Problem18ConditionedGramMoreRows20260930 (character_energy_antitone)
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [Algebra F K] [StarRing K]
variable (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x : K,star x=x^Nat.card F)

attribute [local irreducible] Finset.univ

include hcard hstar

/-- The true repeated Gram character averaged over independent Hermitian constraints. -/
theorem repeated_character_average_le (a b d : ℕ) (hd : d ≤ b*a)
    (A : selfAdjoint (Matrix (Fin b) (Fin b) K)) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (∑g : InjectiveSample K (Fin (b*a) → K) d,
      (‖(∑x : constraintSpace g.val,
        FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter hstar ψ A (repeatedGram x.val)) /
        (Fintype.card (constraintSpace g.val) : ℂ)‖^2)^(b - d)) /
      Nat.card (InjectiveSample K (Fin (b*a) → K) d)  ≤
      rankWeight (Fintype.card K : ℝ) a b d A.val.rank := by
  simp_rw [character_repeatedGram]
  have h := averaged_moment_le hcard hstar ψ hψ (repeatedMatrix a A)
    (repeatedMatrix_hermitian a A) d hd (b - d)
  rw [repeatedMatrix_rank] at h
  simpa only [rankWeight,Nat.mul_comm b a] using h

/-- All nontrivial characters of the actual Hermitian Gram output group. -/
theorem character_energy_eq {a b d : ℕ}
    (g : InjectiveSample K (Fin (b*a) → K) d) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (m : ℕ) :
    (∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
      if χ=1 then 0 else
      (‖(∑x : constraintSpace g.val,χ (repeatedGram x.val)) /
        (Fintype.card (constraintSpace g.val) : ℂ)‖^2)^m) =
    ∑A : {A : selfAdjoint (Matrix (Fin b) (Fin b) K) // A.val.rank ≠ 0},
      (‖(∑x : constraintSpace g.val,
        FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter hstar ψ A.val (repeatedGram x.val)) /
        (Fintype.card (constraintSpace g.val) : ℂ)‖^2)^m := by
  let e := Equiv.ofBijective (FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter hstar ψ)
    (FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter_bijective (i := Fin b) hcard hstar ψ hψ)
  rw [←Equiv.sum_comp e]
  have hz (A : selfAdjoint (Matrix (Fin b) (Fin b) K)) : e A=1 ↔ A.val.rank=0 := by
    change FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter hstar ψ A=1 ↔ _
    rw [FiniteFieldOrthogonalUnitaryTI.hermitianTraceCharacter_eq_one_iff hcard hstar ψ hψ]
    constructor
    · rintro rfl; exact Matrix.rank_zero
    · intro h; apply Subtype.ext
      exact Mathproof.Problem18AlternatingEnergy20260930.matrix_eq_zero_of_rank_eq_zero h
  simp_rw [hz]
  rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
  exact Finset.sum_subtype _ (by intro A; simp) _

/-- Uniform all-character energy bound for the actual conditioned Hermitian law. -/
theorem conditioned_energy_more_rows (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b - d ≤ m) :
    (∑g : InjectiveSample K (Fin (b*a) → K) d,
      ∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
      if χ=1 then 0 else
      (‖(∑x : constraintSpace g.val,χ (repeatedGram x.val)) /
        (Fintype.card (constraintSpace g.val) : ℂ)‖^2)^m) /
      Fintype.card (InjectiveSample K (Fin (b*a) → K) d)  ≤
      64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
  obtain ⟨ψ,hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1<Fintype.card (AddChar F ℂ) by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
    (1 : AddChar F ℂ)
  have he :
      (∑g : InjectiveSample K (Fin (b*a) → K) d,
        ∑χ : AddChar (selfAdjoint (Matrix (Fin b) (Fin b) K)) ℂ,
        if χ=1 then 0 else
        (‖(∑x : constraintSpace g.val,χ (repeatedGram x.val)) /
          (Fintype.card (constraintSpace g.val) : ℂ)‖^2)^(b - d)) /
        Fintype.card (InjectiveSample K (Fin (b*a) → K) d)  ≤ 64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹ := by
    simp_rw [character_energy_eq hcard hstar _ ψ hψ]
    apply le_trans ?_ (hermitian_weighted_average_bound hcard hstar a b d ha hb hdb)
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_le_sum
    intro A hA
    have hp := repeated_character_average_le hcard hstar a b d (by nlinarith) A.val ψ hψ
    simp only [Nat.card_eq_fintype_card] at hp
    convert! hp using 1 <;> congr! (postTransparency := .reducible)
  apply le_trans (div_le_div_of_nonneg_right _ (by positivity)) he
  apply Finset.sum_le_sum
  intro g hg
  apply Finset.sum_le_sum
  intro χ hχ
  split_ifs
  · rfl
  · exact character_energy_antitone _ χ hm

/-- Replacement remains valid after arbitrary anchor-dependent selection. -/
theorem conditioned_replacement_more_rows (a b d m : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hdb : 64*d ≤ b) (hm : b - d ≤ m)
    (A : InjectiveSample K (Fin (b*a) → K) d → Finset (selfAdjoint (Matrix (Fin b) (Fin b) K)))
    (S : Finset (InjectiveSample K (Fin (b*a) → K) d)) :
    (∑g∈S,((Finset.univ.filter (fun x : Fin m → constraintSpace g.val =>
      (∑j,repeatedGram (x j).val)∈A g)).card : ℝ) /
      Fintype.card (Fin m → constraintSpace g.val)) /
      Fintype.card (InjectiveSample K (Fin (b*a) → K) d)  ≤
    (∑g,((A g).card : ℝ)/Fintype.card (selfAdjoint (Matrix (Fin b) (Fin b) K))) /
      Fintype.card (InjectiveSample K (Fin (b*a) → K) d) +
      Real.sqrt ((64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹)/4) := by
  have hdim : Module.finrank K (Fin d → K) ≤ Module.finrank K (Fin (b*a) → K) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    nlinarith
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hdim
  letI : Nonempty (InjectiveSample K (Fin (b*a) → K) d) := ⟨⟨g,hg⟩⟩
  have hh := restricted_sum_replacement_le_sqrt
    (Ω := InjectiveSample K (Fin (b*a) → K) d)
    (G := selfAdjoint (Matrix (Fin b) (Fin b) K))
    (V := fun g => constraintSpace g.val)
    (fun g x => repeatedGram (x : constraintSpace g.val).val) m A S
    (64*(b : ℝ)*(d+1 : ℕ)*((Fintype.card K : ℝ)^(b/4))⁻¹) (by positivity)
    (conditioned_energy_more_rows hcard hstar a b d m ha hb hdb hm)
  convert! hh using 1 <;> congr! (postTransparency := .reducible)

end Mathproof.Problem18HermitianConditionedGram20260930
end

-- Module 479/1686: Mathproof.Meta.Problem18RootConditionedAssembly20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedAssembly20261001
open scoped BigOperators Matrix
open Classical Problem18InvariantIntersectionAverage20260930 Problem18RandomConstraintMoment20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype

noncomputable def probability {X : Type*} [Fintype X] (P : X → Prop) : ℝ :=
  (Nat.card {x : X // P x} : ℝ)/Fintype.card X

theorem probability_filter {X : Type*} [Fintype X] (P : X → Prop) :
    probability P=((Finset.univ.filter P).card : ℝ)/Fintype.card X := by
  simp [probability,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Selection and the bad event may depend on the entire exposed anchor. -/
noncomputable def selected {Ω : Type*} [Fintype Ω] {X : Ω → Type*} [∀g,Fintype (X g)]
    (S : Finset Ω) (P : ∀g,X g → Prop) : ℝ :=
  (∑g∈S,probability (P g))/Fintype.card Ω

noncomputable def reference {Ω G : Type*} [Fintype Ω] [Fintype G] (P : Ω → G → Prop) : ℝ :=
  (∑g,probability (P g))/Fintype.card Ω

section Ordinary
variable {K : Type*} [Field K] [Fintype K]

def rawRowsEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (E : Submodule K V) (m : Nat) (P : (Fin m → V) → Prop) :
    {N : Fin m → V // (∀j,N j∈E) ∧ P N}≃
      {N : Fin m → E // P (fun j=>(N j).val)} where
  toFun N:=⟨fun j=>⟨N.val j,N.property.1 j⟩,N.property.2⟩
  invFun N:=⟨fun j=>(N.val j).val,fun j=>(N.val j).property,N.property⟩
  left_inv N:=rfl
  right_inv N:=by apply Subtype.ext; funext j; rfl

/-- Exact raw probability; rank is discharged by the actual injective anchor. -/
theorem raw_probability_factor {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] {d m : Nat}
    (g : InjectiveSample K (Module.Dual K V) d) (P : (Fin m → V) → Prop) :
    probability (fun N : Fin m → V => (∀j,N j∈constraintKernel g.val) ∧ P N)=
      ((Fintype.card K : ℝ)^(d*m))⁻¹ *
        probability (fun N : Fin m → constraintKernel g.val=>P (fun j=>(N j).val)) := by
  unfold probability
  rw [Nat.card_congr (rawRowsEquiv (constraintKernel g.val) m P)]
  have hc : (Fintype.card (Fin m → V) : ℝ)=
      Fintype.card (Fin m → constraintKernel g.val)*(Fintype.card K : ℝ)^(d*m) := by
    exact_mod_cast (Problem18ConstraintEventFactor20261001.constraint_rows_card_mul g.val g.property m).symm
  rw [hc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- This identity retains every selection and event dependence on the anchor. -/
theorem selected_raw_factor {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] {d m : Nat}
    (S : Finset (InjectiveSample K (Module.Dual K V) d))
    (P : InjectiveSample K (Module.Dual K V) d → (Fin m → V) → Prop) :
    selected S (fun g N=>(∀j,N j∈constraintKernel g.val) ∧ P g N)=
      ((Fintype.card K : ℝ)^(d*m))⁻¹ *
        selected S (fun g (N : Fin m → constraintKernel g.val)=>P g (fun j=>(N j).val)) := by
  unfold selected
  simp_rw [raw_probability_factor]
  simp only [←Finset.mul_sum]
  ring

/-- Odd characteristic, arbitrary nonsingular diagonal complement metric. -/
theorem odd_conditioned [StarRing K] [TrivialStar K]
    (h2 : (2:K)≠0) (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (w : Fin m → K) (hw : ∀j,w j≠0)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      selfAdjoint (Matrix (Fin b) (Fin b) K) → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → constraintKernel g.val)=>
      P g (Problem18WeightedOrdinaryGram20261001.weightedGram _ w N))  ≤
      reference P+Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*((Fintype.card K:ℝ)^(b/4))⁻¹)/4) := by
  have hh:=Problem18WeightedOrdinaryGram20261001.weighted_conditioned_replacement h2 a b d m
    ha hb hd hm w hw (fun g=>Finset.univ.filter (P g)) S
  simpa only [selected,reference,probability_filter,Finset.mem_filter,Finset.mem_univ,true_and] using hh

/-- Characteristic two, nonalternating complement; arbitrary anchor-dependent event. -/
theorem charTwo_conditioned [CharP K 2]
    (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Problem18CharTwoGram20260930.SymMat b K → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → constraintKernel g.val)=>
      P g (∑j,Problem18ConditionedCharacterAssembly20260930.repeatedGram (constraintKernel g.val) (N j)))  ≤
      reference P+Real.sqrt (Problem18ConditionedCharacterAssembly20260930.energyBound K a b d/4) := by
  have hh:=Problem18ConditionedGramMoreRows20260930.conditioned_replacement_more_rows a b d m
    ha hb hd hm (fun g=>Finset.univ.filter (P g)) S
  simpa only [selected,reference,probability_filter,Finset.mem_filter,Finset.mem_univ,true_and] using hh

/-- Alternating complement: the event may include addition of ANY self-adjoint shift.
No alternation hypothesis is placed on that shift or on the resulting matrix. -/
theorem alternating_conditioned [CharP K 2]
    (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ 2*m)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      (Problem18CharTwoGram20260930.StrictPair b → K) → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → constraintKernel g.val × constraintKernel g.val)=>
      P g (∑j,Problem18ConditionedAlternatingGram20261001.repeatedPair (constraintKernel g.val) (N j)))  ≤
      reference P+Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*((Fintype.card K:ℝ)^(b/4))⁻¹)/4) := by
  have hh:=Problem18ConditionedAlternatingGram20261001.alternating_conditioned_replacement a b d m
    ha hb hd hm (fun g=>Finset.univ.filter (P g)) S
  simpa only [selected,reference,probability_filter,Finset.mem_filter,Finset.mem_univ,true_and] using hh
end Ordinary

/-- Actual Hermitian kernel and Gram law, uniformly in all anchor-dependent selections. -/
theorem hermitian_conditioned {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (P : InjectiveSample K (Fin (b*a) → K) d → selfAdjoint (Matrix (Fin b) (Fin b) K) → Prop)
    (S : Finset (InjectiveSample K (Fin (b*a) → K) d)) :
    selected S (fun g (N : Fin m → Problem18AveragedHermitianConstraint20260930.constraintSpace g.val)=>
      P g (∑j,Problem18HermitianRepeatedCoordinates20260930.repeatedGram (a:=a) (b:=b) (N j).val))  ≤
      reference P+Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*((Fintype.card K:ℝ)^(b/4))⁻¹)/4) := by
  have hh:=Problem18HermitianConditionedGram20260930.conditioned_replacement_more_rows hcard hstar
    a b d m ha hb hd hm (fun g=>Finset.univ.filter (P g)) S
  simpa only [selected,reference,probability_filter,Finset.mem_filter,Finset.mem_univ,true_and] using hh

end Mathproof.Problem18RootConditionedAssembly20261001
end

-- Module 480/1686: Mathproof.Meta.Problem18ConditionedGramDecay20260930
section
namespace Mathproof.Problem18ConditionedGramDecay20260930
open Mathproof.Problem18ConditionedCharacterAssembly20260930

/-- Exact finite polynomial absorption selected by Jev round21. -/
theorem linear_le_eight_pow_div (b : ℕ) : b+1 ≤ 8*2^(b/8) := by
  have hb : b+1 ≤ 8*(b/8+1) := by omega
  exact hb.trans (Nat.mul_le_mul_left 8 (Nat.lt_two_pow_self (n := b/8)))

private theorem pow_ratio_le {q : ℝ} (hq : 2 ≤ q) (u v : ℕ) (t : ℝ)
    (ht : (u : ℝ)-v ≤ -t) : q^u*(q^v)⁻¹ ≤ q^(-t) := by
  have hq0 : 0 < q := by linarith
  rw [← div_eq_mul_inv,← Real.rpow_natCast q u,← Real.rpow_natCast q v,
    ← Real.rpow_sub hq0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) ht

/-- The actual characteristic-two energy has a universal explicit exponential rate. -/
theorem explicit_energy_decay (q : ℝ) (hq : 2 ≤ q) (a b d : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) :
    64*(b-1 : ℕ)*(d+1 : ℕ)*(q^(2*b/5))⁻¹ + 4*q^(b+d)/q^(a*b) ≤
      516*(b : ℝ)*q^(-((b : ℝ)/8)) := by
  have hq0 : 0 < q := by linarith
  have hbsub : ((b-1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  have hdb : d ≤ b := by omega
  have hpoly : ((d+1 : ℕ) : ℝ) ≤ 8*q^(b/8) := by
    calc
      _ ≤ ((b+1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hdb 1
      _ ≤ 8*(2:ℝ)^(b/8) := by exact_mod_cast linear_le_eight_pow_div b
      _ ≤ _ := by gcongr
  have hexp : 8*(b/8)+b ≤ 8*(2*b/5) := by omega
  have hexpR : ((b/8 : ℕ) : ℝ) - ((2*b/5 : ℕ) : ℝ) ≤ -((b : ℝ)/8) := by
    have h : 8*((b/8 : ℕ):ℝ)+(b : ℝ) ≤ 8*((2*b/5 : ℕ):ℝ) := by exact_mod_cast hexp
    linarith
  have hr := pow_ratio_le hq (b/8) (2*b/5) ((b:ℝ)/8) hexpR
  have hfirst : 64*(b-1 : ℕ)*(d+1 : ℕ)*(q^(2*b/5))⁻¹ ≤
      512*(b:ℝ)*q^(-((b:ℝ)/8)) := by
    calc
      _ ≤ 64*(b:ℝ)*(8*q^(b/8))*(q^(2*b/5))⁻¹ := by gcongr
      _ = 512*(b:ℝ)*(q^(b/8)*(q^(2*b/5))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  have hab : 2*b ≤ a*b := Nat.mul_le_mul_right b ha
  have ht : ((b+d : ℕ):ℝ)-(a*b : ℕ) ≤ -((b:ℝ)/8) := by
    have h1 : 2*(b:ℝ) ≤ (a*b : ℕ) := by exact_mod_cast hab
    have h2 : 64*(d:ℝ) ≤ b := by exact_mod_cast hd
    push_cast at h1 ⊢
    nlinarith
  have hr2 := pow_ratio_le hq (b+d) (a*b) ((b:ℝ)/8) ht
  have hsecond : 4*q^(b+d)/q^(a*b) ≤ 4*q^(-((b:ℝ)/8)) := by
    simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left hr2 (by norm_num : (0:ℝ) ≤ 4)
  have hbb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hlast : 4*q^(-((b:ℝ)/8)) ≤ 4*(b:ℝ)*q^(-((b:ℝ)/8)) := by
    gcongr
    nlinarith
  nlinarith

/-- Explicit averaged total-variation error at the rate used by the root. -/
theorem sqrt_energy_decay (q : ℝ) (hq : 2 ≤ q) (a b d : ℕ)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) :
    Real.sqrt ((64*(b-1 : ℕ)*(d+1 : ℕ)*(q^(2*b/5))⁻¹ +
      4*q^(b+d)/q^(a*b))/4) ≤ 12*Real.sqrt (b:ℝ)*q^(-((b:ℝ)/16)) := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have he := explicit_energy_decay q hq a b d ha hb hd
  have hp : (q^(-((b:ℝ)/16)))^2 = q^(-((b:ℝ)/8)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ q)]
    congr 1
    norm_num
    ring
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),hp]
  have hz : 0 ≤ (b:ℝ)*q^(-((b:ℝ)/8)) := by positivity
  nlinarith

/-- Concrete field-cardinality specialization for the certified actual Gram energy. -/
theorem energyBound_decay (K : Type*) [Field K] [Fintype K]
    (a b d : ℕ) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) :
    Real.sqrt (energyBound K a b d/4) ≤
      12*Real.sqrt (b:ℝ)*(Fintype.card K : ℝ)^(-((b:ℝ)/16)) := by
  exact sqrt_energy_decay (Fintype.card K : ℝ)
    (by exact_mod_cast Fintype.one_lt_card (α := K)) a b d ha hb hd

end Mathproof.Problem18ConditionedGramDecay20260930
end

-- Module 481/1686: Mathproof.Meta.Problem18RootConditionedOrdinary20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedOrdinary20261001
open scoped BigOperators Matrix
open Classical Problem18InvariantIntersectionAverage20260930 Problem18RandomConstraintMoment20260930
open Problem18RootConditionedAssembly20261001
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K]

noncomputable def rawWeightedGram [StarRing K] [TrivialStar K] {a b m : Nat}
    (w : Fin m → K) (N : Fin m → Fin a → Fin b → K) :
    selfAdjoint (Matrix (Fin b) (Fin b) K) :=
  Problem18WeightedOrdinaryGram20261001.weightedGram ⊤ w (fun j=>⟨N j,Submodule.mem_top⟩)

/-- Joint raw constraint-and-bad probability for the actual weighted complement.
Selection and the entire event may depend on the sampled anchor. -/
theorem raw_odd_replacement [StarRing K] [TrivialStar K]
    (h2 : (2:K) ≠ 0) (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (w : Fin m → K) (hw : ∀j,w j ≠ 0)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      selfAdjoint (Matrix (Fin b) (Fin b) K) → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → Fin a → Fin b → K)=>
      (∀j,N j∈constraintKernel g.val) ∧ P g (rawWeightedGram w N)) ≤
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        (reference P+Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*((Fintype.card K:ℝ)^(b/4))⁻¹)/4)) := by
  rw [selected_raw_factor]
  exact mul_le_mul_of_nonneg_left (odd_conditioned h2 a b d m ha hb hd hm w hw P S) (by positivity)

noncomputable def rawSymmetricGram [CharP K 2] {a b m : Nat}
    (N : Fin m → Fin a → Fin b → K) : Problem18CharTwoGram20260930.SymMat b K :=
  ∑j,Problem18ConditionedCharacterAssembly20260930.repeatedGram ⊤ ⟨N j,Submodule.mem_top⟩

/-- The nonalternating characteristic-two branch in the same actual raw sample,
with an explicit field-uniform exponentially decaying replacement error. -/
theorem raw_charTwo_replacement [CharP K 2]
    (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Problem18CharTwoGram20260930.SymMat b K → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → Fin a → Fin b → K)=>
      (∀j,N j∈constraintKernel g.val) ∧ P g (rawSymmetricGram N)) ≤
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        (reference P+12*Real.sqrt (b:ℝ)*(Fintype.card K:ℝ)^(-((b:ℝ)/16))) := by
  rw [selected_raw_factor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (charTwo_conditioned a b d m ha hb hd hm P S).trans
    (add_le_add (le_refl (reference P)) (Problem18ConditionedGramDecay20260930.energyBound_decay K a b d ha hb hd))

end Mathproof.Problem18RootConditionedOrdinary20261001
end

-- Module 482/1686: Mathproof.Meta.Problem18RootOrdinaryGramCoordinates20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootOrdinaryGramCoordinates20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedOrdinary20261001
variable {K : Type*} [Field K] [Fintype K]

/-- The weighted Fourier sampler is exactly the tensor's right Gram. -/
theorem rawWeightedGram_value [StarRing K] [TrivialStar K] {a b m : Nat}
    (w : Fin m → K) (N : Fin m → Fin a → Fin b → K) :
    (rawWeightedGram w N).val=
      Problem18RootTensorGramCoordinates20261001.tensorGram (Matrix.diagonal w) N := by
  ext i j
  rw [Problem18RootTensorGramCoordinates20261001.tensorGram_bilinear]
  simp only [rawWeightedGram,Problem18WeightedOrdinaryGram20261001.weightedGram,
    Problem18OddConditionedGram20260930.repeatedGram,AddSubmonoidClass.coe_finsetSum,
    selfAdjoint.val_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Problem18FourierCore20260930.rankOneHermitian,star_trivial,
    Matrix.mul_apply,Matrix.diagonal_apply,Matrix.transpose_apply,
    Problem18RootConditionedMetric20261001.rowBlock]
  simp only [mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.mul_sum,Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- The ordinary characteristic-two sampler is the identical actual right Gram. -/
theorem rawSymmetricGram_value [StarRing K] [TrivialStar K] [CharP K 2] {a b m : Nat}
    (N : Fin m → Fin a → Fin b → K) :
    (rawSymmetricGram N).val=Problem18RootTensorGramCoordinates20261001.tensorGram 1 N := by
  ext i j
  rw [Problem18RootTensorGramCoordinates20261001.tensorGram_one_apply]
  simp [rawSymmetricGram,Problem18ConditionedCharacterAssembly20260930.repeatedGram,
    Problem18CharTwoGram20260930.rankOneSymm,Matrix.sum_apply,Matrix.vecMulVec_apply]

end Mathproof.Problem18RootOrdinaryGramCoordinates20261001
end

-- Module 483/1686: Mathproof.Meta.Problem18RootHyperbolicRows20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootHyperbolicRows20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedMetric20261001 Problem18RootTensorGramCoordinates20261001
open Problem18HyperbolicGramCoordinates20260930
variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] {a b m : Nat}

def packRows {V : Type*} (N : Fin m → V×V) : Fin (m+m) → V :=
  fun r=>Sum.elim (fun j=>(N j).1) (fun j=>(N j).2) (finSumFinEquiv.symm r)

def packRowsEquiv (V : Type*) (m : Nat) : (Fin m → V×V)≃(Fin (m+m) → V) where
  toFun:=packRows
  invFun N j:=(N (finSumFinEquiv (Sum.inl j)),N (finSumFinEquiv (Sum.inr j)))
  left_inv N:=by funext j; apply Prod.ext <;> simp only [packRows,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  right_inv N:=by
    funext r
    obtain ⟨r,rfl⟩:=finSumFinEquiv.surjective r
    cases r <;> simp only [packRows,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem packRows_mem_iff {V : Type*} [AddCommGroup V] [Module K V]
    (E : Submodule K V) (N : Fin m → V×V) :
    (∀r,packRows N r∈E) ↔ ∀j,(N j).1∈E ∧ (N j).2∈E := by
  constructor
  · intro h j
    exact ⟨by simpa only [packRows,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using h (finSumFinEquiv (Sum.inl j)),
      by simpa only [packRows,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using h (finSumFinEquiv (Sum.inr j))⟩
  · intro h r
    obtain ⟨r,rfl⟩:=finSumFinEquiv.surjective r
    cases r with
    | inl j=>simpa only [packRows,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using (h j).1
    | inr j=>simpa only [packRows,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using (h j).2

theorem rowBlock_pack (N : Fin m → (Fin a → Fin b → K)×(Fin a → Fin b → K)) (i : Fin a) :
    (rowBlock (packRows N) i)ᵀ=packed (fun j=>((N j).1 i,(N j).2 i)) := by
  ext j r
  obtain ⟨r,rfl⟩:=finSumFinEquiv.surjective r
  cases r <;> simp only [rowBlock,packRows,packed,Matrix.submatrix_apply,Matrix.transpose_apply,Equiv.symm_apply_apply,Matrix.fromCols,Sum.elim_inl,Sum.elim_inr] <;> rfl

/-- Every actual alternating-complement Gram is the paired sampler after the
explicit row bijection; the same bijection preserves the anchor constraint. -/
theorem tensorGram_pack (N : Fin m → (Fin a → Fin b → K)×(Fin a → Fin b → K)) (eps : K) :
    tensorGram (hyperbolicMetric m eps) (packRows N)=
      ∑j,∑i,(Matrix.vecMulVec ((N j).1 i) ((N j).2 i)+
        eps • Matrix.vecMulVec ((N j).2 i) ((N j).1 i)) := by
  rw [tensorGram_bilinear]
  have hx (i : Fin a) : rowBlock (packRows N) i=
      (packed (fun j=>((N j).1 i,(N j).2 i)))ᵀ := by
    rw [←rowBlock_pack,Matrix.transpose_transpose]
  simp_rw [hx,Matrix.transpose_transpose,packed_gram]
  rw [Finset.sum_comm]

end Mathproof.Problem18RootHyperbolicRows20261001
end

-- Module 484/1686: Mathproof.Meta.Problem18RootComplementEvents20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootComplementEvents20261001
open scoped Matrix
open Classical Problem18RootTensorGramCoordinates20261001
open Problem18RootComplementNormalForms20261001 Problem18RootComplementModels20261001
open Problem18RootConditionedOrdinary20261001 Problem18RootOrdinaryGramCoordinates20261001
open Problem18HyperbolicGramCoordinates20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {a b m : Nat}

/-- One diagonal model is chosen from the actual complement before the anchor:
the resulting equality holds for every constraint subspace and every event. -/
theorem odd_complement_events [TrivialStar K]
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det ≠ 0) (h2 : (2:K) ≠ 0) :
    ∃w : Fin m → K,(∀j,w j ≠ 0) ∧
      ∀(E : Submodule K (Fin a → Fin b → K)) (P : Matrix (Fin b) (Fin b) K → Prop),
        Nat.card {N : Fin m → E // P (tensorGram J (fun j=>(N j).val))}=
          Nat.card {N : Fin m → E // P (rawWeightedGram w (fun j=>(N j).val)).val} := by
  obtain ⟨w,R,hw,hR⟩:=odd_normal_form J hJ hn h2
  refine ⟨w,hw,fun E P=>?_⟩
  have hT : Jᵀ=J:=hJ
  have hR' : R.valᴴ*Jᵀ*R.val=(Matrix.diagonal w)ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hT,Matrix.diagonal_transpose] using hR
  simpa only [rawWeightedGram_value] using tensorGram_event_card E J (Matrix.diagonal w) R hR' P

/-- The nonalternating characteristic-two complement gives the actual ordinary
sampler, with its event allowed to depend arbitrarily on exposed anchor data. -/
theorem charTwo_complement_events [TrivialStar K] [CharP K 2]
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det ≠ 0)
    (ha : ¬J.toBilin'.IsAlt) (hm : 0 < m)
    (E : Submodule K (Fin a → Fin b → K)) (P : Matrix (Fin b) (Fin b) K → Prop) :
    Nat.card {N : Fin m → E // P (tensorGram J (fun j=>(N j).val))}=
      Nat.card {N : Fin m → E // P (rawSymmetricGram (fun j=>(N j).val)).val} := by
  obtain ⟨R,hR⟩:=charTwo_nonalternating_normal_form J hJ hn ha hm
  have hT : Jᵀ=J:=hJ
  have hR' : R.valᴴ*Jᵀ*R.val=(1 : Matrix (Fin m) (Fin m) K)ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hT,Matrix.transpose_one] using hR
  simpa only [rawSymmetricGram_value] using tensorGram_event_card E J 1 R hR' P

/-- The alternating-complement coordinate law; combined with the explicit
packRows bijection, it is the actual paired sampler under the same constraints. -/
theorem alternating_complement_events [TrivialStar K] [CharP K 2]
    (J : Matrix (Fin (m+m)) (Fin (m+m)) K) (hJ : J.IsSymm) (hn : J.det ≠ 0)
    (ha : J.toBilin'.IsAlt)
    (E : Submodule K (Fin a → Fin b → K)) (P : Matrix (Fin b) (Fin b) K → Prop) :
    Nat.card {N : Fin (m+m) → E // P (tensorGram J (fun j=>(N j).val))}=
      Nat.card {N : Fin (m+m) → E // P (tensorGram (hyperbolicMetric m (-1:K)) (fun j=>(N j).val))} := by
  obtain ⟨R,hR⟩:=alternating_normal_form J hn ha
  have hT : Jᵀ=J:=hJ
  have hH : (hyperbolicMetric m (-1:K))ᵀ=hyperbolicMetric m (-1:K) := by
    rw [←hR]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hT,Matrix.mul_assoc]
  exact tensorGram_event_card E J _ R
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hT,hH] using hR) P

end Mathproof.Problem18RootComplementEvents20261001
end

-- Module 485/1686: Mathproof.Meta.Problem18RootConditionedUniformError20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedUniformError20261001

/-- A common explicit replacement error for all four actual Gram cases. -/
noncomputable def errorBound (q : ℝ) (b : Nat) : ℝ :=
  12*Real.sqrt (b:ℝ)*q^(-((b:ℝ)/32))

theorem ordinary_error_le (q : ℝ) (hq : 2 ≤ q) (b d : Nat)
    (hb : 8 ≤ b) (hd : 64*d ≤ b) :
    Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*(q^(b/4))⁻¹)/4) ≤ errorBound q b := by
  have hq0 : 0 < q := by linarith
  have hp : ((d+1:Nat):ℝ) ≤ 8*q^(b/8) := by
    calc
      _ ≤ ((b+1:Nat):ℝ) := by exact_mod_cast (show d+1 ≤ b+1 by omega)
      _ ≤ 8*(2:ℝ)^(b/8) := by exact_mod_cast Problem18ConditionedGramDecay20260930.linear_le_eight_pow_div b
      _ ≤ _ := by gcongr
  have hn : 16*(b/8)+b ≤ 16*(b/4) := by omega
  have he : ((b/8:Nat):ℝ)-((b/4:Nat):ℝ) ≤ -((b:ℝ)/16) := by
    have hh : 16*((b/8:Nat):ℝ)+(b:ℝ) ≤ 16*((b/4:Nat):ℝ) := by exact_mod_cast hn
    linarith
  have hr : q^(b/8)*(q^(b/4))⁻¹ ≤ q^(-((b:ℝ)/16)) := by
    rw [←div_eq_mul_inv,←Real.rpow_natCast q (b/8),←Real.rpow_natCast q (b/4),←Real.rpow_sub hq0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) he
  have hsq : (q^(-((b:ℝ)/32)))^2=q^(-((b:ℝ)/16)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (le_of_lt hq0)]
    congr 1
    norm_num
    ring
  apply (Real.sqrt_le_left (by unfold errorBound; positivity)).mpr
  unfold errorBound
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),hsq]
  have h1:=mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (16*(b:ℝ))*(q^(b/4))⁻¹)
  have h2:=mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 128*(b:ℝ))
  have hz : 0 ≤ (b:ℝ)*q^(-((b:ℝ)/16)) := by positivity
  nlinarith

end Mathproof.Problem18RootConditionedUniformError20261001
end

-- Module 486/1686: Mathproof.Meta.Problem18RootConditionedComplementBounds20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedComplementBounds20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedAssembly20261001 Problem18RootComplementEvents20261001
open Problem18RootConditionedOrdinary20261001 Problem18RootTensorGramCoordinates20261001
open Problem18RootConditionedUniformError20261001
open Problem18InvariantIntersectionAverage20260930 Problem18RandomConstraintMoment20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {a b d m : Nat}

theorem probability_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) : probability (fun x=>P (e x))=probability P := by
  unfold probability
  rw [Nat.card_congr (e.subtypeEquivOfSubtype (p:=P)),Fintype.card_congr e]

/-- Transport the raw joint event, including every exposed-anchor selection. -/
theorem selected_raw_event_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V]
    (S : Finset (InjectiveSample K (Module.Dual K V) d))
    (P Q : InjectiveSample K (Module.Dual K V) d → (Fin m → V) → Prop)
    (h : ∀g,Nat.card {N : Fin m → constraintKernel g.val // P g (fun j=>(N j).val)}=
      Nat.card {N : Fin m → constraintKernel g.val // Q g (fun j=>(N j).val)}) :
    selected S (fun g (N : Fin m → V)=>(∀j,N j∈constraintKernel g.val) ∧ P g N)=
      selected S (fun g (N : Fin m → V)=>(∀j,N j∈constraintKernel g.val) ∧ Q g N) := by
  unfold selected
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  unfold probability
  rw [Nat.card_congr (rawRowsEquiv (constraintKernel g.val) m (P g)),
    Nat.card_congr (rawRowsEquiv (constraintKernel g.val) m (Q g)),h g]

/-- Complete odd-characteristic complement estimate for the literal tensor Gram.
The metric is fixed before anchors; selection and bad event are arbitrary. -/
theorem odd_complement_bound [TrivialStar K]
    (h2 : (2:K) ≠ 0) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det ≠ 0)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Matrix (Fin b) (Fin b) K → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → Fin a → Fin b → K)=>
      (∀j,N j∈constraintKernel g.val) ∧ P g (tensorGram J N)) ≤
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        (reference (fun g (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P g H.val)+
          errorBound (Fintype.card K:ℝ) b) := by
  obtain ⟨w,hw,he⟩:=odd_complement_events (a:=a) (b:=b) J hJ hn h2
  rw [selected_raw_event_eq S (fun g N=>P g (tensorGram J N))
    (fun g N=>P g (rawWeightedGram w N).val) (fun g=>he (constraintKernel g.val) (P g))]
  apply (raw_odd_replacement h2 a b d m ha hb hd hm w hw (fun g H=>P g H.val) S).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (le_refl _) (ordinary_error_le _ (by exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α:=K))) b d hb hd)

/-- Complete characteristic-two nonalternating complement estimate, including
anchor-dependent affine shifts through the arbitrary predicate P. -/
theorem charTwo_complement_bound [TrivialStar K] [CharP K 2]
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det ≠ 0)
    (halt : ¬J.toBilin'.IsAlt)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Matrix (Fin b) (Fin b) K → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → Fin a → Fin b → K)=>
      (∀j,N j∈constraintKernel g.val) ∧ P g (tensorGram J N)) ≤
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        (reference (fun g (H : Problem18CharTwoGram20260930.SymMat b K)=>P g H.val)+
          errorBound (Fintype.card K:ℝ) b) := by
  have hm0 : 0 < m := by omega
  rw [selected_raw_event_eq S (fun g N=>P g (tensorGram J N))
    (fun g N=>P g (rawSymmetricGram N).val) (fun g=>
    charTwo_complement_events J hJ hn halt hm0 (constraintKernel g.val) (P g))]
  apply (raw_charTwo_replacement a b d m ha hb hd hm (fun g H=>P g H.val) S).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α:=K))
  · have hb0 : (0:ℝ) ≤ b := by positivity
    linarith

end Mathproof.Problem18RootConditionedComplementBounds20261001
end

-- Module 487/1686: Mathproof.Meta.Problem18AnchorCoordinateEvent20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorCoordinateEvent20261001
noncomputable section
open Classical Matrix
open scoped Matrix BigOperators
open Mathproof.Problem18AnchorContractionCoordinates20261001
open Mathproof.Problem18AnchorInvariantCoordinates20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedComplementBounds20261001 (probability_equiv)
open Mathproof.Problem18RootTensorGramCoordinates20261001
open Mathproof.Problem18PolynomialCovariantSpan20261001
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {a b c d l : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- A fixed invertible coordinate change is a bijection of the entire raw tensor
sample. No spectral or rank selection enters its definition. -/
def tensorEquiv (E : Matrix (Fin c) (Fin d⊕Fin l) K)
    (U : Matrix (Fin d⊕Fin l) (Fin c) K) (hUE : U*E=1) (hEU : E*U=1) :
    Matrix (Fin c) (Fin a×Fin b) K ≃
      Matrix (Fin d) (Fin a×Fin b) K × Matrix (Fin l) (Fin a×Fin b) K where
  toFun A := ((U*A).toRows₁,(U*A).toRows₂)
  invFun z := E*fromRows z.1 z.2
  left_inv A := by
    change E*fromRows (U*A).toRows₁ (U*A).toRows₂=A
    rw [Matrix.fromRows_toRows,←Matrix.mul_assoc,hEU,Matrix.one_mul]
  right_inv z := by
    simp only [←Matrix.mul_assoc,hUE,Matrix.one_mul,Matrix.toRows₁_fromRows,Matrix.toRows₂_fromRows]

/-- All clauses are literal algebraic properties of the sampled tensor in the
fixed coordinates. The projector is an actual polynomial in its Gram operator. -/
def primaryCoordinates (E : Matrix (Fin c) (Fin d⊕Fin l) K)
    (U : Matrix (Fin d⊕Fin l) (Fin c) K) (A : Matrix (Fin c) (Fin a×Fin b) K) : Prop :=
  IsUnit ((U*(A*Aᴴ)*E).toBlocks₁₁) ∧
  (U*(A*Aᴴ)*E).toBlocks₂₁=0 ∧
  ∃p : Polynomial K, Polynomial.aeval (A*Aᴴ) p=
    E*(fromBlocks 1 0 0 0 : Matrix (Fin d⊕Fin l) (Fin d⊕Fin l) K)*U

def firstBad (A : Matrix (Fin c) (Fin a×Fin b) K) : Prop :=
  Algebra.adjoin K (Set.range (fun t : Fin c=>rightMoment A t.val))≠⊤

/-- An actual invariant nonsingular primary block and its actual polynomial
projector turn first-family failure into failure of the two raw Gram matrices. -/
theorem bad_implies_raw (hc : 0<c)
    (E : Matrix (Fin c) (Fin d⊕Fin l) K)
    (U : Matrix (Fin d⊕Fin l) (Fin c) K) (hUE : U*E=1)
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin l) (Fin l) K)
    (hE : Eᴴ*E=fromBlocks B 0 0 C) (hB : IsUnit B)
    (M : Matrix (Fin d) (Fin a×Fin b) K) (N : Matrix (Fin l) (Fin a×Fin b) K)
    (hp : primaryCoordinates E U (E*fromRows M N))
    (hbad : firstBad (E*fromRows M N)) :
    Function.Injective (fun x : Fin d→K=>x ᵥ* M) ∧ N*Mᴴ=0 ∧
      Algebra.adjoin K ({tensorGram Bᵀ (fun r i j=>M r (i,j)),
        tensorGram Cᵀ (fun r i j=>N r (i,j))}:Set (Matrix (Fin b) (Fin b) K))≠⊤ := by
  rcases hp with ⟨hr,hi,p,hp⟩
  refine ⟨primary_block_nonsingular_rows E U hUE B C hE M N hr,
    invariant_forces_cross_zero E U hUE B C hE M N hB hi,?_⟩
  intro hgen
  exact hbad (adapted_pair_generation_suffices hc E U hUE B C hE M N p hp hgen)

theorem probability_mono {X : Type*} [Fintype X] (P Q : X→Prop)
    (h : ∀x,P x→Q x) : probability P≤probability Q := by
  rw [probability_filter,probability_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : Finset.univ.filter P⊆Finset.univ.filter Q := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,h x (Finset.mem_filter.mp hx).2⟩
  exact_mod_cast Finset.card_le_card hs

/-- The actual fixed-coordinate bad event is bounded by its unselected raw pair
failure probability, with no inverse rank fraction or conditional independence. -/
theorem probability_le_raw (hc : 0<c)
    (E : Matrix (Fin c) (Fin d⊕Fin l) K)
    (U : Matrix (Fin d⊕Fin l) (Fin c) K) (hUE : U*E=1) (hEU : E*U=1)
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin l) (Fin l) K)
    (hE : Eᴴ*E=fromBlocks B 0 0 C) (hB : IsUnit B) :
    probability (fun A : Matrix (Fin c) (Fin a×Fin b) K=>primaryCoordinates E U A ∧ firstBad A)≤
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K × Matrix (Fin l) (Fin a×Fin b) K=>
      Function.Injective (fun x : Fin d→K=>x ᵥ* z.1) ∧ z.2*z.1ᴴ=0 ∧
      Algebra.adjoin K ({tensorGram Bᵀ (fun r i j=>z.1 r (i,j)),
        tensorGram Cᵀ (fun r i j=>z.2 r (i,j))}:Set (Matrix (Fin b) (Fin b) K))≠⊤) := by
  rw [←probability_equiv (tensorEquiv (a:=a) (b:=b) E U hUE hEU).symm]
  apply probability_mono
  intro z hz
  exact bad_implies_raw hc E U hUE B C hE hB z.1 z.2 hz.1 hz.2

end
end Mathproof.Problem18AnchorCoordinateEvent20261001
end

-- Module 488/1686: Mathproof.Meta.Problem18SelfAdjointBlockCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false

namespace Mathproof.Problem18SelfAdjointBlockCount20260930
noncomputable section
open Classical
open Mathproof.Problem18FormEmbeddingFiber20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (σ : K ≃+* K)
set_option backward.isDefEq.respectTransparency false

abbrev SelfAdjointOperators (B : Form σ V) :=
  {T : Module.End K V // ∀ x y,B (T x) y=B x (T y)}

abbrev PreservedFirst (B : Form σ V) (C : Form σ W) :=
  {T : SelfAdjointOperators σ (sumForm σ B C) // ∀ x,(T.val (x,0)).2=0}

noncomputable def firstOperator (B : Form σ V) (C : Form σ W)
    (T : PreservedFirst σ B C) : SelfAdjointOperators σ B :=
  ⟨(LinearMap.fst K V W).comp (T.val.val.comp (LinearMap.inl K V W)),by
    intro x y
    have h := T.val.property (x,0) (y,0)
    simpa [sumForm_apply] using h⟩

noncomputable def secondOperator (B : Form σ V) (C : Form σ W)
    (T : PreservedFirst σ B C) : SelfAdjointOperators σ C :=
  ⟨(LinearMap.snd K V W).comp (T.val.val.comp (LinearMap.inr K V W)),by
    intro x y
    have h := T.val.property (0,x) (0,y)
    simpa [sumForm_apply] using h⟩

/-- Self-adjointness forces the other off-diagonal block to vanish. -/
theorem preservedFirst_first_zero (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (T : PreservedFirst σ B C) (w : W) :
    (T.val.val (0,w)).1=0 := by
  apply hB
  intro x
  have h := T.val.property (0,w) (x,0)
  simpa [sumForm_apply,T.property x] using h

theorem block_formula (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (T : PreservedFirst σ B C) (x : V) (w : W) :
    T.val.val (x,w)=((firstOperator σ B C T).val x,(secondOperator σ B C T).val w) := by
  have hl : T.val.val (x,0)=((firstOperator σ B C T).val x,0) :=
    Prod.ext rfl (T.property x)
  have hr : T.val.val (0,w)=(0,(secondOperator σ B C T).val w) :=
    Prod.ext (preservedFirst_first_zero σ B C hB T w) rfl
  have h := T.val.val.map_add (x,0) (0,w)
  simpa only [Prod.mk_add_mk,add_zero,zero_add,hl,hr] using h

noncomputable def combineOperators (B : Form σ V) (C : Form σ W)
    (A : SelfAdjointOperators σ B) (D : SelfAdjointOperators σ C) : PreservedFirst σ B C :=
  ⟨⟨A.val.prodMap D.val,by
    intro x y
    change B (A.val x.1) y.1+C (D.val x.2) y.2=B x.1 (A.val y.1)+C x.2 (D.val y.2)
    rw [A.property,D.property]⟩,by intro x; exact map_zero D.val⟩

/-- Exact splitting with an arbitrary complement form, including alternating complements. -/
noncomputable def blockEquiv (B : Form σ V) (C : Form σ W) (hB : B.SeparatingLeft) :
    PreservedFirst σ B C ≃ (SelfAdjointOperators σ B × SelfAdjointOperators σ C) where
  toFun T := (firstOperator σ B C T,secondOperator σ B C T)
  invFun P := combineOperators σ B C P.1 P.2
  left_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x,w⟩
    exact (block_formula σ B C hB T x w).symm
  right_inv P := by
    apply Prod.ext
    · apply Subtype.ext; apply LinearMap.ext; intro x; rfl
    · apply Subtype.ext; apply LinearMap.ext; intro w; rfl

noncomputable def fixedFirstEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingLeft) (A : SelfAdjointOperators σ B) :
    {T : PreservedFirst σ B C // firstOperator σ B C T=A} ≃ SelfAdjointOperators σ C where
  toFun T := secondOperator σ B C T.val
  invFun D := ⟨combineOperators σ B C A D,by apply Subtype.ext; ext x; rfl⟩
  left_inv T := by
    apply Subtype.ext
    apply (blockEquiv σ B C hB).injective
    apply Prod.ext
    · exact T.property.symm
    · rfl
  right_inv D := by apply Subtype.ext; ext x; rfl

end
end Mathproof.Problem18SelfAdjointBlockCount20260930
end

-- Module 489/1686: Mathproof.Meta.Problem18AdditiveFiberCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AdditiveFiberCount20260930
variable {G H : Type*} [AddGroup G] [AddGroup H] [Finite G] [Finite H]

noncomputable def fiberEquivKer (f : G →+ H) (x : G) :
    {g : G // f g=f x} ≃ f.ker where
  toFun g := ⟨g.val-x,by simp [map_sub,g.property]⟩
  invFun g := ⟨g.val+x,by have hg : f g.val=0 := g.property; simp [map_add,hg]⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv g := by apply Subtype.ext; simp

theorem surjective_fiber_card_mul (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    Nat.card {g : G // f g=y} * Nat.card H=Nat.card G := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  have hc (z : H) : Nat.card {g : G // f g=z}=Nat.card f.ker := by
    obtain ⟨x,rfl⟩ := hf z
    exact Nat.card_congr (fiberEquivKer f x)
  have hs := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at hs
  simp_rw [hc] at hs
  rw [hc]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    Nat.card_eq_fintype_card,mul_comm] using hs

theorem surjective_preimage_card_mul (f : G →+ H) (hf : Function.Surjective f)
    (p : H → Prop) :
    Nat.card {g : G // p (f g)} * Nat.card H=Nat.card {y : H // p y}*Nat.card G := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  let e : (Σ y : {y : H // p y}, {g : G // f g=y.val}) ≃ {g : G // p (f g)} :=
    Equiv.sigmaSubtypeFiberEquivSubtype f (fun _ => Iff.rfl)
  have he := Nat.card_congr e
  rw [Nat.card_sigma] at he
  rw [← he,Finset.sum_mul]
  simp_rw [surjective_fiber_card_mul f hf]
  simp

end Mathproof.Problem18AdditiveFiberCount20260930
end

-- Module 490/1686: Mathproof.Meta.Problem18SelfAdjointCoordinateRestriction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SesquiOperatorForm20260930
variable {K : Type*} [Field K] [Fintype K] {n s : ℕ}
variable (τ : K ≃+* K)

def selfAdjointSpace (B : Form (V := Fin n → K) τ) :
    AddSubgroup (Module.End K (Fin n → K)) where
  carrier := {T | ∀x y,B (T x) y=B x (T y)}
  zero_mem' := by intro x y; simp
  add_mem' := by intro T U hT hU x y; simp only [LinearMap.add_apply,map_add]; rw [hT,hU]
  neg_mem' := by intro T hT x y; simp only [LinearMap.neg_apply,map_neg]; rw [hT]

local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective

noncomputable def pullback (C : Form (V := Fin s → K) τ)
    (L : (Fin n → K) →ₗ[K] (Fin s → K)) : Form (V := Fin n → K) τ where
  toFun x := (C (L x)).comp L
  map_add' x y := by ext z; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' a x := by
    ext z
    simp only [map_smul,map_smulₛₗ,LinearMap.comp_apply,LinearMap.smul_apply]

@[simp] theorem pullback_apply (C : Form (V := Fin s → K) τ)
    (L : (Fin n → K) →ₗ[K] (Fin s → K)) (x y : Fin n → K) :
    pullback τ C L x y=C (L x) (L y) := rfl

def coordinates (B : Form (V := Fin n → K) τ)
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (Z : Finset (Upper s)) :
    selfAdjointSpace τ B →+ (Z → K) where
  toFun T p := B (T.val (E (Pi.single p.val.val.1 1))) (E (Pi.single p.val.val.2 1))
  map_zero' := by funext p; simp
  map_add' T U := by
    funext p
    change B (T.val (E (Pi.single p.val.val.1 1)) + U.val (E (Pi.single p.val.val.1 1)))
      (E (Pi.single p.val.val.2 1)) = _
    exact LinearMap.congr_fun (map_add B _ _) _

theorem coordinates_surjective (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀x y,B y x=eps*τ (B x y))
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (Z : Finset (Upper s)) : Function.Surjective (coordinates τ B E Z) := by
  classical
  intro u
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hE)
  let c : Upper s → K := fun p => if h : p∈Z then u ⟨p,h⟩ else 0
  let C := upperForm τ eps c
  let D := pullback τ C L
  have hD : ∀x y,D y x=eps*τ (D x y) := fun x y =>
    upperForm_symm τ eps hτ heps c (L x) (L y)
  have he : eps≠0 := by intro hz; simp [hz] at heps
  let T : selfAdjointSpace τ B := ⟨formOperator τ B hB D,
    formOperator_selfAdjoint τ B hB eps he hsym D hD⟩
  refine ⟨T,?_⟩
  funext p
  change B (formOperator τ B hB D (E (Pi.single p.val.val.1 1)))
    (E (Pi.single p.val.val.2 1))=u p
  rw [formOperator_spec]
  change C (L (E (Pi.single p.val.val.1 1))) (L (E (Pi.single p.val.val.2 1)))=u p
  have hLE (x : Fin s → K) : L (E x)=x := LinearMap.congr_fun hL x
  rw [hLE,hLE]
  simp only [C,upperForm,Matrix.toLinearMapₛₗ₂'_single,upperMatrix,dif_pos p.val.property]
  simp [c,p.property]

/-- Independent off-diagonal constraints on any injective coordinate family
have their exact codimension in the actual uniform self-adjoint sample. -/
theorem zero_coordinates_card_mul (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀x y,B y x=eps*τ (B x y))
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (Z : Finset (Upper s)) :
    Nat.card {T : selfAdjointSpace τ B // ∀p∈Z,
      B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0}*
      Fintype.card K^Z.card=Nat.card (selfAdjointSpace τ B) := by
  have h := Mathproof.Problem18AdditiveFiberCount20260930.surjective_fiber_card_mul
    (coordinates τ B E Z) (coordinates_surjective τ eps hτ heps B hB hsym E hE Z) 0
  have hc : Nat.card {T : selfAdjointSpace τ B // coordinates τ B E Z T=0}=
      Nat.card {T : selfAdjointSpace τ B // ∀p∈Z,
        B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun T => by
      constructor
      · intro h p hp; exact congrFun h ⟨p,hp⟩
      · intro h; funext p; exact h p.val p.property)
  rw [hc] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe] using h

end Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
end

-- Module 491/1686: Mathproof.Meta.Problem18PairedCentralizerCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18PairedCentralizerCard20260930
open Classical
open Mathproof.Problem18PrimaryIntertwinerBoundary20260930
open Mathproof.Problem18HermitianPairedBoundary20260930
variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [FiniteDimensional K E] [FiniteDimensional K L]
  [Algebra.IsSeparable K E] [Algebra.IsSeparable K L]

end Mathproof.Problem18PairedCentralizerCard20260930
end

-- Module 492/1686: Mathproof.Meta.Problem18PrimaryUnitaryWeights20260930
section
namespace Mathproof.Problem18PrimaryUnitaryWeights20260930
noncomputable section
open Classical
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18NormVectorCard20260930


variable {E : Type*} [Field E] [Fintype E]

/-- The fixed primary size follows from the actual extension cardinality. -/
theorem fixedField_card_of_even_power (φ : E ≃+* E)
    (hinv : Function.Involutive φ) (hne : φ ≠ 1) (q d : ℕ)
    (hcard : Nat.card E=q^(2*d)) : Nat.card (fixedField φ)=q^d := by
  apply Nat.pow_left_injective (show (2:ℕ) ≠ 0 by decide)
  change Nat.card (fixedField φ)^2=(q^d)^2
  rw [← card_fixedField φ hinv hne,hcard,← pow_mul]
  congr 1
  omega

end
end Mathproof.Problem18PrimaryUnitaryWeights20260930
end

-- Module 493/1686: Mathproof.Meta.Problem18FullSelfAdjointCoordinates20260930
section
set_option autoImplicit false

namespace Mathproof.Problem18FullSelfAdjointCoordinates20260930
noncomputable section
open Classical
open scoped BigOperators
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
variable {K : Type*} [Field K] [Fintype K] {n s : ℕ}
variable (τ : K ≃+* K) (eps : K)
set_option backward.isDefEq.respectTransparency false

/-- The true diagonal coordinate group: K for symmetric forms, the fixed field for Hermitian. -/
def diagonalSpace : AddSubgroup K where
  carrier := {z | z=eps*τ z}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change x+y=eps*τ (x+y); rw [map_add,mul_add,← hx,← hy]
  neg_mem' := by intro x hx; change -x=eps*τ (-x); rw [map_neg,mul_neg,← hx]

noncomputable def fullMatrix (u : Upper s → K) (d : Fin s → diagonalSpace τ eps) :
    Matrix (Fin s) (Fin s) K := upperMatrix τ eps u + Matrix.diagonal (fun i => (d i).val)

noncomputable def fullForm (u : Upper s → K) (d : Fin s → diagonalSpace τ eps) :
    Form (V := Fin s → K) τ :=
  Matrix.toLinearMapₛₗ₂' K (τ : K →+* K) (RingHom.id K) (fullMatrix τ eps u d)

theorem fullMatrix_symm (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (u : Upper s → K) (d : Fin s → diagonalSpace τ eps) (i j : Fin s) :
    fullMatrix τ eps u d j i=eps*τ (fullMatrix τ eps u d i j) := by
  unfold fullMatrix
  simp only [Matrix.add_apply,map_add,mul_add]
  rw [upperMatrix_symm τ eps hτ heps u i j]
  congr 1
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact (d i).property
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem fullForm_symm (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (u : Upper s → K) (d : Fin s → diagonalSpace τ eps) (x y : Fin s → K) :
    fullForm τ eps u d y x=eps*τ (fullForm τ eps u d x y) := by
  simp only [fullForm,Matrix.toLinearMapₛₗ₂'_apply,RingHom.id_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [map_sum,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [fullMatrix_symm τ eps hτ heps]
  change τ (y j)*(x i*(eps*τ (fullMatrix τ eps u d i j)))=
    eps*(τ (τ (x i))*(τ (y j)*τ (fullMatrix τ eps u d i j)))
  rw [hτ]
  ring

noncomputable def mixedCoordinates (B : Form (V := Fin n → K) τ)
    (hsym : ∀ x y,B y x=eps*τ (B x y))
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (Z : Finset (Upper s)) (D : Finset (Fin s)) :
    selfAdjointSpace τ B →+ ((Z → K) × (D → diagonalSpace τ eps)) where
  toFun T := (coordinates τ B E Z T,fun i =>
    ⟨B (T.val (E (Pi.single i.val 1))) (E (Pi.single i.val 1)),
      (T.property _ _).trans (hsym _ _)⟩)
  map_zero' := by
    apply Prod.ext
    · exact (coordinates τ B E Z).map_zero
    · funext i; apply Subtype.ext; simp
  map_add' T U := by
    apply Prod.ext
    · exact (coordinates τ B E Z).map_add T U
    · funext i; apply Subtype.ext
      exact LinearMap.congr_fun (map_add B _ _) _

theorem mixedCoordinates_surjective (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y))
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (Z : Finset (Upper s)) (D : Finset (Fin s)) :
    Function.Surjective (mixedCoordinates τ eps B hsym E Z D) := by
  intro u
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hE)
  let c : Upper s → K := fun p => if h : p∈Z then u.1 ⟨p,h⟩ else 0
  let d : Fin s → diagonalSpace τ eps := fun i => if h : i∈D then u.2 ⟨i,h⟩ else 0
  let C := fullForm τ eps c d
  let H := pullback τ C L
  have hH : ∀ x y,H y x=eps*τ (H x y) := fun x y =>
    fullForm_symm τ eps hτ heps c d (L x) (L y)
  have he : eps ≠ 0 := by intro hz; simp [hz] at heps
  let T : selfAdjointSpace τ B := ⟨formOperator τ B hB H,
    formOperator_selfAdjoint τ B hB eps he hsym H hH⟩
  have hLE (x : Fin s → K) : L (E x)=x := LinearMap.congr_fun hL x
  refine ⟨T,?_⟩
  apply Prod.ext
  · funext p
    change B (formOperator τ B hB H (E (Pi.single p.val.val.1 1)))
      (E (Pi.single p.val.val.2 1))=u.1 p
    rw [formOperator_spec]
    change C (L (E (Pi.single p.val.val.1 1))) (L (E (Pi.single p.val.val.2 1)))=u.1 p
    simp only [hLE]
    simp only [C,fullForm,Matrix.toLinearMapₛₗ₂'_single,fullMatrix,Matrix.add_apply,
      upperMatrix,dif_pos p.val.property,Matrix.diagonal_apply_ne _ (ne_of_lt p.val.property),add_zero]
    simp [c,p.property]
  · funext i
    apply Subtype.ext
    change B (formOperator τ B hB H (E (Pi.single i.val 1))) (E (Pi.single i.val 1))=(u.2 i).val
    rw [formOperator_spec]
    change C (L (E (Pi.single i.val 1))) (L (E (Pi.single i.val 1)))=(u.2 i).val
    simp only [hLE]
    simp [C,fullForm,Matrix.toLinearMapₛₗ₂'_single,fullMatrix,upperMatrix,d,i.property]

/-- Every admissible fixed upper/diagonal restriction has exactly the same actual sample count. -/
theorem mixed_fiber_card_mul (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y))
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (Z : Finset (Upper s)) (D : Finset (Fin s))
    (u : (Z → K) × (D → diagonalSpace τ eps)) :
    Nat.card {T : selfAdjointSpace τ B // mixedCoordinates τ eps B hsym E Z D T=u}*
      (Nat.card K^Z.card*Nat.card (diagonalSpace τ eps)^D.card)=
        Nat.card (selfAdjointSpace τ B) := by
  letI : Finite (Module.End K (Fin n → K)) := Finite.of_injective
    (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
  have h := Mathproof.Problem18AdditiveFiberCount20260930.surjective_fiber_card_mul
    (mixedCoordinates τ eps B hsym E Z D)
    (mixedCoordinates_surjective τ eps hτ heps B hB hsym E hE Z D) u
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,Fintype.card_prod] using h

/-- In the ordinary symmetric ensemble every diagonal coordinate ranges over all of K. -/
theorem diagonalSpace_id_card : Nat.card (diagonalSpace (RingEquiv.refl K) 1)=Nat.card K := by
  apply Nat.card_congr
  exact Equiv.subtypeUnivEquiv (by intro x; simp [diagonalSpace])

/-- Hermitian diagonal coordinates are precisely the actual fixed field. -/
theorem diagonalSpace_fixed_card : Nat.card (diagonalSpace τ 1)=
    Nat.card (Mathproof.Problem18InvolutionNorm20260930.fixedField τ) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun z => by
    change (z=1*τ z) ↔ z ∈ Mathproof.Problem18InvolutionNorm20260930.fixedField τ
    rw [Mathproof.Problem18InvolutionNorm20260930.mem_fixedField]
    simp only [one_mul,eq_comm]

/-- The correct q-valued diagonal factor in a quadratic Hermitian ensemble. -/
theorem diagonalSpace_quadratic_card (hτ : Function.Involutive τ) (hne : τ ≠ 1)
    (q : ℕ) (hq : Nat.card K=q^2) : Nat.card (diagonalSpace τ 1)=q := by
  rw [diagonalSpace_fixed_card]
  simpa only [Nat.mul_one,pow_one] using
    Mathproof.Problem18PrimaryUnitaryWeights20260930.fixedField_card_of_even_power τ hτ hne q 1
      (by simpa only [Nat.mul_one] using hq)

end
end Mathproof.Problem18FullSelfAdjointCoordinates20260930
end

-- Module 494/1686: Mathproof.Meta.Problem18ExactSelfAdjointCard20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18ExactSelfAdjointCard20260930
noncomputable section
open Classical
open Mathproof.Problem18FullSelfAdjointCoordinates20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SesquiOperatorForm20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (τ : K ≃+* K) (eps : K)
set_option backward.isDefEq.respectTransparency false

/-- All upper and diagonal coordinates determine the actual self-adjoint operator. -/
theorem fullCoordinates_injective (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) :
    Function.Injective (mixedCoordinates τ eps B hsym (LinearMap.id : Module.End K (Fin n → K))
      Finset.univ Finset.univ) := by
  intro T U hTU
  have hentry (i j : Fin n) :
      B (T.val (Pi.single i 1)) (Pi.single j 1)=B (U.val (Pi.single i 1)) (Pi.single j 1) := by
    have hup (i j : Fin n) (hij : i<j) :
        B (T.val (Pi.single i 1)) (Pi.single j 1)=B (U.val (Pi.single i 1)) (Pi.single j 1) := by
      exact congrArg (fun u => u.1 ⟨⟨(i,j),hij⟩,Finset.mem_univ _⟩) hTU
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hup i j hij
    · subst j
      exact congrArg (fun u => (u.2 ⟨i,Finset.mem_univ _⟩).val) hTU
    · calc
        B (T.val (Pi.single i 1)) (Pi.single j 1) =
          eps*τ (B (T.val (Pi.single j 1)) (Pi.single i 1)) :=
            (T.property _ _).trans (hsym _ _)
        _ = eps*τ (B (U.val (Pi.single j 1)) (Pi.single i 1)) :=
          congrArg (fun z => eps*τ z) (hup j i hij)
        _ = B (U.val (Pi.single i 1)) (Pi.single j 1) :=
          ((U.property _ _).trans (hsym _ _)).symm
  have hform : B.comp T.val=B.comp U.val := by
    apply LinearMap.ext_basis (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
    intro i j
    simpa only [LinearMap.comp_apply,Pi.basisFun_apply] using hentry i j
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply (formEquiv τ B hB).injective
  exact DFunLike.congr_fun hform x

/-- Exact uniform sample cardinal, valid for arbitrary nondegenerate epsilon-Hermitian ambient forms. -/
theorem selfAdjoint_card_exact (hτ : Function.Involutive τ) (heps : eps*τ eps=1)
    (B : Form (V := Fin n → K) τ) (hB : B.SeparatingLeft)
    (hsym : ∀ x y,B y x=eps*τ (B x y)) :
    Nat.card (selfAdjointSpace τ B)=
      Nat.card K^n.choose 2*Nat.card (diagonalSpace τ eps)^n := by
  let e := Equiv.ofBijective
    (mixedCoordinates τ eps B hsym (LinearMap.id : Module.End K (Fin n → K))
      Finset.univ Finset.univ)
    ⟨fullCoordinates_injective τ eps B hB hsym,
      mixedCoordinates_surjective τ eps hτ heps B hB hsym _ Function.injective_id _ _⟩
  have hc := Nat.card_congr e
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_coe,Finset.card_univ,Fintype.card_fin,Upper,
    Mathproof.Problem18AlternatingCounts20260930.card_strictPairs] using hc

/-- Ordinary symmetric samples have n(n+1)/2 free scalar coordinates, regardless of ambient form type. -/
theorem symmetric_card_exact (B : LinearMap.BilinForm K (Fin n → K))
    (hB : B.SeparatingLeft) (hsym : ∀ x y,B y x=B x y) :
    Nat.card (selfAdjointSpace (RingEquiv.refl K) B)=Nat.card K^(n.choose 2+n) := by
  have hc := selfAdjoint_card_exact (RingEquiv.refl K) (1:K) (fun _ => rfl) (by simp)
    B hB (by simpa only [one_mul,RingEquiv.refl_apply] using hsym)
  rw [diagonalSpace_id_card,← pow_add] at hc
  exact hc

/-- Quadratic Hermitian samples have exactly q^(n^2) elements. -/
theorem hermitian_card_exact (hτ : Function.Involutive τ) (hne : τ ≠ 1)
    (q : ℕ) (hq : Nat.card K=q^2) (B : Form (V := Fin n → K) τ)
    (hB : B.SeparatingLeft) (hsym : ∀ x y,B y x=τ (B x y)) :
    Nat.card (selfAdjointSpace τ B)=q^(n*n) := by
  have hc := selfAdjoint_card_exact τ (1:K) hτ (by simp)
    B hB (by simpa only [one_mul] using hsym)
  rw [diagonalSpace_quadratic_card τ hτ hne q hq,hq,← pow_mul,← pow_add] at hc
  have he : 2*n.choose 2+n=n*n := by
    clear B hB hsym hc
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith
  simpa only [he] using hc

end
end Mathproof.Problem18ExactSelfAdjointCard20260930
end

-- Module 495/1686: Mathproof.Meta.Problem18HermitianSampleNormalization20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianSampleNormalization20261001
noncomputable section
open Classical Module Matrix
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18UnitaryFinalFactor20260930
variable {F K V W : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

noncomputable def operatorIsometryEquiv
    (B : V →ₗ⋆[K] V →ₗ[K] K) (C : W →ₗ⋆[K] W →ₗ[K] K)
    (e : V ≃ₗ[K] W) (he : ∀ x y,C (e x) (e y)=B x y) :
    SelfAdjointOperators (starRingAut : K ≃+* K) B ≃
      SelfAdjointOperators (starRingAut : K ≃+* K) C :=
  Equiv.subtypeEquiv e.conj.toEquiv (fun T => by
    constructor
    · intro h x y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      change C (e (T (e.symm (e x)))) (e y)=C (e x) (e (T (e.symm (e y))))
      simpa only [e.symm_apply_apply,he] using h x y
    · intro h x y
      have hh := h (e x) (e y)
      change C (e (T (e.symm (e x)))) (e y)=C (e x) (e (T (e.symm (e y)))) at hh
      simpa only [e.symm_apply_apply,he] using hh)

noncomputable def standardGroupEquiv (n : ℕ) :
    Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) n) ≃
      Matrix.unitaryGroup (Fin n) K where
  toFun e := ⟨e.val.toLinearMap.toMatrix',Matrix.mem_unitaryGroup_iff'.mpr (by
    have he (x : Fin n→K) : e.val.toLinearMap.toMatrix'*ᵥx=e.val x := by
      change (Matrix.toLin' e.val.toLinearMap.toMatrix') x=e.val x
      rw [Matrix.toLin'_toMatrix']
      rfl
    have h := (gram_eq_iff_pairing_eq e.val.toLinearMap.toMatrix' (1:Matrix (Fin n) (Fin n) K)).mp
      (fun x y => by simpa only [he,Matrix.one_mulVec] using e.property x y)
    simpa only [Problem18Assembly.IsUnitary,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_one,Matrix.one_mul] using h)⟩
  invFun U := ⟨unitaryEquiv U.val (Matrix.mem_unitaryGroup_iff'.mp U.property),
    unitaryEquiv_preserves U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)⟩
  left_inv e := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (Matrix.toLin' e.val.toLinearMap.toMatrix') x=e.val x
    rw [Matrix.toLin'_toMatrix']
    rfl
  right_inv U := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_toLin' U.val

/-- Every actual nonsingular Hermitian sample space has the exact standard dimension count. -/
theorem sample_card
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft) :
    Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B)=
      Nat.card F^(Module.finrank K V)^2 := by
  let n := Module.finrank K V
  let I := standardHermitian (K:=K) n
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar B I hB (standardHermitian_symm n) hnB (standardHermitian_separating n) (by simp [n])
  rw [Nat.card_congr (operatorIsometryEquiv B I e he)]
  have hc := Mathproof.Problem18ExactSelfAdjointCard20260930.hermitian_card_exact
    (starRingAut : K ≃+* K) star_involutive
    (Mathproof.Problem18HermitianFixedPrimaryBoundary20260930.quadratic_star_ne_one hcard hstar)
    (Nat.card F) hcard I (standardHermitian_separating n)
    (fun x y => (standardHermitian_symm n).eq x y |>.symm)
  let Ec : SelfAdjointOperators (starRingAut : K ≃+* K) I ≃
      Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace (starRingAut : K ≃+* K) I :=
    { toFun := fun S=>⟨S.val,S.property⟩
      invFun := fun S=>⟨S.val,S.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Nat.card_congr Ec]
  simpa only [n,pow_two] using hc

/-- Actual nonsingular Hermitian isometry carriers have standard unitary orders. -/
theorem isometry_card
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft) :
    Nat.card (Isometries (starRingAut : K ≃+* K) B)=
      Nat.card (Matrix.unitaryGroup (Fin (Module.finrank K V)) K) := by
  let n := Module.finrank K V
  let I := standardHermitian (K:=K) n
  obtain ⟨e,he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar B I hB (standardHermitian_symm n) hnB (standardHermitian_separating n) (by simp [n])
  rw [Mathproof.Problem18FormIsometryTransport20260930.isometry_card_eq
    (starRingAut : K ≃+* K) B I e he]
  exact Nat.card_congr (standardGroupEquiv n)
end
end Mathproof.Problem18HermitianSampleNormalization20261001
end

-- Module 496/1686: Mathproof.Meta.Problem18EtaleHermitianOperatorCount20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleHermitianOperatorCount20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Mathproof.Problem18EtaleHermitianCoefficient20260930
open Mathproof.Problem18EtaleCyclicFrames20260930
open Mathproof.Problem18EtaleHermitianOperatorLower20260930
open Mathproof.Problem18PrimaryOperatorOrbit20260930
variable {F K E V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [CommRing E] [Algebra K E] [FiniteDimensional K E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (φ : E ≃+* E)
  (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (star a))

include hc in
/-- Generator balance extends over a finite algebra, without a field hypothesis on that algebra. -/
theorem twisted_balanced_of_generator (C : E →ₗ⋆[K] E →ₗ[K] K)
    (t : E) (hgen : Algebra.adjoin K ({t}:Set E)=⊤)
    (hadj : ∀ x y,C (t*x) y=C x (φ t*y)) :
    ∀ z x y,C (z*x) y=C x (φ z*y) := by
  intro z
  have hz : z∈Algebra.adjoin K ({t}:Set E) := by rw [hgen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz => simpa only [Set.mem_singleton_iff.mp hz] using hadj
  | algebraMap a =>
    intro x y
    rw [hc]
    simp only [← Algebra.smul_def,map_smulₛₗ,map_smul,LinearMap.smul_apply,
      RingHom.id_apply,starRingEnd_apply]
  | add u v hu hv ihu ihv =>
    intro x y
    simp only [add_mul,map_add,LinearMap.add_apply,ihu,ihv]
  | mul u v hu hv ihu ihv =>
    intro x y
    rw [mul_assoc,ihu,ihv,φ.map_mul]
    congr 1
    ring

/-- Every actual operator/frame incidence recovers its unique fixed unit trace coefficient. -/
theorem incidenceMap_surjective (hφ : Function.Involutive φ)
    (htr : (Algebra.traceForm K E).Nondegenerate)
    (t : E) (ht : φ t=t) (hgen : Algebra.adjoin K ({t}:Set E)=⊤)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft) :
    Function.Surjective (incidenceMap φ hc t ht B) := by
  intro se
  let e := se.2.val
  let C : E →ₗ⋆[K] E →ₗ[K] K := (B.comp e.toLinearMap).compl₂ e.toLinearMap
  have hCs : C.IsSymm := by
    constructor
    intro x y
    exact hB.eq (e x) (e y)
  have hCn : C.SeparatingLeft := by
    intro x hx
    apply e.injective
    rw [map_zero]
    apply hnB
    intro y
    obtain ⟨y,rfl⟩ := e.surjective y
    exact hx y
  have hCb : ∀ z x y,C (z*x) y=C x (φ z*y) := by
    apply twisted_balanced_of_generator φ hc C t hgen
    intro x y
    change B (e (t*x)) (e y)=B (e x) (e (φ t*y))
    rw [ht,se.2.property,se.2.property]
    exact se.1.property.2 _ _
  obtain ⟨u,hu,hunique⟩ := balanced_hermitian_coefficient_units starRingAut φ
    star_involutive hφ hc htr C hCb hCs hCn
  let c : FixedUnits φ := ⟨u,hu.1⟩
  let f : TraceIsometries φ hc B c := ⟨e,hu.2⟩
  refine ⟨⟨c,f⟩,?_⟩
  have hS : traceOperator φ hc t ht B c f=se.1 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    change e (t*e.symm (e x))=se.1.val (e x)
    rw [e.symm_apply_apply]
    exact se.2.property x
  apply Sigma.ext hS
  apply (Subtype.heq_iff_coe_eq (by intro z; simp only [incidenceMap,hS])).mpr
  rfl

/-- The full incidence bijection counts actual coefficients and actual frames. -/
noncomputable def incidenceEquiv (hφ : Function.Involutive φ)
    (htr : (Algebra.traceForm K E).Nondegenerate)
    (t : E) (ht : φ t=t) (hgen : Algebra.adjoin K ({t}:Set E)=⊤)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft) :
    (Σ c : FixedUnits φ,TraceIsometries φ hc B c) ≃
      (Σ S : Operators t B,Frames t S.val) :=
  Equiv.ofBijective (incidenceMap φ hc t ht B)
    ⟨incidenceMap_injective φ hc htr t ht B,
      incidenceMap_surjective φ hc hφ htr t ht hgen B hB hnB⟩
end
end Mathproof.Problem18EtaleHermitianOperatorCount20261001
end

-- Module 497/1686: Mathproof.Meta.Problem18EtaleFrameCard20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleFrameCard20261001
noncomputable section
open Mathproof.Problem18EtaleCyclicFrames20260930
variable {K E V : Type*} [Field K] [CommRing E] [Algebra K E]
  [AddCommGroup V] [Module K V]

/-- Actual scalar units act on each cyclic frame. -/
noncomputable def unitFrame (t : E) (S : Module.End K V) (e : Frames t S) (u : Eˣ) :
    Frames t S :=
  ⟨(u.mulLeftLinearEquiv K E).trans e.val,by
    intro x
    change e.val ((u:E)*(t*x))=S (e.val ((u:E)*x))
    rw [show (u:E)*(t*x)=t*((u:E)*x) by ring,e.property]⟩

/-- Every actual cyclic-frame fiber is a torsor for units of the generated algebra. -/
noncomputable def unitsFrameEquiv (t : E) (ht : Algebra.adjoin K ({t}:Set E)=⊤)
    (S : Module.End K V) (e : Frames t S) : Eˣ ≃ Frames t S := by
  apply Equiv.ofBijective (unitFrame t S e)
  constructor
  · intro u v h
    have hh := congrArg (fun f : Frames t S => f.val 1) h
    have hh' : e.val (u:E)=e.val (v:E) := by
      simpa only [unitFrame,LinearEquiv.trans_apply,Units.mulLeftLinearEquiv_apply,mul_one] using hh
    exact Units.ext (e.val.injective hh')
  · intro f
    let T := f.val.trans e.val.symm
    have hT : ∀ x,T (t*x)=t*T x := by
      intro x
      apply e.val.injective
      change e.val (e.val.symm (f.val (t*x)))=e.val (t*e.val.symm (f.val x))
      rw [e.val.apply_symm_apply,f.property,e.property,e.val.apply_symm_apply]
    have hs (x : E) : T x=T 1*x := generator_commutant_scalar t ht T.toLinearMap hT x
    have hu : IsUnit (T 1) := IsUnit.isUnit_iff_mulLeft_bijective.mpr (by
      have heq : (fun x : E => T 1*x)=T := funext (fun x => (hs x).symm)
      rw [heq]
      exact T.bijective)
    refine ⟨hu.unit,?_⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change e.val ((hu.unit:E)*x)=f.val x
    rw [hu.unit_spec,← hs]
    exact e.val.apply_symm_apply (f.val x)

/-- Exact actual frame count; the witness is the frame whose fiber is counted. -/
theorem frames_card (t : E) (ht : Algebra.adjoin K ({t}:Set E)=⊤)
    (S : Module.End K V) (e : Frames t S) : Nat.card (Frames t S)=Nat.card Eˣ :=
  (Nat.card_congr (unitsFrameEquiv t ht S e)).symm
end
end Mathproof.Problem18EtaleFrameCard20261001
end

-- Module 498/1686: Mathproof.Meta.Problem18SquarefreeQuotientFrames20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeQuotientFrames20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeQuotientAlgebra20260930
open Mathproof.Problem18PrimaryAssemblyBoundary20260930
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18EtaleCyclicFrames20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The actual CRT equivalence turns the simultaneous primary frame into a quotient-generator frame. -/
theorem product_quotient_frame {ι : Type*} [Fintype ι] (g : ι → K[X])
    [∀ i,Fact (Irreducible (g i))] (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (S : Module.End K V) (hf : S.charpoly=∏ i,g i) :
    Nonempty (Frames (AdjoinRoot.root (∏ i,g i)) S) := by
  classical
  have hs : Squarefree S.charpoly := by
    rw [hf]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact (hcop hij).isRelPrime
    · intro i _
      exact (Fact.out : Irreducible (g i)).squarefree
  obtain ⟨e,E,hE,hact⟩ := exists_simultaneous_primary_coordinates S g hm (fun i => Fact.out) hf hs
  let Q := quotientPrimaryEquiv g hm hcop
  refine ⟨⟨Q.toLinearEquiv.trans E,?_⟩⟩
  intro x
  change E (Q (AdjoinRoot.root (∏ i,g i)*x))=S (E (Q x))
  rw [map_mul,quotientPrimaryEquiv_root]
  exact hact (Q x)

/-- Every actual squarefree operator has quotient coordinates; no cyclic-vector or frame premise. -/
theorem squarefree_quotient_frame (f : K[X]) (hm : f.Monic) (hs : Squarefree f)
    (S : Module.End K V) (hf : S.charpoly=f) : Nonempty (Frames (AdjoinRoot.root f) S) := by
  classical
  let g : FactorIndex f → K[X] := fun i => i.val
  letI (i : FactorIndex f) : Fact (Irreducible (g i)) := ⟨factor_irreducible f i⟩
  have hcop : Pairwise (fun i j : FactorIndex f => IsCoprime (g i) (g j)) := by
    intro i j hij
    apply (factor_irreducible f i).coprime_iff_not_dvd.mpr
    intro hd
    have ha := ((factor_irreducible f i).dvd_irreducible_iff_associated (factor_irreducible f j)).mp hd
    exact hij (Subtype.ext (Polynomial.eq_of_monic_of_associated (factor_monic f i) (factor_monic f j) ha))
  have hp : f=∏ i,g i := factor_product f hm hs
  have h := product_quotient_frame g (factor_monic f) hcop S (hf.trans hp)
  have htransport (p q : K[X]) (he : p=q) :
      Nonempty (Frames (AdjoinRoot.root p) S) → Nonempty (Frames (AdjoinRoot.root q) S) := by
    subst q
    exact id
  exact htransport _ f hp.symm h

/-- Equal squarefree characteristic polynomials give an actual generator frame in any finite algebra model. -/
theorem squarefree_generator_frame {E : Type*} [CommRing E] [Algebra K E] [FiniteDimensional K E]
    (t : E) (hs : Squarefree (LinearMap.mulLeft K t).charpoly)
    (S : Module.End K V) (hf : S.charpoly=(LinearMap.mulLeft K t).charpoly) :
    Nonempty (Frames t S) := by
  let R := LinearMap.mulLeft K t
  obtain ⟨e⟩ := squarefree_quotient_frame R.charpoly R.charpoly_monic hs R rfl
  obtain ⟨f⟩ := squarefree_quotient_frame R.charpoly R.charpoly_monic hs S hf
  refine ⟨⟨e.val.symm.trans f.val,?_⟩⟩
  intro x
  have he : e.val.symm (t*x)=AdjoinRoot.root R.charpoly*e.val.symm x := by
    apply e.val.injective
    rw [e.val.apply_symm_apply,e.property,e.val.apply_symm_apply]
    rfl
  change f.val (e.val.symm (t*x))=S (f.val (e.val.symm x))
  rw [he]
  exact f.property _

end
end Mathproof.Problem18SquarefreeQuotientFrames20261001
end

-- Module 499/1686: Mathproof.Meta.Problem18EtaleHermitianCountIdentity20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18EtaleHermitianCountIdentity20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Mathproof.Problem18EtaleHermitianCoefficient20260930
open Mathproof.Problem18EtaleCyclicFrames20260930
open Mathproof.Problem18EtaleHermitianOperatorLower20260930
open Mathproof.Problem18EtaleHermitianOperatorCount20261001
open Mathproof.Problem18EtaleFrameCard20261001
open Mathproof.Problem18SquarefreeQuotientFrames20261001
open Mathproof.Problem18PrimaryOperatorOrbit20260930
variable {F K E V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [CommRing E] [Algebra K E] [FiniteDimensional K E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Exact actual Hermitian squarefree-operator count, obtained from the full
coefficient/frame bijection and actual quotient frames on every operator fiber. -/
theorem operator_card_identity
    (φ : E ≃+* E) (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (star a))
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    (hφ : Function.Involutive φ) (htr : (Algebra.traceForm K E).Nondegenerate)
    (t : E) (ht : φ t=t) (hgen : Algebra.adjoin K ({t}:Set E)=⊤)
    (hs : Squarefree (LinearMap.mulLeft K t).charpoly)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (hd : Module.finrank K E=Module.finrank K V) :
    Nat.card (Operators t B)*Nat.card Eˣ =
      Nat.card (FixedUnits φ)*Nat.card (isometrySubgroup (fun x y => B x y)) := by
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
  have hg (S : Operators t B) : Nat.card (Frames t S.val)=Nat.card Eˣ :=
    frames_card t hgen S.val (Classical.choice (squarefree_generator_frame t hs S.val S.property.1))
  have hi := Nat.card_congr (incidenceEquiv φ hc hφ htr t ht hgen B hB hnB)
  rw [Nat.card_sigma,Nat.card_sigma] at hi
  simp_rw [hf,hg] at hi
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
    using hi.symm
end
end Mathproof.Problem18EtaleHermitianCountIdentity20261001
end

-- Module 500/1686: Mathproof.Meta.Problem18UnitaryPrimaryParity20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18UnitaryPrimaryParity20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18PrimaryUnitaryWeights20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18HermitianFixedPrimaryBoundary20260930

/-- A nontrivial conjugation extends involutively only across odd relative degree. -/
theorem compatible_involution_degree_odd {K E : Type*}
    [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (σ : K ≃+* K) (φ : E ≃+* E) (hσ : σ ≠ 1)
    (hφ : Function.Involutive φ) (hφne : φ ≠ 1)
    (hc : ∀ a : K,φ (algebraMap K E a)=algebraMap K E (σ a))
    (q d : ℕ) (hK : Nat.card K=q^2) (hE : Nat.card E=q^(2*d)) : Odd d := by
  by_contra hodd
  obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp hodd
  have hp : q^d=Nat.card K^m := by
    rw [hK,← pow_mul]
    congr 1
    omega
  apply hσ
  apply RingEquiv.ext
  intro a
  apply (algebraMap K E).injective
  change algebraMap K E (σ a)=algebraMap K E a
  rw [← hc,involution_eq_frobenius φ hφ hφne,
    fixedField_card_of_even_power φ hφ hφne q d hE,hp,← map_pow]
  apply congrArg (algebraMap K E)
  simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card_pow m a

/-- Every actual fixed irreducible factor in a quadratic unitary ensemble has odd degree. -/
theorem self_conjugate_irreducible_degree_odd {K : Type*} [Field K] [Fintype K]
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hne : σ ≠ 1)
    (q : ℕ) (hK : Nat.card K=q^2) (p : K[X]) [Fact (Irreducible p)]
    (hp : Associated (p.map σ.toRingHom) p) : Odd p.natDegree := by
  let E := AdjoinRoot p
  letI : FiniteDimensional K E := (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finite
  letI : Finite E := Finite.of_injective (Module.finBasis K E).equivFun
    (Module.finBasis K E).equivFun.injective
  letI : Fintype E := Fintype.ofFinite E
  let φ := AdjoinRoot.mapRingEquiv σ p p hp
  have hi : Function.Involutive φ := adjoinRoot_conjugation_involutive σ hσ p hp
  have hn : φ ≠ 1 := adjoinRoot_conjugation_ne_one σ hne p hp
  have hc (a : K) : φ (algebraMap K E a)=algebraMap K E (σ a) :=
    AdjoinRoot.map_of σ.toRingHom p p hp.symm.dvd a
  have hdeg : Module.finrank K E=p.natDegree := finrank_quotient_span_eq_natDegree
  have hcard : Nat.card E=q^(2*p.natDegree) := by
    calc
      Nat.card E=Nat.card K^p.natDegree := by
        simp only [Nat.card_eq_fintype_card]
        rw [Module.card_eq_pow_finrank (K := K) (V := E),hdeg]
      _ = _ := by rw [hK,← pow_mul]
  exact compatible_involution_degree_odd σ φ hne hi hn hc q p.natDegree hK hcard

end
end Mathproof.Problem18UnitaryPrimaryParity20260930
end

-- Module 501/1686: Mathproof.Meta.Problem18UnitaryPolynomialSplit20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18UnitaryPolynomialSplit20260930
noncomputable section
open Classical Polynomial
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18UnitaryPrimaryParity20260930
variable {K : Type*} [Field K] [Fintype K] (σ : K ≃+* K)

/-- Coefficientwise fixed polynomials descend to the actual fixed field. -/
theorem fixed_polynomial_descends (p : K[X]) (hp : p.map σ.toRingHom=p) :
    ∃ f : (fixedField σ)[X],f.map (algebraMap (fixedField σ) K)=p := by
  apply (Polynomial.mem_lifts p).mp
  apply (Polynomial.lifts_iff_coeff_lifts p).mpr
  intro i
  refine ⟨⟨p.coeff i,?_⟩,rfl⟩
  apply (mem_fixedField σ _).mpr
  simpa only [Polynomial.coeff_map,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom] using congrArg (fun p : K[X] => p.coeff i) hp

theorem mapped_fixedField_fixed (f : (fixedField σ)[X]) :
    (f.map (algebraMap (fixedField σ) K)).map σ.toRingHom=
      f.map (algebraMap (fixedField σ) K) := by
  ext i
  simp only [Polynomial.coeff_map]
  exact (mem_fixedField σ (f.coeff i).val).mp (f.coeff i).property

theorem polynomial_conjugate_twice (hσ : Function.Involutive σ) (p : K[X]) :
    (p.map σ.toRingHom).map σ.toRingHom=p := by
  ext i
  simpa only [Polynomial.coeff_map,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom] using hσ (p.coeff i)

/-- A nonunit monic fixed divisor of a base irreducible is the entire mapped polynomial. -/
theorem fixed_divisor_eq (f : (fixedField σ)[X]) (hm : f.Monic) (hi : Irreducible f)
    (p : K[X]) (hpm : p.Monic) (hpu : ¬IsUnit p)
    (hpd : p ∣ f.map (algebraMap (fixedField σ) K)) (hpf : p.map σ.toRingHom=p) :
    p=f.map (algebraMap (fixedField σ) K) := by
  obtain ⟨a,ha⟩ := fixed_polynomial_descends σ p hpf
  have ham : a.Monic := Polynomial.monic_of_injective (algebraMap (fixedField σ) K).injective
    (ha.symm ▸ hpm)
  have had : a ∣ f := (Polynomial.map_dvd_map' (algebraMap (fixedField σ) K)).mp (ha.symm ▸ hpd)
  have hau : ¬IsUnit a := by
    intro hu
    apply hpu
    rw [← ha]
    exact hu.map (Polynomial.mapRingHom (algebraMap (fixedField σ) K))
  have haf : f=a := Polynomial.eq_of_monic_of_associated hm ham ((hi.dvd_iff.mp had).resolve_left hau)
  rw [← ha,← haf]

/-- Actual exhaustive fixed-or-paired factorization over the quadratic coefficient field. -/
theorem irreducible_fixed_or_pair (hσ : Function.Involutive σ)
    (f : (fixedField σ)[X]) (hm : f.Monic) (hi : Irreducible f) :
    ∃ g : K[X],g.Monic ∧ Irreducible g ∧
      ((f.map (algebraMap (fixedField σ) K)=g ∧ g.map σ.toRingHom=g) ∨
       (f.map (algebraMap (fixedField σ) K)=g*g.map σ.toRingHom ∧ g.map σ.toRingHom≠g)) := by
  let F := f.map (algebraMap (fixedField σ) K)
  have hF : ¬IsUnit F := Polynomial.not_isUnit_of_natDegree_pos _ (by
    rw [hm.natDegree_map]; exact hi.natDegree_pos)
  obtain ⟨g,hgm,hgi,hgd⟩ := Polynomial.exists_monic_irreducible_factor F hF
  have hgc : Irreducible (g.map σ.toRingHom) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv σ).toMulEquiv).mpr hgi
  have hFfix : F.map σ.toRingHom=F := mapped_fixedField_fixed σ f
  have hgcd : g.map σ.toRingHom ∣ F := by
    have hh := Polynomial.map_dvd σ.toRingHom hgd
    rwa [hFfix] at hh
  refine ⟨g,hgm,hgi,?_⟩
  by_cases hfix : g.map σ.toRingHom=g
  · left
    exact ⟨(fixed_divisor_eq σ f hm hi g hgm hgi.not_isUnit hgd hfix).symm,hfix⟩
  · right
    have hcop : IsCoprime g (g.map σ.toRingHom) := by
      apply hgi.coprime_iff_not_dvd.mpr
      intro hd
      exact hfix (Polynomial.eq_of_monic_of_associated hgm (hgm.map _)
        (hgi.associated_of_dvd hgc hd)).symm
    have hprod : g*g.map σ.toRingHom ∣ F := hcop.mul_dvd hgd hgcd
    have hunit : ¬IsUnit (g*g.map σ.toRingHom) := by
      intro hu
      exact hgi.not_dvd_isUnit hu (dvd_mul_right _ _)
    have hprodFix : (g*g.map σ.toRingHom).map σ.toRingHom=g*g.map σ.toRingHom := by
      rw [Polynomial.map_mul,polynomial_conjugate_twice σ hσ,mul_comm]
    exact ⟨(fixed_divisor_eq σ f hm hi _ (hgm.mul (hgm.map _)) hunit hprod hprodFix).symm,hfix⟩

/-- Odd fixed-field irreducibles stay irreducible; even ones split into exactly a conjugate pair. -/
theorem irreducible_parity_factorization (hσ : Function.Involutive σ) (hne : σ ≠ 1)
    (q : ℕ) (hK : Nat.card K=q^2)
    (f : (fixedField σ)[X]) (hm : f.Monic) (hi : Irreducible f) :
    (Odd f.natDegree ∧ Irreducible (f.map (algebraMap (fixedField σ) K))) ∨
    (Even f.natDegree ∧ ∃ g : K[X],g.Monic ∧ Irreducible g ∧
      f.map (algebraMap (fixedField σ) K)=g*g.map σ.toRingHom ∧
        g.map σ.toRingHom≠g ∧ 2*g.natDegree=f.natDegree) := by
  obtain ⟨g,hgm,hgi,hg | hg⟩ := irreducible_fixed_or_pair σ hσ f hm hi
  · left
    letI : Fact (Irreducible g) := ⟨hgi⟩
    have ho := self_conjugate_irreducible_degree_odd σ hσ hne q hK g (Associated.of_eq hg.2)
    have hd : f.natDegree=g.natDegree := by rw [← hm.natDegree_map (algebraMap (fixedField σ) K),hg.1]
    exact ⟨hd.symm ▸ ho,hg.1.symm ▸ hgi⟩
  · right
    have hd : 2*g.natDegree=f.natDegree := by
      have hh := congrArg Polynomial.natDegree hg.1
      rw [hm.natDegree_map,Polynomial.natDegree_mul hgi.ne_zero (hgm.map _).ne_zero,
        hgm.natDegree_map] at hh
      omega
    exact ⟨⟨g.natDegree,by omega⟩,g,hgm,hgi,hg.1,hg.2,hd⟩

end
end Mathproof.Problem18UnitaryPolynomialSplit20260930
end

-- Module 502/1686: Mathproof.Meta.Problem18QuotientFixedUnits20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18QuotientFixedUnits20261001
noncomputable section
open Polynomial
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18UnitaryPolynomialSplit20260930
open Mathproof.Problem18SquarefreeQuotientUnits20260930
variable {K : Type*} [Field K] [Fintype K] (σ : K ≃+* K)
variable (f : (fixedField σ)[X])
variable (φ : AdjoinRoot (f.map (algebraMap (fixedField σ) K)) ≃+* AdjoinRoot (f.map (algebraMap (fixedField σ) K)))
    (hc : ∀ a : K,φ (AdjoinRoot.of (f.map (algebraMap (fixedField σ) K)) a)=AdjoinRoot.of (f.map (algebraMap (fixedField σ) K)) (σ a))
    (hr : φ (AdjoinRoot.root (f.map (algebraMap (fixedField σ) K)))=AdjoinRoot.root (f.map (algebraMap (fixedField σ) K)))

include σ f φ hc hr

/-- Actual quotient conjugation acts coefficientwise on polynomial representatives. -/
theorem quotient_conjugation_mk (a : K[X]) :
    φ (AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)) a)=AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)) (a.map σ.toRingHom) := by
  have he : φ.toRingHom.comp (AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)))=
      (AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K))).comp (Polynomial.mapRingHom σ.toRingHom) := by
    ext x
    · change φ (AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)) (C x)) =
        AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)) ((C x).map σ.toRingHom)
      rw [Polynomial.map_C,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
      exact hc x
    · change φ (AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)) X) =
        AdjoinRoot.mk (f.map (algebraMap (fixedField σ) K)) (X.map σ.toRingHom)
      rw [Polynomial.map_X,AdjoinRoot.mk_X]
      exact hr
  exact congrArg (fun h : K[X] →+* AdjoinRoot (f.map (algebraMap (fixedField σ) K)) => h a) he

/-- The unique monic remainder commutes with the actual coefficient conjugation. -/
theorem quotient_conjugation_remainder (hm : f.Monic) (x : AdjoinRoot (f.map (algebraMap (fixedField σ) K))) :
    AdjoinRoot.modByMonicHom (hm.map (algebraMap (fixedField σ) K)) (φ x)=
      (AdjoinRoot.modByMonicHom (hm.map (algebraMap (fixedField σ) K)) x).map σ.toRingHom := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [quotient_conjugation_mk σ f φ hc hr,AdjoinRoot.modByMonicHom_mk,
    AdjoinRoot.modByMonicHom_mk,Polynomial.map_modByMonic σ.toRingHom (hm.map (algebraMap (fixedField σ) K)),
    mapped_fixedField_fixed σ f]

/-- Every actual fixed quotient element is the image of an actual base quotient element. -/
theorem fixed_quotient_element_descends (hm : f.Monic)
    (x : AdjoinRoot (f.map (algebraMap (fixedField σ) K))) (hx : φ x=x) :
    ∃ a : AdjoinRoot f,quotientBaseMap (algebraMap (fixedField σ) K) f a=x := by
  let r := AdjoinRoot.modByMonicHom (hm.map (algebraMap (fixedField σ) K)) x
  have hfix : r.map σ.toRingHom=r := by
    have h := quotient_conjugation_remainder σ f φ hc hr hm x
    rw [hx] at h
    exact h.symm
  obtain ⟨a,ha⟩ := fixed_polynomial_descends σ r hfix
  refine ⟨AdjoinRoot.mk f a,?_⟩
  rw [quotientBaseMap_mk,ha]
  exact AdjoinRoot.mk_leftInverse (hm.map (algebraMap (fixedField σ) K)) x

/-- Actual fixed units descend together with their inverses, so the base-unit injection is onto. -/
theorem base_units_fixed_surjective (hm : f.Monic) :
    Function.Surjective (baseUnitsFixedEmbedding (algebraMap (fixedField σ) K) f σ
      (fun a => (mem_fixedField σ a.val).mp a.property) φ hc hr) := by
  intro u
  obtain ⟨x,hx⟩ := fixed_quotient_element_descends σ f φ hc hr hm u.val.val u.property
  have hu : Units.map φ.toMonoidHom u.val=u.val := Units.ext u.property
  have hui : φ (↑u.val⁻¹:AdjoinRoot (f.map (algebraMap (fixedField σ) K)))=(↑u.val⁻¹:AdjoinRoot (f.map (algebraMap (fixedField σ) K))) := by
    have h : Units.map φ.toMonoidHom u.val⁻¹=u.val⁻¹ := by rw [map_inv,hu]
    exact congrArg Units.val h
  obtain ⟨y,hy⟩ := fixed_quotient_element_descends σ f φ hc hr hm (↑u.val⁻¹) hui
  have hxy : x*y=1 := (quotientBaseMap_injective (algebraMap (fixedField σ) K) f) (by rw [map_mul,hx,hy,Units.mul_inv,map_one])
  let v : (AdjoinRoot f)ˣ := ⟨x,y,hxy,by rw [mul_comm]; exact hxy⟩
  refine ⟨v,?_⟩
  apply Subtype.ext
  apply Units.ext
  exact hx

/-- Exact fixed-unit count on the actual scalar-extension quotient. -/
theorem fixed_units_card (hm : f.Monic) :
    Nat.card {u : (AdjoinRoot (f.map (algebraMap (fixedField σ) K)))ˣ // φ u.val=u.val}=Nat.card (AdjoinRoot f)ˣ := by
  let e := baseUnitsFixedEmbedding (algebraMap (fixedField σ) K) f σ
    (fun a => (mem_fixedField σ a.val).mp a.property) φ hc hr
  exact (Nat.card_congr (Equiv.ofBijective e
    ⟨e.injective,base_units_fixed_surjective σ f φ hc hr hm⟩)).symm
end
end Mathproof.Problem18QuotientFixedUnits20261001
end

-- Module 503/1686: Mathproof.Meta.Problem18UnitaryQuotientWeights20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18UnitaryQuotientWeights20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeQuotientAlgebra20260930
open Mathproof.Problem18SquarefreeQuotientUnits20260930
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18UnitaryPolynomialSplit20260930

/-- Evaluation into arbitrary quotient factors, with no irreducibility requirement. -/
noncomputable def coprimeEvaluation {K ι : Type*} [Field K] [Fintype ι]
    (g : ι → K[X]) : AdjoinRoot (∏ i,g i) →ₐ[K] (∀ i,AdjoinRoot (g i)) :=
  AlgHom.pi fun i => AdjoinRoot.liftAlgHom (∏ i,g i)
    (Algebra.ofId K (AdjoinRoot (g i))) (AdjoinRoot.root (g i)) (by
      change Polynomial.aeval (AdjoinRoot.root (g i)) (∏ j,g j)=0
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [AdjoinRoot.aeval_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (g i))))

theorem coprimeEvaluation_mk {K ι : Type*} [Field K] [Fintype ι]
    (g : ι → K[X]) (p : K[X]) (i : ι) :
    coprimeEvaluation g (AdjoinRoot.mk (∏ j,g j) p) i=AdjoinRoot.mk (g i) p := by
  change Polynomial.aeval (AdjoinRoot.root (g i)) p=AdjoinRoot.mk (g i) p
  rw [AdjoinRoot.aeval_eq]

theorem coprimeEvaluation_surjective {K ι : Type*} [Field K] [Fintype ι]
    (g : ι → K[X]) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    Function.Surjective (coprimeEvaluation g) := by
  intro x
  have hc : Pairwise (fun i j => IsCoprime
      (Ideal.span ({g i}:Set K[X])) (Ideal.span ({g j}:Set K[X]))) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij)
  obtain ⟨p,hp⟩ := Ideal.pi_quotient_surjective hc x
  refine ⟨AdjoinRoot.mk (∏ j,g j) p,?_⟩
  funext i
  rw [coprimeEvaluation_mk]
  exact hp i

/-- CRT for arbitrary pairwise coprime monic factors, including paired unitary factors. -/
noncomputable def coprimeQuotientEquiv {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (g : ι → K[X]) (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    AdjoinRoot (∏ i,g i) ≃ₐ[K] (∀ i,AdjoinRoot (g i)) := by
  letI (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) := (AdjoinRoot.powerBasis (hm i).ne_zero).finite
  have hfm : (∏ i,g i).Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hm i)
  letI : FiniteDimensional K (AdjoinRoot (∏ i,g i)) := (AdjoinRoot.powerBasis hfm.ne_zero).finite
  have hd : Module.finrank K (AdjoinRoot (∏ i,g i))=Module.finrank K (∀ i,AdjoinRoot (g i)) := by
    have hprod : Module.finrank K (AdjoinRoot (∏ i,g i))=(∏ i,g i).natDegree := finrank_quotient_span_eq_natDegree
    have hi (i) : Module.finrank K (AdjoinRoot (g i))=(g i).natDegree := finrank_quotient_span_eq_natDegree
    rw [hprod,Module.finrank_pi_fintype]
    simp_rw [hi]
    exact Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hm i)
  exact AlgEquiv.ofBijective (coprimeEvaluation g)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(coprimeEvaluation g).toLinearMap) hd).mpr
      (coprimeEvaluation_surjective g hcop),coprimeEvaluation_surjective g hcop⟩

/-- Multiplicative unit counts over the actual coprime quotient decomposition. -/
theorem coprime_product_units_card {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (g : ι → K[X]) (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    Nat.card (AdjoinRoot (∏ i,g i))ˣ=∏ i,Nat.card (AdjoinRoot (g i))ˣ := by
  let e := (Units.mapEquiv (coprimeQuotientEquiv g hm hcop).toRingEquiv.toMulEquiv).trans
    (MulEquiv.piUnits : (∀ i,AdjoinRoot (g i))ˣ ≃* ∀ i,(AdjoinRoot (g i))ˣ)
  rw [Nat.card_congr e.toEquiv,Nat.card_pi]

theorem irreducible_quotient_units_card {K : Type*} [Field K] [Fintype K]
    (g : K[X]) (hg : Irreducible g) : Nat.card (AdjoinRoot g)ˣ=Nat.card K^g.natDegree-1 := by
  letI : Fact (Irreducible g) := ⟨hg⟩
  letI : FiniteDimensional K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  letI : Finite (AdjoinRoot g) := Finite.of_injective (Module.finBasis K (AdjoinRoot g)).equivFun
    (Module.finBasis K (AdjoinRoot g)).equivFun.injective
  rw [Nat.card_units,Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card]

theorem paired_quotient_units_card {K : Type*} [Field K] [Fintype K]
    (g h : K[X]) (hgm : g.Monic) (hhm : h.Monic) (hgi : Irreducible g) (hhi : Irreducible h)
    (hc : IsCoprime g h) :
    Nat.card (AdjoinRoot (g*h))ˣ=(Nat.card K^g.natDegree-1)*(Nat.card K^h.natDegree-1) := by
  classical
  let v : Fin 2 → K[X] := ![g,h]
  have hm : ∀ i,(v i).Monic := by intro i; fin_cases i <;> assumption
  have hcop : Pairwise (fun i j => IsCoprime (v i) (v j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hc
    · exact hc.symm
    · exact (hij rfl).elim
  have hp := coprime_product_units_card v hm hcop
  have hv : (∏ i,v i)=g*h := by simp [v,Fin.prod_univ_two]
  rw [hv] at hp
  simpa only [v,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    irreducible_quotient_units_card g hgi,irreducible_quotient_units_card h hhi] using hp

/-- The actual scalar-extension quotient of a base irreducible has the fixed/paired
unit weight q^d+1 in odd degree and q^d-1 in even degree. -/
theorem irreducible_base_unit_weight {K : Type*} [Field K] [Fintype K]
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hne : σ≠1)
    (f : (fixedField σ)[X]) (hm : f.Monic) (hi : Irreducible f) :
    Nat.card (AdjoinRoot (f.map (algebraMap (fixedField σ) K)))ˣ=
      (Nat.card (fixedField σ)^f.natDegree-1)*
        (if Odd f.natDegree then Nat.card (fixedField σ)^f.natDegree+1
         else Nat.card (fixedField σ)^f.natDegree-1) := by
  classical
  letI : Fintype (fixedField σ) := Fintype.ofFinite _
  let q := Nat.card (fixedField σ)
  have hK : Nat.card K=q^2 := card_fixedField σ hσ hne
  rcases irreducible_parity_factorization σ hσ hne q hK f hm hi with ⟨ho,hfi⟩ | ⟨he,g,hgm,hgi,hfg,hgne,hdeg⟩
  · rw [if_pos ho,irreducible_quotient_units_card _ hfi,hm.natDegree_map,hK,pow_right_comm]
    have hx : 1≤q^f.natDegree := one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')
    have hh := Nat.sub_add_cancel hx
    have hh2 : q^f.natDegree*q^f.natDegree≥1 := by nlinarith
    have hh3 := Nat.sub_add_cancel hh2
    dsimp only [q] at *
    rw [pow_two]
    nlinarith
  · have hgc : Irreducible (g.map σ.toRingHom) :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv σ).toMulEquiv).mpr hgi
    have hc : IsCoprime g (g.map σ.toRingHom) := by
      apply hgi.coprime_iff_not_dvd.mpr
      intro hd
      exact hgne (Polynomial.eq_of_monic_of_associated hgm (hgm.map _)
        (hgi.associated_of_dvd hgc hd)).symm
    rw [if_neg (Nat.not_odd_iff_even.mpr he),hfg,paired_quotient_units_card g _ hgm (hgm.map _) hgi hgc hc,
      hgm.natDegree_map,hK,←pow_mul,hdeg]

/-- Exact primary weight product for every actual squarefree base polynomial. -/
theorem squarefree_base_unit_weights {K : Type*} [Field K] [Fintype K]
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hne : σ≠1)
    (f : (fixedField σ)[X]) (hm : f.Monic) (hs : Squarefree f) :
    Nat.card (AdjoinRoot (f.map (algebraMap (fixedField σ) K)))ˣ = Nat.card (AdjoinRoot f)ˣ *
      ∏ j : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f,
        (if Odd j.val.natDegree then Nat.card (fixedField σ)^j.val.natDegree+1
         else Nat.card (fixedField σ)^j.val.natDegree-1) := by
  classical
  letI : Fintype (fixedField σ) := Fintype.ofFinite _
  let i := algebraMap (fixedField σ) K
  let g : Mathproof.Problem18BoundaryNormalizedFactors20260930.FactorIndex f → (fixedField σ)[X] := fun j => j.val
  have hgm (j) : (g j).Monic := Mathproof.Problem18BoundaryNormalizedFactors20260930.factor_monic f j
  have hgi (j) : Irreducible (g j) := Mathproof.Problem18BoundaryNormalizedFactors20260930.factor_irreducible f j
  have hcop : Pairwise (fun j k => IsCoprime (g j) (g k)) := by
    intro j k hjk
    apply (hgi j).coprime_iff_not_dvd.mpr
    intro hd
    have ha := ((hgi j).dvd_irreducible_iff_associated (hgi k)).mp hd
    exact hjk (Subtype.ext (Polynomial.eq_of_monic_of_associated (hgm j) (hgm k) ha))
  have hmapcop : Pairwise (fun j k => IsCoprime ((g j).map i) ((g k).map i)) := by
    intro j k hjk
    exact (hcop hjk).map (Polynomial.mapRingHom i)
  have hprod : f.map i=∏ j,(g j).map i := by
    calc
      f.map i=(∏ j,g j).map i := congrArg (fun p => p.map i)
        (Mathproof.Problem18BoundaryNormalizedFactors20260930.factor_product f hm hs)
      _ = _ := map_prod (Polynomial.mapRingHom i) _ _
  have hu := coprime_product_units_card (fun j => (g j).map i) (fun j => (hgm j).map i) hmapcop
  rw [←hprod] at hu
  have hlocal (j) : Nat.card (AdjoinRoot ((g j).map i))ˣ=
      (Nat.card (fixedField σ)^(g j).natDegree-1)*
        (if Odd (g j).natDegree then Nat.card (fixedField σ)^(g j).natDegree+1
         else Nat.card (fixedField σ)^(g j).natDegree-1) :=
    irreducible_base_unit_weight σ hσ hne (g j) (hgm j) (hgi j)
  simp_rw [hlocal] at hu
  rw [Finset.prod_mul_distrib] at hu
  rw [squarefree_quotient_units_card f hm hs]
  exact hu
end
end Mathproof.Problem18UnitaryQuotientWeights20261001
end

