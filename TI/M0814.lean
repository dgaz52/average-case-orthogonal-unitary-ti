/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0781

@[expose] public section
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000

-- Module 609/1686: Mathproof.Meta.Problem18BalancedCrossExponent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Balanced cross constraints replace the isotropic-subspace enumeration in
    the radical branch of the low-rank anchor estimate. -/
namespace Mathproof.Problem18BalancedCrossExponent20260930

/-- Splitting the radical rows into two nearly equal blocks gives exponential
suppression from their cross constraints alone. This is the exponent required
by the fixed-invariant-subspace estimate, with room for integer rounding. -/
theorem balanced_cross_exponent
    (p z r s t : ℝ) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsp : s ≤ p) (hsr : s ≤ r)
    (ht : t = p + z) (hbalance : 0 ≤ z - p) (hclose : z - p ≤ 1)
    (ht4 : 4 ≤ t) (hrt : r ≤ 2 * t) :
    t * r ≤ 16 * ((p - s) * (r - s) + s * z) := by
  by_cases htr : t ≤ r
  · have ha : 0 ≤ (p - s) * (r - z - s) :=
      mul_nonneg (sub_nonneg.mpr hsp) (by linarith)
    have hb : (z - p) ^ 2 ≤ 1 := by nlinarith
    have hc : t * r ≤ 2 * t ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hrt)]
    nlinarith [sq_nonneg t]
  · have hrt' : r ≤ t := le_of_lt (lt_of_not_ge htr)
    have ha := sq_nonneg (2 * s - r)
    have hb := mul_nonneg hbalance hs
    have hc := mul_nonneg hr (show 0 ≤ t - r by linarith)
    have hd := mul_nonneg hr (show 0 ≤ 2 * p - t + 1 by linarith)
    have he := mul_nonneg hr (show 0 ≤ t - 4 by linarith)
    nlinarith

end Mathproof.Problem18BalancedCrossExponent20260930
end

-- Module 610/1686: Mathproof.Meta.Problem18AnchorBalancedCross20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Balanced cross-zero probability for the radical branch -/
namespace Mathproof.Problem18AnchorBalancedCross20260930

open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AnchorCrossEvent20260930
open Mathproof.Problem18AnchorRankStrata20260930

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A balanced split of `t` radical coordinates forces every rank stratum
below the uniform `q^(-floor(t*r/16))` scale. -/
theorem rank_stratum_cross_weight_balanced
    (p z r s t : ℕ) (hsp : s ≤ p) (hsr : s ≤ r)
    (ht : t = p + z) (hpz : p ≤ z) (hzp : z ≤ p + 1)
    (ht4 : 4 ≤ t) (hrt : r ≤ 2 * t) :
    (Nat.card {A : Matrix (Fin p) (Fin r) K // A.rank = s} : ℝ) /
          Fintype.card (Matrix (Fin p) (Fin r) K) *
        ((Fintype.card K : ℝ) ^ (s * z))⁻¹ ≤
      4 * ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹ := by
  let q : ℝ := Fintype.card K
  let E : ℕ := (p - s) * (r - s) + s * z
  have hterm := rank_stratum_cross_weight_bound (K := K)
    p r z s hsp hsr
  have hcross := Mathproof.Problem18BalancedCrossExponent20260930.balanced_cross_exponent
    (p : ℝ) (z : ℝ) (r : ℝ) (s : ℝ) (t : ℝ)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hsp) (by exact_mod_cast hsr)
    (by exact_mod_cast ht)
    (by
      have hpzR : (p : ℝ) ≤ z := by exact_mod_cast hpz
      linarith)
    (by
      have hzpR : (z : ℝ) ≤ p + 1 := by exact_mod_cast hzp
      linarith)
    (by exact_mod_cast ht4) (by exact_mod_cast hrt)
  have hE : (E : ℝ) =
      ((p : ℝ) - s) * ((r : ℝ) - s) + s * z := by
    dsimp only [E]
    push_cast [hsp, hsr]
    rfl
  have hmulR : (t * r : ℝ) ≤ 16 * (E : ℝ) := by
    rw [hE]
    exact hcross
  have hmul : t * r ≤ 16 * E := by exact_mod_cast hmulR
  have hdiv : (t * r) / 16 ≤ E := Nat.div_le_of_le_mul hmul
  have hq : 0 < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by
    have hq2 : (2 : ℝ) ≤ q := by
      dsimp only [q]
      exact_mod_cast Fintype.one_lt_card (α := K)
    linarith
  have hpow : q ^ ((t * r) / 16) ≤ q ^ E :=
    pow_le_pow_right₀ hq1 hdiv
  have hinv : (q ^ E)⁻¹ ≤ (q ^ ((t * r) / 16))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hq _) hpow
  calc
    _ ≤ 4 * (q ^ E)⁻¹ := by simpa only [q, E] using hterm
    _ ≤ 4 * (q ^ ((t * r) / 16))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)

/-- Summing all possible ranks gives the complete cross-zero event bound for
a balanced split of the radical coordinates. -/
theorem cross_rank_sum_balanced
    (p z r t : ℕ) (ht : t = p + z) (hpz : p ≤ z) (hzp : z ≤ p + 1)
    (ht4 : 4 ≤ t) (hrt : r ≤ 2 * t) :
    (∑ s : Fin (min p r + 1),
      (Nat.card {A : Matrix (Fin p) (Fin r) K // A.rank = s.val} : ℝ) /
          Fintype.card (Matrix (Fin p) (Fin r) K) *
        ((Fintype.card K : ℝ) ^ (s.val * z))⁻¹) ≤
      4 * (p + 1) *
        ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹ := by
  have hterm (s : Fin (min p r + 1)) :
      (Nat.card {A : Matrix (Fin p) (Fin r) K // A.rank = s.val} : ℝ) /
            Fintype.card (Matrix (Fin p) (Fin r) K) *
          ((Fintype.card K : ℝ) ^ (s.val * z))⁻¹ ≤
        4 * ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹ := by
    have hsmin : s.val ≤ min p r := by omega
    exact rank_stratum_cross_weight_balanced (K := K)
      p z r s.val t (hsmin.trans (min_le_left _ _))
      (hsmin.trans (min_le_right _ _)) ht hpz hzp ht4 hrt
  calc
    _ ≤ ∑ _s : Fin (min p r + 1),
          4 * ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹ :=
      Finset.sum_le_sum fun s _ => hterm s
    _ = (min p r + 1) *
          (4 * ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹) := by simp
    _ ≤ (p + 1) *
          (4 * ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹) := by
      gcongr
      exact_mod_cast min_le_left p r
    _ = _ := by ring

/-- The actual rectangular cross-zero event obeys the balanced radical-branch
bound. -/
theorem crossZero_probability_balanced
    (p z r t : ℕ) (ht : t = p + z) (hpz : p ≤ z) (hzp : z ≤ p + 1)
    (ht4 : 4 ≤ t) (hrt : r ≤ 2 * t) :
    (Nat.card (CrossZeroPairs (K := K) p r z) : ℝ) /
        Fintype.card
          (Matrix (Fin p) (Fin r) K × Matrix (Fin z) (Fin r) K) ≤
      4 * (p + 1) *
        ((Fintype.card K : ℝ) ^ ((t * r) / 16))⁻¹ := by
  rw [crossZero_probability_eq_rank_sum]
  exact cross_rank_sum_balanced p z r t ht hpz hzp ht4 hrt

end Mathproof.Problem18AnchorBalancedCross20260930
end

-- Module 611/1686: Mathproof.Meta.Problem18AnchorFixedProbability20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Actual fixed-subspace probabilities from the cross-zero bounds -/
namespace Mathproof.Problem18AnchorFixedProbability20260930

open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorCrossEvent20260930
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18AnchorFixedEvent20260930
open Mathproof.Problem18AnchorBalancedCross20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [DecidableEq K]

/-- The division-free event comparison is exactly the corresponding
probability comparison. -/
theorem preservingSample_probability_le_crossZero
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) {k z m : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] V)
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, RightOrthogonalTo B W (rightTestVector E l)) :
    (Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → V × V) ≤
      (Nat.card (CrossZeroPairs (K := K) k (m + m) z) : ℝ) /
        Nat.card
          (Matrix (Fin k) (Fin (m + m)) K ×
            Matrix (Fin z) (Fin (m + m)) K) := by
  have hnat := preservingSample_card_mul_le_crossZero (m := m)
    B hB eps heps W E hE hw hv
  have hsampNat : 0 < Nat.card (Fin m → V × V) := Nat.card_pos
  have hsamp :
      (0 : ℝ) < Nat.card (Fin m → V × V) := by exact_mod_cast hsampNat
  have hmatNat :
      0 < Nat.card
        (Matrix (Fin k) (Fin (m + m)) K ×
          Matrix (Fin z) (Fin (m + m)) K) := Nat.card_pos
  have hmat :
      (0 : ℝ) <
        Nat.card
          (Matrix (Fin k) (Fin (m + m)) K ×
            Matrix (Fin z) (Fin (m + m)) K) := by exact_mod_cast hmatNat
  apply (div_le_div_iff₀ hsamp hmat).2
  exact_mod_cast hnat

/-- Actual fixed-subspace preservation probability in the large orthogonal
complement branch. -/
theorem preservingSample_probability_largeComplement
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) {k z m n : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] V)
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, RightOrthogonalTo B W (rightTestVector E l))
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hzn : n ≤ 4 * z) :
    (Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → V × V) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 8))⁻¹ := by
  calc
    _ ≤ (Nat.card (CrossZeroPairs (K := K) k (m + m) z) : ℝ) /
          Nat.card
            (Matrix (Fin k) (Fin (m + m)) K ×
              Matrix (Fin z) (Fin (m + m)) K) :=
      preservingSample_probability_le_crossZero
        B hB eps heps W E hE hw hv
    _ ≤ _ := by
      simpa only [Nat.card_eq_fintype_card] using
        crossZero_probability_largeComplement (K := K)
          k (m + m) z n hkn hrn hzn

/-- Actual fixed-subspace preservation probability in the balanced radical
branch. -/
theorem preservingSample_probability_balanced
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) {p z m t : ℕ}
    (E : (Fin (p + z) → K) →ₗ[K] V)
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, RightOrthogonalTo B W (rightTestVector E l))
    (ht : t = p + z) (hpz : p ≤ z) (hzp : z ≤ p + 1)
    (ht4 : 4 ≤ t) (hrt : m + m ≤ 2 * t) :
    (Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → V × V) ≤
      4 * (p + 1) *
        ((Fintype.card K : ℝ) ^ ((t * (m + m)) / 16))⁻¹ := by
  calc
    _ ≤ (Nat.card (CrossZeroPairs (K := K) p (m + m) z) : ℝ) /
          Nat.card
            (Matrix (Fin p) (Fin (m + m)) K ×
              Matrix (Fin z) (Fin (m + m)) K) :=
      preservingSample_probability_le_crossZero
        B hB eps heps W E hE hw hv
    _ ≤ _ := by
      simpa only [Nat.card_eq_fintype_card] using
        crossZero_probability_balanced (K := K)
          p z (m + m) t ht hpz hzp ht4 hrt

end Mathproof.Problem18AnchorFixedProbability20260930
end

-- Module 612/1686: Mathproof.Meta.Problem18AnchorFixedSubspace20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Fixed-subspace anchor bounds after choosing adapted coordinates -/
namespace Mathproof.Problem18AnchorFixedSubspace20260930

open scoped BigOperators Matrix
open Module LinearMap Submodule
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorAdaptedSubspace20260930
open Mathproof.Problem18AnchorAdaptedCoordinates20260930
open Mathproof.Problem18AnchorFixedProbability20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [DecidableEq K]

/-- If the nonradical part of the right orthogonal is large, the actual
fixed-`W` preservation probability has the large-complement bound. -/
theorem preservingSample_probability_of_largeComplement
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) (m n k : ℕ)
    (hn : finrank K V = n) (hk : finrank K W = k)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hlarge :
      n ≤ 4 * (n - k - finrank K ↥(W ⊓ (B.orthogonal W)))) :
    (Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → V × V) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 8))⁻¹ := by
  obtain ⟨C, hCO, hWC, hCdim⟩ :=
    exists_orthogonal_complement B W
  have horth := B.finrank_orthogonal hB W
  rw [hn, hk] at horth
  have hz :
      finrank K C =
        n - k - finrank K ↥(W ⊓ (B.orthogonal W)) := by
    omega
  obtain ⟨E, hE, hw, hv⟩ :=
    exists_adaptedCoordinateMap B W C hCO hWC
  have hbound :=
    preservingSample_probability_largeComplement
      B hB eps heps W E hE hw hv
      (n := n)
      (by simpa only [hk] using hkn)
      hrn
      (by simpa only [hz] using hlarge)
  simpa only [hk] using hbound

end Mathproof.Problem18AnchorFixedSubspace20260930
end

-- Module 613/1686: Mathproof.Meta.Problem18AnchorRadicalCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Coordinate blocks inside the radical of a subspace -/
namespace Mathproof.Problem18AnchorRadicalCoordinates20260930

open Module LinearMap Submodule
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18AnchorAdaptedCoordinates20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Any decomposition of the dimension of a subspace `R` into `p+z`
gives an injective coordinate family with both blocks inside `R`. -/
theorem exists_subspaceBlockCoordinateMap
    (B : LinearMap.BilinForm K V) (W R : Submodule K V)
    (hRW : R ≤ W) (hRO : R ≤ B.orthogonal W)
    (p z : ℕ) (ht : finrank K R = p + z) :
    ∃ E : (Fin (p + z) → K) →ₗ[K] V,
      Function.Injective E ∧
      (∀ i, leftTestVector E i ∈ W) ∧
      (∀ l, RightOrthogonalTo B W (rightTestVector E l)) := by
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

end Mathproof.Problem18AnchorRadicalCoordinates20260930
end

-- Module 614/1686: Mathproof.Meta.Problem18AnchorFixedRadical20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Fixed-subspace bound in the radical branch -/
namespace Mathproof.Problem18AnchorFixedRadical20260930

open scoped BigOperators Matrix
open Module LinearMap Submodule
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorAdaptedSubspace20260930
open Mathproof.Problem18AnchorRadicalCoordinates20260930
open Mathproof.Problem18AnchorFixedProbability20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [DecidableEq K]

/-- If the nonradical orthogonal complement is small, split the radical into
two balanced coordinate blocks and apply the balanced cross estimate. -/
theorem preservingSample_probability_of_smallComplement
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) (m n k : ℕ)
    (hn : finrank K V = n) (hk : finrank K W = k)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hr256 : 256 ≤ m + m)
    (hsmall :
      ¬ n ≤ 4 * (n - k - finrank K ↥(W ⊓ (B.orthogonal W)))) :
    (Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → V × V) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
  let R : Submodule K V := W ⊓ B.orthogonal W
  let t := finrank K R
  obtain ⟨C, hCO, hWC, hCdim⟩ :=
    exists_orthogonal_complement B W
  have horth := B.finrank_orthogonal hB W
  rw [hn, hk] at horth
  have hzt : finrank K C + t = n - k := by
    dsimp only [t, R]
    rw [horth] at hCdim
    exact hCdim
  have hz :
      finrank K C =
        n - k - finrank K ↥(W ⊓ (B.orthogonal W)) := by
    dsimp only [t, R] at hzt
    omega
  have hsmallC : 4 * finrank K C < n := by
    rw [hz]
    omega
  have ht_le_k : t ≤ k := by
    rw [← hk]
    exact Submodule.finrank_mono inf_le_left
  have ht4 : 4 ≤ t := by omega
  have hrt : m + m ≤ 2 * t := by omega
  have hk2t : k ≤ 2 * t := by omega
  let p := t / 2
  let z := t - p
  have hsum : t = p + z := by
    dsimp only [p, z]
    omega
  have hpz : p ≤ z := by
    dsimp only [p, z]
    omega
  have hzp : z ≤ p + 1 := by
    dsimp only [p, z]
    omega
  have hRdim : finrank K R = p + z := by
    simpa only [t] using hsum
  obtain ⟨E, hE, hw, hv⟩ :=
    exists_subspaceBlockCoordinateMap B W R inf_le_left inf_le_right
      p z hRdim
  have hbound :=
    preservingSample_probability_balanced
      B hB eps heps W E hE hw hv
      hsum hpz hzp ht4 hrt
  have hmul : k * (m + m) ≤ 2 * (t * (m + m)) := by
    calc
      k * (m + m) ≤ (2 * t) * (m + m) :=
        Nat.mul_le_mul_right (m + m) hk2t
      _ = 2 * (t * (m + m)) := by ring
  have hexp :
      (k * (m + m)) / 32 ≤ (t * (m + m)) / 16 := by
    omega
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by
    have hq2 : (2 : ℝ) ≤ q := by
      dsimp only [q]
      exact_mod_cast Fintype.one_lt_card (α := K)
    linarith
  have hpow :
      q ^ ((k * (m + m)) / 32) ≤
        q ^ ((t * (m + m)) / 16) :=
    pow_le_pow_right₀ hq1 hexp
  have hinv :
      (q ^ ((t * (m + m)) / 16))⁻¹ ≤
        (q ^ ((k * (m + m)) / 32))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hq _) hpow
  have hcoef : (4 : ℝ) * (p + 1) ≤ 4 * (k + 1) := by
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (le_trans (Nat.div_le_self t 2) ht_le_k) 1)
  calc
    _ ≤ 4 * (p + 1) *
        ((Fintype.card K : ℝ) ^ ((t * (m + m)) / 16))⁻¹ := hbound
    _ ≤ 4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
      change (4 * (p + 1) : ℝ) *
          (q ^ ((t * (m + m)) / 16))⁻¹ ≤
        (4 * (k + 1) : ℝ) *
          (q ^ ((k * (m + m)) / 32))⁻¹
      exact mul_le_mul hcoef hinv (by positivity) (by positivity)

end Mathproof.Problem18AnchorFixedRadical20260930
end

-- Module 615/1686: Mathproof.Meta.Problem18AnchorFixedAll20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Uniform fixed-subspace anchor bound in both geometric branches -/
namespace Mathproof.Problem18AnchorFixedAll20260930

open scoped BigOperators Matrix
open Module LinearMap Submodule
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorFixedSubspace20260930
open Mathproof.Problem18AnchorFixedRadical20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [DecidableEq K]

/-- Every fixed subspace of dimension at most half the ambient dimension has
the same uniform anchor-preservation bound, regardless of its radical. -/
theorem preservingSample_probability_fixedSubspace
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) (m n k : ℕ)
    (hn : finrank K V = n) (hk : finrank K W = k)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hr256 : 256 ≤ m + m) :
    (Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → V × V) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
  by_cases hlarge :
      n ≤ 4 * (n - k - finrank K ↥(W ⊓ (B.orthogonal W)))
  · have hbound :=
      preservingSample_probability_of_largeComplement
        B hB eps heps W m n k hn hk hkn hrn hlarge
    let q : ℝ := Fintype.card K
    have hq : 0 < q := by positivity
    have hq1 : (1 : ℝ) ≤ q := by
      have hq2 : (2 : ℝ) ≤ q := by
        dsimp only [q]
        exact_mod_cast Fintype.one_lt_card (α := K)
      linarith
    have hexp :
        (k * (m + m)) / 32 ≤ (k * (m + m)) / 8 := by omega
    have hpow :
        q ^ ((k * (m + m)) / 32) ≤
          q ^ ((k * (m + m)) / 8) :=
      pow_le_pow_right₀ hq1 hexp
    have hinv :
        (q ^ ((k * (m + m)) / 8))⁻¹ ≤
          (q ^ ((k * (m + m)) / 32))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hq _) hpow
    calc
      _ ≤ 4 * (k + 1) *
          ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 8))⁻¹ := hbound
      _ ≤ 4 * (k + 1) *
          ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
        change (4 * (k + 1) : ℝ) *
            (q ^ ((k * (m + m)) / 8))⁻¹ ≤
          (4 * (k + 1) : ℝ) *
            (q ^ ((k * (m + m)) / 32))⁻¹
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
  · exact preservingSample_probability_of_smallComplement
      B hB eps heps W m n k hn hk hkn hrn hr256 hlarge

end Mathproof.Problem18AnchorFixedAll20260930
end

-- Module 616/1686: Mathproof.Meta.Problem18ShiftedInvariantCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ShiftedInvariantCount20260930
open scoped BigOperators
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorHermitian20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorShiftCard20260930
open Problem18MatrixAlgebraClassification20260929
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
local instance : Finite (Module.End K V) :=
  Finite.of_injective (fun T : Module.End K V => (T : V → V)) DFunLike.coe_injective

/-- Actual subspace-preservation count cannot increase under any fixed shift. -/
theorem bilinear_shift_card_le (B : LinearMap.BilinForm K V) (eps : K)
    (W : Submodule K V) (shift : Module.End K V) (m : ℕ) :
    Nat.card {u : Fin m → V×V // Preserves W (bilinearAnchor B eps shift u)}≤
      Nat.card {u : Fin m → V×V // Preserves W (∑j,anchorPair B eps (u j).1 (u j).2)} := by
  classical
  letI : Fintype (Module.End K V) := Fintype.ofFinite _
  exact hyperbolic_shift_submodule_card_le (anchorPairAddHom B eps) m
    (stabilizerAlgebra W).toSubmodule shift

theorem hermitian_shift_card_le [StarRing K] (B : HermitianForm (K := K) (V := V))
    (W : Submodule K V) (shift : Module.End K V) (m : ℕ) :
    Nat.card {u : Fin m → V×V // Preserves W (hermitianAnchor B shift u)}≤
      Nat.card {u : Fin m → V×V // Preserves W (∑j,hermitianAnchorPair B (u j).1 (u j).2)} := by
  classical
  letI : Fintype (Module.End K V) := Fintype.ofFinite _
  exact hyperbolic_shift_submodule_card_le (hermitianAnchorPairAddHom B) m
    (stabilizerAlgebra W).toSubmodule shift

theorem shifted_bilinear_fixed_probability [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (eps : K) (heps : eps^2=1)
    (W : Submodule K V) (shift : Module.End K V) (m : ℕ)
    (hk : 2*Module.finrank K W≤Module.finrank K V)
    (hrn : 2*(m+m)≤Module.finrank K V) (hr : 256≤ m+m) :
    (Nat.card {u : Fin m → V×V // Preserves W (bilinearAnchor B eps shift u)} : ℝ)/
      Nat.card (Fin m → V×V)≤4*(Module.finrank K W+1)*
        ((Fintype.card K : ℝ)^(Module.finrank K W*(m+m)/32))⁻¹ := by
  classical
  have hc := bilinear_shift_card_le B eps W shift m
  have hcr : (Nat.card {u : Fin m → V×V // Preserves W (bilinearAnchor B eps shift u)} : ℝ)≤
      Nat.card {u : Fin m → V×V // Preserves W (∑j,anchorPair B eps (u j).1 (u j).2)} := by
    exact_mod_cast hc
  exact (div_le_div_of_nonneg_right hcr (by positivity)).trans
    (Mathproof.Problem18AnchorFixedAll20260930.preservingSample_probability_fixedSubspace
      B hB eps heps W m (Module.finrank K V) (Module.finrank K W) rfl rfl hk hrn hr)

end Mathproof.Problem18ShiftedInvariantCount20260930
end

-- Module 617/1686: Mathproof.Meta.Problem18BilinearReducibleAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BilinearReducibleAnchor20260930
open scoped BigOperators
open Module
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18WeightedGeometricPreservation20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18EmbeddedFieldUnion20260930
open Mathproof.Problem18ProbabilityAssembly20260930
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
local instance (B : LinearMap.BilinForm K (Fin n → K)) : Nonempty (selfAdjointSpace (RingEquiv.refl K) B) := ⟨0⟩
noncomputable local instance (B : LinearMap.BilinForm K (Fin n → K)) : Fintype (selfAdjointSpace (RingEquiv.refl K) B) := Fintype.ofFinite _
noncomputable local instance (B : LinearMap.BilinForm K (Fin n → K)) (k : ℕ) :
    Fintype (NondegenerateSubspace (RingEquiv.refl K) B k) := Fintype.ofFinite _
noncomputable local instance (B : LinearMap.BilinForm K (Fin n → K)) (k : ℕ) :
    Fintype (Mathproof.Problem18IsotropicSubspaceCount20260930.IsotropicSubspace (RingEquiv.refl K) B k) := Fintype.ofFinite _

abbrev Sample (B : LinearMap.BilinForm K (Fin n → K)) (m : ℕ) :=
  selfAdjointSpace (RingEquiv.refl K) B × (Fin m → (Fin n → K)×(Fin n → K))

def DimensionEvent (B : LinearMap.BilinForm K (Fin n → K)) (eps : K)
    (shift : Module.End K (Fin n → K)) (k : ℕ) (z : Sample B m) : Prop :=
  ∃W : GeometricSubspace (RingEquiv.refl K) B k,
    Preserves (underlying (RingEquiv.refl K) B W) z.1.val ∧
    Preserves (underlying (RingEquiv.refl K) B W) (bilinearAnchor B eps shift z.2)

theorem dimension_event_probability_le
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (eps : K) (hsym : IsEpsilonSymmetric eps B) (shift : Module.End K (Fin n → K))
    (k : ℕ) (hk : 2*k≤n) (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {z : Sample B m // DimensionEvent B eps shift k z} : ℝ)/
      Fintype.card (Sample B m)≤32*(k+1)*(Fintype.card K : ℝ)^k*
        ((Fintype.card K : ℝ)^(k*(m+m)/32))⁻¹ := by
  classical
  have hA := geometric_weighted_bound (RingEquiv.refl K) B eps (fun _ => rfl)
    (by simpa only [RingEquiv.refl_apply,pow_two] using hsym.1) hB
    (fun x y => hsym.2 y x) k hk
  have h := product_exists_probability_le
    (fun W : GeometricSubspace (RingEquiv.refl K) B k =>
      fun T : selfAdjointSpace (RingEquiv.refl K) B => Preserves (underlying (RingEquiv.refl K) B W) T.val)
    (fun W : GeometricSubspace (RingEquiv.refl K) B k =>
      fun u : Fin m → (Fin n → K)×(Fin n → K) =>
        Preserves (underlying (RingEquiv.refl K) B W) (bilinearAnchor B eps shift u))
    (8*(Fintype.card K : ℝ)^k)
    (4*(k+1)*((Fintype.card K : ℝ)^(k*(m+m)/32))⁻¹) (by positivity) hA
    (fun W => by
      have hdim := underlying_finrank (RingEquiv.refl K) B W
      have hh := Mathproof.Problem18ShiftedInvariantCount20260930.shifted_bilinear_fixed_probability
        B hB eps hsym.1 (underlying (RingEquiv.refl K) B W) shift m
        (by simpa only [hdim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hk)
        (by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hrn) hr
      simpa only [hdim,Nat.card_eq_fintype_card] using hh)
  change (Nat.card {z : Sample B m // DimensionEvent B eps shift k z} : ℝ)/
    Fintype.card (Sample B m)≤_ at h
  convert h using 1 <;> ring

theorem all_dimensions_probability_le
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (eps : K) (hsym : IsEpsilonSymmetric eps B) (shift : Module.End K (Fin n → K))
    (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {z : Sample B m // ∃i : Fin (n/2),DimensionEvent B eps shift (i.val+1) z} : ℝ)/
      Fintype.card (Sample B m)≤96*((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
  classical
  let E : Fin (n/2) → Finset (Sample B m) := fun i =>
    Finset.univ.filter (DimensionEvent B eps shift (i.val+1))
  have he : Finset.univ.filter (fun z : Sample B m =>
      ∃i : Fin (n/2),DimensionEvent B eps shift (i.val+1) z)=Finset.univ.biUnion E := by
    ext z; simp [E]
  have hq : (2 : ℝ)≤Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  calc
    _ = ((Finset.univ.biUnion E).card : ℝ)/Fintype.card (Sample B m) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,he]
    _ ≤ ∑i : Fin (n/2),((E i).card : ℝ)/Fintype.card (Sample B m) := family_union_probability_le E
    _ ≤ ∑i : Fin (n/2),32*((i.val+1 : ℕ)+1 : ℝ)*(Fintype.card K : ℝ)^(i.val+1)*
        ((Fintype.card K : ℝ)^((i.val+1)*(m+m)/32))⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [E,Nat.card_eq_fintype_card,Fintype.card_subtype] using
        dimension_event_probability_le B hB eps hsym shift (i.val+1) (by have := i.isLt; omega) hrn hr
    _ ≤ _ := by
      simpa only [←Fin.sum_univ_eq_sum_range] using reducible_sum_le _ hq (m+m) (n/2) hr

end Mathproof.Problem18BilinearReducibleAnchor20260930
end

-- Module 618/1686: Mathproof.Meta.Problem18CommutantRepresentative20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CommutantRepresentative20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930
open Mathproof.Problem18AnchorBilinear20260930
open Problem18MatrixAlgebraClassification20260929
open Problem18FiniteIrreducibleAlgebra20260929

noncomputable def transportInvolution {E L : Type*} [Field E] [Field L]
    (e : E ≃+* L) (σ : E ≃+* E) : L ≃+* L := e.symm.trans (σ.trans e)

theorem transportInvolution_involutive {E L : Type*} [Field E] [Field L]
    (e : E ≃+* L) (σ : E ≃+* E) (hσ : Function.Involutive σ) :
    Function.Involutive (transportInvolution e σ) := by
  intro a
  change e (σ (e.symm (e (σ (e.symm a))))) = a
  rw [e.symm_apply_apply, hσ, e.apply_symm_apply]

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V]
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

/-- Transport the actual full commutant to the single chosen finite-field
representative for its degree; its involution and embedding are explicit outputs. -/
theorem exists_representative_embedding
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (H T : Module.End K V) (hH : IsSelfAdjointFor B H) (hT : IsSelfAdjointFor B T)
    [IsSimpleModule (pairAlgebra H T) V] (eps : K) (hsym : IsEpsilonSymmetric eps B)
    (m : ℕ) [NeZero m] (hm : Module.finrank K (pairCommutant H T) = m) :
    ∃ (σ : FiniteField.Extension K (ringChar K) m ≃+*
          FiniteField.Extension K (ringChar K) m)
      (ρ : FiniteField.Extension K (ringChar K) m →ₐ[K] Module.End K V),
      Function.Involutive σ ∧
      (∀ a : K, σ (algebraMap K _ a) = algebraMap K _ a) ∧
      (∀ a x y, B (ρ a x) y = B x (ρ (σ a) y)) ∧
      (∀ a, Commute (ρ a) H ∧ Commute (ρ a) T) := by
  letI := commutantField (pairAlgebra H T) V
  letI : Finite (pairCommutant H T) := Finite.of_injective
    (fun f : pairCommutant H T => (f : V → V)) DFunLike.coe_injective
  let e := FiniteField.algEquivExtension K (ringChar K) m (pairCommutant H T) hm
  let σ₀ := commutantInvolution B hB H T hH hT eps hsym
  let ρ₀ := commutantAlgHom (pairAlgebra H T)
  let σ := transportInvolution e.toRingEquiv σ₀
  let ρ := ρ₀.comp e.symm.toAlgHom
  refine ⟨σ, ρ, transportInvolution_involutive e.toRingEquiv σ₀
    (commutantAdjoint_involutive B hB H T hH hT eps hsym), ?_, ?_, ?_⟩
  · intro a
    change e (σ₀ (e.symm (algebraMap K _ a))) = algebraMap K _ a
    rw [e.symm.commutes, commutantInvolution_fixes_scalars, e.commutes]
  · intro a x y
    have h := actual_compatible_embedding B hB H T hH hT eps hsym (e.symm a) x y
    change B (ρ₀ (e.symm a) x) y = B x (ρ₀ (e.symm (e (σ₀ (e.symm a)))) y)
    rw [e.symm_apply_apply]
    exact h
  · intro a
    exact (centralizer_adjoin_pair H T (ρ₀ (e.symm a))).mp
      (commutantEquiv (pairAlgebra H T) (e.symm a)).property

end Mathproof.Problem18CommutantRepresentative20260930
end

-- Module 619/1686: Mathproof.Meta.Problem18FiniteFieldInvolutions20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18FiniteFieldInvolutions20260930
variable (E : Type*) [Field E] [Fintype E]

noncomputable def asPrimeAlgEquiv (p : ℕ) [Fact p.Prime] [CharP E p]
    [Algebra (ZMod p) E] (σ : E ≃+* E) : E ≃ₐ[ZMod p] E where
  toRingEquiv := σ
  commutes' a := by
    rw [← ZMod.natCast_zmod_val a]
    simp only [map_natCast]
    exact map_natCast σ a.val

/-- There are at most two involutions on a finite field, including identity;
this is independent of the chosen base field and hence covers Hermitian twists. -/
theorem ring_involution_card_le_two :
    Nat.card {σ : E ≃+* E // Function.Involutive σ} ≤ 2 := by
  classical
  let p := ringChar E
  letI : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  letI : Fintype (E ≃ₐ[ZMod p] E) := Fintype.ofFinite _
  let f : {σ : E ≃+* E // Function.Involutive σ} →
      {g : E ≃ₐ[ZMod p] E // g^2 = 1} := fun σ =>
    ⟨asPrimeAlgEquiv E p σ.1, by
      ext x
      change σ.1 (σ.1 x) = x
      exact σ.2 x⟩
  have hf : Function.Injective f := by
    intro σ τ h
    apply Subtype.ext
    apply RingEquiv.ext
    intro x
    exact congrArg (fun z : {g : E ≃ₐ[ZMod p] E // g^2 = 1} => z.1 x) h
  calc
    _ ≤ Nat.card {g : E ≃ₐ[ZMod p] E // g^2 = 1} := Nat.card_le_card_of_injective f hf
    _ = (Finset.univ.filter (fun g : E ≃ₐ[ZMod p] E => g^2=1)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ 2 := IsCyclic.card_pow_eq_one_le (by decide)

end Mathproof.Problem18FiniteFieldInvolutions20260930
end

-- Module 620/1686: Mathproof.Meta.Problem18BoundedCommutantRepresentative20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BoundedCommutantRepresentative20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930
open Mathproof.Problem18CommutantRepresentative20260930
open Mathproof.Problem18AnchorBilinear20260930
open Problem18MatrixAlgebraClassification20260929
open Problem18FiniteIrreducibleAlgebra20260929
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V]
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

/-- Every actual proper irreducible self-adjoint pair is covered by one of the
chosen field representatives in degrees 2 through dim V. -/
theorem proper_irreducible_covered
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (H T : Module.End K V) (hH : IsSelfAdjointFor B H) (hT : IsSelfAdjointFor B T)
    [IsSimpleModule (pairAlgebra H T) V] (eps : K) (hsym : IsEpsilonSymmetric eps B)
    (hproper : pairAlgebra H T ≠ ⊤) :
    ∃ (m : ℕ) (hpos : 0 < m),
      letI : NeZero m := ⟨Nat.ne_of_gt hpos⟩
      2 ≤ m ∧ m ≤ Module.finrank K V ∧
      ∃ (σ : FiniteField.Extension K (ringChar K) m ≃+*
          FiniteField.Extension K (ringChar K) m)
        (ρ : FiniteField.Extension K (ringChar K) m →ₐ[K] Module.End K V),
        Function.Involutive σ ∧
        (∀ a : K, σ (algebraMap K _ a) = algebraMap K _ a) ∧
        (∀ a x y, B (ρ a x) y = B x (ρ (σ a) y)) ∧
        (∀ a, Commute (ρ a) H ∧ Commute (ρ a) T) := by
  letI : Nontrivial V := IsSimpleModule.nontrivial (pairAlgebra H T) V
  letI := commutantField (pairAlgebra H T) V
  letI : Finite (pairCommutant H T) := Finite.of_injective
    (fun f : pairCommutant H T => (f : V → V)) DFunLike.coe_injective
  have hp : 0 < Module.finrank K (pairCommutant H T) := Module.finrank_pos
  have hv : 0 < Module.finrank K V := Module.finrank_pos
  have hd := commutant_degree_dvd (pairAlgebra H T)
  have hn : Module.finrank K (pairCommutant H T) ≠ 1 :=
    commutant_degree_ne_one (pairAlgebra H T) hproper
  have htwo : 2 ≤ Module.finrank K (pairCommutant H T) := by omega
  refine ⟨Module.finrank K (pairCommutant H T), hp, ?_⟩
  letI : NeZero (Module.finrank K (pairCommutant H T)) := ⟨Nat.ne_of_gt hp⟩
  refine ⟨htwo, Nat.le_of_dvd hv hd, ?_⟩
  exact exists_representative_embedding B hB H T hH hT eps hsym _ rfl

end Mathproof.Problem18BoundedCommutantRepresentative20260930
end

-- Module 621/1686: Mathproof.Meta.Problem18HermitianCommutantCoverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18HermitianCommutantCoverage20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18HermitianAdjoint20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra pairCommutant)
open Mathproof.Problem18CommutantRepresentative20260930
open Problem18MatrixAlgebraClassification20260929
open Problem18FiniteIrreducibleAlgebra20260929
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V]
variable (B : HermitianForm (K := K) (V := V)) (hB : B.SeparatingLeft)
  (H T : Module.End K V) (hH : HermitianSelfAdjoint B H) (hT : HermitianSelfAdjoint B T)

noncomputable def commutantAdjoint (f : pairCommutant H T) : pairCommutant H T :=
  (commutantEquiv (pairAlgebra H T)).symm
    ⟨adjoint B hB (commutantAlgHom (pairAlgebra H T) f),
      full_commutant_adjoint_stable B hB H T hH hT _
        (commutantEquiv (pairAlgebra H T) f).property⟩

theorem embed_commutantAdjoint (f : pairCommutant H T) :
    commutantAlgHom (pairAlgebra H T) (commutantAdjoint B hB H T hH hT f) =
      adjoint B hB (commutantAlgHom (pairAlgebra H T) f) := by
  ext x
  rfl

theorem commutantAdjoint_involutive (hsym : B.IsSymm) :
    Function.Involutive (commutantAdjoint B hB H T hH hT) := by
  intro f
  apply commutantAlgHom_injective (pairAlgebra H T)
  rw [embed_commutantAdjoint, embed_commutantAdjoint, adjoint_involutive B hB hsym]

noncomputable def commutantInvolution [IsSimpleModule (pairAlgebra H T) V]
    (hsym : B.IsSymm) : pairCommutant H T ≃+* pairCommutant H T where
  toFun := commutantAdjoint B hB H T hH hT
  invFun := commutantAdjoint B hB H T hH hT
  left_inv := commutantAdjoint_involutive B hB H T hH hT hsym
  right_inv := commutantAdjoint_involutive B hB H T hH hT hsym
  map_add' f g := by
    apply commutantAlgHom_injective (pairAlgebra H T)
    rw [embed_commutantAdjoint, map_add, adjoint_add, map_add,
      embed_commutantAdjoint, embed_commutantAdjoint]
  map_mul' f g := by
    apply commutantAlgHom_injective (pairAlgebra H T)
    rw [embed_commutantAdjoint, map_mul, adjoint_mul, map_mul,
      ← embed_commutantAdjoint, ← embed_commutantAdjoint]
    rw [← map_mul, ← map_mul, commutant_mul_comm]

theorem commutantInvolution_on_scalars [IsSimpleModule (pairAlgebra H T) V]
    (hsym : B.IsSymm) (a : K) :
    commutantInvolution B hB H T hH hT hsym (algebraMap K (pairCommutant H T) a) =
      algebraMap K (pairCommutant H T) (star a) := by
  apply commutantAlgHom_injective (pairAlgebra H T)
  change commutantAlgHom (pairAlgebra H T) (commutantAdjoint B hB H T hH hT _) = _
  rw [embed_commutantAdjoint, AlgHom.commutes, adjoint_scalar, AlgHom.commutes]

theorem actual_compatible_embedding [IsSimpleModule (pairAlgebra H T) V]
    (hsym : B.IsSymm) :
    ∀ a x y, B (commutantAlgHom (pairAlgebra H T) a x) y =
      B x (commutantAlgHom (pairAlgebra H T)
        (commutantInvolution B hB H T hH hT hsym a) y) := by
  intro a x y
  have h := adjoint_spec B hB
    (commutantAlgHom (pairAlgebra H T) (commutantAdjoint B hB H T hH hT a)) x y
  rw [← embed_commutantAdjoint B hB H T hH hT,
    commutantAdjoint_involutive B hB H T hH hT hsym] at h
  exact h

variable [Fintype K]
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

include hB hH hT in
theorem exists_representative_embedding [IsSimpleModule (pairAlgebra H T) V]
    (hsym : B.IsSymm) (m : ℕ) [NeZero m]
    (hm : Module.finrank K (pairCommutant H T) = m) :
    ∃ (σ : FiniteField.Extension K (ringChar K) m ≃+*
          FiniteField.Extension K (ringChar K) m)
      (ρ : FiniteField.Extension K (ringChar K) m →ₐ[K] Module.End K V),
      Function.Involutive σ ∧
      (∀ a : K, σ (algebraMap K _ a) = algebraMap K _ (star a)) ∧
      (∀ a x y, B (ρ a x) y = B x (ρ (σ a) y)) ∧
      (∀ a, Commute (ρ a) H ∧ Commute (ρ a) T) := by
  letI := commutantField (pairAlgebra H T) V
  letI : Finite (pairCommutant H T) := Finite.of_injective
    (fun f : pairCommutant H T => (f : V → V)) DFunLike.coe_injective
  let e := FiniteField.algEquivExtension K (ringChar K) m (pairCommutant H T) hm
  let σ₀ := commutantInvolution B hB H T hH hT hsym
  let ρ₀ := commutantAlgHom (pairAlgebra H T)
  let σ := transportInvolution e.toRingEquiv σ₀
  let ρ := ρ₀.comp e.symm.toAlgHom
  refine ⟨σ, ρ, transportInvolution_involutive e.toRingEquiv σ₀
    (commutantAdjoint_involutive B hB H T hH hT hsym), ?_, ?_, ?_⟩
  · intro a
    change e (σ₀ (e.symm (algebraMap K _ a))) = algebraMap K _ (star a)
    rw [e.symm.commutes, commutantInvolution_on_scalars, e.commutes]
  · intro a x y
    have h := actual_compatible_embedding B hB H T hH hT hsym (e.symm a) x y
    change B (ρ₀ (e.symm a) x) y = B x (ρ₀ (e.symm (e (σ₀ (e.symm a)))) y)
    rw [e.symm_apply_apply]
    exact h
  · intro a
    exact (centralizer_adjoin_pair H T (ρ₀ (e.symm a))).mp
      (commutantEquiv (pairAlgebra H T) (e.symm a)).property

include hB hH hT in
theorem proper_irreducible_covered [IsSimpleModule (pairAlgebra H T) V]
    (hsym : B.IsSymm) (hproper : pairAlgebra H T ≠ ⊤) :
    ∃ (m : ℕ) (hpos : 0 < m),
      letI : NeZero m := ⟨Nat.ne_of_gt hpos⟩
      2 ≤ m ∧ m ≤ Module.finrank K V ∧
      ∃ (σ : FiniteField.Extension K (ringChar K) m ≃+*
          FiniteField.Extension K (ringChar K) m)
        (ρ : FiniteField.Extension K (ringChar K) m →ₐ[K] Module.End K V),
        Function.Involutive σ ∧
        (∀ a : K, σ (algebraMap K _ a) = algebraMap K _ (star a)) ∧
        (∀ a x y, B (ρ a x) y = B x (ρ (σ a) y)) ∧
        (∀ a, Commute (ρ a) H ∧ Commute (ρ a) T) := by
  letI : Nontrivial V := IsSimpleModule.nontrivial (pairAlgebra H T) V
  letI := commutantField (pairAlgebra H T) V
  letI : Finite (pairCommutant H T) := Finite.of_injective
    (fun f : pairCommutant H T => (f : V → V)) DFunLike.coe_injective
  have hp : 0 < Module.finrank K (pairCommutant H T) := Module.finrank_pos
  have hv : 0 < Module.finrank K V := Module.finrank_pos
  have hd := commutant_degree_dvd (pairAlgebra H T)
  have hn : Module.finrank K (pairCommutant H T) ≠ 1 :=
    commutant_degree_ne_one (pairAlgebra H T) hproper
  have htwo : 2 ≤ Module.finrank K (pairCommutant H T) := by omega
  refine ⟨Module.finrank K (pairCommutant H T), hp, ?_⟩
  letI : NeZero (Module.finrank K (pairCommutant H T)) := ⟨Nat.ne_of_gt hp⟩
  refine ⟨htwo, Nat.le_of_dvd hv hd, ?_⟩
  exact exists_representative_embedding B hB H T hH hT hsym _ rfl

end Mathproof.Problem18HermitianCommutantCoverage20260930
end

-- Module 622/1686: Mathproof.Meta.Problem18FieldInvolutionUnion20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18FieldInvolutionUnion20260930
open scoped BigOperators Matrix
open Mathproof.Problem18EmbeddedFieldUnion20260930
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18ProbabilityAssembly20260930
open Mathproof.Problem18FiniteFieldInvolutions20260930
variable (K : Type*) [Field K] [Fintype K]
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
abbrev Extension (i : ℕ) := FiniteField.Extension K (ringChar K) (i+1)
local instance extensionAutFinite (i : ℕ) : Finite (Extension K i ≃+* Extension K i) :=
  Finite.of_injective (fun σ : Extension K i ≃+* Extension K i => (σ : _ → _))
    DFunLike.coe_injective

abbrev Twists (τ : K ≃+* K) (i : ℕ) :=
  {σ : Extension K i ≃+* Extension K i // Function.Involutive σ ∧
    ∀ a : K, σ (algebraMap K _ a) = algebraMap K _ (τ a)}
abbrev Degree (n : ℕ) := {i : Fin n // 0 < i.val}
abbrev Index (τ : K ≃+* K) (n : ℕ) := (i : Degree n) × Twists K τ i.val.val

theorem twists_card_le_two (τ : K ≃+* K) (i : ℕ) : Nat.card (Twists K τ i) ≤ 2 := by
  letI : Fintype (Extension K i) := Fintype.ofFinite _
  let f : Twists K τ i → {σ : Extension K i ≃+* Extension K i // Function.Involutive σ} :=
    fun σ => ⟨σ.val,σ.property.1⟩
  exact (Nat.card_le_card_of_injective f (by intro σ π h; exact Subtype.ext (show σ.val = π.val from congrArg (fun z : {σ : Extension K i ≃+* Extension K i // Function.Involutive σ} => z.val) h))).trans
    (ring_involution_card_le_two (Extension K i))

theorem index_card_le (τ : K ≃+* K) (n : ℕ) : Nat.card (Index K τ n) ≤ 2*n := by
  classical
  letI : Fintype (Degree n) := Fintype.ofFinite _
  have hi : Nat.card (Degree n) ≤ n := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      (Nat.card_le_card_of_injective (Subtype.val : Degree n → Fin n) Subtype.val_injective)
  calc
    _ = ∑ i : Degree n, Nat.card (Twists K τ i.val.val) := Nat.card_sigma
    _ ≤ ∑ _i : Degree n, 2 := Finset.sum_le_sum (fun i _ => twists_card_le_two K τ i.val.val)
    _ = 2*Nat.card (Degree n) := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]
    _ ≤ 2*n := Nat.mul_le_mul_left 2 hi

theorem finite_union_probability_le {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Finite I]
    (P : I → Ω → Prop) (δ : ℝ)
    (h : ∀ i, (Nat.card {x : Ω // P i x} : ℝ)/Fintype.card Ω ≤ δ) :
    (Nat.card {x : Ω // ∃ i, P i x} : ℝ)/Fintype.card Ω ≤ Nat.card I*δ := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  let A : I → Finset Ω := fun i => Finset.univ.filter (P i)
  have heq : Finset.univ.filter (fun x : Ω => ∃ i, P i x) = Finset.univ.biUnion A := by
    ext x
    simp [A]
  calc
    _ = ((Finset.univ.biUnion A).card : ℝ)/Fintype.card Ω := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,heq]
    _ ≤ ∑ i : I, ((A i).card : ℝ)/Fintype.card Ω := family_union_probability_le A
    _ ≤ ∑ _i : I, δ := Finset.sum_le_sum (fun i _ => by
      simpa only [A,Nat.card_eq_fintype_card,Fintype.card_subtype] using h i)
    _ = _ := by simp [Nat.card_eq_fintype_card]

variable {K} {n r : ℕ}

end Mathproof.Problem18FieldInvolutionUnion20260930
end

-- Module 623/1686: Mathproof.Meta.Problem18IndexedCommutantCoverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IndexedCommutantCoverage20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18FieldInvolutionUnion20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

theorem bilinear_covered (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (H T : Module.End K (Fin n → K)) (hH : IsSelfAdjointFor B H) (hT : IsSelfAdjointFor B T)
    [IsSimpleModule (pairAlgebra H T) (Fin n → K)]
    (eps : K) (hsym : IsEpsilonSymmetric eps B) (hp : pairAlgebra H T≠⊤) :
    ∃ i : Index K (RingEquiv.refl K) n,
      ∃ ρ : CompatibleEmbedding i.2.val (fun x y => B x y),
        ∀ a, Commute (ρ.val a) H ∧ Commute (ρ.val a) T := by
  obtain ⟨m,hpos,hmin,hmax,σ,ρ,hinv,hscalar,hcompat,hcomm⟩ :=
    Mathproof.Problem18BoundedCommutantRepresentative20260930.proper_irreducible_covered
      B hB H T hH hT eps hsym hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
  let i : Degree n := ⟨⟨k,by omega⟩,by change 0<k; omega⟩
  exact ⟨⟨i,⟨σ,hinv,hscalar⟩⟩,⟨ρ,hcompat⟩,hcomm⟩

theorem hermitian_covered [StarRing K]
    (B : HermitianForm (K := K) (V := Fin n → K)) (hB : B.SeparatingLeft) (hsym : B.IsSymm)
    (H T : Module.End K (Fin n → K)) (hH : HermitianSelfAdjoint B H) (hT : HermitianSelfAdjoint B T)
    [IsSimpleModule (pairAlgebra H T) (Fin n → K)] (hp : pairAlgebra H T≠⊤) :
    ∃ i : Index K (starRingAut : K ≃+* K) n,
      ∃ ρ : CompatibleEmbedding i.2.val (fun x y => B x y),
        ∀ a, Commute (ρ.val a) H ∧ Commute (ρ.val a) T := by
  obtain ⟨m,hpos,hmin,hmax,σ,ρ,hinv,hscalar,hcompat,hcomm⟩ :=
    Mathproof.Problem18HermitianCommutantCoverage20260930.proper_irreducible_covered
      B hB H T hH hT hsym hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
  let i : Degree n := ⟨⟨k,by omega⟩,by change 0<k; omega⟩
  exact ⟨⟨i,⟨σ,hinv,hscalar⟩⟩,⟨ρ,hcompat⟩,hcomm⟩

end Mathproof.Problem18IndexedCommutantCoverage20260930
end

-- Module 624/1686: Mathproof.Meta.Problem18ShiftedCommutingAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ShiftedCommutingAnchor20260930
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorHermitian20260930
open Mathproof.Problem18EmbeddedFieldUnion20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18AnchorShiftCard20260930
variable {K E V : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V]

def commutingSubmodule (ρ : E →ₐ[K] Module.End K V) : Submodule K (Module.End K V) where
  carrier := {f | ∀ a x, f (ρ a x)=ρ a (f x)}
  zero_mem' := by intro a x; simp
  add_mem' := by
    intro f g hf hg a x
    simp only [LinearMap.add_apply,map_add]
    exact congrArg₂ (· + ·) (hf a x) (hg a x)
  smul_mem' := by
    intro c f hf a x
    simp only [LinearMap.smul_apply,map_smul]
    exact congrArg (c • ·) (hf a x)

variable [Fintype K] [Fintype E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  {n m : ℕ}

theorem shifted_bilinear_commuting_probability_le
    (ρ : E →ₐ[K] Module.End K (Fin n → K))
    (he : 2 ≤ Module.finrank K E) (hrn : 2*(m+m) ≤ n)
    (eps : K) (heps : eps≠0) (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (shift : Module.End K (Fin n → K)) :
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      ∀ a x, bilinearAnchor G.toBilin' eps shift u (ρ a x)=
        ρ a (bilinearAnchor G.toBilin' eps shift u x)} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) ≤
      4*((m+m)+5)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹ := by
  classical
  letI : Finite (Module.End K (Fin n → K)) := Finite.of_injective
    (fun f : Module.End K (Fin n → K) => (f : _ → _)) DFunLike.coe_injective
  letI : Fintype (Module.End K (Fin n → K)) := Fintype.ofFinite _
  have hc := hyperbolic_shift_submodule_card_le
    (anchorPairAddHom G.toBilin' eps) m (commutingSubmodule ρ) shift
  have hp : (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      ∀ a x, bilinearAnchor G.toBilin' eps shift u (ρ a x)=
        ρ a (bilinearAnchor G.toBilin' eps shift u x)} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) ≤
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      (∑ j,anchorPair G.toBilin' eps (u j).1 (u j).2) ∈ commutingSubmodule ρ} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc
  refine hp.trans ?_
  rw [paired_gram_event_probability eps G (fun f => f∈commutingSubmodule ρ)]
  simpa [commutingSubmodule] using embedding_gram_commuting_probability_le ρ he hrn
    (hyperbolicMetric m eps) (hyperbolicMetric_det_ne_zero m eps heps) G hG

theorem shifted_hermitian_commuting_probability_le [StarRing K]
    (ρ : E →ₐ[K] Module.End K (Fin n → K))
    (he : 2 ≤ Module.finrank K E) (hrn : 2*(m+m) ≤ n)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (shift : Module.End K (Fin n → K)) :
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      ∀ a x, hermitianAnchor (matrixHermitianForm G) shift u (ρ a x)=
        ρ a (hermitianAnchor (matrixHermitianForm G) shift u x)} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) ≤
      4*((m+m)+5)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹ := by
  classical
  letI : Finite (Module.End K (Fin n → K)) := Finite.of_injective
    (fun f : Module.End K (Fin n → K) => (f : _ → _)) DFunLike.coe_injective
  letI : Fintype (Module.End K (Fin n → K)) := Fintype.ofFinite _
  have hc := hyperbolic_shift_submodule_card_le
    (hermitianAnchorPairAddHom (matrixHermitianForm G)) m (commutingSubmodule ρ) shift
  have hp : (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      ∀ a x, hermitianAnchor (matrixHermitianForm G) shift u (ρ a x)=
        ρ a (hermitianAnchor (matrixHermitianForm G) shift u x)} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) ≤
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      (∑ j,hermitianAnchorPair (matrixHermitianForm G) (u j).1 (u j).2) ∈ commutingSubmodule ρ} : ℝ)/
      Fintype.card (Fin m → (Fin n → K)×(Fin n → K)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc
  refine hp.trans ?_
  rw [paired_hermitian_gram_event_probability G (fun f => f∈commutingSubmodule ρ)]
  simpa [commutingSubmodule] using embedding_hermitian_gram_commuting_probability_le ρ he hrn
    (hyperbolicMetric m (1:K)) (hyperbolicMetric_det_ne_zero m 1 one_ne_zero) G hG

end Mathproof.Problem18ShiftedCommutingAnchor20260930
end

-- Module 625/1686: Mathproof.Meta.Problem18ShiftedFieldUnion20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ShiftedFieldUnion20260930
open scoped BigOperators Matrix
open Mathproof.Problem18ShiftedCommutingAnchor20260930
open Mathproof.Problem18EmbeddedFieldUnion20260930
open Mathproof.Problem18WeightedCommutant20260930
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E]
  [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] {n m : ℕ}

/-- Actual union over all compatible embeddings for a fixed extension and involution. -/
theorem compatible_embedding_shifted_pair_probability_le
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E)) (hσ : Function.Involutive σ)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x=eps*τ (B x y))
    {S : Type*} [Fintype S] [Nonempty S]
    (sample : S → Module.End K (Fin n → K)) (hinj : Function.Injective sample)
    (hself : ∀ s x y, B (sample s x) y=B x (sample s y))
    (hsize : (Fintype.card K : ℝ)^(n.choose 2) ≤ Fintype.card S)
    (he : 2 ≤ Module.finrank K E) (hrn : 2*(m+m) ≤ n)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (shift : Module.End K (Fin n → K)) (anchorEps : K) (hEps : anchorEps≠0) :
    (Nat.card {z : S×(Fin m → (Fin n → K)×(Fin n → K)) //
      ∃ ρ : CompatibleEmbedding σ (fun x y => B x y),
        (∀ a x, sample z.1 (ρ.1 a x)=ρ.1 a (sample z.1 x)) ∧
        (∀ a x, bilinearAnchor G.toBilin' anchorEps shift z.2 (ρ.1 a x)=
          ρ.1 a (bilinearAnchor G.toBilin' anchorEps shift z.2 x))} : ℝ)/
      Fintype.card (S×(Fin m → (Fin n → K)×(Fin n → K))) ≤
      64*((m+m)+5)*(Fintype.card K : ℝ)^(2*n)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹ := by
  classical
  letI := Fintype.ofFinite (CompatibleEmbedding σ (fun x y => B x y))
  have h := product_exists_probability_le
    (fun ρ : CompatibleEmbedding σ (fun x y => B x y) =>
      fun s : S => ∀ a x, sample s (ρ.1 a x)=ρ.1 a (sample s x))
    (fun ρ : CompatibleEmbedding σ (fun x y => B x y) =>
      fun X : (Fin m → (Fin n → K)×(Fin n → K)) => ∀ a x,
        bilinearAnchor G.toBilin' anchorEps shift X (ρ.1 a x)=ρ.1 a (bilinearAnchor G.toBilin' anchorEps shift X x))
    (16*(Fintype.card K : ℝ)^(2*n))
    (4*((m+m)+5)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹) (by positivity)
    (weighted_commuting_probability_bound τ σ eps hcompat hσ B hB hsym sample hinj hself hsize)
    (fun ρ => shifted_bilinear_commuting_probability_le ρ.1 he hrn anchorEps hEps G hG shift)
  convert h using 1 <;> ring

/-- The corresponding actual Hermitian product-sample event. -/
theorem compatible_embedding_shifted_hermitian_pair_probability_le [StarRing K]
    (τ : K ≃+* K) (σ : E ≃+* E) (eps : K)
    (hcompat : (algebraMap K E).comp (τ : K →+* K) =
      (σ : E →+* E).comp (algebraMap K E)) (hσ : Function.Involutive σ)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x=eps*τ (B x y))
    {S : Type*} [Fintype S] [Nonempty S]
    (sample : S → Module.End K (Fin n → K)) (hinj : Function.Injective sample)
    (hself : ∀ s x y, B (sample s x) y=B x (sample s y))
    (hsize : (Fintype.card K : ℝ)^(n.choose 2) ≤ Fintype.card S)
    (he : 2 ≤ Module.finrank K E) (hrn : 2*(m+m) ≤ n)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (shift : Module.End K (Fin n → K)) :
    (Nat.card {z : S×(Fin m → (Fin n → K)×(Fin n → K)) //
      ∃ ρ : CompatibleEmbedding σ (fun x y => B x y),
        (∀ a x, sample z.1 (ρ.1 a x)=ρ.1 a (sample z.1 x)) ∧
        (∀ a x, hermitianAnchor (matrixHermitianForm G) shift z.2 (ρ.1 a x)=
          ρ.1 a (hermitianAnchor (matrixHermitianForm G) shift z.2 x))} : ℝ)/
      Fintype.card (S×(Fin m → (Fin n → K)×(Fin n → K))) ≤
      64*((m+m)+5)*(Fintype.card K : ℝ)^(2*n)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹ := by
  classical
  letI := Fintype.ofFinite (CompatibleEmbedding σ (fun x y => B x y))
  have h := product_exists_probability_le
    (fun ρ : CompatibleEmbedding σ (fun x y => B x y) =>
      fun s : S => ∀ a x, sample s (ρ.1 a x)=ρ.1 a (sample s x))
    (fun ρ : CompatibleEmbedding σ (fun x y => B x y) =>
      fun X : (Fin m → (Fin n → K)×(Fin n → K)) => ∀ a x,
        hermitianAnchor (matrixHermitianForm G) shift X (ρ.1 a x)=ρ.1 a (hermitianAnchor (matrixHermitianForm G) shift X x))
    (16*(Fintype.card K : ℝ)^(2*n))
    (4*((m+m)+5)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹) (by positivity)
    (weighted_commuting_probability_bound τ σ eps hcompat hσ B hB hsym sample hinj hself hsize)
    (fun ρ => shifted_hermitian_commuting_probability_le ρ.1 he hrn G hG shift)
  convert h using 1 <;> ring

open Mathproof.Problem18FieldInvolutionUnion20260930
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
local instance extensionAutFinite (i : ℕ) : Finite (Extension K i ≃+* Extension K i) :=
  Finite.of_injective (fun σ : Extension K i ≃+* Extension K i => (σ : _ → _))
    DFunLike.coe_injective

theorem all_fields_shifted_probability_le
    (τ : K ≃+* K) (eps : K)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x=eps*τ (B x y))
    {S : Type*} [Fintype S] [Nonempty S]
    (sample : S → Module.End K (Fin n → K)) (hinj : Function.Injective sample)
    (hself : ∀ s x y, B (sample s x) y=B x (sample s y))
    (hsize : (Fintype.card K : ℝ)^(n.choose 2) ≤ Fintype.card S)
    (hr : 256 ≤ m+m) (hrn : 2*(m+m) ≤ n)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (shift : Module.End K (Fin n → K)) (anchorEps : K) (hEps : anchorEps≠0) :
    (Nat.card {z : S×(Fin m → (Fin n → K)×(Fin n → K)) //
      ∃ i : Index K τ n,
      ∃ ρ : CompatibleEmbedding i.2.val (fun x y => B x y),
        (∀ a x, sample z.1 (ρ.1 a x)=ρ.1 a (sample z.1 x)) ∧
        (∀ a x, bilinearAnchor G.toBilin' anchorEps shift z.2 (ρ.1 a x)=
          ρ.1 a (bilinearAnchor G.toBilin' anchorEps shift z.2 x))} : ℝ)/
      Fintype.card (S×(Fin m → (Fin n → K)×(Fin n → K))) ≤
      256*((Fintype.card K : ℝ)^(m+m))⁻¹ := by
  classical
  let δ := 64*((m+m)+5)*(Fintype.card K : ℝ)^(2*n)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have h := finite_union_probability_le
    (fun (i : Index K τ n) (z : S×(Fin m → (Fin n → K)×(Fin n → K))) =>
      ∃ ρ : CompatibleEmbedding i.2.val (fun x y => B x y),
        (∀ a x, sample z.1 (ρ.1 a x)=ρ.1 a (sample z.1 x)) ∧
        (∀ a x, bilinearAnchor G.toBilin' anchorEps shift z.2 (ρ.1 a x)=
          ρ.1 a (bilinearAnchor G.toBilin' anchorEps shift z.2 x))) δ (fun i => ?_)
  · have hc : (Nat.card (Index K τ n) : ℝ) ≤ 2*n := by exact_mod_cast index_card_le K τ n
    refine h.trans ((mul_le_mul_of_nonneg_right hc hδ).trans ?_)
    simpa only [δ,Nat.cast_add] using Mathproof.Problem18IrreducibleUnionNumerics20260930.degree_involution_union_bound
      (Fintype.card K) (by exact_mod_cast Fintype.one_lt_card (α := K)) n (m+m) hr hrn
  · letI : Fintype (Extension K i.1.val.val) := Fintype.ofFinite _
    have he : 2 ≤ Module.finrank K (Extension K i.1.val.val) := by
      rw [FiniteField.finrank_extension]
      have := i.1.property
      omega
    have hc : (algebraMap K (Extension K i.1.val.val)).comp (τ : K →+* K) =
        i.2.val.toRingHom.comp (algebraMap K _) := by
      ext a
      exact (i.2.property.2 a).symm
    exact compatible_embedding_shifted_pair_probability_le τ i.2.val eps hc i.2.property.1
      B hB hsym sample hinj hself hsize he hrn G hG shift anchorEps hEps

theorem all_fields_shifted_hermitian_probability_le [StarRing K]
    (τ : K ≃+* K) (eps : K)
    (B : (Fin n → K) →ₛₗ[(τ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x=eps*τ (B x y))
    {S : Type*} [Fintype S] [Nonempty S]
    (sample : S → Module.End K (Fin n → K)) (hinj : Function.Injective sample)
    (hself : ∀ s x y, B (sample s x) y=B x (sample s y))
    (hsize : (Fintype.card K : ℝ)^(n.choose 2) ≤ Fintype.card S)
    (hr : 256 ≤ m+m) (hrn : 2*(m+m) ≤ n)
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (shift : Module.End K (Fin n → K)) :
    (Nat.card {z : S×(Fin m → (Fin n → K)×(Fin n → K)) //
      ∃ i : Index K τ n,
      ∃ ρ : CompatibleEmbedding i.2.val (fun x y => B x y),
        (∀ a x, sample z.1 (ρ.1 a x)=ρ.1 a (sample z.1 x)) ∧
        (∀ a x, hermitianAnchor (matrixHermitianForm G) shift z.2 (ρ.1 a x)=
          ρ.1 a (hermitianAnchor (matrixHermitianForm G) shift z.2 x))} : ℝ)/
      Fintype.card (S×(Fin m → (Fin n → K)×(Fin n → K))) ≤
      256*((Fintype.card K : ℝ)^(m+m))⁻¹ := by
  classical
  let δ := 64*((m+m)+5)*(Fintype.card K : ℝ)^(2*n)*((Fintype.card K : ℝ)^(n*(m+m)/8))⁻¹
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have h := finite_union_probability_le
    (fun (i : Index K τ n) (z : S×(Fin m → (Fin n → K)×(Fin n → K))) =>
      ∃ ρ : CompatibleEmbedding i.2.val (fun x y => B x y),
        (∀ a x, sample z.1 (ρ.1 a x)=ρ.1 a (sample z.1 x)) ∧
        (∀ a x, hermitianAnchor (matrixHermitianForm G) shift z.2 (ρ.1 a x)=
          ρ.1 a (hermitianAnchor (matrixHermitianForm G) shift z.2 x))) δ (fun i => ?_)
  · have hc : (Nat.card (Index K τ n) : ℝ) ≤ 2*n := by exact_mod_cast index_card_le K τ n
    refine h.trans ((mul_le_mul_of_nonneg_right hc hδ).trans ?_)
    simpa only [δ,Nat.cast_add] using Mathproof.Problem18IrreducibleUnionNumerics20260930.degree_involution_union_bound
      (Fintype.card K) (by exact_mod_cast Fintype.one_lt_card (α := K)) n (m+m) hr hrn
  · letI : Fintype (Extension K i.1.val.val) := Fintype.ofFinite _
    have he : 2 ≤ Module.finrank K (Extension K i.1.val.val) := by
      rw [FiniteField.finrank_extension]
      have := i.1.property
      omega
    have hc : (algebraMap K (Extension K i.1.val.val)).comp (τ : K →+* K) =
        i.2.val.toRingHom.comp (algebraMap K _) := by
      ext a
      exact (i.2.property.2 a).symm
    exact compatible_embedding_shifted_hermitian_pair_probability_le τ i.2.val eps hc i.2.property.1
      B hB hsym sample hinj hself hsize he hrn G hG shift

end Mathproof.Problem18ShiftedFieldUnion20260930
end

-- Module 626/1686: Mathproof.Meta.Problem18BilinearIrreducibleAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BilinearIrreducibleAnchor20260930
open scoped BigOperators
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18FieldInvolutionUnion20260930
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun f : Module.End K (Fin n → K) => (f : _ → _))
    DFunLike.coe_injective
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

/-- Actual irreducible nongeneration event for the full self-adjoint sample,
including every compatible extension field and an arbitrary fixed shift. -/
theorem irreducible_probability_le
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (eps : K) (hsym : IsEpsilonSymmetric eps G.toBilin')
    (shift : Module.End K (Fin n → K)) (hshift : IsSelfAdjointFor G.toBilin' shift)
    (hr : 256≤ m+m) (hrn : 2*(m+m)≤n) :
    (Nat.card {z : BilinearSelfAdjoint G.toBilin' × (Fin m → (Fin n → K)×(Fin n → K)) //
      IsSimpleModule (pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val) (Fin n → K) ∧
      pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤} : ℝ)/
      Nat.card (BilinearSelfAdjoint G.toBilin' × (Fin m → (Fin n → K)×(Fin n → K))) ≤
      256*((Fintype.card K : ℝ)^(m+m))⁻¹ := by
  classical
  let S := BilinearSelfAdjoint G.toBilin'
  let X := Fin m → (Fin n → K)×(Fin n → K)
  letI : Fintype S := Fintype.ofFinite _
  letI : Nonempty S := ⟨⟨0,by intro x y; simp⟩⟩
  have hB := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hG
  have he : eps≠0 := by
    intro hz
    have hh := hsym.1
    rw [hz] at hh
    norm_num at hh
  have hsize : (Fintype.card K : ℝ)^n.choose 2≤Fintype.card S := by
    have hh := Mathproof.Problem18SelfAdjointSampleCard20260930.selfAdjoint_card_lower
      (RingEquiv.refl K) eps (fun _ => rfl)
      (by simpa [pow_two] using hsym.1) G.toBilin' hB.1
      (fun x y => hsym.2 y x)
    change Fintype.card K^n.choose 2≤Nat.card S at hh
    rw [Nat.card_eq_fintype_card] at hh
    exact_mod_cast hh
  have h := Mathproof.Problem18ShiftedFieldUnion20260930.all_fields_shifted_probability_le
    (RingEquiv.refl K) eps G.toBilin' hB (fun x y => hsym.2 y x)
    (Subtype.val : S → Module.End K (Fin n → K)) Subtype.val_injective
    (fun s => s.property) hsize hr hrn G hG shift eps he
  let P (z : S×X) := IsSimpleModule
    (pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val) (Fin n → K) ∧
      pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤
  let Q (z : S×X) := ∃ i : Index K (RingEquiv.refl K) n,
    ∃ ρ : CompatibleEmbedding i.2.val (fun x y => G.toBilin' x y),
      (∀ a x, z.1.val (ρ.val a x)=ρ.val a (z.1.val x)) ∧
      (∀ a x, bilinearAnchor G.toBilin' eps shift z.2 (ρ.val a x)=
        ρ.val a (bilinearAnchor G.toBilin' eps shift z.2 x))
  have hPQ (z : S×X) (hz : P z) : Q z := by
    letI := hz.1
    have hH : IsSelfAdjointFor G.toBilin' (bilinearAnchor G.toBilin' eps shift z.2) := by
      intro x y
      have ha := anchorSum_isSelfAdjoint hsym m z.2 x y
      simpa only [bilinearAnchor,LinearMap.add_apply,map_add,hshift x y] using
        congrArg (fun a => G.toBilin' x (shift y)+a) ha
    obtain ⟨i,ρ,hc⟩ := Mathproof.Problem18IndexedCommutantCoverage20260930.bilinear_covered
      G.toBilin' hB _ z.1.val hH z.1.property eps hsym hz.2
    refine ⟨i,ρ,?_,?_⟩
    · intro a x
      exact DFunLike.congr_fun (hc a).2.eq.symm x
    · intro a x
      exact DFunLike.congr_fun (hc a).1.eq.symm x
  have hc : Nat.card {z : S×X // P z}≤Nat.card {z : S×X // Q z} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,hPQ z.val z.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg (fun z : {z : S×X // Q z} => z.val) h))
  have hcr : (Nat.card {z : S×X // P z} : ℝ)≤Nat.card {z : S×X // Q z} := by exact_mod_cast hc
  have hb := (div_le_div_of_nonneg_right hcr (by positivity : (0 : ℝ)≤Fintype.card (S×X))).trans h
  simpa only [P,S,X,Nat.card_eq_fintype_card] using hb

end Mathproof.Problem18BilinearIrreducibleAnchor20260930
end

-- Module 627/1686: Mathproof.Meta.Problem18AnchorGeometricCoverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AnchorGeometricCoverage20260930
open Module
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Problem18MatrixAlgebraClassification20260929
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Failure of simplicity gives an actual common invariant base-field subspace. -/
theorem exists_invariant_of_not_simple [Nontrivial V] (H T : Module.End K V)
    (h : ¬IsSimpleModule (pairAlgebra H T) V) :
    ∃ W : Submodule K V, W≠⊥ ∧ W≠⊤ ∧ Preserves W H ∧ Preserves W T := by
  classical
  by_contra hn
  apply h
  apply isSimple_of_no_invariant
  intro W hW
  by_cases hb : W=⊥
  · exact Or.inl hb
  by_cases ht : W=⊤
  · exact Or.inr ht
  exact False.elim (hn ⟨W,hb,ht,
    hW (Algebra.subset_adjoin (by simp [pairAlgebra])),
    hW (Algebra.subset_adjoin (by simp [pairAlgebra]))⟩)

/-- Exhaustive actual nongeneration coverage by small geometric witnesses
or a proper irreducible algebra; no extension-field witness is assumed. -/
theorem bilinear_nongeneration_covered [Nontrivial V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (H T : Module.End K V) (hH : ∀x y,B (H x) y=B x (H y))
    (hT : ∀x y,B (T x) y=B x (T y)) (hp : pairAlgebra H T≠⊤) :
    (∃ W : Submodule K V, W≠⊥ ∧ 2*finrank K W≤finrank K V ∧
      Preserves W H ∧ Preserves W T ∧
      (W ⊓ B.orthogonal W=⊥ ∨ W≤B.orthogonal W)) ∨
    (IsSimpleModule (pairAlgebra H T) V ∧ pairAlgebra H T≠⊤) := by
  by_cases hs : IsSimpleModule (pairAlgebra H T) V
  · exact Or.inr ⟨hs,hp⟩
  obtain ⟨U,hU,hUt,hUH,hUT⟩ := exists_invariant_of_not_simple H T hs
  exact Or.inl (Mathproof.Problem18MinimalInvariant20260930.bilinear_small_witness
    B hB H T hH hT U hU hUt hUH hUT)

theorem sesqui_nongeneration_covered [Fintype K] {n : ℕ} [Nontrivial (Fin n → K)]
    (σ : K ≃+* K)
    (B : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) →ₗ[K] K)
    (hB : B.Nondegenerate) (H T : Module.End K (Fin n → K))
    (hH : ∀x y,B (H x) y=B x (H y)) (hT : ∀x y,B (T x) y=B x (T y))
    (hp : pairAlgebra H T≠⊤) :
    (∃ W : Submodule K (Fin n → K), W≠⊥ ∧ 2*finrank K W≤n ∧
      Preserves W H ∧ Preserves W T ∧
      (W ⊓ W.orthogonalBilin B=⊥ ∨ W≤W.orthogonalBilin B)) ∨
    (IsSimpleModule (pairAlgebra H T) (Fin n → K) ∧ pairAlgebra H T≠⊤) := by
  by_cases hs : IsSimpleModule (pairAlgebra H T) (Fin n → K)
  · exact Or.inr ⟨hs,hp⟩
  obtain ⟨U,hU,hUt,hUH,hUT⟩ := exists_invariant_of_not_simple H T hs
  exact Or.inl (Mathproof.Problem18SesquiOrthogonalDimension20260930.small_witness
    σ B hB H T hH hT U hU hUt hUH hUT)

end Mathproof.Problem18AnchorGeometricCoverage20260930
end

-- Module 628/1686: Mathproof.Meta.Problem18BilinearFullAnchorCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BilinearFullAnchorCoordinates20260930
open scoped BigOperators
open Module
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18BilinearReducibleAnchor20260930
open Mathproof.Problem18WeightedGeometricPreservation20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective

/-- Concrete coordinate-space full-sample low-rank anchor estimate. All
reducible and irreducible obstructions are counted in the actual sample. -/
theorem nongeneration_probability_le
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (eps : K) (hsym : IsEpsilonSymmetric eps G.toBilin')
    (shift : Module.End K (Fin n → K)) (hshift : IsSelfAdjointFor G.toBilin' shift)
    (hr : 256≤ m+m) (hrn : 2*(m+m)≤n) :
    (Nat.card {z : Sample G.toBilin' m //
      pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤} : ℝ)/
      Nat.card (Sample G.toBilin' m)≤640*((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype (Sample G.toBilin' m) := Fintype.ofFinite _
  letI : Nonempty (Sample G.toBilin' m) := ⟨(0,fun _ => (0,0))⟩
  have hB := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hG
  let Bad (z : Sample G.toBilin' m) := pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤
  let Red (z : Sample G.toBilin' m) := ∃i : Fin (n/2), DimensionEvent G.toBilin' eps shift (i.val+1) z
  let Irr (z : Sample G.toBilin' m) :=
    IsSimpleModule (pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val) (Fin n → K) ∧ Bad z
  have hcover (z : Sample G.toBilin' m) (hz : Bad z) : Red z ∨ Irr z := by
    have hH : IsSelfAdjointFor G.toBilin' (bilinearAnchor G.toBilin' eps shift z.2) := by
      intro x y
      have ha := anchorSum_isSelfAdjoint hsym m z.2 x y
      simpa only [bilinearAnchor,LinearMap.add_apply,map_add,hshift x y] using
        congrArg (fun a => G.toBilin' x (shift y)+a) ha
    rcases Mathproof.Problem18AnchorGeometricCoverage20260930.bilinear_nongeneration_covered
      G.toBilin' hB _ z.1.val hH z.1.property hz with hred | hirr
    · left
      obtain ⟨W,hW,hk,hWH,hWT,hgeom⟩ := hred
      have hkpos := Submodule.one_le_finrank_iff.mpr hW
      simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
      let i : Fin (n/2) := ⟨finrank K W-1,by omega⟩
      have hi : finrank K W=i.val+1 := by dsimp only [i]; omega
      refine ⟨i,?_⟩
      rcases hgeom with hg | hg
      · exact ⟨Sum.inl ⟨W,hi,hg⟩,hWT,hWH⟩
      · exact ⟨Sum.inr ⟨W,hi,fun x hx y hy => hg hy x hx⟩,hWT,hWH⟩
    · exact Or.inr hirr
  have hc : Nat.card {z : Sample G.toBilin' m // Bad z}≤
      Nat.card {z : Sample G.toBilin' m // Red z ∨ Irr z} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,hcover z.val z.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg
        (fun z : {z : Sample G.toBilin' m // Red z ∨ Irr z} => z.val) h))
  have hor : Nat.card {z : Sample G.toBilin' m // Red z ∨ Irr z}≤
      Nat.card {z : Sample G.toBilin' m // Red z}+Nat.card {z : Sample G.toBilin' m // Irr z} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_or Red Irr
  have hcr : (Nat.card {z : Sample G.toBilin' m // Bad z} : ℝ)≤
      Nat.card {z : Sample G.toBilin' m // Red z}+Nat.card {z : Sample G.toBilin' m // Irr z} := by
    exact_mod_cast hc.trans hor
  have hred := all_dimensions_probability_le G.toBilin' hB eps hsym shift hrn hr
  have hirr := Mathproof.Problem18BilinearIrreducibleAnchor20260930.irreducible_probability_le
    G hG eps hsym shift hshift hr hrn
  have hsum := div_le_div_of_nonneg_right hcr (by positivity :
    (0 : ℝ)≤Nat.card (Sample G.toBilin' m))
  rw [add_div] at hsum
  have hq : (1 : ℝ)≤Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hp : (Fintype.card K : ℝ)^((m+m+127)/128)≤(Fintype.card K : ℝ)^(m+m) :=
    pow_le_pow_right₀ hq (by omega)
  have hinv : ((Fintype.card K : ℝ)^(m+m))⁻¹≤((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hp
  have hpos : (0 : ℝ)≤((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by positivity
  change (Nat.card {z : Sample G.toBilin' m // Bad z} : ℝ)/Nat.card (Sample G.toBilin' m)≤_
  simp only [←Nat.card_eq_fintype_card] at hred hirr
  change (Nat.card {z : Sample G.toBilin' m // Red z} : ℝ)/Nat.card (Sample G.toBilin' m)≤_ at hred
  change (Nat.card {z : Sample G.toBilin' m // Irr z} : ℝ)/Nat.card (Sample G.toBilin' m)≤_ at hirr
  rw [Nat.card_eq_fintype_card (α := K)] at hred hirr
  nlinarith

end Mathproof.Problem18BilinearFullAnchorCoordinates20260930
end

-- Module 629/1686: Mathproof.Meta.Problem18HermitianCrossEvent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianCrossEvent20260930
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18SesquilinearFrameCount20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorCrossEvent20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n k z m : ℕ}

noncomputable def sampleTwist : (Fin m → (Fin n → K)×(Fin n → K)) ≃+
    (Fin m → (Fin n → K)×(Fin n → K)) where
  toFun u j := (twist (starRingAut : K ≃+* K) (u j).1,
    twist (starRingAut : K ≃+* K) (u j).2)
  invFun u j := (twist (starRingAut : K ≃+* K) (u j).1,
    twist (starRingAut : K ≃+* K) (u j).2)
  left_inv u := by ext j i <;> simp [twist]
  right_inv u := by ext j i <;> simp [twist]
  map_add' u v := by ext j i <;> simp [twist,map_add]

noncomputable def conjugateLeft :
    (Matrix (Fin k) (Fin (m+m)) K × Matrix (Fin z) (Fin (m+m)) K) ≃+
      (Matrix (Fin k) (Fin (m+m)) K × Matrix (Fin z) (Fin (m+m)) K) where
  toFun P := ((fun i j => star (P.1 i j)),P.2)
  invFun P := ((fun i j => star (P.1 i j)),P.2)
  left_inv P := by ext i j <;> simp
  right_inv P := by ext i j <;> simp
  map_add' P Q := by
    apply Prod.ext
    · funext i j; exact star_add (P.1 i j) (Q.1 i j)
    · rfl

noncomputable def matrixMap (B : HermitianForm (K := K) (V := Fin n → K))
    (E : (Fin (k+z) → K) →ₗ[K] (Fin n → K)) :
    (Fin m → (Fin n → K)×(Fin n → K)) →+
      (Matrix (Fin k) (Fin (m+m)) K × Matrix (Fin z) (Fin (m+m)) K) :=
  conjugateLeft.toAddMonoidHom.comp
    ((anchorMatrixLinearMap (untwistForm (starRingAut : K ≃+* K) B) 1 E).toAddMonoidHom.comp
      sampleTwist.toAddMonoidHom)

theorem matrixMap_surjective (B : HermitianForm (K := K) (V := Fin n → K))
    (hB : B.Nondegenerate) (E : (Fin (k+z) → K) →ₗ[K] (Fin n → K))
    (hE : Function.Injective E) : Function.Surjective (matrixMap (m := m) B E) := by
  exact conjugateLeft.surjective.comp
    ((anchorMatrixMap_surjective (untwistForm (starRingAut : K ≃+* K) B)
      (untwistForm_nondegenerate (starRingAut : K ≃+* K) B hB) 1 (by simp) E hE).comp sampleTwist.surjective)

theorem matrixMap_cross (B : HermitianForm (K := K) (V := Fin n → K))
    (E : (Fin (k+z) → K) →ₗ[K] (Fin n → K))
    (u : Fin m → (Fin n → K)×(Fin n → K)) (i : Fin k) (l : Fin z) :
    (matrixMap B E u).1.mulVec ((matrixMap B E u).2 l) i=
      B ((∑ j,hermitianAnchorPair B (u j).1 (u j).2) (leftTestVector E i))
        (rightTestVector E l) := by
  change (∑ c : Fin (m+m),
    star (anchorLeftMatrix (untwistForm (starRingAut : K ≃+* K) B) 1
      (leftTestVector E) (sampleTwist u) i c) *
    anchorRightMatrix (untwistForm (starRingAut : K ≃+* K) B)
      (rightTestVector E) (sampleTwist u) l c)=_
  rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [anchorLeftMatrix,anchorRightMatrix,Equiv.symm_apply_apply,one_mul]
  change (∑ j, (star (untwistForm (starRingAut : K ≃+* K) B
      (twist (starRingAut : K ≃+* K) (u j).2) (leftTestVector E i)) *
    untwistForm (starRingAut : K ≃+* K) B
      (twist (starRingAut : K ≃+* K) (u j).1) (rightTestVector E l) +
    star (untwistForm (starRingAut : K ≃+* K) B
      (twist (starRingAut : K ≃+* K) (u j).1) (leftTestVector E i)) *
    untwistForm (starRingAut : K ≃+* K) B
      (twist (starRingAut : K ≃+* K) (u j).2) (rightTestVector E l)))=_
  simp only [untwistForm_apply_twist]
  simp only [LinearMap.coe_sum,Finset.sum_apply,map_sum,hermitianAnchorPair,
    LinearMap.add_apply,LinearMap.smulRight_apply,map_add,map_smulₛₗ,
    LinearMap.add_apply,LinearMap.smul_apply,starRingEnd_apply,smul_eq_mul]

theorem preserving_card_mul_le (B : HermitianForm (K := K) (V := Fin n → K))
    (hB : B.Nondegenerate) (W : Submodule K (Fin n → K))
    (E : (Fin (k+z) → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (hw : ∀i,leftTestVector E i∈W)
    (hv : ∀l,∀w∈W,B w (rightTestVector E l)=0) :
    Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      Preserves W (∑j,hermitianAnchorPair B (u j).1 (u j).2)}*
      Nat.card (Matrix (Fin k) (Fin (m+m)) K × Matrix (Fin z) (Fin (m+m)) K) ≤
      Nat.card (CrossZeroPairs (K := K) k (m+m) z)*
        Nat.card (Fin m → (Fin n → K)×(Fin n → K)) := by
  classical
  have he := Mathproof.Problem18AdditiveFiberCount20260930.surjective_preimage_card_mul
    (matrixMap (m := m) B E) (matrixMap_surjective B hB E hE)
    (fun P => ∀l,P.1.mulVec (P.2 l)=0)
  have hc : Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      Preserves W (∑j,hermitianAnchorPair B (u j).1 (u j).2)}≤
    Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) //
      ∀l,(matrixMap B E u).1.mulVec ((matrixMap B E u).2 l)=0} := by
    let f : {u : Fin m → (Fin n → K)×(Fin n → K) //
        Preserves W (∑j,hermitianAnchorPair B (u j).1 (u j).2)} →
      {u : Fin m → (Fin n → K)×(Fin n → K) //
        ∀l,(matrixMap B E u).1.mulVec ((matrixMap B E u).2 l)=0} := fun u =>
      ⟨u.val,by
        intro l
        funext i
        rw [matrixMap_cross]
        exact hv l _ (u.property _ (hw i))⟩
    exact Nat.card_le_card_of_injective f
      (by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun v : {u : Fin m → (Fin n → K)×(Fin n → K) //
          ∀l,(matrixMap B E u).1.mulVec ((matrixMap B E u).2 l)=0} => v.val) h)
  exact (Nat.mul_le_mul_right _ hc).trans_eq he

end Mathproof.Problem18HermitianCrossEvent20260930
end

-- Module 630/1686: Mathproof.Meta.Problem18HermitianFixedProbability20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Actual fixed-subspace probabilities from the cross-zero bounds -/
namespace Mathproof.Problem18HermitianFixedProbability20260930

open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorCrossEvent20260930
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18HermitianCrossEvent20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBalancedCross20260930

variable {K : Type*} [Field K] [Fintype K] [StarRing K] [DecidableEq K]
  {N : ℕ}

/-- The division-free event comparison is exactly the corresponding
probability comparison. -/
theorem preservingSample_probability_le_crossZero
    (B : HermitianForm (K := K) (V := (Fin N → K))) (hB : B.Nondegenerate)
    (W : Submodule K (Fin N → K)) {k z m : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] (Fin N → K))
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, ∀w∈W,B w (rightTestVector E l)=0) :
    (Nat.card {u : Fin m → (Fin N → K) × (Fin N → K) //
        Preserves W (∑ j,
          hermitianAnchorPair
            B (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → (Fin N → K) × (Fin N → K)) ≤
      (Nat.card (CrossZeroPairs (K := K) k (m + m) z) : ℝ) /
        Nat.card
          (Matrix (Fin k) (Fin (m + m)) K ×
            Matrix (Fin z) (Fin (m + m)) K) := by
  have hnat := preserving_card_mul_le (m := m)
    B hB W E hE hw hv
  have hsampNat : 0 < Nat.card (Fin m → (Fin N → K) × (Fin N → K)) := Nat.card_pos
  have hsamp :
      (0 : ℝ) < Nat.card (Fin m → (Fin N → K) × (Fin N → K)) := by exact_mod_cast hsampNat
  have hmatNat :
      0 < Nat.card
        (Matrix (Fin k) (Fin (m + m)) K ×
          Matrix (Fin z) (Fin (m + m)) K) := Nat.card_pos
  have hmat :
      (0 : ℝ) <
        Nat.card
          (Matrix (Fin k) (Fin (m + m)) K ×
            Matrix (Fin z) (Fin (m + m)) K) := by exact_mod_cast hmatNat
  apply (div_le_div_iff₀ hsamp hmat).2
  exact_mod_cast hnat

/-- Actual fixed-subspace preservation probability in the large orthogonal
complement branch. -/
theorem preservingSample_probability_largeComplement
    (B : HermitianForm (K := K) (V := (Fin N → K))) (hB : B.Nondegenerate)
    (W : Submodule K (Fin N → K)) {k z m n : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] (Fin N → K))
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, ∀w∈W,B w (rightTestVector E l)=0)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hzn : n ≤ 4 * z) :
    (Nat.card {u : Fin m → (Fin N → K) × (Fin N → K) //
        Preserves W (∑ j,
          hermitianAnchorPair
            B (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → (Fin N → K) × (Fin N → K)) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 8))⁻¹ := by
  calc
    _ ≤ (Nat.card (CrossZeroPairs (K := K) k (m + m) z) : ℝ) /
          Nat.card
            (Matrix (Fin k) (Fin (m + m)) K ×
              Matrix (Fin z) (Fin (m + m)) K) :=
      preservingSample_probability_le_crossZero
        B hB W E hE hw hv
    _ ≤ _ := by
      simpa only [Nat.card_eq_fintype_card] using
        crossZero_probability_largeComplement (K := K)
          k (m + m) z n hkn hrn hzn

/-- Actual fixed-subspace preservation probability in the balanced radical
branch. -/
theorem preservingSample_probability_balanced
    (B : HermitianForm (K := K) (V := (Fin N → K))) (hB : B.Nondegenerate)
    (W : Submodule K (Fin N → K)) {p z m t : ℕ}
    (E : (Fin (p + z) → K) →ₗ[K] (Fin N → K))
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, ∀w∈W,B w (rightTestVector E l)=0)
    (ht : t = p + z) (hpz : p ≤ z) (hzp : z ≤ p + 1)
    (ht4 : 4 ≤ t) (hrt : m + m ≤ 2 * t) :
    (Nat.card {u : Fin m → (Fin N → K) × (Fin N → K) //
        Preserves W (∑ j,
          hermitianAnchorPair
            B (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → (Fin N → K) × (Fin N → K)) ≤
      4 * (p + 1) *
        ((Fintype.card K : ℝ) ^ ((t * (m + m)) / 16))⁻¹ := by
  calc
    _ ≤ (Nat.card (CrossZeroPairs (K := K) p (m + m) z) : ℝ) /
          Nat.card
            (Matrix (Fin p) (Fin (m + m)) K ×
              Matrix (Fin z) (Fin (m + m)) K) :=
      preservingSample_probability_le_crossZero
        B hB W E hE hw hv
    _ ≤ _ := by
      simpa only [Nat.card_eq_fintype_card] using
        crossZero_probability_balanced (K := K)
          p z (m + m) t ht hpz hzp ht4 hrt

end Mathproof.Problem18HermitianFixedProbability20260930
end

-- Module 631/1686: Mathproof.Meta.Problem18HermitianFixedAll20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianFixedAll20260930
open scoped BigOperators Matrix
open Module LinearMap Submodule
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18SesquiAdaptedCoordinates20260930
open Mathproof.Problem18HermitianFixedProbability20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [DecidableEq K] {N : ℕ}

/-- If the nonradical part of the right orthogonal is large, the actual
fixed-`W` preservation probability has the large-complement bound. -/
theorem preservingSample_probability_of_largeComplement
    (B : HermitianForm (K := K) (V := (Fin N → K))) (hB : B.Nondegenerate)
    (W : Submodule K (Fin N → K)) (m n k : ℕ)
    (hn : finrank K (Fin N → K) = n) (hk : finrank K W = k)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hlarge :
      n ≤ 4 * (n - k - finrank K ↥(W ⊓ (W.orthogonalBilin B)))) :
    (Nat.card {u : Fin m → (Fin N → K) × (Fin N → K) //
        Preserves W (∑ j,
          hermitianAnchorPair
            B (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → (Fin N → K) × (Fin N → K)) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 8))⁻¹ := by
  obtain ⟨C, hCO, hWC, hCdim⟩ :=
    exists_orthogonal_complement B W
  have horthsum := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal
    (starRingAut : K ≃+* K) B hB W
  have hN : N=n := by simpa using hn
  have horth : finrank K (W.orthogonalBilin B)=n-k := by rw [hk] at horthsum; omega
  have hz :
      finrank K C =
        n - k - finrank K ↥(W ⊓ (W.orthogonalBilin B)) := by
    omega
  obtain ⟨E, hE, hw, hv⟩ :=
    exists_adaptedCoordinateMap B W C hCO hWC
  have hbound :=
    preservingSample_probability_largeComplement
      B hB W E hE hw hv
      (n := n)
      (by simpa only [hk] using hkn)
      hrn
      (by simpa only [hz] using hlarge)
  simpa only [hk] using hbound

/-- If the nonradical orthogonal complement is small, split the radical into
two balanced coordinate blocks and apply the balanced cross estimate. -/
theorem preservingSample_probability_of_smallComplement
    (B : HermitianForm (K := K) (V := (Fin N → K))) (hB : B.Nondegenerate)
    (W : Submodule K (Fin N → K)) (m n k : ℕ)
    (hn : finrank K (Fin N → K) = n) (hk : finrank K W = k)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hr256 : 256 ≤ m + m)
    (hsmall :
      ¬ n ≤ 4 * (n - k - finrank K ↥(W ⊓ (W.orthogonalBilin B)))) :
    (Nat.card {u : Fin m → (Fin N → K) × (Fin N → K) //
        Preserves W (∑ j,
          hermitianAnchorPair
            B (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → (Fin N → K) × (Fin N → K)) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
  let R : Submodule K (Fin N → K) := W ⊓ W.orthogonalBilin B
  let t := finrank K R
  obtain ⟨C, hCO, hWC, hCdim⟩ :=
    exists_orthogonal_complement B W
  have horthsum := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal
    (starRingAut : K ≃+* K) B hB W
  have hN : N=n := by simpa using hn
  have horth : finrank K (W.orthogonalBilin B)=n-k := by rw [hk] at horthsum; omega
  have hzt : finrank K C + t = n - k := by
    dsimp only [t, R]
    rw [horth] at hCdim
    exact hCdim
  have hz :
      finrank K C =
        n - k - finrank K ↥(W ⊓ (W.orthogonalBilin B)) := by
    dsimp only [t, R] at hzt
    omega
  have hsmallC : 4 * finrank K C < n := by
    rw [hz]
    omega
  have ht_le_k : t ≤ k := by
    rw [← hk]
    exact Submodule.finrank_mono inf_le_left
  have ht4 : 4 ≤ t := by omega
  have hrt : m + m ≤ 2 * t := by omega
  have hk2t : k ≤ 2 * t := by omega
  let p := t / 2
  let z := t - p
  have hsum : t = p + z := by
    dsimp only [p, z]
    omega
  have hpz : p ≤ z := by
    dsimp only [p, z]
    omega
  have hzp : z ≤ p + 1 := by
    dsimp only [p, z]
    omega
  have hRdim : finrank K R = p + z := by
    simpa only [t] using hsum
  obtain ⟨E, hE, hw, hv⟩ :=
    exists_subspaceBlockCoordinateMap B W R inf_le_left inf_le_right
      p z hRdim
  have hbound :=
    preservingSample_probability_balanced
      B hB W E hE hw hv
      hsum hpz hzp ht4 hrt
  have hmul : k * (m + m) ≤ 2 * (t * (m + m)) := by
    calc
      k * (m + m) ≤ (2 * t) * (m + m) :=
        Nat.mul_le_mul_right (m + m) hk2t
      _ = 2 * (t * (m + m)) := by ring
  have hexp :
      (k * (m + m)) / 32 ≤ (t * (m + m)) / 16 := by
    omega
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by
    have hq2 : (2 : ℝ) ≤ q := by
      dsimp only [q]
      exact_mod_cast Fintype.one_lt_card (α := K)
    linarith
  have hpow :
      q ^ ((k * (m + m)) / 32) ≤
        q ^ ((t * (m + m)) / 16) :=
    pow_le_pow_right₀ hq1 hexp
  have hinv :
      (q ^ ((t * (m + m)) / 16))⁻¹ ≤
        (q ^ ((k * (m + m)) / 32))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hq _) hpow
  have hcoef : (4 : ℝ) * (p + 1) ≤ 4 * (k + 1) := by
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (le_trans (Nat.div_le_self t 2) ht_le_k) 1)
  calc
    _ ≤ 4 * (p + 1) *
        ((Fintype.card K : ℝ) ^ ((t * (m + m)) / 16))⁻¹ := hbound
    _ ≤ 4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
      change (4 * (p + 1) : ℝ) *
          (q ^ ((t * (m + m)) / 16))⁻¹ ≤
        (4 * (k + 1) : ℝ) *
          (q ^ ((k * (m + m)) / 32))⁻¹
      exact mul_le_mul hcoef hinv (by positivity) (by positivity)

/-- Every fixed subspace of dimension at most half the ambient dimension has
the same uniform anchor-preservation bound, regardless of its radical. -/
theorem preservingSample_probability_fixedSubspace
    (B : HermitianForm (K := K) (V := (Fin N → K))) (hB : B.Nondegenerate)
    (W : Submodule K (Fin N → K)) (m n k : ℕ)
    (hn : finrank K (Fin N → K) = n) (hk : finrank K W = k)
    (hkn : 2 * k ≤ n) (hrn : 2 * (m + m) ≤ n)
    (hr256 : 256 ≤ m + m) :
    (Nat.card {u : Fin m → (Fin N → K) × (Fin N → K) //
        Preserves W (∑ j,
          hermitianAnchorPair
            B (u j).1 (u j).2)} : ℝ) /
        Nat.card (Fin m → (Fin N → K) × (Fin N → K)) ≤
      4 * (k + 1) *
        ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
  by_cases hlarge :
      n ≤ 4 * (n - k - finrank K ↥(W ⊓ (W.orthogonalBilin B)))
  · have hbound :=
      preservingSample_probability_of_largeComplement
        B hB W m n k hn hk hkn hrn hlarge
    let q : ℝ := Fintype.card K
    have hq : 0 < q := by positivity
    have hq1 : (1 : ℝ) ≤ q := by
      have hq2 : (2 : ℝ) ≤ q := by
        dsimp only [q]
        exact_mod_cast Fintype.one_lt_card (α := K)
      linarith
    have hexp :
        (k * (m + m)) / 32 ≤ (k * (m + m)) / 8 := by omega
    have hpow :
        q ^ ((k * (m + m)) / 32) ≤
          q ^ ((k * (m + m)) / 8) :=
      pow_le_pow_right₀ hq1 hexp
    have hinv :
        (q ^ ((k * (m + m)) / 8))⁻¹ ≤
          (q ^ ((k * (m + m)) / 32))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hq _) hpow
    calc
      _ ≤ 4 * (k + 1) *
          ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 8))⁻¹ := hbound
      _ ≤ 4 * (k + 1) *
          ((Fintype.card K : ℝ) ^ ((k * (m + m)) / 32))⁻¹ := by
        change (4 * (k + 1) : ℝ) *
            (q ^ ((k * (m + m)) / 8))⁻¹ ≤
          (4 * (k + 1) : ℝ) *
            (q ^ ((k * (m + m)) / 32))⁻¹
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
  · exact preservingSample_probability_of_smallComplement
      B hB W m n k hn hk hkn hrn hr256 hlarge

end Mathproof.Problem18HermitianFixedAll20260930
end

-- Module 632/1686: Mathproof.Meta.Problem18ShiftedHermitianFixed20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ShiftedHermitianFixed20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n m : ℕ}

theorem shifted_hermitian_fixed_probability
    (B : HermitianForm (K := K) (V := Fin n → K)) (hB : B.Nondegenerate)
    (W : Submodule K (Fin n → K)) (shift : Module.End K (Fin n → K)) (m : ℕ)
    (hk : 2*Module.finrank K W≤n) (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) // Preserves W (hermitianAnchor B shift u)} : ℝ)/
      Nat.card (Fin m → (Fin n → K)×(Fin n → K))≤4*(Module.finrank K W+1)*
        ((Fintype.card K : ℝ)^(Module.finrank K W*(m+m)/32))⁻¹ := by
  classical
  have hc := Mathproof.Problem18ShiftedInvariantCount20260930.hermitian_shift_card_le B W shift m
  have hcr : (Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) // Preserves W (hermitianAnchor B shift u)} : ℝ)≤
      Nat.card {u : Fin m → (Fin n → K)×(Fin n → K) // Preserves W (∑j,hermitianAnchorPair B (u j).1 (u j).2)} := by
    exact_mod_cast hc
  exact (div_le_div_of_nonneg_right hcr (by positivity)).trans
    (Mathproof.Problem18HermitianFixedAll20260930.preservingSample_probability_fixedSubspace
      B hB W m n (Module.finrank K W) (by simp) rfl hk hrn hr)

end Mathproof.Problem18ShiftedHermitianFixed20260930
end

-- Module 633/1686: Mathproof.Meta.Problem18HermitianReducibleAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianReducibleAnchor20260930
open scoped BigOperators
open Module
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18WeightedGeometricPreservation20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18EmbeddedFieldUnion20260930
open Mathproof.Problem18ProbabilityAssembly20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
local instance (B : HermitianForm (K := K) (V := Fin n → K)) : Nonempty (selfAdjointSpace (starRingAut : K ≃+* K) B) := ⟨0⟩
noncomputable local instance (B : HermitianForm (K := K) (V := Fin n → K)) : Fintype (selfAdjointSpace (starRingAut : K ≃+* K) B) := Fintype.ofFinite _
noncomputable local instance (B : HermitianForm (K := K) (V := Fin n → K)) (k : ℕ) :
    Fintype (NondegenerateSubspace (starRingAut : K ≃+* K) B k) := Fintype.ofFinite _
noncomputable local instance (B : HermitianForm (K := K) (V := Fin n → K)) (k : ℕ) :
    Fintype (Mathproof.Problem18IsotropicSubspaceCount20260930.IsotropicSubspace (starRingAut : K ≃+* K) B k) := Fintype.ofFinite _

abbrev Sample (B : HermitianForm (K := K) (V := Fin n → K)) (m : ℕ) :=
  selfAdjointSpace (starRingAut : K ≃+* K) B × (Fin m → (Fin n → K)×(Fin n → K))

def DimensionEvent (B : HermitianForm (K := K) (V := Fin n → K))
    (shift : Module.End K (Fin n → K)) (k : ℕ) (z : Sample B m) : Prop :=
  ∃W : GeometricSubspace (starRingAut : K ≃+* K) B k,
    Preserves (underlying (starRingAut : K ≃+* K) B W) z.1.val ∧
    Preserves (underlying (starRingAut : K ≃+* K) B W) (hermitianAnchor B shift z.2)

theorem dimension_event_probability_le
    (B : HermitianForm (K := K) (V := Fin n → K)) (hB : B.Nondegenerate)
    (hsym : B.IsSymm) (shift : Module.End K (Fin n → K))
    (k : ℕ) (hk : 2*k≤n) (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {z : Sample B m // DimensionEvent B shift k z} : ℝ)/
      Fintype.card (Sample B m)≤32*(k+1)*(Fintype.card K : ℝ)^k*
        ((Fintype.card K : ℝ)^(k*(m+m)/32))⁻¹ := by
  classical
  have hA := geometric_weighted_bound (starRingAut : K ≃+* K) B 1 (fun a => star_star a) (by simp) hB
    (fun x y => by
      change B y x = 1 * star (B x y)
      simpa only [one_mul,starRingEnd_apply] using (hsym.eq x y).symm) k hk
  have h := product_exists_probability_le
    (fun W : GeometricSubspace (starRingAut : K ≃+* K) B k =>
      fun T : selfAdjointSpace (starRingAut : K ≃+* K) B => Preserves (underlying (starRingAut : K ≃+* K) B W) T.val)
    (fun W : GeometricSubspace (starRingAut : K ≃+* K) B k =>
      fun u : Fin m → (Fin n → K)×(Fin n → K) =>
        Preserves (underlying (starRingAut : K ≃+* K) B W) (hermitianAnchor B shift u))
    (8*(Fintype.card K : ℝ)^k)
    (4*(k+1)*((Fintype.card K : ℝ)^(k*(m+m)/32))⁻¹) (by positivity) hA
    (fun W => by
      have hdim := underlying_finrank (starRingAut : K ≃+* K) B W
      have hh := Mathproof.Problem18ShiftedHermitianFixed20260930.shifted_hermitian_fixed_probability
        B hB (underlying (starRingAut : K ≃+* K) B W) shift m
        (by simpa only [hdim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hk)
        (by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hrn) hr
      simpa only [hdim,Nat.card_eq_fintype_card] using hh)
  change (Nat.card {z : Sample B m // DimensionEvent B shift k z} : ℝ)/
    Fintype.card (Sample B m)≤_ at h
  convert h using 1 <;> ring

theorem all_dimensions_probability_le
    (B : HermitianForm (K := K) (V := Fin n → K)) (hB : B.Nondegenerate)
    (hsym : B.IsSymm) (shift : Module.End K (Fin n → K))
    (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {z : Sample B m // ∃i : Fin (n/2),DimensionEvent B shift (i.val+1) z} : ℝ)/
      Fintype.card (Sample B m)≤96*((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
  classical
  let E : Fin (n/2) → Finset (Sample B m) := fun i =>
    Finset.univ.filter (DimensionEvent B shift (i.val+1))
  have he : Finset.univ.filter (fun z : Sample B m =>
      ∃i : Fin (n/2),DimensionEvent B shift (i.val+1) z)=Finset.univ.biUnion E := by
    ext z; simp [E]
  have hq : (2 : ℝ)≤Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  calc
    _ = ((Finset.univ.biUnion E).card : ℝ)/Fintype.card (Sample B m) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,he]
    _ ≤ ∑i : Fin (n/2),((E i).card : ℝ)/Fintype.card (Sample B m) := family_union_probability_le E
    _ ≤ ∑i : Fin (n/2),32*((i.val+1 : ℕ)+1 : ℝ)*(Fintype.card K : ℝ)^(i.val+1)*
        ((Fintype.card K : ℝ)^((i.val+1)*(m+m)/32))⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [E,Nat.card_eq_fintype_card,Fintype.card_subtype] using
        dimension_event_probability_le B hB hsym shift (i.val+1) (by have := i.isLt; omega) hrn hr
    _ ≤ _ := by
      simpa only [←Fin.sum_univ_eq_sum_range] using reducible_sum_le _ hq (m+m) (n/2) hr

end Mathproof.Problem18HermitianReducibleAnchor20260930
end

-- Module 634/1686: Mathproof.Meta.Problem18HermitianIrreducibleAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18HermitianIrreducibleAnchor20260930
open scoped BigOperators
open Mathproof.Problem18AnchorHermitian20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18FieldInvolutionUnion20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun f : Module.End K (Fin n → K) => (f : _ → _))
    DFunLike.coe_injective
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

/-- Actual irreducible nongeneration event for the full self-adjoint sample,
including every compatible extension field and an arbitrary fixed shift. -/
theorem irreducible_probability_le
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (hB : (matrixHermitianForm G).Nondegenerate) (hsym : (matrixHermitianForm G).IsSymm)
    (shift : Module.End K (Fin n → K)) (hshift : HermitianSelfAdjoint (matrixHermitianForm G) shift)
    (hr : 256≤ m+m) (hrn : 2*(m+m)≤n) :
    (Nat.card {z : HermitianSelfAdjointSpace (matrixHermitianForm G) × (Fin m → (Fin n → K)×(Fin n → K)) //
      IsSimpleModule (pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val) (Fin n → K) ∧
      pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val≠⊤} : ℝ)/
      Nat.card (HermitianSelfAdjointSpace (matrixHermitianForm G) × (Fin m → (Fin n → K)×(Fin n → K))) ≤
      256*((Fintype.card K : ℝ)^(m+m))⁻¹ := by
  classical
  let S := HermitianSelfAdjointSpace (matrixHermitianForm G)
  let X := Fin m → (Fin n → K)×(Fin n → K)
  letI : Fintype S := Fintype.ofFinite _
  letI : Nonempty S := ⟨⟨0,by intro x y; simp⟩⟩
  have hs : ∀x y,matrixHermitianForm G y x=(1 : K)*
      (starRingAut : K ≃+* K) (matrixHermitianForm G x y) := by
    intro x y
    change matrixHermitianForm G y x = 1 * star (matrixHermitianForm G x y)
    simpa only [one_mul,starRingEnd_apply] using (hsym.eq x y).symm
  have hsize : (Fintype.card K : ℝ)^n.choose 2≤Fintype.card S := by
    have hh := Mathproof.Problem18SelfAdjointSampleCard20260930.selfAdjoint_card_lower
      (starRingAut : K ≃+* K) 1 (fun a => star_star a)
      (by simp) (matrixHermitianForm G) hB.1 hs
    change Fintype.card K^n.choose 2≤Nat.card S at hh
    rw [Nat.card_eq_fintype_card] at hh
    exact_mod_cast hh
  have h := Mathproof.Problem18ShiftedFieldUnion20260930.all_fields_shifted_hermitian_probability_le
    (starRingAut : K ≃+* K) 1 (matrixHermitianForm G) hB hs
    (Subtype.val : S → Module.End K (Fin n → K)) Subtype.val_injective
    (fun s => s.property) hsize hr hrn G hG shift
  let P (z : S×X) := IsSimpleModule
    (pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val) (Fin n → K) ∧
      pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val≠⊤
  let Q (z : S×X) := ∃ i : Index K (starRingAut : K ≃+* K) n,
    ∃ ρ : CompatibleEmbedding i.2.val (fun x y => (matrixHermitianForm G) x y),
      (∀ a x, z.1.val (ρ.val a x)=ρ.val a (z.1.val x)) ∧
      (∀ a x, hermitianAnchor (matrixHermitianForm G) shift z.2 (ρ.val a x)=
        ρ.val a (hermitianAnchor (matrixHermitianForm G) shift z.2 x))
  have hPQ (z : S×X) (hz : P z) : Q z := by
    letI := hz.1
    have hH : HermitianSelfAdjoint (matrixHermitianForm G) (hermitianAnchor (matrixHermitianForm G) shift z.2) := by
      intro x y
      have ha := hermitianAnchorSum_isSelfAdjoint hsym m z.2 x y
      simpa only [hermitianAnchor,LinearMap.add_apply,map_add,hshift x y] using
        congrArg (fun a => (matrixHermitianForm G) x (shift y)+a) ha
    obtain ⟨i,ρ,hc⟩ := Mathproof.Problem18IndexedCommutantCoverage20260930.hermitian_covered
      (matrixHermitianForm G) hB.1 hsym _ z.1.val hH z.1.property hz.2
    refine ⟨i,ρ,?_,?_⟩
    · intro a x
      exact DFunLike.congr_fun (hc a).2.eq.symm x
    · intro a x
      exact DFunLike.congr_fun (hc a).1.eq.symm x
  have hc : Nat.card {z : S×X // P z}≤Nat.card {z : S×X // Q z} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,hPQ z.val z.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg (fun z : {z : S×X // Q z} => z.val) h))
  have hcr : (Nat.card {z : S×X // P z} : ℝ)≤Nat.card {z : S×X // Q z} := by exact_mod_cast hc
  have hb := (div_le_div_of_nonneg_right hcr (by positivity : (0 : ℝ)≤Fintype.card (S×X))).trans h
  simpa only [P,S,X,Nat.card_eq_fintype_card] using hb

end Mathproof.Problem18HermitianIrreducibleAnchor20260930
end

-- Module 635/1686: Mathproof.Meta.Problem18HermitianCoordinateForm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18HermitianCoordinateForm20260930
open scoped Matrix
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18SesquilinearFrameCount20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n : ℕ}

/-- The actual coefficient matrix of a Hermitian form, with no chosen Gram representation hypothesis. -/
noncomputable def gram (B : HermitianForm (K := K) (V := Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  (Matrix.toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)).symm B

end Mathproof.Problem18HermitianCoordinateForm20260930
end

-- Module 636/1686: Mathproof.Meta.Problem18HermitianFullAnchorCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18HermitianFullAnchorCoordinates20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18HermitianCoordinateForm20260930
open Mathproof.Problem18AnchorHermitian20260930
open scoped BigOperators
open Module
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18HermitianReducibleAnchor20260930
open Mathproof.Problem18WeightedGeometricPreservation20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective

/-- Concrete coordinate-space full-sample low-rank anchor estimate. All
reducible and irreducible obstructions are counted in the actual sample. -/
theorem nongeneration_probability_le
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (hB : (matrixHermitianForm G).Nondegenerate) (hsym : (matrixHermitianForm G).IsSymm)
    (shift : Module.End K (Fin n → K)) (hshift : HermitianSelfAdjoint (matrixHermitianForm G) shift)
    (hr : 256≤ m+m) (hrn : 2*(m+m)≤n) :
    (Nat.card {z : Sample (matrixHermitianForm G) m //
      pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val≠⊤} : ℝ)/
      Nat.card (Sample (matrixHermitianForm G) m)≤640*((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype (Sample (matrixHermitianForm G) m) := Fintype.ofFinite _
  letI : Nonempty (Sample (matrixHermitianForm G) m) := ⟨(0,fun _ => (0,0))⟩
  let Bad (z : Sample (matrixHermitianForm G) m) := pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val≠⊤
  let Red (z : Sample (matrixHermitianForm G) m) := ∃i : Fin (n/2), DimensionEvent (matrixHermitianForm G) shift (i.val+1) z
  let Irr (z : Sample (matrixHermitianForm G) m) :=
    IsSimpleModule (pairAlgebra (hermitianAnchor (matrixHermitianForm G) shift z.2) z.1.val) (Fin n → K) ∧ Bad z
  have hcover (z : Sample (matrixHermitianForm G) m) (hz : Bad z) : Red z ∨ Irr z := by
    have hH : HermitianSelfAdjoint (matrixHermitianForm G) (hermitianAnchor (matrixHermitianForm G) shift z.2) := by
      intro x y
      have ha := hermitianAnchorSum_isSelfAdjoint hsym m z.2 x y
      simpa only [hermitianAnchor,LinearMap.add_apply,map_add,hshift x y] using
        congrArg (fun a => (matrixHermitianForm G) x (shift y)+a) ha
    rcases Mathproof.Problem18AnchorGeometricCoverage20260930.sesqui_nongeneration_covered
      (starRingAut : K ≃+* K) (matrixHermitianForm G) hB _ z.1.val hH z.1.property hz with hred | hirr
    · left
      obtain ⟨W,hW,hk,hWH,hWT,hgeom⟩ := hred
      have hkpos := Submodule.one_le_finrank_iff.mpr hW
      let i : Fin (n/2) := ⟨finrank K W-1,by omega⟩
      have hi : finrank K W=i.val+1 := by dsimp only [i]; omega
      refine ⟨i,?_⟩
      rcases hgeom with hg | hg
      · exact ⟨Sum.inl ⟨W,hi,hg⟩,hWT,hWH⟩
      · exact ⟨Sum.inr ⟨W,hi,fun x hx y hy => hg hy x hx⟩,hWT,hWH⟩
    · exact Or.inr hirr
  have hc : Nat.card {z : Sample (matrixHermitianForm G) m // Bad z}≤
      Nat.card {z : Sample (matrixHermitianForm G) m // Red z ∨ Irr z} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,hcover z.val z.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg
        (fun z : {z : Sample (matrixHermitianForm G) m // Red z ∨ Irr z} => z.val) h))
  have hor : Nat.card {z : Sample (matrixHermitianForm G) m // Red z ∨ Irr z}≤
      Nat.card {z : Sample (matrixHermitianForm G) m // Red z}+Nat.card {z : Sample (matrixHermitianForm G) m // Irr z} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_or Red Irr
  have hcr : (Nat.card {z : Sample (matrixHermitianForm G) m // Bad z} : ℝ)≤
      Nat.card {z : Sample (matrixHermitianForm G) m // Red z}+Nat.card {z : Sample (matrixHermitianForm G) m // Irr z} := by
    exact_mod_cast hc.trans hor
  have hred := all_dimensions_probability_le (matrixHermitianForm G) hB hsym shift hrn hr
  have hirr := Mathproof.Problem18HermitianIrreducibleAnchor20260930.irreducible_probability_le
    G hG hB hsym shift hshift hr hrn
  have hsum := div_le_div_of_nonneg_right hcr (by positivity :
    (0 : ℝ)≤Nat.card (Sample (matrixHermitianForm G) m))
  rw [add_div] at hsum
  have hq : (1 : ℝ)≤Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hp : (Fintype.card K : ℝ)^((m+m+127)/128)≤(Fintype.card K : ℝ)^(m+m) :=
    pow_le_pow_right₀ hq (by omega)
  have hinv : ((Fintype.card K : ℝ)^(m+m))⁻¹≤((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hp
  have hpos : (0 : ℝ)≤((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by positivity
  change (Nat.card {z : Sample (matrixHermitianForm G) m // Bad z} : ℝ)/Nat.card (Sample (matrixHermitianForm G) m)≤_
  simp only [←Nat.card_eq_fintype_card] at hred hirr
  change (Nat.card {z : Sample (matrixHermitianForm G) m // Red z} : ℝ)/Nat.card (Sample (matrixHermitianForm G) m)≤_ at hred
  change (Nat.card {z : Sample (matrixHermitianForm G) m // Irr z} : ℝ)/Nat.card (Sample (matrixHermitianForm G) m)≤_ at hirr
  rw [Nat.card_eq_fintype_card (α := K)] at hred hirr
  nlinarith

end Mathproof.Problem18HermitianFullAnchorCoordinates20260930
end

-- Module 637/1686: Mathproof.Meta.Problem18AlternatingCoordinateRestriction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AlternatingCoordinateRestriction20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930 (Upper)
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AlternatingCoordinateModel20260930
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930 (pullback pullback_apply)
variable {K : Type*} [Field K] [Fintype K] {n s : ℕ}

def alternatingSpace (B : LinearMap.BilinForm K (Fin n → K)) :
    AddSubgroup (Module.End K (Fin n → K)) where
  carrier := {T | (∀x y,B (T x) y=B x (T y)) ∧ ∀x,B x (T x)=0}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro T U hT hU
    constructor
    · intro x y; simp only [LinearMap.add_apply,map_add]; rw [hT.1,hU.1]
    · intro x; simp only [LinearMap.add_apply,map_add,hT.2,hU.2,add_zero]
  neg_mem' := by
    intro T hT
    constructor
    · intro x y; simp only [LinearMap.neg_apply,map_neg]; rw [hT.1]
    · intro x; simp only [LinearMap.neg_apply,map_neg,hT.2,neg_zero]

local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective

def coordinates (B : LinearMap.BilinForm K (Fin n → K))
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (Z : Finset (Upper s)) :
    alternatingSpace B →+ (Z → K) where
  toFun T p := B (T.val (E (Pi.single p.val.val.1 1))) (E (Pi.single p.val.val.2 1))
  map_zero' := by funext p; simp
  map_add' T U := by
    funext p
    change B (T.val (E (Pi.single p.val.val.1 1)) + U.val (E (Pi.single p.val.val.1 1)))
      (E (Pi.single p.val.val.2 1)) = _
    exact LinearMap.congr_fun (map_add B _ _) _

theorem coordinates_surjective
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.SeparatingLeft)
    (hsym : ∀x y,B y x= -B x y)
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (Z : Finset (Upper s)) : Function.Surjective (coordinates B E Z) := by
  classical
  intro u
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hE)
  let c : Upper s → K := fun p => if h : p∈Z then u ⟨p,h⟩ else 0
  let A : AltMat s K := ⟨altOfFun c,altOfFun_isAlt c⟩
  let C := A.val.toBilin'
  let D := pullback (RingEquiv.refl K) C L
  have hD : ∀x y,D y x=(-1 : K)*(RingEquiv.refl K) (D x y) := by
    intro x y
    simpa only [D,pullback_apply,RingEquiv.refl_apply,neg_one_mul,C]
      using ((toBilin_isAlt A).neg_eq (L x) (L y)).symm
  have hs : ∀x y,B y x=(-1 : K)*(RingEquiv.refl K) (B x y) := by
    intro x y; simpa only [RingEquiv.refl_apply,neg_one_mul] using hsym x y
  let T : alternatingSpace B := ⟨formOperator (RingEquiv.refl K) B hB D,
    formOperator_selfAdjoint (RingEquiv.refl K) B hB (-1 : K) (neg_ne_zero.mpr one_ne_zero) hs D hD,
    formOperator_alternating (RingEquiv.refl K) B hB (-1 : K) (neg_ne_zero.mpr one_ne_zero) hs D hD
      (fun x => toBilin_isAlt A (L x))⟩
  refine ⟨T,?_⟩
  funext p
  change B (formOperator (RingEquiv.refl K) B hB D (E (Pi.single p.val.val.1 1)))
    (E (Pi.single p.val.val.2 1))=u p
  rw [formOperator_spec (RingEquiv.refl K) B hB D]
  change C (L (E (Pi.single p.val.val.1 1))) (L (E (Pi.single p.val.val.2 1)))=u p
  have hLE (x : Fin s → K) : L (E x)=x := LinearMap.congr_fun hL x
  rw [hLE,hLE]
  simp only [C,Matrix.toBilin'_single,A,altOfFun_apply_lt p.val.property]
  simp [c,p.property]

theorem zero_coordinates_card_mul
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.SeparatingLeft)
    (hsym : ∀x y,B y x= -B x y)
    (E : (Fin s → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (Z : Finset (Upper s)) :
    Nat.card {T : alternatingSpace B // ∀p∈Z,
      B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0}*
      Fintype.card K^Z.card=Nat.card (alternatingSpace B) := by
  have h := Mathproof.Problem18AdditiveFiberCount20260930.surjective_fiber_card_mul
    (coordinates B E Z) (coordinates_surjective B hB hsym E hE Z) 0
  have hc : Nat.card {T : alternatingSpace B // coordinates B E Z T=0}=
      Nat.card {T : alternatingSpace B // ∀p∈Z,
        B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun T => by
      constructor
      · intro h p hp; exact congrFun h ⟨p,hp⟩
      · intro h; funext p; exact h p.val p.property)
  rw [hc] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe] using h

end Mathproof.Problem18AlternatingCoordinateRestriction20260930
end

-- Module 638/1686: Mathproof.Meta.Problem18AlternatingPreservationCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AlternatingPreservationCount20260930
open Mathproof.Problem18AlternatingCoordinateRestriction20260930
open Mathproof.Problem18SelfAdjointSampleCard20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AnchorForcedCoordinates20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n t a c : ℕ}

/-- Actual preservation forces independently selectable off-diagonal form entries.
The coordinate hypotheses describe an injective family, not a counting oracle. -/
theorem preservation_card_mul_le (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.SeparatingLeft)
    (hsym : ∀x y,B y x= -B x y) (W : Submodule K (Fin n → K))
    (E : (Fin (t+a+c) → K) →ₗ[K] (Fin n → K)) (hE : Function.Injective E)
    (hw : ∀i : Fin (t+a+c), i.val<t+a → E (Pi.single i 1)∈W)
    (hz : ∀j : Fin (t+a+c), j.val<t ∨ t+a≤j.val →
      ∀w∈W,B w (E (Pi.single j 1))=0) :
    Nat.card {T : alternatingSpace B // Preserves W T.val} *
      Fintype.card K^(t.choose 2+t*a+(t+a)*c) ≤ Nat.card (alternatingSpace B) := by
  classical
  let Z := alternatingForcedSet t a c
  have hc := zero_coordinates_card_mul B hB hsym E hE Z
  have hforced (T : alternatingSpace B) (hT : Preserves W T.val)
      (p : Upper (t+a+c)) (hp : p∈Z) :
      B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    change B (T.val (E (Pi.single (alternatingForcedPair t a c u).val.1 1)))
      (E (Pi.single (alternatingForcedPair t a c u).val.2 1))=0
    rcases u with u | u
    · apply hz _ (Or.inl (by simp only [alternatingForcedPair]; exact u.val.2.isLt))
      exact hT _ (hw _ (by simp only [alternatingForcedPair]; have := u.val.1.isLt; omega))
    · rcases u with u | u
      · rw [T.property.1,hsym]
        have hh := hz (alternatingForcedPair t a c (Sum.inr (Sum.inl u))).val.1
          (Or.inl (by simp only [alternatingForcedPair]; exact u.1.isLt))
          (T.val (E (Pi.single (alternatingForcedPair t a c (Sum.inr (Sum.inl u))).val.2 1)))
          (hT _ (hw _ (by simp only [alternatingForcedPair]; have := u.2.isLt; omega)))
        rw [hh,neg_zero]
      · apply hz _ (Or.inr (by simp only [alternatingForcedPair]; omega))
        exact hT _ (hw _ (by simp only [alternatingForcedPair]; exact u.1.isLt))
  have hcard : Nat.card {T : alternatingSpace B // Preserves W T.val} ≤
      Nat.card {T : alternatingSpace B // ∀p∈Z,
        B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0} :=
    Nat.card_le_card_of_injective (fun T => ⟨T.val,hforced T.val T.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg
        (fun z : {T : alternatingSpace B // ∀p∈Z,
          B (T.val (E (Pi.single p.val.1 1))) (E (Pi.single p.val.2 1))=0} => z.val) h))
  have hh := Nat.mul_le_mul_right (Fintype.card K^Z.card) hcard
  rw [hc] at hh
  simpa only [Z,alternatingForcedSet_card] using hh

end Mathproof.Problem18AlternatingPreservationCount20260930
end

-- Module 639/1686: Mathproof.Meta.Problem18AlternatingGeometricPreservation20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AlternatingGeometricPreservation20260930
open Module
open Mathproof.Problem18AlternatingPreservationCount20260930
open Mathproof.Problem18AlternatingCoordinateRestriction20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18SesquiAdaptedCoordinates20260930
open Mathproof.Problem18AnchorEventMap20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

theorem nondegenerate_preservation_card_mul_le (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (hsym : ∀x y,B y x= -B x y) (W : Submodule K (Fin n → K))
    (hW : W ⊓ W.orthogonalBilin B=⊥) :
    Nat.card {T : alternatingSpace B // Preserves W T.val} *
      Fintype.card K^(finrank K W*(n-finrank K W)) ≤ Nat.card (alternatingSpace B) := by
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
  have hg := preservation_card_mul_le B hB.1 hsym W
    (t := 0) (a := k) (c := z)
  rw [Nat.zero_add] at hg
  simp only [Nat.choose_zero_succ,zero_mul] at hg
  have hh := hg E hE hf (by simpa only [Nat.not_lt_zero,false_or] using hl)
  have hd := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal (RingEquiv.refl K) B hB W
  have hz : z=n-k := by dsimp [z,O,k]; omega
  simpa only [Nat.choose_zero_succ,zero_mul,zero_add,hz,k] using hh

theorem isotropic_preservation_card_mul_le (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (hsym : ∀x y,B y x= -B x y) (W : Submodule K (Fin n → K))
    (hW : W≤W.orthogonalBilin B) :
    Nat.card {T : alternatingSpace B // Preserves W T.val} *
      Fintype.card K^((finrank K W).choose 2+finrank K W*(n-2*finrank K W)) ≤
      Nat.card (alternatingSpace B) := by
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
  have hg := preservation_card_mul_le B hB.1 hsym W
    (t := k) (a := 0) (c := z)
  simp only [Nat.add_zero,mul_zero] at hg
  have hh := hg E hE hf (fun j _ => hl j)
  have hd := Mathproof.Problem18SesquiOrthogonalDimension20260930.finrank_add_orthogonal (RingEquiv.refl K) B hB W
  rw [inf_eq_left.mpr hW] at hCdim
  have hz : z=n-2*k := by dsimp [z,k]; omega
  simpa only [mul_zero,add_zero,hz,k] using hh

end Mathproof.Problem18AlternatingGeometricPreservation20260930
end

-- Module 640/1686: Mathproof.Meta.Problem18AlternatingWeightedPreservation20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AlternatingWeightedPreservation20260930
open Mathproof.Problem18WeightedGeometricPreservation20260930 (NondegenerateSubspace GeometricSubspace underlying)
open scoped BigOperators
open Module
open Mathproof.Problem18AlternatingCoordinateRestriction20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18AlternatingGeometricPreservation20260930
open Mathproof.Problem18IsotropicSubspaceCount20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (B : LinearMap.BilinForm K (Fin n → K))

local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
local instance : Nonempty (alternatingSpace B) := ⟨0⟩
noncomputable local instance : Fintype (alternatingSpace B) := Fintype.ofFinite _
noncomputable local instance (k : ℕ) : Fintype (NondegenerateSubspace (RingEquiv.refl K) B k) := Fintype.ofFinite _
noncomputable local instance (k : ℕ) : Fintype (IsotropicSubspace (RingEquiv.refl K) B k) := Fintype.ofFinite _

theorem nondegenerate_weighted_bound (hB : B.Nondegenerate) (hsym : ∀x y,B y x= -B x y)
    (k : ℕ) (hk : k≤n) :
    (∑W : NondegenerateSubspace (RingEquiv.refl K) B k,
      (Nat.card {T : alternatingSpace B // Preserves W.val T.val} : ℝ)/
        Fintype.card (alternatingSpace B))≤4 := by
  classical
  have hcard := Nat.card_le_card_of_injective
    (fun W : NondegenerateSubspace (RingEquiv.refl K) B k =>
      (⟨W.val,W.property.1⟩ : {W : Submodule K (Fin n → K) // finrank K W=k}))
    (by intro x y h; exact Subtype.ext (congrArg (fun z : {W : Submodule K (Fin n → K) // finrank K W=k} => z.val) h))
  have hc : (Fintype.card (NondegenerateSubspace (RingEquiv.refl K) B k) : ℝ)≤
      4*(Fintype.card K : ℝ)^(k*(n-k)+0) := by
    have hh : (Nat.card (NondegenerateSubspace (RingEquiv.refl K) B k) : ℝ)≤
        Nat.card {W : Submodule K (Fin n → K) // finrank K W=k} := by exact_mod_cast hcard
    simpa only [Nat.card_eq_fintype_card,add_zero] using
      hh.trans (Mathproof.Problem18Grassmann20260929.subspace_card_bound n k hk)
  have hp (W : NondegenerateSubspace (RingEquiv.refl K) B k) :
      (Nat.card {T : alternatingSpace B // Preserves W.val T.val} : ℝ)*
        (Fintype.card K : ℝ)^(k*(n-k))≤Fintype.card (alternatingSpace B) := by
    have hh := nondegenerate_preservation_card_mul_le B hB hsym W.val W.property.2
    rw [W.property.1,Nat.card_eq_fintype_card (α := alternatingSpace B)] at hh
    exact_mod_cast hh
  simpa only [pow_zero,mul_one] using weighted_card_bound
    (fun W : NondegenerateSubspace (RingEquiv.refl K) B k => fun T : alternatingSpace B => Preserves W.val T.val)
    (Fintype.card K : ℝ) (by positivity) (k*(n-k)) 0 4 hc hp

theorem isotropic_weighted_bound (hB : B.Nondegenerate) (hsym : ∀x y,B y x= -B x y)
    (k : ℕ) (hk : 2*k≤n) :
    (∑W : IsotropicSubspace (RingEquiv.refl K) B k,
      (Nat.card {T : alternatingSpace B // Preserves W.val T.val} : ℝ)/
        Fintype.card (alternatingSpace B))≤4*(Fintype.card K : ℝ)^k := by
  classical
  have hc : (Fintype.card (IsotropicSubspace (RingEquiv.refl K) B k) : ℝ)≤
      4*(Fintype.card K : ℝ)^((k.choose 2+k*(n-2*k))+k) := by
    simpa only [Nat.card_eq_fintype_card,isotropic_exponent n k hk] using
      Mathproof.Problem18IsotropicCountBound20260930.isotropic_card_bound (RingEquiv.refl K) B hB k hk
  have hp (W : IsotropicSubspace (RingEquiv.refl K) B k) :
      (Nat.card {T : alternatingSpace B // Preserves W.val T.val} : ℝ)*
        (Fintype.card K : ℝ)^(k.choose 2+k*(n-2*k))≤Fintype.card (alternatingSpace B) := by
    have hW : W.val≤W.val.orthogonalBilin B := fun x hx y hy => W.property.2 y hy x hx
    have hh := isotropic_preservation_card_mul_le B hB hsym W.val hW
    rw [W.property.1,Nat.card_eq_fintype_card (α := alternatingSpace B)] at hh
    exact_mod_cast hh
  exact weighted_card_bound
    (fun W : IsotropicSubspace (RingEquiv.refl K) B k => fun T : alternatingSpace B => Preserves W.val T.val)
    (Fintype.card K : ℝ) (by positivity) (k.choose 2+k*(n-2*k)) k 4 hc hp

theorem geometric_weighted_bound (hB : B.Nondegenerate) (hsym : ∀x y,B y x= -B x y)
    (k : ℕ) (hk : 2*k≤n) :
    (∑W : GeometricSubspace (RingEquiv.refl K) B k,
      (Nat.card {T : alternatingSpace B // Preserves (underlying (RingEquiv.refl K) B W) T.val} : ℝ)/
        Fintype.card (alternatingSpace B))≤8*(Fintype.card K : ℝ)^k := by
  rw [Fintype.sum_sum_type]
  have h1 := nondegenerate_weighted_bound B hB hsym k (by omega)
  have h2 := isotropic_weighted_bound B hB hsym k hk
  have hq : (1 : ℝ)≤(Fintype.card K : ℝ)^k := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  change _+_≤_
  dsimp only [underlying]
  linarith

end Mathproof.Problem18AlternatingWeightedPreservation20260930
end

-- Module 641/1686: Mathproof.Meta.Problem18AlternatingReducibleAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AlternatingReducibleAnchor20260930
open scoped BigOperators
open Module
open Mathproof.Problem18AlternatingCoordinateRestriction20260930
open Mathproof.Problem18AlternatingWeightedPreservation20260930 (geometric_weighted_bound)
open Mathproof.Problem18WeightedGeometricPreservation20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18EmbeddedFieldUnion20260930
open Mathproof.Problem18ProbabilityAssembly20260930
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
local instance (B : LinearMap.BilinForm K (Fin n → K)) : Nonempty (alternatingSpace B) := ⟨0⟩
noncomputable local instance (B : LinearMap.BilinForm K (Fin n → K)) : Fintype (alternatingSpace B) := Fintype.ofFinite _
noncomputable local instance (B : LinearMap.BilinForm K (Fin n → K)) (k : ℕ) :
    Fintype (NondegenerateSubspace (RingEquiv.refl K) B k) := Fintype.ofFinite _
noncomputable local instance (B : LinearMap.BilinForm K (Fin n → K)) (k : ℕ) :
    Fintype (Mathproof.Problem18IsotropicSubspaceCount20260930.IsotropicSubspace (RingEquiv.refl K) B k) := Fintype.ofFinite _

abbrev Sample (B : LinearMap.BilinForm K (Fin n → K)) (m : ℕ) :=
  alternatingSpace B × (Fin m → (Fin n → K)×(Fin n → K))

def DimensionEvent (B : LinearMap.BilinForm K (Fin n → K)) (eps : K)
    (shift : Module.End K (Fin n → K)) (k : ℕ) (z : Sample B m) : Prop :=
  ∃W : GeometricSubspace (RingEquiv.refl K) B k,
    Preserves (underlying (RingEquiv.refl K) B W) z.1.val ∧
    Preserves (underlying (RingEquiv.refl K) B W) (bilinearAnchor B eps shift z.2)

theorem dimension_event_probability_le
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (eps : K) (hsym : IsEpsilonSymmetric eps B) (hskew : ∀x y,B y x= -B x y) (shift : Module.End K (Fin n → K))
    (k : ℕ) (hk : 2*k≤n) (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {z : Sample B m // DimensionEvent B eps shift k z} : ℝ)/
      Fintype.card (Sample B m)≤32*(k+1)*(Fintype.card K : ℝ)^k*
        ((Fintype.card K : ℝ)^(k*(m+m)/32))⁻¹ := by
  classical
  have hA := Mathproof.Problem18AlternatingWeightedPreservation20260930.geometric_weighted_bound B hB hskew k hk
  have h := product_exists_probability_le
    (fun W : GeometricSubspace (RingEquiv.refl K) B k =>
      fun T : alternatingSpace B => Preserves (underlying (RingEquiv.refl K) B W) T.val)
    (fun W : GeometricSubspace (RingEquiv.refl K) B k =>
      fun u : Fin m → (Fin n → K)×(Fin n → K) =>
        Preserves (underlying (RingEquiv.refl K) B W) (bilinearAnchor B eps shift u))
    (8*(Fintype.card K : ℝ)^k)
    (4*(k+1)*((Fintype.card K : ℝ)^(k*(m+m)/32))⁻¹) (by positivity) hA
    (fun W => by
      have hdim := underlying_finrank (RingEquiv.refl K) B W
      have hh := Mathproof.Problem18ShiftedInvariantCount20260930.shifted_bilinear_fixed_probability
        B hB eps hsym.1 (underlying (RingEquiv.refl K) B W) shift m
        (by simpa only [hdim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hk)
        (by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hrn) hr
      simpa only [hdim,Nat.card_eq_fintype_card] using hh)
  change (Nat.card {z : Sample B m // DimensionEvent B eps shift k z} : ℝ)/
    Fintype.card (Sample B m)≤_ at h
  convert h using 1 <;> ring

theorem all_dimensions_probability_le
    (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (eps : K) (hsym : IsEpsilonSymmetric eps B) (hskew : ∀x y,B y x= -B x y) (shift : Module.End K (Fin n → K))
    (hrn : 2*(m+m)≤n) (hr : 256≤ m+m) :
    (Nat.card {z : Sample B m // ∃i : Fin (n/2),DimensionEvent B eps shift (i.val+1) z} : ℝ)/
      Fintype.card (Sample B m)≤96*((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
  classical
  let E : Fin (n/2) → Finset (Sample B m) := fun i =>
    Finset.univ.filter (DimensionEvent B eps shift (i.val+1))
  have he : Finset.univ.filter (fun z : Sample B m =>
      ∃i : Fin (n/2),DimensionEvent B eps shift (i.val+1) z)=Finset.univ.biUnion E := by
    ext z; simp [E]
  have hq : (2 : ℝ)≤Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  calc
    _ = ((Finset.univ.biUnion E).card : ℝ)/Fintype.card (Sample B m) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,he]
    _ ≤ ∑i : Fin (n/2),((E i).card : ℝ)/Fintype.card (Sample B m) := family_union_probability_le E
    _ ≤ ∑i : Fin (n/2),32*((i.val+1 : ℕ)+1 : ℝ)*(Fintype.card K : ℝ)^(i.val+1)*
        ((Fintype.card K : ℝ)^((i.val+1)*(m+m)/32))⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [E,Nat.card_eq_fintype_card,Fintype.card_subtype] using
        dimension_event_probability_le B hB eps hsym hskew shift (i.val+1) (by have := i.isLt; omega) hrn hr
    _ ≤ _ := by
      simpa only [←Fin.sum_univ_eq_sum_range] using reducible_sum_le _ hq (m+m) (n/2) hr

end Mathproof.Problem18AlternatingReducibleAnchor20260930
end

-- Module 642/1686: Mathproof.Meta.Problem18AlternatingIrreducibleAnchor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AlternatingIrreducibleAnchor20260930
open scoped BigOperators
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18CompatibleEmbeddingIncidence20260930
open Mathproof.Problem18FieldInvolutionUnion20260930
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun f : Module.End K (Fin n → K) => (f : _ → _))
    DFunLike.coe_injective
local instance : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩

/-- Actual irreducible nongeneration event for the actual alternating-operator sample,
including every compatible extension field and an arbitrary fixed shift. -/
theorem irreducible_probability_le
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (eps : K) (hsym : IsEpsilonSymmetric eps G.toBilin')
    (hskew : ∀x y,G.toBilin' y x= -G.toBilin' x y)
    (shift : Module.End K (Fin n → K)) (hshift : IsSelfAdjointFor G.toBilin' shift)
    (hr : 256≤ m+m) (hrn : 2*(m+m)≤n) :
    (Nat.card {z : BilinearAlternatingOperator G.toBilin' × (Fin m → (Fin n → K)×(Fin n → K)) //
      IsSimpleModule (pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val) (Fin n → K) ∧
      pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤} : ℝ)/
      Nat.card (BilinearAlternatingOperator G.toBilin' × (Fin m → (Fin n → K)×(Fin n → K))) ≤
      256*((Fintype.card K : ℝ)^(m+m))⁻¹ := by
  classical
  let S := BilinearAlternatingOperator G.toBilin'
  let X := Fin m → (Fin n → K)×(Fin n → K)
  letI : Fintype S := Fintype.ofFinite _
  letI : Nonempty S := ⟨⟨0,⟨by intro x y; simp,by intro x; simp⟩⟩⟩
  have hB := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hG
  have he : eps≠0 := by
    intro hz
    have hh := hsym.1
    rw [hz] at hh
    norm_num at hh
  have hsize : (Fintype.card K : ℝ)^n.choose 2≤Fintype.card S := by
    have hh := Mathproof.Problem18AlternatingCoordinateModel20260930.alternating_sample_card_lower
      G.toBilin' hB hskew
    change Fintype.card K^n.choose 2≤Nat.card S at hh
    rw [Nat.card_eq_fintype_card] at hh
    exact_mod_cast hh
  have h := Mathproof.Problem18ShiftedFieldUnion20260930.all_fields_shifted_probability_le
    (RingEquiv.refl K) eps G.toBilin' hB (fun x y => hsym.2 y x)
    (Subtype.val : S → Module.End K (Fin n → K)) Subtype.val_injective
    (fun s => s.property.1) hsize hr hrn G hG shift eps he
  let P (z : S×X) := IsSimpleModule
    (pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val) (Fin n → K) ∧
      pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤
  let Q (z : S×X) := ∃ i : Index K (RingEquiv.refl K) n,
    ∃ ρ : CompatibleEmbedding i.2.val (fun x y => G.toBilin' x y),
      (∀ a x, z.1.val (ρ.val a x)=ρ.val a (z.1.val x)) ∧
      (∀ a x, bilinearAnchor G.toBilin' eps shift z.2 (ρ.val a x)=
        ρ.val a (bilinearAnchor G.toBilin' eps shift z.2 x))
  have hPQ (z : S×X) (hz : P z) : Q z := by
    letI := hz.1
    have hH : IsSelfAdjointFor G.toBilin' (bilinearAnchor G.toBilin' eps shift z.2) := by
      intro x y
      have ha := anchorSum_isSelfAdjoint hsym m z.2 x y
      simpa only [bilinearAnchor,LinearMap.add_apply,map_add,hshift x y] using
        congrArg (fun a => G.toBilin' x (shift y)+a) ha
    obtain ⟨i,ρ,hc⟩ := Mathproof.Problem18IndexedCommutantCoverage20260930.bilinear_covered
      G.toBilin' hB _ z.1.val hH z.1.property.1 eps hsym hz.2
    refine ⟨i,ρ,?_,?_⟩
    · intro a x
      exact DFunLike.congr_fun (hc a).2.eq.symm x
    · intro a x
      exact DFunLike.congr_fun (hc a).1.eq.symm x
  have hc : Nat.card {z : S×X // P z}≤Nat.card {z : S×X // Q z} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,hPQ z.val z.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg (fun z : {z : S×X // Q z} => z.val) h))
  have hcr : (Nat.card {z : S×X // P z} : ℝ)≤Nat.card {z : S×X // Q z} := by exact_mod_cast hc
  have hb := (div_le_div_of_nonneg_right hcr (by positivity : (0 : ℝ)≤Fintype.card (S×X))).trans h
  simpa only [P,S,X,Nat.card_eq_fintype_card] using hb

end Mathproof.Problem18AlternatingIrreducibleAnchor20260930
end

-- Module 643/1686: Mathproof.Meta.Problem18AlternatingFullAnchorCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AlternatingFullAnchorCoordinates20260930
open scoped BigOperators
open Module
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18AlternatingReducibleAnchor20260930
open Mathproof.Problem18WeightedGeometricPreservation20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective

/-- Concrete coordinate-space full-sample low-rank anchor estimate. All
reducible and irreducible obstructions are counted in the actual sample. -/
theorem nongeneration_probability_le
    (G : Matrix (Fin n) (Fin n) K) (hG : G.det≠0)
    (eps : K) (hsym : IsEpsilonSymmetric eps G.toBilin')
    (hskew : ∀x y,G.toBilin' y x= -G.toBilin' x y)
    (shift : Module.End K (Fin n → K)) (hshift : IsSelfAdjointFor G.toBilin' shift)
    (hr : 256≤ m+m) (hrn : 2*(m+m)≤n) :
    (Nat.card {z : Sample G.toBilin' m //
      pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤} : ℝ)/
      Nat.card (Sample G.toBilin' m)≤640*((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype (Sample G.toBilin' m) := Fintype.ofFinite _
  letI : Nonempty (Sample G.toBilin' m) := ⟨(0,fun _ => (0,0))⟩
  have hB := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hG
  let Bad (z : Sample G.toBilin' m) := pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val≠⊤
  let Red (z : Sample G.toBilin' m) := ∃i : Fin (n/2), DimensionEvent G.toBilin' eps shift (i.val+1) z
  let Irr (z : Sample G.toBilin' m) :=
    IsSimpleModule (pairAlgebra (bilinearAnchor G.toBilin' eps shift z.2) z.1.val) (Fin n → K) ∧ Bad z
  have hcover (z : Sample G.toBilin' m) (hz : Bad z) : Red z ∨ Irr z := by
    have hH : IsSelfAdjointFor G.toBilin' (bilinearAnchor G.toBilin' eps shift z.2) := by
      intro x y
      have ha := anchorSum_isSelfAdjoint hsym m z.2 x y
      simpa only [bilinearAnchor,LinearMap.add_apply,map_add,hshift x y] using
        congrArg (fun a => G.toBilin' x (shift y)+a) ha
    rcases Mathproof.Problem18AnchorGeometricCoverage20260930.bilinear_nongeneration_covered
      G.toBilin' hB _ z.1.val hH z.1.property.1 hz with hred | hirr
    · left
      obtain ⟨W,hW,hk,hWH,hWT,hgeom⟩ := hred
      have hkpos := Submodule.one_le_finrank_iff.mpr hW
      simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
      let i : Fin (n/2) := ⟨finrank K W-1,by omega⟩
      have hi : finrank K W=i.val+1 := by dsimp only [i]; omega
      refine ⟨i,?_⟩
      rcases hgeom with hg | hg
      · exact ⟨Sum.inl ⟨W,hi,hg⟩,hWT,hWH⟩
      · exact ⟨Sum.inr ⟨W,hi,fun x hx y hy => hg hy x hx⟩,hWT,hWH⟩
    · exact Or.inr hirr
  have hc : Nat.card {z : Sample G.toBilin' m // Bad z}≤
      Nat.card {z : Sample G.toBilin' m // Red z ∨ Irr z} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,hcover z.val z.property⟩)
      (by intro x y h; exact Subtype.ext (congrArg
        (fun z : {z : Sample G.toBilin' m // Red z ∨ Irr z} => z.val) h))
  have hor : Nat.card {z : Sample G.toBilin' m // Red z ∨ Irr z}≤
      Nat.card {z : Sample G.toBilin' m // Red z}+Nat.card {z : Sample G.toBilin' m // Irr z} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_or Red Irr
  have hcr : (Nat.card {z : Sample G.toBilin' m // Bad z} : ℝ)≤
      Nat.card {z : Sample G.toBilin' m // Red z}+Nat.card {z : Sample G.toBilin' m // Irr z} := by
    exact_mod_cast hc.trans hor
  have hred := all_dimensions_probability_le G.toBilin' hB eps hsym hskew shift hrn hr
  have hirr := Mathproof.Problem18AlternatingIrreducibleAnchor20260930.irreducible_probability_le
    G hG eps hsym hskew shift hshift hr hrn
  have hsum := div_le_div_of_nonneg_right hcr (by positivity :
    (0 : ℝ)≤Nat.card (Sample G.toBilin' m))
  rw [add_div] at hsum
  have hq : (1 : ℝ)≤Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hp : (Fintype.card K : ℝ)^((m+m+127)/128)≤(Fintype.card K : ℝ)^(m+m) :=
    pow_le_pow_right₀ hq (by omega)
  have hinv : ((Fintype.card K : ℝ)^(m+m))⁻¹≤((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hp
  have hpos : (0 : ℝ)≤((Fintype.card K : ℝ)^((m+m+127)/128))⁻¹ := by positivity
  change (Nat.card {z : Sample G.toBilin' m // Bad z} : ℝ)/Nat.card (Sample G.toBilin' m)≤_
  simp only [←Nat.card_eq_fintype_card] at hred hirr
  change (Nat.card {z : Sample G.toBilin' m // Red z} : ℝ)/Nat.card (Sample G.toBilin' m)≤_ at hred
  change (Nat.card {z : Sample G.toBilin' m // Irr z} : ℝ)/Nat.card (Sample G.toBilin' m)≤_ at hirr
  rw [Nat.card_eq_fintype_card (α := K)] at hred hirr
  nlinarith

end Mathproof.Problem18AlternatingFullAnchorCoordinates20260930
end

-- Module 644/1686: Mathproof.Meta.Problem18AnchorResidualAverage20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorResidualAverage20261001
noncomputable section
open Classical Matrix
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorSelectionNormalization20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18HyperbolicGramCoordinates20260930
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false

/-- Finite averaging over actual residual coordinates preserves a uniform
pointwise bound; the event can depend on all residual coordinates. -/
theorem probability_product_bound {Z X : Type*} [Fintype Z] [Fintype X]
    (P : Z→X→Prop) (ε : ℝ) (hε : 0≤ε) (h : ∀z,probability (P z)≤ε) :
    probability (fun z : Z×X=>P z.1 z.2)≤ε := by
  rw [←reference_eq_product]
  unfold reference
  by_cases hz : Fintype.card Z=0
  · simp [hz,hε]
  · have hzR : (0:ℝ)<Fintype.card Z := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (div_le_iff₀ hzR).mpr
    calc
      _ ≤ ∑_z:Z,ε := Finset.sum_le_sum (fun z _=>h z)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

variable {K Z : Type*} [Field K] [Fintype K] [Fintype Z] {n m : ℕ}
local instance : Finite (Module.End K (Fin n→K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n→K)=>(T : _→_)) DFunLike.coe_injective

end
end Mathproof.Problem18AnchorResidualAverage20261001
end

-- Module 645/1686: Mathproof.Meta.Problem18AnchorMatrixProbability20261001
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18AnchorMatrixProbability20261001
noncomputable section
open Classical Matrix Module
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedComplementBounds20261001 (probability_equiv)
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18FinalFactor20260930
attribute [local instance] Fintype.ofFinite
attribute [local irreducible] Finset.univ
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}
local instance : Finite (Module.End K (Fin n→K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n→K)=>(T : _→_)) DFunLike.coe_injective

/-- Generation is unchanged by the actual matrix/operator algebra equivalence. -/
theorem matrix_adjoin_ne_top_iff (H T : Matrix (Fin n) (Fin n) K) :
    pairAlgebra H.toLin' T.toLin'≠⊤ ↔ Algebra.adjoin K ({H,T}:Set (Matrix (Fin n) (Fin n) K))≠⊤ := by
  let φ := Matrix.toLinAlgEquiv' (R:=K) (n:=Fin n)
  have hmap : (Algebra.adjoin K ({H,T}:Set (Matrix (Fin n) (Fin n) K))).map φ.toAlgHom=
      pairAlgebra H.toLin' T.toLin' := by
    rw [AlgHom.map_adjoin]
    simp only [Set.image_insert_eq,Set.image_singleton]
    rfl
  have htop : (⊤:Subalgebra K (Matrix (Fin n) (Fin n) K)).map φ.toAlgHom=⊤ := by
    rw [Algebra.map_top]
    exact (AlgHom.range_eq_top φ.toAlgHom).mpr φ.surjective
  rw [←hmap,←htop]
  exact not_congr (Subalgebra.map_injective φ.injective).eq_iff

private theorem hermitianForm_one [StarRing K] :
    matrixHermitianForm (1:Matrix (Fin n) (Fin n) K)=standardHermitian n := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [matrixHermitianForm_apply,Matrix.one_mulVec,standardHermitian_apply]

/-- The concrete Hermitian matrix pair law is the already-certified full anchor
law transported along actual finite sample bijections. -/
theorem hermitian_matrix_anchor [StarRing K]
    (S : selfAdjoint (Matrix (Fin n) (Fin n) K))
    (hr : 256 ≤ m + m) (hrn : 2 * (m + m) ≤ n) :
    probability (fun z : selfAdjoint (Matrix (Fin n) (Fin n) K) × (Fin m→(Fin n→K)×(Fin n→K))=>
      Algebra.adjoin K ({S.val+packed z.2*hyperbolicMetric m (1:K)*(packed z.2)ᴴ,z.1.val}:
        Set (Matrix (Fin n) (Fin n) K))≠⊤) ≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  let B := matrixHermitianForm (1:Matrix (Fin n) (Fin n) K)
  have heB : B=standardHermitian n := hermitianForm_one
  have hs : B.IsSymm := heB.symm ▸ standardHermitian_symm n
  have hn : B.Nondegenerate := by
    have hl : B.SeparatingLeft := heB.symm ▸ standardHermitian_separating n
    exact ⟨hl,fun x hx=>hl x (fun y=>hs.isRefl.eq_zero (hx y))⟩
  have hS : HermitianSelfAdjoint B S.val.toLin' := by
    rw [heB]
    exact (Mathproof.Problem18HermitianSpectralMatrix20261001.standardMatrixEquiv n |>.symm S).property
  have hp0 := Mathproof.Problem18HermitianFullAnchorCoordinates20260930.nongeneration_probability_le
    (1:Matrix (Fin n) (Fin n) K) (by simp) hn hs S.val.toLin' hS hr hrn
  have hp : probability (fun z : Mathproof.Problem18HermitianReducibleAnchor20260930.Sample B m=>
    pairAlgebra (hermitianAnchor B S.val.toLin' z.2) z.1.val≠⊤)≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    simpa only [probability,Nat.card_eq_fintype_card,standardForm] using hp0
  rw [heB] at hp
  let e := (Mathproof.Problem18HermitianSpectralMatrix20261001.standardMatrixEquiv (K:=K) n).symm.prodCongr
    (Equiv.refl (Fin m→(Fin n→K)×(Fin n→K)))
  have ht := probability_equiv e (fun z : Mathproof.Problem18HermitianReducibleAnchor20260930.Sample (standardHermitian n) m =>
      pairAlgebra (hermitianAnchor (standardHermitian n) S.val.toLin' z.2) z.1.val ≠ ⊤)
  have hp := le_trans (c := 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹) ht.le (by
    simp only [probability, ←Nat.card_eq_fintype_card] at hp ⊢
    convert! hp using 1 <;> rfl)
  have ha (u : Fin m→(Fin n→K)×(Fin n→K)) :
      hermitianAnchor (standardHermitian n) S.val.toLin' u=
        (S.val+packed u*hyperbolicMetric m (1:K)*(packed u)ᴴ).toLin' := by
    rw [←hermitianForm_one]
    unfold hermitianAnchor
    rw [←packed_hermitian_gram_operator u (1:Matrix (Fin n) (Fin n) K),Matrix.mul_one]
    exact (Matrix.toLin'.map_add _ _).symm
  change probability (fun z : selfAdjoint (Matrix (Fin n) (Fin n) K) × (Fin m→(Fin n→K)×(Fin n→K))=>
    pairAlgebra (hermitianAnchor (standardHermitian n) S.val.toLin' z.2) z.1.val.toLin'≠⊤)≤_ at hp
  simpa only [ha,matrix_adjoin_ne_top_iff] using hp

/-- The ordinary symmetric matrix reference uses every diagonal entry, in all
characteristics; it is not replaced by alternating noise. -/
theorem ordinary_matrix_anchor
    (S : Mathproof.Problem18CharTwoGram20260930.SymMat n K)
    (hr : 256 ≤ m + m) (hrn : 2 * (m + m) ≤ n) :
    probability (fun z : Mathproof.Problem18CharTwoGram20260930.SymMat n K × (Fin m→(Fin n→K)×(Fin n→K))=>
      Algebra.adjoin K ({S.val+packed z.2*hyperbolicMetric m (1:K)*(packed z.2)ᵀ,z.1.val}:
        Set (Matrix (Fin n) (Fin n) K))≠⊤) ≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  have hs : IsEpsilonSymmetric (1:K) (standardForm n) := by
    refine ⟨by simp,?_⟩
    intro x y
    simpa only [one_mul] using (standardForm_symm (K:=K) n).eq x y
  have hS : IsSelfAdjointFor (standardForm n) S.val.toLin' :=
    (Mathproof.Problem18OrdinarySpectralMatrix20261001.standardMatrixEquiv n |>.symm S).property
  have hp0 := Mathproof.Problem18BilinearFullAnchorCoordinates20260930.nongeneration_probability_le
    (1:Matrix (Fin n) (Fin n) K) (by simp) (1:K) hs S.val.toLin' hS hr hrn
  have hp : probability (fun z : Mathproof.Problem18BilinearReducibleAnchor20260930.Sample (standardForm n) m=>
    pairAlgebra (bilinearAnchor (standardForm n) 1 S.val.toLin' z.2) z.1.val≠⊤)≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    simpa only [probability,Nat.card_eq_fintype_card,standardForm] using hp0
  let e := (Mathproof.Problem18OrdinarySpectralMatrix20261001.standardMatrixEquiv (K:=K) n).symm.prodCongr
    (Equiv.refl (Fin m→(Fin n→K)×(Fin n→K)))
  have ht := probability_equiv e (fun z : Mathproof.Problem18BilinearReducibleAnchor20260930.Sample (standardForm n) m =>
      pairAlgebra (bilinearAnchor (standardForm n) 1 S.val.toLin' z.2) z.1.val ≠ ⊤)
  have hp := le_trans (c := 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹) ht.le (by
    simp only [probability, ←Nat.card_eq_fintype_card] at hp ⊢
    convert! hp using 1 <;> rfl)
  have ha (u : Fin m→(Fin n→K)×(Fin n→K)) :
      bilinearAnchor (standardForm n) 1 S.val.toLin' u=
        (S.val+packed u*hyperbolicMetric m (1:K)*(packed u)ᵀ).toLin' := by
    unfold bilinearAnchor standardForm
    rw [←packed_gram_operator u (1:K) (1:Matrix (Fin n) (Fin n) K),Matrix.mul_one]
    exact (Matrix.toLin'.map_add _ _).symm
  change probability (fun z : Mathproof.Problem18CharTwoGram20260930.SymMat n K × (Fin m→(Fin n→K)×(Fin n→K))=>
    pairAlgebra (bilinearAnchor (standardForm n) 1 S.val.toLin' z.2) z.1.val.toLin'≠⊤)≤_ at hp
  simpa only [ha,matrix_adjoin_ne_top_iff] using hp

/-- The exact self-adjoint matrix reference used by the ordinary conditioned
law is the same full symmetric sample, including all diagonal entries. -/
theorem ordinary_selfAdjoint_matrix_anchor [StarRing K] [TrivialStar K]
    (S : selfAdjoint (Matrix (Fin n) (Fin n) K))
    (hr : 256 ≤ m + m) (hrn : 2 * (m + m) ≤ n) :
    probability (fun z : selfAdjoint (Matrix (Fin n) (Fin n) K) × (Fin m→(Fin n→K)×(Fin n→K))=>
      Algebra.adjoin K ({S.val+packed z.2*hyperbolicMetric m (1:K)*(packed z.2)ᴴ,z.1.val}:
        Set (Matrix (Fin n) (Fin n) K))≠⊤) ≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  let e := (Mathproof.Problem18OddConditionedGram20260930.matrixEquiv (K:=K) n).symm
  have hp := ordinary_matrix_anchor (e S) hr hrn
  have ht := probability_equiv (e.prodCongr (Equiv.refl (Fin m→(Fin n→K)×(Fin n→K)))) (fun z : Mathproof.Problem18CharTwoGram20260930.SymMat n K × (Fin m→(Fin n→K)×(Fin n→K)) =>
      Algebra.adjoin K ({(e S).val+packed z.2*hyperbolicMetric m (1:K)*(packed z.2)ᵀ,z.1.val}:
        Set (Matrix (Fin n) (Fin n) K)) ≠ ⊤)
  have hp := le_trans (c := 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹) ht.le (by
    simp only [probability, ←Nat.card_eq_fintype_card] at hp ⊢
    convert! hp using 1 <;> rfl)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, probability,
    ←Nat.card_eq_fintype_card] at hp ⊢
  convert! hp using 1 <;> rfl

end
end Mathproof.Problem18AnchorMatrixProbability20261001
end

-- Module 646/1686: Mathproof.Meta.Problem18AnchorAlternatingMatrixProbability20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorAlternatingMatrixProbability20261001
noncomputable section
open Classical Matrix Module
open scoped Matrix BigOperators
open Mathproof.Problem18AlternatingCoordinateModel20260930
open Mathproof.Problem18AnchorTarget20260930
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18FinalFactor20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18AnchorMatrixProbability20261001
open Mathproof.Problem18CompatibleCommutantCoverage20260930 (pairAlgebra)
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedComplementBounds20261001 (probability_equiv)
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {n m : ℕ}
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local irreducible] Finset.univ
local instance : Finite (Module.End K (Fin n→K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n→K)=>(T : _→_)) DFunLike.coe_injective

/-- The actual alternating operator sample for I is exactly the full strict-upper
matrix sample. The source shift remains an arbitrary symmetric matrix. -/
def alternatingMatrixEquiv (n : ℕ) :
    BilinearAlternatingOperator (standardForm (K:=K) n) ≃ AltMat n K where
  toFun T := ⟨T.val.toMatrix',by
    apply isAlt_of_quadForm_eq_zero
    intro x
    have hh := T.property.2 x
    simpa only [standardForm,Matrix.toBilin'_apply',Matrix.one_mulVec,
      ←Matrix.toLin'_apply,Matrix.toLin'_toMatrix',Matrix.toLin'_one,LinearMap.id_apply,dotProduct_comm] using hh⟩
  invFun A := ⟨A.val.toLin',by
    have hs : A.val.IsSymm := by
      rw [Matrix.IsSymm,A.property.skew]
      ext i j
      exact CharTwo.neg_eq _
    exact (Mathproof.Problem18OrdinarySpectralMatrix20261001.standardMatrixEquiv n |>.symm ⟨A.val,hs⟩).property,
    by
      intro x
      rw [standardForm,Matrix.toBilin'_apply',Matrix.one_mulVec,
        Matrix.toLin'_apply,dotProduct_comm]
      exact quadForm_eq_zero_of_isAlt A.property x⟩
  left_inv T := Subtype.ext (Matrix.toLin'_toMatrix' T.val)
  right_inv A := Subtype.ext (LinearMap.toMatrix'_toLin' A.val)

/-- The alternating complementary reference law permits an arbitrary ordinary
symmetric shift, exactly as produced by the residual source coordinates. -/
theorem alternating_matrix_anchor
    (S : Mathproof.Problem18CharTwoGram20260930.SymMat n K)
    (hr : 256 ≤ m + m) (hrn : 2 * (m + m) ≤ n) :
    probability (fun z : ({p : Fin n×Fin n // p.1<p.2}→K) × (Fin m→(Fin n→K)×(Fin n→K))=>
      Algebra.adjoin K ({S.val+packed z.2*hyperbolicMetric m (1:K)*(packed z.2)ᵀ,altOfFun z.1}:
        Set (Matrix (Fin n) (Fin n) K))≠⊤) ≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  have hs : IsEpsilonSymmetric (1:K) (standardForm n) := by
    refine ⟨by simp,?_⟩
    intro x y
    simpa only [one_mul] using (standardForm_symm (K:=K) n).eq x y
  have hk : ∀x y,standardForm (K:=K) n y x= -standardForm n x y := by
    intro x y
    rw [CharTwo.neg_eq]
    exact (standardForm_symm n).eq y x
  have hS : IsSelfAdjointFor (standardForm n) S.val.toLin' :=
    (Mathproof.Problem18OrdinarySpectralMatrix20261001.standardMatrixEquiv n |>.symm S).property
  have hp0 := Mathproof.Problem18AlternatingFullAnchorCoordinates20260930.nongeneration_probability_le
    (1:Matrix (Fin n) (Fin n) K) (by simp) (1:K) hs hk S.val.toLin' hS hr hrn
  have hp : probability (fun z : Mathproof.Problem18AlternatingReducibleAnchor20260930.Sample (standardForm n) m=>
    pairAlgebra (bilinearAnchor (standardForm n) 1 S.val.toLin' z.2) z.1.val≠⊤)≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    simpa only [probability,Nat.card_eq_fintype_card,standardForm] using hp0
  let e := ((altEquivStrict (n:=n) (K:=K)).symm.trans (alternatingMatrixEquiv n).symm).prodCongr
    (Equiv.refl (Fin m→(Fin n→K)×(Fin n→K)))
  have ht := probability_equiv e (fun z : Mathproof.Problem18AlternatingReducibleAnchor20260930.Sample (standardForm n) m =>
      pairAlgebra (bilinearAnchor (standardForm n) 1 S.val.toLin' z.2) z.1.val ≠ ⊤)
  have hp := le_trans (c := 640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹) ht.le (by
    simp only [probability, ←Nat.card_eq_fintype_card] at hp ⊢
    convert! hp using 1 <;> rfl)
  have ha (u : Fin m→(Fin n→K)×(Fin n→K)) :
      bilinearAnchor (standardForm n) 1 S.val.toLin' u=
        (S.val+packed u*hyperbolicMetric m (1:K)*(packed u)ᵀ).toLin' := by
    unfold bilinearAnchor standardForm
    rw [←packed_gram_operator u (1:K) (1:Matrix (Fin n) (Fin n) K),Matrix.mul_one]
    exact (Matrix.toLin'.map_add _ _).symm
  change probability (fun z : ({p : Fin n×Fin n // p.1<p.2}→K) × (Fin m→(Fin n→K)×(Fin n→K))=>
    pairAlgebra (bilinearAnchor (standardForm n) 1 S.val.toLin' z.2) (altOfFun z.1).toLin'≠⊤)≤_ at hp
  simpa only [ha,matrix_adjoin_ne_top_iff] using hp
end
end Mathproof.Problem18AnchorAlternatingMatrixProbability20261001
end

-- Module 647/1686: Mathproof.Meta.Problem18AnchorTensorDecomposition20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorTensorDecomposition20261001
noncomputable section
open Classical Matrix
open scoped BigOperators Matrix
open Mathproof.Problem18RootTensorGramCoordinates20261001
open Mathproof.Problem18RootConditionedMetric20261001
open Mathproof.Problem18HyperbolicGramCoordinates20260930
variable {K : Type*} [Field K] [StarRing K] {a b d m r : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- The frozen tensor Gram is the sum of the actual single-coordinate Grams. -/
theorem tensorGram_inner_sum (J : Matrix (Fin d) (Fin d) K)
    (N : Fin d→Fin a→Fin b→K) :
    tensorGram J N=∑i,(rowBlock N i)ᵀ*J*((rowBlock N i)ᵀ)ᴴ := by
  simp only [tensorGram,metricGram,Matrix.transpose_sum,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_assoc,Matrix.conjTranspose_transpose,
    Matrix.transpose_conjTranspose]

/-- Every contribution and residual shift stays inside the actual Hermitian
sample space, including the trivial-star ordinary specialization. -/
theorem tensorGram_isHermitian (J : Matrix (Fin d) (Fin d) K) (hJ : J.IsHermitian)
    (N : Fin d→Fin a→Fin b→K) : (tensorGram J N).IsHermitian := by
  rw [tensorGram_inner_sum]
  change (∑i,(rowBlock N i)ᵀ*J*((rowBlock N i)ᵀ)ᴴ)ᴴ=_
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hJ

/-- Splitting the first actual tensor coordinate exposes one independent raw
matrix and retains every other contribution in an explicit residual sum. -/
theorem tensorGram_inner_succ (J : Matrix (Fin d) (Fin d) K)
    (N : Fin d→Fin (a+1)→Fin b→K) :
    tensorGram J N=(rowBlock N 0)ᵀ*J*((rowBlock N 0)ᵀ)ᴴ+
      tensorGram J (fun r i j=>N r i.succ j) := by
  rw [tensorGram_inner_sum,Fin.sum_univ_succ,tensorGram_inner_sum]
  rfl

/-- Exact orthogonal row-block Gram identity over arbitrary characteristic. -/
theorem gram_fromCols (H : Matrix (Fin d) (Fin d) K)
    (C : Matrix (Fin r) (Fin r) K) (X : Matrix (Fin b) (Fin d) K)
    (Y : Matrix (Fin b) (Fin r) K) :
    fromCols X Y * fromBlocks H 0 0 C * (fromCols X Y)ᴴ=
      X*H*Xᴴ+Y*C*Yᴴ := by
  rw [Matrix.fromCols_mul_fromBlocks,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero,add_zero,zero_add]

/-- Literal flat coordinates for a metric split; the reindexing is an actual
bijection and does not alter the Gram law. -/
theorem gram_reindex_columns (H : Matrix (Fin d) (Fin d) K)
    (C : Matrix (Fin r) (Fin r) K) (X : Matrix (Fin b) (Fin d) K)
    (Y : Matrix (Fin b) (Fin r) K) :
    (fromCols X Y).submatrix id finSumFinEquiv.symm *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks H 0 0 C) *
      ((fromCols X Y).submatrix id finSumFinEquiv.symm)ᴴ=
      X*H*Xᴴ+Y*C*Yᴴ := by
  change (fromCols X Y).submatrix id finSumFinEquiv.symm *
    (fromBlocks H 0 0 C).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
    ((fromCols X Y)ᴴ).submatrix finSumFinEquiv.symm id=_
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact gram_fromCols H C X Y

/-- The exposed hyperbolic rows in the actual source metric are precisely the
already-certified Hermitian anchor sampler. Residual rows are an explicit shift. -/
theorem hyperbolic_residual_gram
    (u : Fin m→(Fin b→K)×(Fin b→K))
    (C : Matrix (Fin r) (Fin r) K) (Y : Matrix (Fin b) (Fin r) K) :
    (fromCols (packed u) Y).submatrix id finSumFinEquiv.symm *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks (hyperbolicMetric m (1:K)) 0 0 C) *
      ((fromCols (packed u) Y).submatrix id finSumFinEquiv.symm)ᴴ=
      (∑j,(Matrix.vecMulVec (u j).1 (star (u j).2)+Matrix.vecMulVec (u j).2 (star (u j).1)))+
        Y*C*Yᴴ := by
  rw [gram_reindex_columns,packed_hermitian_gram]

/-- Actual raw tensor rows split bijectively into their first coordinate matrix
and their remaining coordinate rows. -/
def tensorRowsEquiv (d a b : ℕ) :
    (Fin d→Fin (a+1)→Fin b→K) ≃
      Matrix (Fin b) (Fin d) K × (Fin d→Fin a→Fin b→K) where
  toFun N := (fun j r=>N r 0 j,fun r i j=>N r i.succ j)
  invFun z r i j := Fin.cases (z.1 j r) (fun k=>z.2 r k j) i
  left_inv N := by
    funext r i j
    cases i using Fin.cases <;> rfl
  right_inv z := by
    apply Prod.ext <;> rfl

/-- The literal first-coordinate matrix splits into its hyperbolic and residual
columns by a finite coordinate bijection. -/
def splitColumnsEquiv (d r b : ℕ) :
    Matrix (Fin b) (Fin (d+r)) K ≃
      Matrix (Fin b) (Fin d) K × Matrix (Fin b) (Fin r) K where
  toFun X := (fun i j=>X i (finSumFinEquiv (Sum.inl j)),fun i j=>X i (finSumFinEquiv (Sum.inr j)))
  invFun z := (fromCols z.1 z.2).submatrix id finSumFinEquiv.symm
  left_inv X := by
    funext i j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases j <;> simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.fromCols] <;> rfl
  right_inv z := by
    apply Prod.ext <;> funext i j <;>
      simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.fromCols] <;> rfl

/-- Every actual raw source sample is exactly one hyperbolic anchor sample,
one residual matrix, and the remaining tensor coordinates. -/
def sourceSampleEquiv (m r a b : ℕ) :
    (Fin ((m+m)+r)→Fin (a+1)→Fin b→K) ≃
      ((Fin m→(Fin b→K)×(Fin b→K)) × Matrix (Fin b) (Fin r) K) ×
        (Fin ((m+m)+r)→Fin a→Fin b→K) :=
  (tensorRowsEquiv ((m+m)+r) a b).trans
    (((splitColumnsEquiv (m+m) r b).trans
      ((packedEquiv (K:=K) b m).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

/-- The actual source Gram in those bijective coordinates is the certified
hyperbolic anchor plus an explicit residual shift. -/
theorem sourceSample_gram (C : Matrix (Fin r) (Fin r) K)
    (z : ((Fin m→(Fin b→K)×(Fin b→K)) × Matrix (Fin b) (Fin r) K) ×
      (Fin ((m+m)+r)→Fin a→Fin b→K)) :
    let J := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (hyperbolicMetric m (1:K)) 0 0 C)
    tensorGram J ((sourceSampleEquiv m r a b).symm z)=
      (∑j,(Matrix.vecMulVec (z.1.1 j).1 (star (z.1.1 j).2)+
        Matrix.vecMulVec (z.1.1 j).2 (star (z.1.1 j).1)))+
      (z.1.2*C*z.1.2ᴴ+tensorGram J z.2) := by
  dsimp only
  rw [tensorGram_inner_succ]
  change (fromCols (packed z.1.1) z.1.2).submatrix id finSumFinEquiv.symm *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks (hyperbolicMetric m (1:K)) 0 0 C) *
    ((fromCols (packed z.1.1) z.1.2).submatrix id finSumFinEquiv.symm)ᴴ+
    tensorGram _ z.2=_
  rw [hyperbolic_residual_gram,add_assoc]

end
end Mathproof.Problem18AnchorTensorDecomposition20261001
end

-- Module 648/1686: Mathproof.Meta.Problem18AnchorSourceReference20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorSourceReference20261001
noncomputable section
open Classical Matrix
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorTensorDecomposition20261001
open Mathproof.Problem18AnchorMatrixProbability20261001
open Mathproof.Problem18AnchorResidualAverage20261001
open Mathproof.Problem18AnchorSelectionNormalization20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedComplementBounds20261001 (probability_equiv)
open Mathproof.Problem18RootTensorGramCoordinates20261001
open Mathproof.Problem18HyperbolicGramCoordinates20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {m r a b : ℕ}
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local irreducible] Finset.univ

abbrev SourceRows (K : Type*) (m r a b : ℕ) := Fin ((m+m)+r)→Fin (a+1)→Fin b→K
abbrev Residual (K : Type*) (m r a b : ℕ) :=
  Matrix (Fin b) (Fin r) K × (Fin ((m+m)+r)→Fin a→Fin b→K)

def sourceMetric (C : Matrix (Fin r) (Fin r) K) : Matrix (Fin ((m+m)+r)) (Fin ((m+m)+r)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks (hyperbolicMetric m (1:K)) 0 0 C)

theorem sourceMetric_isSymm (C : Matrix (Fin r) (Fin r) K) (hC : C.IsSymm) :
    (sourceMetric (m:=m) C).IsSymm := by
  apply Matrix.IsSymm.reindex
  apply Matrix.IsSymm.fromBlocks _ (by simp) hC
  apply Matrix.IsSymm.reindex
  ext i j
  cases i <;> cases j <;>
    simp [metricBlocks,Matrix.fromBlocks,Matrix.transpose_apply,Matrix.one_apply,eq_comm]

theorem sourceMetric_isHermitian (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian) :
    (sourceMetric (m:=m) C).IsHermitian := by
  apply Matrix.IsHermitian.reindex
  apply Matrix.IsHermitian.fromBlocks _ (by simp) hC
  apply Matrix.IsHermitian.reindex
  ext i j
  cases i <;> cases j <;>
    simp [metricBlocks,Matrix.fromBlocks,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,apply_ite]

def residualShift (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (z : Residual K m r a b) : selfAdjoint (Matrix (Fin b) (Fin b) K) :=
  ⟨z.1*C*z.1ᴴ+tensorGram (sourceMetric C) z.2,
    (Matrix.isHermitian_mul_mul_conjTranspose _ hC).add
      (tensorGram_isHermitian _ (sourceMetric_isHermitian C hC) z.2)⟩

/-- Exact permutation of actual finite source and reference samples. -/
def referenceSamplesEquiv (T : Type*) :
    (SourceRows K m r a b × T) ≃
      Residual K m r a b × (T × (Fin m→(Fin b→K)×(Fin b→K))) where
  toFun z := let s := sourceSampleEquiv m r a b z.1; ((s.1.2,s.2),(z.2,s.1.1))
  invFun z := ((sourceSampleEquiv m r a b).symm ((z.2.2,z.1.1),z.1.2),z.2.1)
  left_inv z := by
    change ((sourceSampleEquiv m r a b).symm (sourceSampleEquiv m r a b z.1),z.2)=z
    simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv z := by
    simp only [Equiv.apply_symm_apply,Prod.mk.eta]

theorem sampled_source_gram (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (z : Residual K m r a b) (u : Fin m→(Fin b→K)×(Fin b→K)) :
    tensorGram (sourceMetric C) ((sourceSampleEquiv m r a b).symm ((u,z.1),z.2))=
      (residualShift C hC z).val+packed u*hyperbolicMetric m (1:K)*(packed u)ᴴ := by
  dsimp only [sourceMetric,residualShift]
  rw [sourceSample_gram,←packed_hermitian_gram]
  exact add_comm _ _

private theorem reference_from_pointwise {T : Type*} [Fintype T]
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (noise : T→Matrix (Fin b) (Fin b) K) (ε : ℝ) (hε : 0≤ε)
    (hpoint : ∀S : selfAdjoint (Matrix (Fin b) (Fin b) K),
      probability (fun z : T×(Fin m→(Fin b→K)×(Fin b→K))=>
        Algebra.adjoin K ({S.val+packed z.2*hyperbolicMetric m (1:K)*(packed z.2)ᴴ,noise z.1}:
          Set (Matrix (Fin b) (Fin b) K))≠⊤)≤ε) :
    reference (fun M : SourceRows K m r a b=>fun T:T=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,noise T}:Set (Matrix (Fin b) (Fin b) K))≠⊤)≤ε := by
  rw [reference_eq_product]
  rw [←probability_equiv (referenceSamplesEquiv (K:=K) (m:=m) (r:=r) (a:=a) (b:=b) T).symm]
  change probability (fun z : Residual K m r a b × (T×(Fin m→(Fin b→K)×(Fin b→K)))=>
    Algebra.adjoin K ({(tensorGram (sourceMetric C)
      ((sourceSampleEquiv m r a b).symm ((z.2.2,z.1.1),z.1.2))),noise z.2.1}:
        Set (Matrix (Fin b) (Fin b) K))≠⊤)≤ε
  simp only [sampled_source_gram C hC]
  exact probability_product_bound (Z := Residual K m r a b)
    (X := T×(Fin m→(Fin b→K)×(Fin b→K)))
    (fun z s => Algebra.adjoin K ({((residualShift C hC z).val + packed s.2*hyperbolicMetric m (1:K)*(packed s.2)ᴴ),noise s.1}:
      Set (Matrix (Fin b) (Fin b) K)) ≠ ⊤) ε hε
    (fun z=>hpoint (residualShift C hC z))

/-- Actual Hermitian full-source reference estimate after integrating every
residual source coordinate; no source rank or spectral selection is imposed. -/
theorem hermitian_source_reference (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (hr : 256 ≤ m + m) (hrb : 2 * (m + m) ≤ b) :
    reference (fun M : SourceRows K m r a b=>fun T : selfAdjoint (Matrix (Fin b) (Fin b) K)=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,T.val}:Set (Matrix (Fin b) (Fin b) K))≠⊤)≤
        640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  exact reference_from_pointwise C hC Subtype.val _ (by positivity)
    (fun S=>hermitian_matrix_anchor S hr hrb)

/-- Actual full ordinary symmetric reference, with all diagonal coordinates,
uses the same unconditioned source sample and explicit residual shift. -/
theorem ordinary_source_reference [TrivialStar K]
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (hr : 256 ≤ m + m) (hrb : 2 * (m + m) ≤ b) :
    reference (fun M : SourceRows K m r a b=>fun T : selfAdjoint (Matrix (Fin b) (Fin b) K)=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,T.val}:Set (Matrix (Fin b) (Fin b) K))≠⊤)≤
        640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  exact reference_from_pointwise C hC Subtype.val _ (by positivity)
    (fun S=>ordinary_selfAdjoint_matrix_anchor S hr hrb)

/-- Alternating complement noise in characteristic two retains an arbitrary
ordinary residual shift; it is never replaced by full symmetric noise. -/
theorem alternating_source_reference [TrivialStar K] [CharP K 2]
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (hr : 256 ≤ m + m) (hrb : 2 * (m + m) ≤ b) :
    reference (fun M : SourceRows K m r a b=>fun T : {p : Fin b×Fin b // p.1<p.2}→K=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,
        Mathproof.Problem18AlternatingCoordinateModel20260930.altOfFun T}:
          Set (Matrix (Fin b) (Fin b) K))≠⊤)≤
        640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  apply reference_from_pointwise C hC _ _ (by positivity)
  intro S
  let e := (Mathproof.Problem18OddConditionedGram20260930.matrixEquiv (K:=K) b).symm
  have hh := Mathproof.Problem18AnchorAlternatingMatrixProbability20261001.alternating_matrix_anchor
    (e S) hr hrb
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial,probability,
    ←Nat.card_eq_fintype_card] at hh ⊢
  convert! hh using 1 <;> rfl
/-- The literal SymMat reference in the characteristic-two conditioned law has
exactly the same actual sample cardinalities as the self-adjoint matrix subtype. -/
theorem symmetric_source_reference [TrivialStar K]
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (hr : 256 ≤ m + m) (hrb : 2 * (m + m) ≤ b) :
    reference (fun M : SourceRows K m r a b=>fun T : Mathproof.Problem18CharTwoGram20260930.SymMat b K=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,T.val}:Set (Matrix (Fin b) (Fin b) K))≠⊤)≤
        640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
  have hh := ordinary_source_reference (a:=a) C hC hr hrb
  have he : reference (fun M : SourceRows K m r a b=>fun T : Mathproof.Problem18CharTwoGram20260930.SymMat b K=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,T.val}:Set (Matrix (Fin b) (Fin b) K))≠⊤)=
    reference (fun M : SourceRows K m r a b=>fun T : selfAdjoint (Matrix (Fin b) (Fin b) K)=>
      Algebra.adjoin K ({tensorGram (sourceMetric C) M,T.val}:Set (Matrix (Fin b) (Fin b) K))≠⊤) := by
    unfold reference
    congr 1
    apply Finset.sum_congr rfl
    intro M _
    have he' := probability_equiv (Mathproof.Problem18OddConditionedGram20260930.matrixEquiv (K:=K) b)
      (fun T=>Algebra.adjoin K ({tensorGram (sourceMetric C) M,T.val}:Set (Matrix (Fin b) (Fin b) K))≠⊤)
    simp only [probability,←Nat.card_eq_fintype_card] at he' ⊢
    convert! he' using 1 <;> rfl
  rw [he]
  exact hh

end
end Mathproof.Problem18AnchorSourceReference20261001
end

-- Module 649/1686: Mathproof.Meta.Problem18RootConditionedCoordinates20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedCoordinates20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedRows20261001 Problem18InvariantIntersectionAverage20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] {a b d m : Nat}
abbrev Row (a b : Nat) (K : Type*) := Fin a → Fin b → K

/-- The literal dot-product duality in the tensor's first two coordinates. -/
def rowDual : Row a b K →ₗ[K] Module.Dual K (Row a b K) where
  toFun x:={toFun:=fun y=>∑i,∑j,x i j*y i j
            map_add':=by intros; simp [mul_add,Finset.sum_add_distrib]
            map_smul':=by intros; simp [Finset.mul_sum,mul_left_comm,mul_assoc]}
  map_add':=by intros; ext y; simp [add_mul,Finset.sum_add_distrib]
  map_smul':=by intros; ext y; simp [Finset.mul_sum,mul_assoc]

theorem rowDual_injective : Function.Injective (rowDual (K:=K) (a:=a) (b:=b)) := by
  intro x y h
  ext i j
  have hh:=congrArg (fun f : Module.Dual K (Row a b K)=>f (Pi.single i (Pi.single j 1))) h
  simpa [rowDual,Pi.single_apply,Function.update_apply,ite_apply] using hh

noncomputable def rowDualEquiv : Row a b K≃ₗ[K]Module.Dual K (Row a b K) :=
  LinearEquiv.ofBijective rowDual ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rowDual_injective,by
      simp only [Module.card_eq_pow_finrank (K:=K) (V:=Row a b K),
        Module.card_eq_pow_finrank (K:=K) (V:=Module.Dual K (Row a b K)),Subspace.dual_finrank_eq]⟩)

def anchorMatrix (M : InjectiveSample K (Row a b K) d) : Matrix (Fin d) (Fin a×Fin b) K :=
  fun r ij=>M.val (Pi.single r 1) ij.1 ij.2

def leftoverMatrix (N : Fin m → Row a b K) : Matrix (Fin m) (Fin a×Fin b) K :=
  fun j ik=>N j ik.1 ik.2

/-- The abstract common-kernel constraint is exactly N Mᵀ=0 in the original entries. -/
theorem cross_iff_matrix (M : InjectiveSample K (Row a b K) d) (N : Fin m → Row a b K) :
    Cross rowDualEquiv M N ↔ leftoverMatrix N*(anchorMatrix M)ᵀ=0 := by
  constructor
  · intro h
    ext j r
    have hh:=h j (Pi.single r 1)
    simpa [rowDualEquiv,rowDual,leftoverMatrix,anchorMatrix,Matrix.mul_apply,Fintype.sum_prod_type,mul_comm] using hh
  · intro h j x
    have hf : ((frameEquiv rowDualEquiv d M).val.flip) (N j)=0 := by
      apply LinearMap.pi_ext
      intro r z
      have hh:=congrArg (fun A : Matrix (Fin m) (Fin d) K=>A j r) h
      have hz : Pi.single r z=z • Pi.single r (1:K) := by
        ext k
        by_cases hk : k=r <;> simp [Pi.single,hk]
      rw [hz,map_smul]
      have hzero : ((frameEquiv rowDualEquiv d M).val.flip) (N j) (Pi.single r 1)=0 := by
        simpa [frameEquiv,rowDualEquiv,rowDual,leftoverMatrix,anchorMatrix,Matrix.mul_apply,
          Fintype.sum_prod_type,mul_comm] using hh
      simp [hzero]
    exact congrArg (fun f : Module.Dual K (Fin d → K)=>f x) hf

end Mathproof.Problem18RootConditionedCoordinates20261001
end

-- Module 650/1686: Mathproof.Meta.Problem18RootConditionedHermitian20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedHermitian20261001
open scoped BigOperators Matrix
open Classical Problem18InvariantIntersectionAverage20260930
open Problem18AveragedHermitianConstraint20260930 Problem18RootConditionedAssembly20261001
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {n d m : Nat}

theorem constraint_rank (g : InjectiveSample K (Fin n → K) d) :
    (LinearMap.toMatrix' g.val)ᴴ.rank=d := by
  have hlin : (LinearMap.toMatrix' g.val).mulVecLin=g.val:=Matrix.toLin'_toMatrix' g.val
  rw [Problem18UnitaryRestrictionRank20260930.finite_rank_conjTranspose,Matrix.rank,
    hlin,LinearMap.finrank_range_of_inj g.property]
  simp

/-- Literal N Mᴴ=0, where M consists of the sampled anchor rows. -/
theorem cross_iff_kernel (g : InjectiveSample K (Fin n → K) d) (N : Fin m → Fin n → K) :
    (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ↔ ∀j,N j∈constraintSpace g.val := by
  constructor
  · intro h j
    apply funext
    intro r
    have hh:=congrArg (fun A : Matrix (Fin m) (Fin d) K=>A j r) h
    simpa [constraintSpace,Matrix.mulVecLin_apply,Matrix.mulVec,Matrix.mul_apply,
      Matrix.conjTranspose_apply,dotProduct,mul_comm] using hh
  · intro h
    ext j r
    have hh:=congrArg (fun x : Fin d → K=>x r) (h j)
    simpa [constraintSpace,Matrix.mulVecLin_apply,Matrix.mulVec,Matrix.mul_apply,
      Matrix.conjTranspose_apply,dotProduct,mul_comm] using hh

theorem constraint_card_mul (g : InjectiveSample K (Fin n → K) d) (m : Nat) :
    Fintype.card (Fin m → constraintSpace g.val)*(Fintype.card K)^(d*m)=
      Fintype.card (Fin m → Fin n → K) := by
  have hr:=constraint_rank g
  have hd : Module.finrank K (constraintSpace g.val)=n-d := by
    have hh:=((LinearMap.toMatrix' g.val)ᴴ.mulVecLin).finrank_range_add_finrank_ker
    change Module.finrank K (LinearMap.range (LinearMap.toMatrix' g.val)ᴴ.mulVecLin)=d at hr
    rw [hr] at hh
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K (LinearMap.ker (LinearMap.toMatrix' g.val)ᴴ.mulVecLin)=n-d
    omega
  have hdn : d ≤ n := by
    have hh:=Submodule.finrank_le (LinearMap.range g.val)
    rw [LinearMap.finrank_range_of_inj g.property] at hh
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hh
  rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K:=K) (V:=constraintSpace g.val),hd,
    ←pow_mul,←pow_add]
  have he : (n-d)*m+d*m=n*m := by rw [←add_mul,Nat.sub_add_cancel hdn]
  rw [he]
  simp [pow_mul]

/-- Exact conditional fibre factor for the actual Hermitian anchor coordinates. -/
theorem raw_probability_factor (g : InjectiveSample K (Fin n → K) d)
    (P : (Fin m → Fin n → K) → Prop) :
    probability (fun N : Fin m → Fin n → K=>(Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧ P N)=
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        probability (fun N : Fin m → constraintSpace g.val=>P (fun j=>(N j).val)) := by
  simp_rw [cross_iff_kernel]
  unfold probability
  rw [Nat.card_congr (rawRowsEquiv (constraintSpace g.val) m P)]
  have hc : (Fintype.card (Fin m → Fin n → K):ℝ)=
      Fintype.card (Fin m → constraintSpace g.val)*(Fintype.card K:ℝ)^(d*m) := by
    exact_mod_cast (constraint_card_mul g m).symm
  rw [hc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The raw joint invariant-and-bad event bound, before any anchor selection.
An arbitrary P may include a nonzero anchor-dependent self-adjoint shift. -/
theorem raw_hermitian_replacement {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (P : InjectiveSample K (Fin (b*a) → K) d → selfAdjoint (Matrix (Fin b) (Fin b) K) → Prop)
    (S : Finset (InjectiveSample K (Fin (b*a) → K) d)) :
    selected S (fun g (N : Fin m → Fin (b*a) → K)=>
      (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧
      P g (∑j,Problem18HermitianRepeatedCoordinates20260930.repeatedGram (a:=a) (b:=b) (N j))) ≤
    ((Fintype.card K:ℝ)^(d*m))⁻¹ *
      (reference P+Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*((Fintype.card K:ℝ)^(b/4))⁻¹)/4)) := by
  have hh:=hermitian_conditioned hcard hstar a b d m ha hb hd hm P S
  have he : selected S (fun g (N : Fin m → Fin (b*a) → K)=>
      (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧
      P g (∑j,Problem18HermitianRepeatedCoordinates20260930.repeatedGram (a:=a) (b:=b) (N j)))=
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        selected S (fun g (N : Fin m → constraintSpace g.val)=>
          P g (∑j,Problem18HermitianRepeatedCoordinates20260930.repeatedGram (a:=a) (b:=b) (N j).val)) := by
    unfold selected
    simp_rw [raw_probability_factor]
    simp only [←Finset.mul_sum]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Mathproof.Problem18RootConditionedHermitian20261001
end

-- Module 651/1686: Mathproof.Meta.Problem18RootFlatComplement20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootFlatComplement20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedAssembly20261001 Problem18RootConditionedMetric20261001
open Problem18RootComplementModels20261001 Problem18RootTensorGramCoordinates20261001
open Problem18RootConditionedUniformError20261001 Problem18InvariantIntersectionAverage20260930
open Problem18AveragedHermitianConstraint20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {a b d m : Nat}

def reshape (v : Fin (b*a) → K) : Fin a → Fin b → K :=
  fun i j=>v (finProdFinEquiv (j,i))

def flatGram (J : Matrix (Fin m) (Fin m) K) (N : Fin m → Fin (b*a) → K) :
    Matrix (Fin b) (Fin b) K := tensorGram J (fun r=>reshape (N r))

theorem flatGram_one (N : Fin m → Fin (b*a) → K) :
    flatGram 1 N=↑(∑r,Problem18HermitianRepeatedCoordinates20260930.repeatedGram
      (a:=a) (b:=b) (N r)) := by
  rw [flatGram,tensorGram_one_repeated]
  simp only [reshape,Prod.mk.eta,Equiv.apply_symm_apply]

theorem flatGram_mix (J R : Matrix (Fin m) (Fin m) K)
    (N : Fin m → Fin (b*a) → K) :
    flatGram J (mixRows R N)=flatGram (Rᴴ*Jᵀ*R)ᵀ N := by
  have hm : (fun r=>reshape (mixRows R N r))=mixRows R (fun r=>reshape (N r)) := by
    funext r i j
    simp [reshape,mixRows,Finset.sum_apply]
  simp only [flatGram,tensorGram,hm,metricGram_mix,Matrix.transpose_transpose]

/-- Actual flat-coordinate sample bijection, preserving the same Hermitian cross kernel. -/
theorem flat_event_card (E : Submodule K (Fin (b*a) → K))
    (J H : Matrix (Fin m) (Fin m) K) (R : (Matrix (Fin m) (Fin m) K)ˣ)
    (hR : R.valᴴ*Jᵀ*R.val=Hᵀ) (P : Matrix (Fin b) (Fin b) K → Prop) :
    Nat.card {N : Fin m → E // P (flatGram J (fun j=>(N j).val))}=
      Nat.card {N : Fin m → E // P (flatGram H (fun j=>(N j).val))} := by
  let e : (Fin m → E)≃(Fin m → E):=mixRowsEquiv R
  have he (N : Fin m → E) : (fun j=>(e N j).val)=mixRows R.val (fun j=>(N j).val) := by
    funext j
    simp [e,mixRowsEquiv,mixRows]
  let ee : {N : Fin m → E // P (flatGram H (fun j=>(N j).val))}≃
      {N : Fin m → E // P (flatGram J (fun j=>(N j).val))} :=
    { toFun:=fun N=>⟨e N.val,by rw [he,flatGram_mix,hR,Matrix.transpose_transpose]; exact N.property⟩
      invFun:=fun N=>⟨e.symm N.val,by
        have hh:=he (e.symm N.val)
        rw [e.apply_symm_apply] at hh
        have ht:=flatGram_mix J R.val (fun j=>(e.symm N.val j).val)
        rw [hR,Matrix.transpose_transpose,←hh] at ht
        rw [←ht]
        exact N.property⟩
      left_inv:=by intro N; apply Subtype.ext; exact e.symm_apply_apply _
      right_inv:=by intro N; apply Subtype.ext; exact e.apply_symm_apply _ }
  exact (Nat.card_congr ee).symm

/-- Complete arbitrary-complement Hermitian estimate in literal NMᴴ=0 coordinates.
No independence is asserted after selection, and P can include any anchor shift. -/
theorem hermitian_complement_bound {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ m)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsHermitian) (hn : J.det ≠ 0)
    (P : InjectiveSample K (Fin (b*a) → K) d → Matrix (Fin b) (Fin b) K → Prop)
    (S : Finset (InjectiveSample K (Fin (b*a) → K) d)) :
    selected S (fun g (N : Fin m → Fin (b*a) → K)=>
      (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧ P g (flatGram J N)) ≤
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        (reference (fun g (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P g H.val)+
          errorBound (Fintype.card K:ℝ) b) := by
  obtain ⟨R,hR⟩:=hermitian_normal_form hcard hstar Jᵀ hJ.transpose (by simpa using hn)
  have he : selected S (fun g (N : Fin m → Fin (b*a) → K)=>
      (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧ P g (flatGram J N))=
      selected S (fun g (N : Fin m → Fin (b*a) → K)=>
      (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧ P g (flatGram 1 N)) := by
    unfold selected
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    rw [Problem18RootConditionedHermitian20261001.raw_probability_factor,
      Problem18RootConditionedHermitian20261001.raw_probability_factor]
    congr 1
    unfold probability
    rw [flat_event_card (constraintSpace g.val) J 1 R
      (by simpa only [Matrix.transpose_one] using hR) (P g)]
  rw [he]
  simp_rw [flatGram_one]
  apply (Problem18RootConditionedHermitian20261001.raw_hermitian_replacement
    hcard hstar a b d m ha hb hd hm (fun g H=>P g H.val) S).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (le_refl _)
    (ordinary_error_le _ (by exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α:=K))) b d hb hd)

end Mathproof.Problem18RootFlatComplement20261001
end

-- Module 652/1686: Mathproof.Meta.Problem18AnchorFrameCoordinates20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorFrameCoordinates20261001
noncomputable section
open Classical Matrix
open scoped Matrix BigOperators
open Mathproof.Problem18RootConditionedCoordinates20261001
open Mathproof.Problem18RootConditionedRows20261001
open Mathproof.Problem18InvariantIntersectionAverage20260930
variable {K : Type*} [Field K] [Fintype K] {a b d m : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- The actual raw source matrix is in bijection with all linear row maps. -/
def matrixRowsEquiv (a b d : ℕ) :
    Matrix (Fin d) (Fin a×Fin b) K ≃ₗ[K] ((Fin d→K)→ₗ[K]Row a b K) :=
  ((Matrix.transposeLinearEquiv (Fin d) (Fin a×Fin b) K K).trans Matrix.toLin').trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl K (Fin d→K)) (LinearEquiv.curry K K (Fin a) (Fin b)))

theorem matrixRowsEquiv_apply (M : Matrix (Fin d) (Fin a×Fin b) K)
    (x : Fin d→K) (i : Fin a) (j : Fin b) :
    matrixRowsEquiv a b d M x i j=(x ᵥ* M) (i,j) := by
  change (Mᵀ*ᵥx) (i,j)=(x ᵥ* M) (i,j)
  rw [Matrix.mulVec_transpose]

theorem matrixRowsEquiv_injective_iff (M : Matrix (Fin d) (Fin a×Fin b) K) :
    Function.Injective (matrixRowsEquiv a b d M) ↔ Function.Injective (fun x : Fin d→K=>x ᵥ* M) := by
  constructor
  · intro h x y hxy
    apply h
    funext i j
    rw [matrixRowsEquiv_apply,matrixRowsEquiv_apply]
    exact congrArg (fun z : Fin a×Fin b→K=>z (i,j)) hxy
  · intro h x y hxy
    apply h
    funext ij
    simpa only [matrixRowsEquiv_apply] using congrArg (fun z : Row a b K=>z ij.1 ij.2) hxy

/-- Full-rank raw matrices are exactly the same anchors used by the conditioned
Gram theorem; no fresh sample is introduced. -/
def matrixFrameEquiv (a b d : ℕ) :
    {M : Matrix (Fin d) (Fin a×Fin b) K // Function.Injective (fun x : Fin d→K=>x ᵥ* M)} ≃
      InjectiveSample K (Row a b K) d :=
  (matrixRowsEquiv a b d).toEquiv.subtypeEquiv (fun M=>(matrixRowsEquiv_injective_iff M).symm)

theorem anchorMatrix_frame (M : {M : Matrix (Fin d) (Fin a×Fin b) K //
    Function.Injective (fun x : Fin d→K=>x ᵥ* M)}) :
    anchorMatrix (matrixFrameEquiv a b d M)=M.val := by
  ext r ij
  change matrixRowsEquiv a b d M.val (Pi.single r 1) ij.1 ij.2=M.val r ij
  rw [matrixRowsEquiv_apply]
  rw [Matrix.single_one_vecMul]
  rfl

/-- The same full-rank raw matrix gives the literal ordinary cross constraint
in the abstract dual-frame coordinates of the conditioned complement law. -/
theorem cross_frame_iff (M : {M : Matrix (Fin d) (Fin a×Fin b) K //
    Function.Injective (fun x : Fin d→K=>x ᵥ* M)}) (N : Fin m→Row a b K) :
    Cross rowDualEquiv (matrixFrameEquiv a b d M) N ↔ leftoverMatrix N*M.valᵀ=0 := by
  rw [cross_iff_matrix,anchorMatrix_frame]

/-- Flat unitary coordinates use the frozen (j,i) ordering in Fin(b*a). -/
def columnEquiv (a b : ℕ) : (Fin a×Fin b)≃Fin (b*a) :=
  (Equiv.prodComm (Fin a) (Fin b)).trans finProdFinEquiv

def flatColumns (a b d : ℕ) : Matrix (Fin d) (Fin a×Fin b) K ≃ₗ[K] Matrix (Fin d) (Fin (b*a)) K where
  toFun M r j:=M r ((columnEquiv a b).symm j)
  invFun M r j:=M r (columnEquiv a b j)
  left_inv M:=by funext r j; simp only [Equiv.symm_apply_apply]
  right_inv M:=by funext r j; simp only [Equiv.apply_symm_apply]
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def flatRowsEquiv (a b d : ℕ) :
    Matrix (Fin d) (Fin a×Fin b) K ≃ₗ[K] ((Fin d→K)→ₗ[K](Fin (b*a)→K)) :=
  ((flatColumns a b d).trans (Matrix.transposeLinearEquiv (Fin d) (Fin (b*a)) K K)).trans Matrix.toLin'

theorem flatRowsEquiv_apply (M : Matrix (Fin d) (Fin a×Fin b) K)
    (x : Fin d→K) (ij : Fin a×Fin b) :
    flatRowsEquiv a b d M x (columnEquiv a b ij)=(x ᵥ* M) ij := by
  change (((flatColumns a b d M)ᵀ)*ᵥx) (columnEquiv a b ij)=_
  rw [Matrix.mulVec_transpose]
  simp only [Matrix.vecMul,dotProduct,flatColumns,LinearEquiv.coe_mk,
    LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem flatRowsEquiv_injective_iff (M : Matrix (Fin d) (Fin a×Fin b) K) :
    Function.Injective (flatRowsEquiv a b d M) ↔ Function.Injective (fun x : Fin d→K=>x ᵥ* M) := by
  constructor
  · intro h x y hxy
    apply h
    funext j
    obtain ⟨ij,rfl⟩ := (columnEquiv a b).surjective j
    rw [flatRowsEquiv_apply,flatRowsEquiv_apply]
    exact congrArg (fun z : Fin a×Fin b→K=>z ij) hxy
  · intro h x y hxy
    apply h
    funext ij
    simpa only [flatRowsEquiv_apply] using congrArg (fun z : Fin (b*a)→K=>z (columnEquiv a b ij)) hxy

def flatFrameEquiv (a b d : ℕ) :
    {M : Matrix (Fin d) (Fin a×Fin b) K // Function.Injective (fun x : Fin d→K=>x ᵥ* M)} ≃
      InjectiveSample K (Fin (b*a)→K) d :=
  (flatRowsEquiv a b d).toEquiv.subtypeEquiv (fun M=>(flatRowsEquiv_injective_iff M).symm)

theorem flat_frame_matrix (M : {M : Matrix (Fin d) (Fin a×Fin b) K //
    Function.Injective (fun x : Fin d→K=>x ᵥ* M)}) :
    (LinearMap.toMatrix' (flatFrameEquiv a b d M).val)ᵀ=flatColumns a b d M.val := by
  change (LinearMap.toMatrix' (((flatColumns a b d M.val)ᵀ).toLin'))ᵀ=_
  rw [LinearMap.toMatrix'_toLin',Matrix.transpose_transpose]

/-- Column flattening preserves the literal raw Hermitian cross matrix. -/
theorem flat_cross [StarRing K] (M : Matrix (Fin d) (Fin a×Fin b) K)
    (N : Matrix (Fin m) (Fin a×Fin b) K) :
    flatColumns a b m N*(flatColumns a b d M)ᴴ=N*Mᴴ := by
  ext i j
  change (∑ k : Fin (b*a),N i ((columnEquiv a b).symm k)*star (M j ((columnEquiv a b).symm k)))=
    ∑ k : Fin a×Fin b,N i k*star (M j k)
  exact (columnEquiv a b).symm.sum_comp (fun k=>N i k*star (M j k))

/-- The flat metric Gram is exactly the frozen tensor Gram of the same raw rows. -/
theorem flat_gram [StarRing K] (J : Matrix (Fin m) (Fin m) K)
    (N : Matrix (Fin m) (Fin a×Fin b) K) :
    Mathproof.Problem18RootFlatComplement20261001.flatGram J (flatColumns a b m N)=
      Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram J (fun r i j=>N r (i,j)) := by
  unfold Mathproof.Problem18RootFlatComplement20261001.flatGram
  congr 1
  funext r i j
  change N r ((columnEquiv a b).symm (finProdFinEquiv (j,i)))=N r (i,j)
  simp [columnEquiv]
end
end Mathproof.Problem18AnchorFrameCoordinates20261001
end

-- Module 653/1686: Mathproof.Meta.Problem18RootConditionedPairs20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootConditionedPairs20261001
open scoped BigOperators
open Classical Problem18InvariantIntersectionAverage20260930 Problem18RandomConstraintMoment20260930
open Problem18RootConditionedAssembly20261001
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] {d m : Nat}

def pairRowsEquiv (E : Submodule K V) (m : Nat) (P : (Fin m → V×V) → Prop) :
    {N : Fin m → V×V // (∀j,(N j).1∈E ∧ (N j).2∈E) ∧ P N}≃
      {N : Fin m → E×E // P (fun j=>((N j).1.val,(N j).2.val))} where
  toFun N:=⟨fun j=>(⟨(N.val j).1,(N.property.1 j).1⟩,⟨(N.val j).2,(N.property.1 j).2⟩),N.property.2⟩
  invFun N:=⟨fun j=>((N.val j).1.val,(N.val j).2.val),
    fun j=>⟨(N.val j).1.property,(N.val j).2.property⟩,N.property⟩
  left_inv N:=rfl
  right_inv N:=by apply Subtype.ext; funext j; rfl

theorem pair_card_mul (g : InjectiveSample K (Module.Dual K V) d) (m : Nat) :
    Fintype.card (Fin m → constraintKernel g.val × constraintKernel g.val)*(Fintype.card K)^(d*(2*m))=
      Fintype.card (Fin m → V×V) := by
  have hh:=congrArg (fun t : Nat=>t^2)
    (Problem18ConstraintEventFactor20261001.constraint_rows_card_mul g.val g.property m)
  have he : d*(2*m)=(d*m)*2 := by ring
  rw [he]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,mul_pow,pow_mul,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh

/-- Both hyperbolic rows satisfy the same actual anchor constraints; the raw
probability factor is q^(-d*2m), without an independence assumption after selection. -/
theorem raw_pair_probability_factor (g : InjectiveSample K (Module.Dual K V) d)
    (P : (Fin m → V×V) → Prop) :
    probability (fun N : Fin m → V×V=>(∀j,(N j).1∈constraintKernel g.val ∧
      (N j).2∈constraintKernel g.val) ∧ P N)=
    ((Fintype.card K:ℝ)^(d*(2*m)))⁻¹ *
      probability (fun N : Fin m → constraintKernel g.val × constraintKernel g.val=>
        P (fun j=>((N j).1.val,(N j).2.val))) := by
  unfold probability
  rw [Nat.card_congr (pairRowsEquiv (constraintKernel g.val) m P)]
  have hc : (Fintype.card (Fin m → V×V):ℝ)=
      Fintype.card (Fin m → constraintKernel g.val × constraintKernel g.val)*
        (Fintype.card K:ℝ)^(d*(2*m)) := by exact_mod_cast (pair_card_mul g m).symm
  rw [hc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Actual paired complementary Gram, before restriction to the common kernel. -/
noncomputable def rawPairGram [CharP K 2] {a b m : Nat}
    (N : Fin m → (Fin a → Fin b → K) × (Fin a → Fin b → K)) :
    Problem18CharTwoGram20260930.StrictPair b → K :=
  ∑j,∑i,Problem18PfaffianSpectral20260930.hyperbolicPairStrict ((N j).1 i,(N j).2 i)

/-- Raw invariant-and-bad events for an alternating complement, with arbitrary
anchor-dependent events on the affine translate of the alternating output. -/
theorem raw_alternating_replacement [CharP K 2]
    (a b d m : Nat) (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ 2*m)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      (Problem18CharTwoGram20260930.StrictPair b → K) → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin m → (Fin a → Fin b → K) × (Fin a → Fin b → K))=>
      (∀j,(N j).1∈constraintKernel g.val ∧ (N j).2∈constraintKernel g.val) ∧ P g (rawPairGram N)) ≤
      ((Fintype.card K:ℝ)^(d*(2*m)))⁻¹ *
        (reference P+Real.sqrt ((64*(b:ℝ)*(d+1:Nat)*((Fintype.card K:ℝ)^(b/4))⁻¹)/4)) := by
  have hh:=alternating_conditioned a b d m ha hb hd hm P S
  have he : selected S (fun g (N : Fin m → (Fin a → Fin b → K) × (Fin a → Fin b → K))=>
      (∀j,(N j).1∈constraintKernel g.val ∧ (N j).2∈constraintKernel g.val) ∧ P g (rawPairGram N))=
      ((Fintype.card K:ℝ)^(d*(2*m)))⁻¹ *
        selected S (fun g (N : Fin m → constraintKernel g.val × constraintKernel g.val)=>
          P g (∑j,Problem18ConditionedAlternatingGram20261001.repeatedPair _ (N j))) := by
    unfold selected
    simp_rw [raw_pair_probability_factor]
    change (∑g∈S,((Fintype.card K:ℝ)^(d*(2*m)))⁻¹ *
      probability (fun N : Fin m → constraintKernel g.val × constraintKernel g.val=>
        P g (∑j,Problem18ConditionedAlternatingGram20261001.repeatedPair _ (N j))))/_=_
    simp only [←Finset.mul_sum]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Mathproof.Problem18RootConditionedPairs20261001
end

-- Module 654/1686: Mathproof.Meta.Problem18RootAlternatingGramCoordinates20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootAlternatingGramCoordinates20261001
open scoped BigOperators Matrix
open Classical Problem18RootHyperbolicRows20261001 Problem18RootTensorGramCoordinates20261001
open Problem18RootConditionedPairs20261001 Problem18AlternatingCoordinateModel20260930
open Problem18HyperbolicGramCoordinates20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K] [CharP K 2]
  {a b m : Nat}

/-- The alternating sampler is the literal full Gram matrix, not merely a
necessary condition on its upper entries. -/
theorem rawPairGram_value
    (N : Fin m → (Fin a → Fin b → K) × (Fin a → Fin b → K)) :
    altOfFun (rawPairGram N)=tensorGram (hyperbolicMetric m (-1:K)) (packRows N) := by
  rw [tensorGram_pack]
  ext i j
  rw [altOfFun_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp only [dif_pos h,rawPairGram,Finset.sum_apply,
      Problem18PfaffianSpectral20260930.hyperbolicPairStrict,
      Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      smul_eq_mul,CharTwo.neg_eq,one_mul]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro k hk
    ring
  · subst j
    simp [rawPairGram,Matrix.sum_apply,Matrix.vecMulVec_apply,CharTwo.neg_eq,
      CharTwo.add_self_eq_zero,mul_comm]
  · simp only [dif_neg (not_lt_of_gt h),dif_pos h,rawPairGram,Finset.sum_apply,
      Problem18PfaffianSpectral20260930.hyperbolicPairStrict,
      Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      smul_eq_mul,CharTwo.neg_eq,one_mul,CharTwo.neg_eq]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro k hk
    ring

end Mathproof.Problem18RootAlternatingGramCoordinates20261001
end

-- Module 655/1686: Mathproof.Meta.Problem18RootAlternatingComplementBound20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RootAlternatingComplementBound20261001
open scoped BigOperators Matrix
open Classical Problem18RootConditionedAssembly20261001 Problem18RootComplementEvents20261001
open Problem18RootConditionedComplementBounds20261001 Problem18RootTensorGramCoordinates20261001
open Problem18RootConditionedPairs20261001 Problem18RootConditionedUniformError20261001
open Problem18RootHyperbolicRows20261001 Problem18RootAlternatingGramCoordinates20261001
open Problem18AlternatingCoordinateModel20260930 Problem18HyperbolicGramCoordinates20260930
open Problem18InvariantIntersectionAverage20260930 Problem18RandomConstraintMoment20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Problem18InvariantIntersectionAverage20260930.linearMapFintype
variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K] [CharP K 2]
  {a b d m : Nat}

/-- Complete alternating-complement bound for the actual full matrix output.
The reference law is uniform alternating noise; any self-adjoint anchor shift
belongs to P and is unrestricted. No mistaken alternating-shift premise occurs. -/
theorem alternating_complement_bound
    (ha : 2 ≤ a) (hb : 8 ≤ b) (hd : 64*d ≤ b) (hm : b-d ≤ 2*m)
    (J : Matrix (Fin (m+m)) (Fin (m+m)) K) (hJ : J.IsSymm) (hn : J.det ≠ 0)
    (halt : J.toBilin'.IsAlt)
    (P : InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d →
      Matrix (Fin b) (Fin b) K → Prop)
    (S : Finset (InjectiveSample K (Module.Dual K (Fin a → Fin b → K)) d)) :
    selected S (fun g (N : Fin (m+m) → Fin a → Fin b → K)=>
      (∀j,N j∈constraintKernel g.val) ∧ P g (tensorGram J N)) ≤
      ((Fintype.card K:ℝ)^(d*(2*m)))⁻¹ *
        (reference (fun g (H : Problem18CharTwoGram20260930.StrictPair b → K)=>P g (altOfFun H))+
          errorBound (Fintype.card K:ℝ) b) := by
  rw [selected_raw_event_eq S (fun g N=>P g (tensorGram J N))
    (fun g N=>P g (tensorGram (hyperbolicMetric m (-1:K)) N)) (fun g=>
    alternating_complement_events J hJ hn halt (constraintKernel g.val) (P g))]
  have he : selected S (fun g (N : Fin (m+m) → Fin a → Fin b → K)=>
      (∀j,N j∈constraintKernel g.val) ∧ P g (tensorGram (hyperbolicMetric m (-1:K)) N))=
      selected S (fun g (N : Fin m → (Fin a → Fin b → K) × (Fin a → Fin b → K))=>
      (∀j,(N j).1∈constraintKernel g.val ∧ (N j).2∈constraintKernel g.val) ∧
        P g (altOfFun (rawPairGram N))) := by
    unfold selected
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    have hh:=probability_equiv (packRowsEquiv (Fin a → Fin b → K) m)
      (fun N=>(∀j,N j∈constraintKernel g.val) ∧ P g (tensorGram (hyperbolicMetric m (-1:K)) N))
    change probability (fun N : Fin m → (Fin a → Fin b → K) × (Fin a → Fin b → K)=>
      (∀j,packRows N j∈constraintKernel g.val) ∧
        P g (tensorGram (hyperbolicMetric m (-1:K)) (packRows N)))=_ at hh
    simpa only [packRows_mem_iff,←rawPairGram_value] using hh.symm
  rw [he]
  apply (raw_alternating_replacement a b d m ha hb hd hm (fun g H=>P g (altOfFun H)) S).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (le_refl _)
    (ordinary_error_le _ (by exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α:=K))) b d hb hd)

end Mathproof.Problem18RootAlternatingComplementBound20261001
end

-- Module 656/1686: Mathproof.Meta.Problem18AnchorRawOrdinaryConditional20261001
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18AnchorRawOrdinaryConditional20261001
noncomputable section
open Classical Matrix
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorFrameCoordinates20261001
open Mathproof.Problem18AnchorSelectionNormalization20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedCoordinates20261001
open Mathproof.Problem18RootConditionedRows20261001
open Mathproof.Problem18RootConditionedComplementBounds20261001
open Mathproof.Problem18RootTensorGramCoordinates20261001
open Mathproof.Problem18RootConditionedUniformError20261001
open Mathproof.Problem18InvariantIntersectionAverage20260930
attribute [local instance] Fintype.ofFinite
attribute [local instance] Mathproof.Problem18InvariantIntersectionAverage20260930.linearMapFintype
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Finset.univ

/-- An actual change of finite anchor coordinates preserves the reference law. -/
theorem reference_equiv {Ω Ω' X : Type*} [Fintype Ω] [Fintype Ω'] [Fintype X]
    (e : Ω≃Ω') (P : Ω'→X→Prop) : reference (fun g=>P (e g))=reference P := by
  rw [reference_eq_product,reference_eq_product]
  exact probability_equiv (e.prodCongr (Equiv.refl X)) (fun z=>P z.1 z.2)

variable {K : Type*} [Field K] [Fintype K] [StarRing K] [TrivialStar K]
  {a b d m : ℕ}

/-- The actual full-rank source rows and raw cross-constrained complement rows
obey the conditioned law with their original sampling weight. The reference
law samples every raw source matrix; there is no inverse rank-density factor. -/
theorem odd_raw_matrix_bound (h2 : (2:K)≠0)
    (ha : 2≤a) (hb : 8≤b) (hd : 64*d≤b) (hm : b - d ≤ m)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det≠0)
    (P : Matrix (Fin d) (Fin a×Fin b) K→Matrix (Fin b) (Fin b) K→Prop) :
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K × (Fin m→Row a b K)=>
      Function.Injective (fun x : Fin d→K=>x ᵥ* z.1) ∧
      (leftoverMatrix z.2*z.1ᵀ=0 ∧ P z.1 (tensorGram J z.2))) ≤
        ((Fintype.card K:ℝ)^(d*m))⁻¹ *
          (reference (fun M (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P M H.val)+
            errorBound (Fintype.card K:ℝ) b) := by
  let G (M : Matrix (Fin d) (Fin a×Fin b) K) := Function.Injective (fun x : Fin d→K=>x ᵥ* M)
  let e := (matrixFrameEquiv (K:=K) a b d).trans (frameEquiv rowDualEquiv d)
  let P' (g : InjectiveSample K (Module.Dual K (Row a b K)) d)
      (H : Matrix (Fin b) (Fin b) K) := P (e.symm g).val H
  have hc := odd_complement_bound h2 ha hb hd hm J hJ hn P' Finset.univ
  change reference (fun g (N : Fin m→Row a b K)=>
    (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel g.val) ∧
      P' g (tensorGram J N)) ≤ _ at hc
  rw [←reference_equiv e (fun g (N : Fin m→Row a b K)=>
    (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel g.val) ∧
      P' g (tensorGram J N)),
    ←reference_equiv e (fun g (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P' g H.val)] at hc
  have hx (M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}) (N : Fin m→Row a b K) :
      (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel (e M).val) ↔
        leftoverMatrix N*M.valᵀ=0 := by
    rw [←cross_frame_iff M N]
    constructor
    · intro h j x
      exact congrArg (fun f : Module.Dual K (Fin d→K)=>f x) (h j)
    · intro h j
      apply LinearMap.ext
      intro x
      exact h j x
  simp only [P',Equiv.symm_apply_apply,hx] at hc
  exact admissible_raw_bound G
    (fun M N=>leftoverMatrix N*Mᵀ=0 ∧ P M (tensorGram J N))
    (fun M (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P M H.val)
    _ _ (by positivity) (by unfold errorBound; positivity) (by
      convert! hc using 1 <;> congr! (postTransparency := .reducible))

/-- The same actual raw-matrix transfer for a nonalternating characteristic-two complement. -/
theorem charTwo_raw_matrix_bound [CharP K 2]
    (ha : 2≤a) (hb : 8≤b) (hd : 64*d≤b) (hm : b - d ≤ m)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsSymm) (hn : J.det≠0)
    (halt : ¬J.toBilin'.IsAlt)
    (P : Matrix (Fin d) (Fin a×Fin b) K→Matrix (Fin b) (Fin b) K→Prop) :
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K × (Fin m→Row a b K)=>
      Function.Injective (fun x : Fin d→K=>x ᵥ* z.1) ∧
      (leftoverMatrix z.2*z.1ᵀ=0 ∧ P z.1 (tensorGram J z.2))) ≤
        ((Fintype.card K:ℝ)^(d*m))⁻¹ *
          (reference (fun M (H : Mathproof.Problem18CharTwoGram20260930.SymMat b K)=>P M H.val)+
            errorBound (Fintype.card K:ℝ) b) := by
  let G (M : Matrix (Fin d) (Fin a×Fin b) K) := Function.Injective (fun x : Fin d→K=>x ᵥ* M)
  let e := (matrixFrameEquiv (K:=K) a b d).trans (frameEquiv rowDualEquiv d)
  let P' (g : InjectiveSample K (Module.Dual K (Row a b K)) d)
      (H : Matrix (Fin b) (Fin b) K) := P (e.symm g).val H
  have hc := charTwo_complement_bound ha hb hd hm J hJ hn halt P' Finset.univ
  change reference (fun g (N : Fin m→Row a b K)=>
    (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel g.val) ∧
      P' g (tensorGram J N)) ≤ _ at hc
  rw [←reference_equiv e (fun g (N : Fin m→Row a b K)=>
    (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel g.val) ∧
      P' g (tensorGram J N)),
    ←reference_equiv e (fun g (H : Mathproof.Problem18CharTwoGram20260930.SymMat b K)=>P' g H.val)] at hc
  have hx (M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}) (N : Fin m→Row a b K) :
      (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel (e M).val) ↔
        leftoverMatrix N*M.valᵀ=0 := by
    rw [←cross_frame_iff M N]
    constructor
    · intro h j x
      exact congrArg (fun f : Module.Dual K (Fin d→K)=>f x) (h j)
    · intro h j
      apply LinearMap.ext
      intro x
      exact h j x
  simp only [P',Equiv.symm_apply_apply,hx] at hc
  exact admissible_raw_bound G
    (fun M N=>leftoverMatrix N*Mᵀ=0 ∧ P M (tensorGram J N))
    (fun M (H : Mathproof.Problem18CharTwoGram20260930.SymMat b K)=>P M H.val)
    _ _ (by positivity) (by unfold errorBound; positivity) (by
      convert! hc using 1 <;> congr! (postTransparency := .reducible))

/-- Actual alternating-complement raw transfer, including arbitrary source-dependent shifts. -/
theorem alternating_raw_matrix_bound [CharP K 2]
    (ha : 2≤a) (hb : 8≤b) (hd : 64*d≤b) (hm : b-d≤2*m)
    (J : Matrix (Fin (m+m)) (Fin (m+m)) K) (hJ : J.IsSymm) (hn : J.det≠0)
    (halt : J.toBilin'.IsAlt)
    (P : Matrix (Fin d) (Fin a×Fin b) K→Matrix (Fin b) (Fin b) K→Prop) :
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K × (Fin (m+m)→Row a b K)=>
      Function.Injective (fun x : Fin d→K=>x ᵥ* z.1) ∧
      (leftoverMatrix z.2*z.1ᵀ=0 ∧ P z.1 (tensorGram J z.2))) ≤
        ((Fintype.card K:ℝ)^(d*(2*m)))⁻¹ *
          (reference (fun M (H : Mathproof.Problem18CharTwoGram20260930.StrictPair b→K)=>P M (Mathproof.Problem18AlternatingCoordinateModel20260930.altOfFun H))+
            errorBound (Fintype.card K:ℝ) b) := by
  let G (M : Matrix (Fin d) (Fin a×Fin b) K) := Function.Injective (fun x : Fin d→K=>x ᵥ* M)
  let e := (matrixFrameEquiv (K:=K) a b d).trans (frameEquiv rowDualEquiv d)
  let P' (g : InjectiveSample K (Module.Dual K (Row a b K)) d)
      (H : Matrix (Fin b) (Fin b) K) := P (e.symm g).val H
  have hc := Mathproof.Problem18RootAlternatingComplementBound20261001.alternating_complement_bound ha hb hd hm J hJ hn halt P' Finset.univ
  change reference (fun g (N : Fin (m+m)→Row a b K)=>
    (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel g.val) ∧
      P' g (tensorGram J N)) ≤ _ at hc
  rw [←reference_equiv e (fun g (N : Fin (m+m)→Row a b K)=>
    (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel g.val) ∧
      P' g (tensorGram J N)),
    ←reference_equiv e (fun g (H : Mathproof.Problem18CharTwoGram20260930.StrictPair b→K)=>P' g (Mathproof.Problem18AlternatingCoordinateModel20260930.altOfFun H))] at hc
  have hx (M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}) (N : Fin (m+m)→Row a b K) :
      (∀j,N j∈Mathproof.Problem18RandomConstraintMoment20260930.constraintKernel (e M).val) ↔
        leftoverMatrix N*M.valᵀ=0 := by
    rw [←cross_frame_iff M N]
    constructor
    · intro h j x
      exact congrArg (fun f : Module.Dual K (Fin d→K)=>f x) (h j)
    · intro h j
      apply LinearMap.ext
      intro x
      exact h j x
  simp only [P',Equiv.symm_apply_apply,hx] at hc
  exact admissible_raw_bound G
    (fun M N=>leftoverMatrix N*Mᵀ=0 ∧ P M (tensorGram J N))
    (fun M (H : Mathproof.Problem18CharTwoGram20260930.StrictPair b→K)=>P M (Mathproof.Problem18AlternatingCoordinateModel20260930.altOfFun H))
    _ _ (by positivity) (by unfold errorBound; positivity) (by
      convert! hc using 1 <;> congr! (postTransparency := .reducible))

set_option backward.isDefEq.respectTransparency true
omit [TrivialStar K] in
/-- Actual raw Hermitian rows, retaining the exact NMᴴ constraint and the
sampling fraction of full-rank anchors. -/
theorem hermitian_raw_matrix_bound {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (ha : 2≤a) (hb : 8≤b) (hd : 64*d≤b) (hm : b - d ≤ m)
    (J : Matrix (Fin m) (Fin m) K) (hJ : J.IsHermitian) (hn : J.det≠0)
    (P : Matrix (Fin d) (Fin a×Fin b) K→Matrix (Fin b) (Fin b) K→Prop) :
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K × Matrix (Fin m) (Fin a×Fin b) K=>
      Function.Injective (fun x : Fin d→K=>x ᵥ* z.1) ∧
      (z.2*z.1ᴴ=0 ∧ P z.1 (tensorGram J (fun r i j=>z.2 r (i,j))))) ≤
        ((Fintype.card K:ℝ)^(d*m))⁻¹ *
          (reference (fun M (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P M H.val)+
            errorBound (Fintype.card K:ℝ) b) := by
  let G (M : Matrix (Fin d) (Fin a×Fin b) K) := Function.Injective (fun x : Fin d→K=>x ᵥ* M)
  let e := flatFrameEquiv (K:=K) a b d
  let P' (g : InjectiveSample K (Fin (b*a)→K) d)
      (H : Matrix (Fin b) (Fin b) K) := P (e.symm g).val H
  have hc := Mathproof.Problem18RootFlatComplement20261001.hermitian_complement_bound
    hcard hstar ha hb hd hm J hJ hn P' Finset.univ
  change reference (fun g (N : Fin m→Fin (b*a)→K)=>
    (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧
      P' g (Mathproof.Problem18RootFlatComplement20261001.flatGram J N)) ≤ _ at hc
  rw [←reference_equiv e (fun g (N : Fin m→Fin (b*a)→K)=>
    (Matrix.of N)*((LinearMap.toMatrix' g.val)ᵀ)ᴴ=0 ∧
      P' g (Mathproof.Problem18RootFlatComplement20261001.flatGram J N)),
    ←reference_equiv e (fun g (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P' g H.val)] at hc
  simp only [P',Equiv.symm_apply_apply] at hc
  have hrow (M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}) :
      probability (fun N : Matrix (Fin m) (Fin a×Fin b) K=>
        N*M.valᴴ=0 ∧ P M.val (tensorGram J (fun r i j=>N r (i,j))))=
      probability (fun N : Fin m→Fin (b*a)→K=>
        (Matrix.of N)*((LinearMap.toMatrix' (e M).val)ᵀ)ᴴ=0 ∧
          P M.val (Mathproof.Problem18RootFlatComplement20261001.flatGram J N)) := by
    have he := probability_equiv (flatColumns (K:=K) a b m).toEquiv
      (fun N : Fin m→Fin (b*a)→K=>
        (Matrix.of N)*((LinearMap.toMatrix' (e M).val)ᵀ)ᴴ=0 ∧
          P M.val (Mathproof.Problem18RootFlatComplement20261001.flatGram J N))
    simp only [e,flat_frame_matrix] at he
    change probability (fun N : Matrix (Fin m) (Fin a×Fin b) K=>
      flatColumns a b m N*(flatColumns a b d M.val)ᴴ=0 ∧
        P M.val (Mathproof.Problem18RootFlatComplement20261001.flatGram J (flatColumns a b m N)))=
      probability (fun N : Fin m→Fin (b*a)→K=>
        (Matrix.of N)*(flatColumns a b d M.val)ᴴ=0 ∧
          P M.val (Mathproof.Problem18RootFlatComplement20261001.flatGram J N)) at he
    simpa only [e,flat_frame_matrix,flat_cross,flat_gram] using he
  have hc' : reference (fun M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}=>
      fun N : Matrix (Fin m) (Fin a×Fin b) K=>
        N*M.valᴴ=0 ∧ P M.val (tensorGram J (fun r i j=>N r (i,j)))) ≤
      ((Fintype.card K:ℝ)^(d*m))⁻¹ *
        (reference (fun M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}=>
          fun H : selfAdjoint (Matrix (Fin b) (Fin b) K)=>P M.val H.val)+errorBound (Fintype.card K:ℝ) b) := by
    have heq : reference (fun M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}=>
        fun N : Matrix (Fin m) (Fin a×Fin b) K=>
          N*M.valᴴ=0 ∧ P M.val (tensorGram J (fun r i j=>N r (i,j))))=
        reference (fun M : {M : Matrix (Fin d) (Fin a×Fin b) K//G M}=>
          fun N : Fin m→Fin (b*a)→K=>
            (Matrix.of N)*((LinearMap.toMatrix' (e M).val)ᵀ)ᴴ=0 ∧
              P M.val (Mathproof.Problem18RootFlatComplement20261001.flatGram J N)) := by
      unfold reference
      congr 1
      apply Finset.sum_congr rfl
      intro M _
      exact hrow M
    rw [heq]
    convert! hc using 1 <;> congr! (postTransparency := .reducible)
  exact admissible_raw_bound
    (Ω:=Matrix (Fin d) (Fin a×Fin b) K)
    (X:=Matrix (Fin m) (Fin a×Fin b) K)
    (Y:=selfAdjoint (Matrix (Fin b) (Fin b) K)) G
    (fun M N=>N*Mᴴ=0 ∧ P M (tensorGram J (fun r i j=>N r (i,j))))
    (fun M (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P M H.val)
    _ _ (by positivity) (by unfold errorBound; positivity) (by
      convert! hc' using 1 <;> congr! (postTransparency := .reducible))

end
end Mathproof.Problem18AnchorRawOrdinaryConditional20261001
end

-- Module 657/1686: Mathproof.Meta.Problem18AnchorRawPairBound20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorRawPairBound20261001
noncomputable section
open Classical Matrix
open scoped BigOperators Matrix
open Mathproof.Problem18AnchorSourceReference20261001
open Mathproof.Problem18AnchorRawOrdinaryConditional20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedRows20261001
open Mathproof.Problem18RootTensorGramCoordinates20261001
open Mathproof.Problem18RootConditionedUniformError20261001
open Mathproof.Problem18RootConditionedCoordinates20261001 (Row leftoverMatrix)
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {m r a b l : ℕ}
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local irreducible] Finset.univ

def rowCurryEquiv (d a b : ℕ) : Matrix (Fin d) (Fin a×Fin b) K ≃ (Fin d→Fin a→Fin b→K) where
  toFun M r i j := M r (i,j)
  invFun M r ij := M r ij.1 ij.2
  left_inv M := rfl
  right_inv M := rfl

theorem reference_curry {T : Type*} [Fintype T] (d a b : ℕ)
    (P : (Fin d→Fin a→Fin b→K)→T→Prop) :
    reference (fun M : Matrix (Fin d) (Fin a×Fin b) K=>P (fun r i j=>M r (i,j)))=reference P :=
  reference_equiv (rowCurryEquiv (K:=K) d a b) P

/-- Actual odd raw pair failure after the exact source anchor has been integrated.
The factor Q^(-d*l) is retained for cancellation against the subspace count. -/
theorem odd_raw_pair_bound [TrivialStar K] (h2 : (2:K)≠0)
    (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b) (hl : b-((m+m)+r)≤l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (J : Matrix (Fin l) (Fin l) K) (hJ : J.IsSymm) (hnJ : J.det≠0)
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun z : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K × (Fin l→Row (a+1) b K)=>
      Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* z.1) ∧
      (leftoverMatrix z.2*z.1ᵀ=0 ∧
        Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>z.1 r (i,j)),tensorGram J z.2}:
          Set (Matrix (Fin b) (Fin b) K))≠⊤))≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*l))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  let P (M : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K) (H : Matrix (Fin b) (Fin b) K) :=
    Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>M r (i,j)),H}:
      Set (Matrix (Fin b) (Fin b) K))≠⊤
  have hh := odd_raw_matrix_bound h2 ha hb hd hl J hJ hnJ P
  have hs : reference (fun M (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P M H.val)≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    dsimp only [P]
    have he := reference_curry (K:=K) (T:=selfAdjoint (Matrix (Fin b) (Fin b) K)) ((m+m)+r) (a+1) b
      (fun M H=>Algebra.adjoin K ({tensorGram (sourceMetric C) M,H.val}:
        Set (Matrix (Fin b) (Fin b) K))≠⊤)
    exact he.le.trans (ordinary_source_reference (a:=a) C hC hr hrb)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))

/-- The full ordinary characteristic-two complement has the same raw pair bound. -/
theorem charTwo_raw_pair_bound [TrivialStar K] [CharP K 2]
    (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b) (hl : b-((m+m)+r)≤l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (J : Matrix (Fin l) (Fin l) K) (hJ : J.IsSymm) (hnJ : J.det≠0) (halt : ¬J.toBilin'.IsAlt)
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun z : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K × (Fin l→Row (a+1) b K)=>
      Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* z.1) ∧
      (leftoverMatrix z.2*z.1ᵀ=0 ∧
        Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>z.1 r (i,j)),tensorGram J z.2}:
          Set (Matrix (Fin b) (Fin b) K))≠⊤))≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*l))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  let P (M : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K) (H : Matrix (Fin b) (Fin b) K) :=
    Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>M r (i,j)),H}:
      Set (Matrix (Fin b) (Fin b) K))≠⊤
  have hh := charTwo_raw_matrix_bound ha hb hd hl J hJ hnJ halt P
  have hs : reference (fun M (H : Mathproof.Problem18CharTwoGram20260930.SymMat b K)=>P M H.val)≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    dsimp only [P]
    have he := reference_curry (K:=K) (T:=Mathproof.Problem18CharTwoGram20260930.SymMat b K) ((m+m)+r) (a+1) b
      (fun M H=>Algebra.adjoin K ({tensorGram (sourceMetric C) M,H.val}:
        Set (Matrix (Fin b) (Fin b) K))≠⊤)
    exact he.le.trans (symmetric_source_reference (a:=a) C hC hr hrb)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))

/-- The actual alternating complement is counted in its literal strict-upper
reference ensemble, while the source retains its ordinary residual shift. -/
theorem alternating_raw_pair_bound [TrivialStar K] [CharP K 2]
    (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b) (hl : b-((m+m)+r)≤2*l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (J : Matrix (Fin (l+l)) (Fin (l+l)) K) (hJ : J.IsSymm) (hnJ : J.det≠0) (halt : J.toBilin'.IsAlt)
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun z : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K × (Fin (l+l)→Row (a+1) b K)=>
      Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* z.1) ∧
      (leftoverMatrix z.2*z.1ᵀ=0 ∧
        Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>z.1 r (i,j)),tensorGram J z.2}:
          Set (Matrix (Fin b) (Fin b) K))≠⊤))≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*(2*l)))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  let P (M : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K) (H : Matrix (Fin b) (Fin b) K) :=
    Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>M r (i,j)),H}:
      Set (Matrix (Fin b) (Fin b) K))≠⊤
  have hh := alternating_raw_matrix_bound ha hb hd hl J hJ hnJ halt P
  have hs : reference (fun M (H : Mathproof.Problem18CharTwoGram20260930.StrictPair b→K)=>
      P M (Mathproof.Problem18AlternatingCoordinateModel20260930.altOfFun H))≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    dsimp only [P]
    have he := reference_curry (K:=K) (T:=Mathproof.Problem18CharTwoGram20260930.StrictPair b→K) ((m+m)+r) (a+1) b
      (fun M H=>Algebra.adjoin K ({tensorGram (sourceMetric C) M,Mathproof.Problem18AlternatingCoordinateModel20260930.altOfFun H}:
        Set (Matrix (Fin b) (Fin b) K))≠⊤)
    exact he.le.trans (alternating_source_reference (a:=a) C hC hr hrb)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))

/-- Actual unitary raw pair failure, with literal NMᴴ=0 and the same source sample. -/
theorem hermitian_raw_pair_bound {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b) (hl : b-((m+m)+r)≤l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian)
    (J : Matrix (Fin l) (Fin l) K) (hJ : J.IsHermitian) (hnJ : J.det≠0)
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun z : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K × Matrix (Fin l) (Fin (a+1)×Fin b) K=>
      Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* z.1) ∧
      (z.2*z.1ᴴ=0 ∧
        Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>z.1 r (i,j)),
          tensorGram J (fun r i j=>z.2 r (i,j))}:Set (Matrix (Fin b) (Fin b) K))≠⊤))≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*l))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  let P (M : Matrix (Fin ((m+m)+r)) (Fin (a+1)×Fin b) K) (H : Matrix (Fin b) (Fin b) K) :=
    Algebra.adjoin K ({tensorGram (sourceMetric C) (fun r i j=>M r (i,j)),H}:
      Set (Matrix (Fin b) (Fin b) K))≠⊤
  have hh := hermitian_raw_matrix_bound hcard hstar ha hb hd hl J hJ hnJ P
  have hs : reference (fun M (H : selfAdjoint (Matrix (Fin b) (Fin b) K))=>P M H.val)≤
      640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹ := by
    dsimp only [P]
    have he := reference_curry (K:=K) (T:=selfAdjoint (Matrix (Fin b) (Fin b) K)) ((m+m)+r) (a+1) b
      (fun M H=>Algebra.adjoin K ({tensorGram (sourceMetric C) M,H.val}:
        Set (Matrix (Fin b) (Fin b) K))≠⊤)
    exact he.le.trans (hermitian_source_reference (a:=a) C hC hr hrb)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))
end
end Mathproof.Problem18AnchorRawPairBound20261001
end

-- Module 658/1686: Mathproof.Meta.Problem18AnchorCoordinateBounds20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorCoordinateBounds20261001
noncomputable section
open Classical Matrix
open scoped Matrix BigOperators
open Mathproof.Problem18AnchorCoordinateEvent20261001
open Mathproof.Problem18AnchorRawPairBound20261001
open Mathproof.Problem18AnchorSourceReference20261001
open Mathproof.Problem18RootConditionedAssembly20261001
open Mathproof.Problem18RootConditionedUniformError20261001
open Mathproof.Problem18RootConditionedComplementBounds20261001 (probability_equiv)
open Mathproof.Problem18RootConditionedCoordinates20261001 (Row leftoverMatrix)
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {m r a b c l : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- Quantitative first-family failure on one actual fixed regular source block.
The matrices E,U are inverse ambient coordinates, not sampled oracles. -/
theorem hermitian_coordinate_bound {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b)
    (hl : b-((m+m)+r)≤l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian) (hsC : C.IsSymm)
    (J : Matrix (Fin l) (Fin l) K) (hJ : J.IsHermitian) (hnJ : J.det≠0)
    (E : Matrix (Fin c) (Fin ((m+m)+r)⊕Fin l) K)
    (U : Matrix (Fin ((m+m)+r)⊕Fin l) (Fin c) K)
    (hUE : U*E=1) (hEU : E*U=1)
    (hE : Eᴴ*E=fromBlocks (sourceMetric C) 0 0 J) (hB : IsUnit (sourceMetric (m:=m) C))
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryCoordinates E U A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*l))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have hh := probability_le_raw (a:=a+1) (b:=b) hc E U hUE hEU (sourceMetric C) J hE hB
  rw [(sourceMetric_isSymm C hsC).eq] at hh
  exact hh.trans (hermitian_raw_pair_bound hcard hstar ha hb hd hl C hC Jᵀ hJ.transpose
    (by simpa only [Matrix.det_transpose] using hnJ) hr hrb)

/-- Currying the complementary rows is a bijection of actual raw samples. -/
theorem matrix_row_probability {d : ℕ}
    (P : Matrix (Fin d) (Fin a×Fin b) K→Matrix (Fin l) (Fin a×Fin b) K→Prop) :
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K×Matrix (Fin l) (Fin a×Fin b) K=>P z.1 z.2)=
    probability (fun z : Matrix (Fin d) (Fin a×Fin b) K×(Fin l→Row a b K)=>P z.1 (leftoverMatrix z.2)) := by
  exact (probability_equiv ((Equiv.refl (Matrix (Fin d) (Fin a×Fin b) K)).prodCongr
    (rowCurryEquiv (K:=K) l a b)).symm _).symm

/-- Actual odd first-family failure on a fixed source coordinate block. -/
theorem odd_coordinate_bound [TrivialStar K] (h2 : (2:K)≠0)
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b)
    (hl : b-((m+m)+r)≤l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian) (hsC : C.IsSymm)
    (J : Matrix (Fin l) (Fin l) K) (hJ : J.IsSymm) (hnJ : J.det≠0)
    (E : Matrix (Fin c) (Fin ((m+m)+r)⊕Fin l) K)
    (U : Matrix (Fin ((m+m)+r)⊕Fin l) (Fin c) K)
    (hUE : U*E=1) (hEU : E*U=1)
    (hE : Eᴴ*E=fromBlocks (sourceMetric C) 0 0 J) (hB : IsUnit (sourceMetric (m:=m) C))
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryCoordinates E U A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*(l)))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have hh := probability_le_raw (a:=a+1) (b:=b) hc E U hUE hEU (sourceMetric C) J hE hB
  rw [(sourceMetric_isSymm C hsC).eq,hJ.eq] at hh
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have he := matrix_row_probability (K:=K) (a:=a+1) (b:=b) (d:=(m+m)+r) (l:=l)
    (fun M N => Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* M) ∧ N*Mᵀ=0 ∧
      Algebra.adjoin K ({(Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram (sourceMetric C) (fun r i j=>M r (i,j))),Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram J (fun r i j=>N r (i,j))}:Set (Matrix (Fin b) (Fin b) K))≠⊤)
  exact (hh.trans he.le).trans (odd_raw_pair_bound h2 ha hb hd hl C hC J hJ hnJ hr hrb)

/-- Actual charTwo first-family failure on a fixed source coordinate block. -/
theorem charTwo_coordinate_bound [TrivialStar K] [CharP K 2]
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b)
    (hl : b-((m+m)+r)≤l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian) (hsC : C.IsSymm)
    (J : Matrix (Fin l) (Fin l) K) (hJ : J.IsSymm) (hnJ : J.det≠0) (halt : ¬J.toBilin'.IsAlt)
    (E : Matrix (Fin c) (Fin ((m+m)+r)⊕Fin l) K)
    (U : Matrix (Fin ((m+m)+r)⊕Fin l) (Fin c) K)
    (hUE : U*E=1) (hEU : E*U=1)
    (hE : Eᴴ*E=fromBlocks (sourceMetric C) 0 0 J) (hB : IsUnit (sourceMetric (m:=m) C))
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryCoordinates E U A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*(l)))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have hh := probability_le_raw (a:=a+1) (b:=b) hc E U hUE hEU (sourceMetric C) J hE hB
  rw [(sourceMetric_isSymm C hsC).eq,hJ.eq] at hh
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have he := matrix_row_probability (K:=K) (a:=a+1) (b:=b) (d:=(m+m)+r) (l:=l)
    (fun M N => Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* M) ∧ N*Mᵀ=0 ∧
      Algebra.adjoin K ({(Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram (sourceMetric C) (fun r i j=>M r (i,j))),Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram J (fun r i j=>N r (i,j))}:Set (Matrix (Fin b) (Fin b) K))≠⊤)
  exact (hh.trans he.le).trans (charTwo_raw_pair_bound ha hb hd hl C hC J hJ hnJ halt hr hrb)

/-- Actual alternating first-family failure on a fixed source coordinate block. -/
theorem alternating_coordinate_bound [TrivialStar K] [CharP K 2]
    (hc : 0<c) (ha : 2≤a+1) (hb : 8≤b) (hd : 64*((m+m)+r)≤b)
    (hl : b-((m+m)+r)≤2*l)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsHermitian) (hsC : C.IsSymm)
    (J : Matrix (Fin (l+l)) (Fin (l+l)) K) (hJ : J.IsSymm) (hnJ : J.det≠0) (halt : J.toBilin'.IsAlt)
    (E : Matrix (Fin c) (Fin ((m+m)+r)⊕Fin (l+l)) K)
    (U : Matrix (Fin ((m+m)+r)⊕Fin (l+l)) (Fin c) K)
    (hUE : U*E=1) (hEU : E*U=1)
    (hE : Eᴴ*E=fromBlocks (sourceMetric C) 0 0 J) (hB : IsUnit (sourceMetric (m:=m) C))
    (hr : 256≤ m+m) (hrb : 2*(m+m)≤b) :
    probability (fun A : Matrix (Fin c) (Fin (a+1)×Fin b) K=>primaryCoordinates E U A ∧ firstBad A)≤
      ((Fintype.card K:ℝ)^(((m+m)+r)*(2*l)))⁻¹ *
        (640*((Fintype.card K:ℝ)^((m+m+127)/128))⁻¹+errorBound (Fintype.card K:ℝ) b) := by
  have hh := probability_le_raw (a:=a+1) (b:=b) hc E U hUE hEU (sourceMetric C) J hE hB
  rw [(sourceMetric_isSymm C hsC).eq,hJ.eq] at hh
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have he := matrix_row_probability (K:=K) (a:=a+1) (b:=b) (d:=(m+m)+r) (l:=(l+l))
    (fun M N => Function.Injective (fun x : Fin ((m+m)+r)→K=>x ᵥ* M) ∧ N*Mᵀ=0 ∧
      Algebra.adjoin K ({(Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram (sourceMetric C) (fun r i j=>M r (i,j))),Mathproof.Problem18RootTensorGramCoordinates20261001.tensorGram J (fun r i j=>N r (i,j))}:Set (Matrix (Fin b) (Fin b) K))≠⊤)
  exact (hh.trans he.le).trans (alternating_raw_pair_bound ha hb hd hl C hC J hJ hnJ halt hr hrb)

end
end Mathproof.Problem18AnchorCoordinateBounds20261001
end

-- Module 659/1686: Mathproof.Meta.Problem18AnchorMetricCoordinates20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorMetricCoordinates20261001
noncomputable section
open Classical Matrix Module
open scoped Matrix BigOperators
open Mathproof.Problem18AnchorMetricSplit20261001
open Mathproof.Problem18AnchorSourceReference20261001
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18HyperbolicGramCoordinates20260930
open Mathproof.Problem18ClassicalOrbitBoundary20260930
open Mathproof.Problem18AtlasDeterminantProduct20261001
open Mathproof.Problem18OddFormClassRepresentatives20261001
variable {K V : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

/-- Literal finite-sum coordinates for the fixed source metric. -/
def flatSplit (d r : ℕ) : (Fin (d+r)→K) ≃ₗ[K] ((Fin d→K)×(Fin r→K)) where
  toFun x := (fun i=>x (finSumFinEquiv (Sum.inl i)),fun j=>x (finSumFinEquiv (Sum.inr j)))
  invFun z i := Sum.elim z.1 z.2 (finSumFinEquiv.symm i)
  left_inv x := by
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp
  right_inv z := by simp
  map_add' x y := rfl
  map_smul' c x := rfl

theorem reindex_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι≃κ) (M : Matrix ι ι K) (x y : κ→K) :
    star x ⬝ᵥ (Matrix.reindex e e M*ᵥy)=star (x∘e) ⬝ᵥ (M*ᵥ(y∘e)) := by
  simp only [dotProduct,mulVec,Finset.mul_sum,Pi.star_apply]
  rw [←Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Equiv.sum_comp e]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Function.comp_apply]

theorem source_pairing {m r : ℕ} (C : Matrix (Fin r) (Fin r) K)
    (x y : Fin ((m+m)+r)→K) :
    star x ⬝ᵥ (sourceMetric C*ᵥy)=
      star (flatSplit (K:=K) (m+m) r x).1 ⬝ᵥ
        (hyperbolicMetric m (1:K)*ᵥ(flatSplit (K:=K) (m+m) r y).1)+
      star (flatSplit (K:=K) (m+m) r x).2 ⬝ᵥ(C*ᵥ(flatSplit (K:=K) (m+m) r y).2) := by
  rw [sourceMetric,reindex_pairing]
  simp only [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
  simp only [dotProduct,Fintype.sum_sum_type,Pi.star_apply,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem sourceMetric_isUnit {m r : ℕ} (C : Matrix (Fin r) (Fin r) K) (hC : C.det≠0) :
    IsUnit (sourceMetric (m:=m) C) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [sourceMetric,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero (hyperbolicMetric_det_ne_zero m (1:K) one_ne_zero) hC

/-- The actual odd-field splitting is realized in the precise flat source
coordinates used by the random tensor and the anchor sampler. -/
theorem odd_source_coordinates [TrivialStar K] (hodd : ringChar K≠2) (m r : ℕ)
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (b : Module.Basis (Fin ((m+m)+(r+1))) K V) :
    ∃ (C : Matrix (Fin (r+1)) (Fin (r+1)) K)
      (f : (Fin ((m+m)+(r+1))→K) ≃ₗ[K] V),
      C.IsHermitian ∧ C.IsSymm ∧ IsUnit (sourceMetric (m:=m) C) ∧
      ∀x y,B (f x) (f y)=star x ⬝ᵥ(sourceMetric C*ᵥy) := by
  obtain ⟨s,e,he⟩ := odd_anchor_metric_split hodd m r B hs hn b
  let C := Matrix.diagonal (modelCoefficients r s)
  have hCs : C.IsSymm := Matrix.isSymm_diagonal _
  refine ⟨C,(flatSplit (K:=K) (m+m) (r+1)).trans e,?_,hCs,?_,?_⟩
  · simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hCs.eq
  · apply sourceMetric_isUnit
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>modelCoefficients_nonzero r s i)
  · intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,he,source_pairing]
    rw [sumForm_apply,Matrix.toBilin'_apply',modelForm,
      Mathproof.Problem18DiagonalFormOrder20260930.diagonalForm_apply]
    simp only [star_trivial,Matrix.mulVec_diagonal,dotProduct,C]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Actual nonalternating characteristic-two source coordinates. -/
theorem charTwo_source_coordinates [TrivialStar K] [CharP K 2] (m r : ℕ)
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate) (ha : ¬B.IsAlt)
    (b : Module.Basis (Fin ((m+m)+(r+1))) K V) :
    ∃ (C : Matrix (Fin (r+1)) (Fin (r+1)) K)
      (f : (Fin ((m+m)+(r+1))→K) ≃ₗ[K] V),
      C.IsHermitian ∧ C.IsSymm ∧ IsUnit (sourceMetric (m:=m) C) ∧
      ∀x y,B (f x) (f y)=star x ⬝ᵥ(sourceMetric C*ᵥy) := by
  obtain ⟨e,he⟩ := charTwo_anchor_metric_split m r B hs hn ha b
  let C := Matrix.diagonal (modelCoefficients r (1 : SquareClass K))
  have hCs : C.IsSymm := Matrix.isSymm_diagonal _
  refine ⟨C,(flatSplit (K:=K) (m+m) (r+1)).trans e,?_,hCs,?_,?_⟩
  · simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hCs.eq
  · apply sourceMetric_isUnit
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>modelCoefficients_nonzero r 1 i)
  · intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,he,source_pairing]
    rw [sumForm_apply,Matrix.toBilin'_apply',modelForm,
      Mathproof.Problem18DiagonalFormOrder20260930.diagonalForm_apply]
    simp only [star_trivial,Matrix.mulVec_diagonal,dotProduct,C]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Actual unitary source coordinates use the identity residual metric, including
characteristic two. No extra classification hypothesis is introduced. -/
theorem hermitian_source_coordinates {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀x:K,star x=x^Nat.card F)
    (m r : ℕ) (B : V →ₗ⋆[K] V →ₗ[K] K) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (b : Module.Basis (Fin ((m+m)+r)) K V) :
    ∃ f : (Fin ((m+m)+r)→K) ≃ₗ[K] V,
      ∀x y,B (f x) (f y)=star x ⬝ᵥ(sourceMetric (m:=m) (1 : Matrix (Fin r) (Fin r) K)*ᵥy) := by
  obtain ⟨e,he⟩ := hermitian_anchor_metric_split hcard hstar m r B hs hn b
  refine ⟨(flatSplit (K:=K) (m+m) r).trans e,?_⟩
  intro x y
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,he,source_pairing]
  rw [sumForm_apply,matrixHermitian_apply,
    Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_apply,Matrix.one_mulVec]

end
end Mathproof.Problem18AnchorMetricCoordinates20261001
end

-- Module 660/1686: Mathproof.Meta.Problem18ActualPrimaryBlock20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18ActualPrimaryBlock20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial Module
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Problem18PrimaryKernelCharpoly20260930
open Mathproof.Meta.Problem18SpectralBlocks20260930
open Mathproof.Meta.Problem18SpectralDecomposition20260930
open Mathproof.Problem18OppositeGramPrimary20261001
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The actual coprime primary projector has the exact kernel space as its range,
is idempotent, and has a polynomial of degree below the ambient dimension. -/
theorem actual_primary_projector (S : Module.End K V) (p q : K[X])
    (hc : IsCoprime p q) (hχ : S.charpoly=p*q) :
    ∃ e : K[X],e.degree<(Module.finrank K V:WithBot ℕ) ∧
      LinearMap.range (aeval S e)=LinearMap.ker (aeval S p) ∧
      (aeval S e).comp (aeval S e)=aeval S e ∧
      (∀ x∈LinearMap.ker (aeval S p),(aeval S e) x=x) ∧
      (∀ x∈LinearMap.ker (aeval S q),(aeval S e) x=0) := by
  obtain ⟨e,he,hp,hq⟩ := exists_finrank_bounded_crt_projector_polynomial (S:=S) hc
  change ∀ x ∈ LinearMap.ker (aeval S p),(aeval S e) x=x at hp
  change ∀ x ∈ LinearMap.ker (aeval S q),(aeval S e) x=0 at hq
  let U := LinearMap.ker (aeval S p)
  let Z := LinearMap.ker (aeval S q)
  have hcomp : IsCompl U Z := isCompl_primarySpaces_of_charpoly_eq_mul hc hχ
  let E := Submodule.prodEquivOfIsCompl U Z hcomp
  have hrange : LinearMap.range (aeval S e)=U := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨⟨u,z⟩,rfl⟩ := E.surjective x
      change (aeval S e) (u.val+z.val)∈U
      rw [map_add,hp u.val u.property,hq z.val z.property,add_zero]
      exact u.property
    · intro hy
      exact ⟨y,hp y hy⟩
  refine ⟨e,he,hrange,?_,hp,hq⟩
  apply LinearMap.ext
  intro x
  apply hp
  change (aeval S e) x∈U
  rw [←hrange]
  exact LinearMap.mem_range_self (aeval S e) x

/-- All operator-side properties of an actual nonzero coprime primary block. -/
theorem primary_operator_properties (S : Module.End K V) (p : K[X])
    (hm : p.Monic) (hp : p.coeff 0≠0) (hdvd : p∣S.charpoly)
    (hc : IsCoprime p (S.charpoly/p)) :
    Module.finrank K (LinearMap.ker (aeval S p))=p.natDegree ∧
      (S.restrict (primary_kernel_invariant S p)).charpoly=p ∧
      Function.Bijective (S.restrict (primary_kernel_invariant S p)) ∧
      ∃ e : K[X],e.degree<(Module.finrank K V:WithBot ℕ) ∧
        LinearMap.range (aeval S e)=LinearMap.ker (aeval S p) ∧
        (aeval S e).comp (aeval S e)=aeval S e := by
  have hχ : S.charpoly=p*(S.charpoly/p) := (EuclideanDomain.mul_div_cancel' hm.ne_zero hdvd).symm
  have hq : (S.charpoly/p).Monic := hm.of_mul_monic_left (hχ ▸ S.charpoly_monic)
  have hr := coprime_primary_charpoly S p (S.charpoly/p) hm hq hc hχ
  obtain ⟨e,he,her,hei,_,_⟩ := actual_primary_projector S p (S.charpoly/p) hc hχ
  refine ⟨?_,hr,primary_restriction_bijective S p hp (primary_kernel_invariant S p),e,he,her,hei⟩
  simpa only [LinearMap.charpoly_natDegree] using congrArg Polynomial.natDegree hr

/-- In every characteristic, the actual symmetric simple-primary event supplies
a nonsingular invariant block; alternating ambient forms are not excluded. -/
theorem ordinary_primary_regular (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (S : Module.End K V) (hS : ∀ x y,B (S x) y=B x (S y))
    (p : K[X]) (hdvd : p∣S.charpoly) (hc : IsCoprime p (S.charpoly/p)) (hp : p≠0) :
    (B.restrict (LinearMap.ker (aeval S p))).Nondegenerate := by
  have hχ : S.charpoly=p*(S.charpoly/p) := (EuclideanDomain.mul_div_cancel' hp hdvd).symm
  exact (Mathproof.Problem18IntrinsicPrimarySplit20261001.primary_restrictions_nondegenerate
    B hB hnB S hS p (S.charpoly/p) hc hχ).1

/-- Actual Hermitian primary regularity follows from fixed polynomial coefficients,
including an even-degree base factor which splits into a conjugate pair. -/
theorem hermitian_primary_regular [Fintype K] [StarRing K]
    {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ x : K,star x=x^Nat.card F)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (S : Module.End K V) (hS : ∀ x y,B (S x) y=B x (S y))
    (p : K[X]) (hp : p≠0) (hfix : p.map (starRingAut : K ≃+* K).toRingHom=p)
    (hdvd : p∣S.charpoly) (hc : IsCoprime p (S.charpoly/p)) :
    (B.domRestrict₁₂ (LinearMap.ker (aeval S p)) (LinearMap.ker (aeval S p))).Nondegenerate := by
  have hχ : S.charpoly=p*(S.charpoly/p) := (EuclideanDomain.mul_div_cancel' hp hdvd).symm
  have hχfix := Mathproof.Problem18HermitianIntrinsicJoint20261001.selfAdjoint_charpoly_fixed
    hcard hstar B hB hnB.1 S hS
  have hqfix : (S.charpoly/p).map (starRingAut : K ≃+* K).toRingHom=S.charpoly/p := by
    rw [Polynomial.map_div,hχfix,hfix]
  have hcomp := isCompl_primarySpaces_of_charpoly_eq_mul hc hχ
  have h := Mathproof.Meta.Problem18HermitianSpectral20260930.coprime_primarySpaces_nondegenerate
    (sigma := (starRingAut : K ≃+* K)) (B:=B) (S:=S) hB hnB hS hfix hqfix hc 1 1
    (by simpa only [pow_one,primarySpace,polyEval] using hcomp.sup_eq_top)
  change (B.domRestrict₁₂ (LinearMap.ker (aeval S (p^1)))
      (LinearMap.ker (aeval S (p^1)))).Nondegenerate ∧
    (B.domRestrict₁₂ (LinearMap.ker (aeval S ((S.charpoly/p)^1)))
      (LinearMap.ker (aeval S ((S.charpoly/p)^1)))).Nondegenerate at h
  rw [pow_one,pow_one] at h
  exact h.1
end
end Mathproof.Problem18ActualPrimaryBlock20261001
end

-- Module 661/1686: Mathproof.Meta.Problem18AnchorFixedSubspaceCoordinates20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorFixedSubspaceCoordinates20261001
noncomputable section
open Classical Matrix Module
open scoped Matrix BigOperators
open Mathproof.Problem18UnitaryFinalFactor20260930
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {c d l : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- Coordinates are chosen on the fixed actual subspace and its actual orthogonal
complement before the tensor is sampled. -/
def adaptedEquiv (W : Submodule K (Fin c→K))
    (hc : IsCompl W (W.orthogonalBilin (standardHermitian c)))
    (f : (Fin d→K) ≃ₗ[K] W)
    (g : (Fin l→K) ≃ₗ[K] W.orthogonalBilin (standardHermitian c)) :
    ((Fin d⊕Fin l)→K) ≃ₗ[K] (Fin c→K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin l) K K).trans
    ((f.prodCongr g).trans (Submodule.prodEquivOfIsCompl _ _ hc))

variable (W : Submodule K (Fin c→K))
    (hc : IsCompl W (W.orthogonalBilin (standardHermitian c)))
    (f : (Fin d→K) ≃ₗ[K] W)
    (g : (Fin l→K) ≃ₗ[K] W.orthogonalBilin (standardHermitian c))

theorem adapted_apply (x : (Fin d⊕Fin l)→K) :
    adaptedEquiv W hc f g x=(f (x∘Sum.inl)).val+(g (x∘Sum.inr)).val := rfl

def E : Matrix (Fin c) (Fin d⊕Fin l) K := (adaptedEquiv W hc f g).toLinearMap.toMatrix'
def U : Matrix (Fin d⊕Fin l) (Fin c) K := (adaptedEquiv W hc f g).symm.toLinearMap.toMatrix'

theorem inverse_left : U W hc f g*E W hc f g=1 := by
  rw [U,E,←LinearMap.toMatrix'_comp]
  have hh : (adaptedEquiv W hc f g).symm.toLinearMap.comp (adaptedEquiv W hc f g).toLinearMap=LinearMap.id := by
    ext x; simp
  rw [hh,LinearMap.toMatrix'_id]

theorem inverse_right : E W hc f g*U W hc f g=1 := by
  rw [U,E,←LinearMap.toMatrix'_comp]
  have hh : (adaptedEquiv W hc f g).toLinearMap.comp (adaptedEquiv W hc f g).symm.toLinearMap=LinearMap.id := by
    ext x; simp
  rw [hh,LinearMap.toMatrix'_id]

/-- The actual adapted basis has precisely its source and complementary Gram
blocks; the cross blocks vanish by orthogonal-complement membership. -/
theorem adapted_gram (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin l) (Fin l) K)
    (hf : ∀x y,standardHermitian c (f x).val (f y).val=star x ⬝ᵥ (B*ᵥy))
    (hg : ∀x y,standardHermitian c (g x).val (g y).val=star x ⬝ᵥ (C*ᵥy)) :
    (E W hc f g)ᴴ*E W hc f g=fromBlocks B 0 0 C := by
  have hp (x y : (Fin d⊕Fin l)→K) :
      standardHermitian c (adaptedEquiv W hc f g x) (adaptedEquiv W hc f g y)=
        star x ⬝ᵥ ((fromBlocks B 0 0 C)*ᵥy) := by
    rw [adapted_apply,adapted_apply]
    have hxy : standardHermitian c (f (x∘Sum.inl)).val (g (y∘Sum.inr)).val=0 :=
      (g (y∘Sum.inr)).property _ (f (x∘Sum.inl)).property
    have hyx : standardHermitian c (g (x∘Sum.inr)).val (f (y∘Sum.inl)).val=0 :=
      (standardHermitian_symm c).isRefl.eq_zero
        ((g (x∘Sum.inr)).property _ (f (y∘Sum.inl)).property)
    simp only [map_add,LinearMap.add_apply,hxy,hyx,add_zero,zero_add,hf,hg,
      Matrix.fromBlocks_mulVec,Matrix.zero_mulVec]
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.star_apply,Function.comp_apply]
  ext i j
  have hh := hp (Pi.single i 1) (Pi.single j 1)
  have he (x : (Fin d⊕Fin l)→K) : adaptedEquiv W hc f g x=E W hc f g*ᵥx :=
    (LinearMap.toMatrix'_mulVec _ _).symm
  rw [he,he,standardHermitian_pullback] at hh
  simpa using hh

theorem inverse_in_W (x : Fin c→K) :
    (adaptedEquiv W hc f g).symm x∘Sum.inr=0 ↔ x∈W := by
  let e := adaptedEquiv W hc f g
  constructor
  · intro hz
    have he := e.apply_symm_apply x
    rw [adapted_apply,hz,map_zero,ZeroMemClass.coe_zero,add_zero] at he
    exact he ▸ (f (e.symm x∘Sum.inl)).property
  · intro hx
    have he : e.symm x=Sum.elim (f.symm ⟨x,hx⟩) 0 := by
      apply e.injective
      rw [e.apply_symm_apply,adapted_apply]
      simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,map_zero,
        ZeroMemClass.coe_zero,add_zero,LinearEquiv.apply_symm_apply]
    rw [he]
    rfl

/-- Actual invariance of W gives the literal zero lower-left conjugated block. -/
theorem invariant_block_zero (S : Module.End K (Fin c→K))
    (hS : ∀x∈W,S x∈W) :
    (U W hc f g*S.toMatrix'*E W hc f g).toBlocks₂₁=0 := by
  ext i j
  let x : (Fin d⊕Fin l)→K := Pi.single (Sum.inl j) 1
  have hex : adaptedEquiv W hc f g x∈W := by
    rw [adapted_apply]
    have hz : x∘Sum.inr=0 := by ext k; simp [x]
    rw [hz,map_zero,ZeroMemClass.coe_zero,add_zero]
    exact (f (x∘Sum.inl)).property
  have hz := (inverse_in_W W hc f g (S (adaptedEquiv W hc f g x))).mpr
    (hS _ hex)
  have hh := congrFun hz i
  change ((adaptedEquiv W hc f g).symm (S (adaptedEquiv W hc f g x))) (Sum.inr i)=0 at hh
  have hm : (U W hc f g*S.toMatrix'*E W hc f g)*ᵥx=
      (adaptedEquiv W hc f g).symm (S (adaptedEquiv W hc f g x)) := by
    simp only [←Matrix.mulVec_mulVec,U,E,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe]
  rw [←hm] at hh
  simpa only [x,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.of_apply,Matrix.toBlocks₂₁,Matrix.zero_apply] using hh

/-- Any actual projector with the correct actions on W and W-perp has exactly
the matrix used by the frozen first-family contraction identity. -/
theorem projector_matrix (P : Module.End K (Fin c→K))
    (hW : ∀x∈W,P x=x)
    (hZ : ∀x∈W.orthogonalBilin (standardHermitian c),P x=0) :
    P.toMatrix'=E W hc f g*(fromBlocks 1 0 0 0 : Matrix (Fin d⊕Fin l) (Fin d⊕Fin l) K)*U W hc f g := by
  apply Matrix.mulVec_injective
  funext x
  simp only [←Matrix.mulVec_mulVec,U,E,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe]
  let e := adaptedEquiv W hc f g
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [LinearEquiv.symm_apply_apply,adapted_apply,map_add,hW _ (f (y∘Sum.inl)).property,
    hZ _ (g (y∘Sum.inr)).property,add_zero]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.one_mulVec,Matrix.zero_mulVec,add_zero,zero_add,adapted_apply,
    Function.comp_def,Sum.elim_inl,Sum.elim_inr,map_zero,ZeroMemClass.coe_zero,add_zero]

/-- The actual other coprime primary kernel equals W-perp. Fixed coefficients
are explicit; no self-adjointness of arbitrary Bezout coefficients is asserted. -/
theorem primary_orthogonal_eq (S : Module.End K (Fin c→K)) (p q : Polynomial K)
    (hW : W=LinearMap.ker (Polynomial.aeval S p))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate)
    (hS : ∀x y,standardHermitian c (S x) y=standardHermitian c x (S y))
    (hp : p.map (starRingAut : K ≃+* K).toRingHom=p)
    (hq : q.map (starRingAut : K ≃+* K).toRingHom=q)
    (hpq : IsCoprime p q) (hχ : S.charpoly=p*q) :
    W.orthogonalBilin (standardHermitian c)=LinearMap.ker (Polynomial.aeval S q) := by
  let Z := LinearMap.ker (Polynomial.aeval S q)
  have hcomp : IsCompl W Z := hW.symm ▸
    Mathproof.Meta.Problem18SpectralDecomposition20260930.isCompl_primarySpaces_of_charpoly_eq_mul hpq hχ
  have horth : Z≤W.orthogonalBilin (standardHermitian c) := by
    rw [hW]
    exact Mathproof.Meta.Problem18HermitianSpectral20260930.primarySpace_le_orthogonal
      (sigma:=(starRingAut : K ≃+* K)) (B:=standardHermitian c) (S:=S) (p:=p) (q:=q) hS hp hq hpq
  apply le_antisymm _ horth
  intro x hx
  let e := Submodule.prodEquivOfIsCompl W Z hcomp
  obtain ⟨⟨u,z⟩,rfl⟩ := e.surjective x
  have hu : u=0 := by
    apply hnW.2
    intro y
    have hh := hx y.val y.property
    change standardHermitian c y.val (u.val+z.val)=0 at hh
    rw [map_add,horth z.property y.val y.property,add_zero] at hh
    exact hh
  change u.val+z.val∈Z
  rw [hu,ZeroMemClass.coe_zero,zero_add]
  exact z.property

/-- An actual coprime primary event constructs the polynomial whose literal
matrix is the adapted projection consumed by first-family generation. -/
theorem primary_projector_matrix (S : Module.End K (Fin c→K)) (p q : Polynomial K)
    (hW : W=LinearMap.ker (Polynomial.aeval S p))
    (hnW : ((standardHermitian c).domRestrict₁₂ W W).Nondegenerate)
    (hS : ∀x y,standardHermitian c (S x) y=standardHermitian c x (S y))
    (hp : p.map (starRingAut : K ≃+* K).toRingHom=p)
    (hq : q.map (starRingAut : K ≃+* K).toRingHom=q)
    (hpq : IsCoprime p q) (hχ : S.charpoly=p*q) :
    ∃ t : Polynomial K,t.degree<(c:WithBot ℕ) ∧
      Polynomial.aeval S.toMatrix' t=
        E W hc f g*(fromBlocks 1 0 0 0 : Matrix (Fin d⊕Fin l) (Fin d⊕Fin l) K)*U W hc f g := by
  obtain ⟨t,ht,_,_,htW,htZ⟩ :=
    Mathproof.Problem18ActualPrimaryBlock20261001.actual_primary_projector S p q hpq hχ
  refine ⟨t,by simpa using ht,?_⟩
  have hZ := primary_orthogonal_eq W S p q hW hnW hS hp hq hpq hχ
  have hm := projector_matrix W hc f g (Polynomial.aeval S t)
    (fun x hx=>htW x (hW ▸ hx)) (fun x hx=>htZ x (hZ ▸ hx))
  have he := (Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv' (R:=K) (n:=Fin c)) S t).symm
  change LinearMap.toMatrix' (Polynomial.aeval S t)=Polynomial.aeval S.toMatrix' t at he
  rw [←he]
  exact hm

/-- The upper-left block is the actual restricted operator in the chosen source
coordinates, so nonsingularity is inherited from the primary restriction. -/
theorem restriction_block (S : Module.End K (Fin c→K)) (hS : ∀x∈W,S x∈W) :
    (U W hc f g*S.toMatrix'*E W hc f g).toBlocks₁₁=
      (f.symm.conj (S.restrict hS)).toMatrix' := by
  let e := adaptedEquiv W hc f g
  have hl (x : Fin d→K) : e (Sum.elim x 0)=(f x).val := by
    rw [adapted_apply]
    simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,map_zero,ZeroMemClass.coe_zero,add_zero]
  have hi (x : Fin d→K) : e.symm (S (f x).val)=Sum.elim (f.symm (S.restrict hS (f x))) 0 := by
    apply e.injective
    rw [e.apply_symm_apply,hl,f.apply_symm_apply]
    rfl
  ext i j
  let x : (Fin d⊕Fin l)→K := Pi.single (Sum.inl j) 1
  have hx : x=Sum.elim (Pi.single j 1) 0 := by
    ext k
    cases k <;> simp [x,Pi.single_apply]
  have hm : (U W hc f g*S.toMatrix'*E W hc f g)*ᵥx=
      e.symm (S (e x)) := by
    simp only [←Matrix.mulVec_mulVec,U,E,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,e]
  have hh := congrFun hm (Sum.inl i)
  rw [hx,hl,hi] at hh
  simpa only [←hx,x,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.of_apply,Sum.elim_inl,
    Matrix.toBlocks₁₁,LinearMap.toMatrix'_apply,LinearEquiv.conj_apply,LinearEquiv.symm_symm,LinearMap.comp_apply,LinearEquiv.coe_coe] using hh

theorem restriction_block_isUnit (S : Module.End K (Fin c→K))
    (hS : ∀x∈W,S x∈W) (hb : Function.Bijective (S.restrict hS)) :
    IsUnit ((U W hc f g*S.toMatrix'*E W hc f g).toBlocks₁₁) := by
  rw [restriction_block W hc f g S hS,LinearMap.isUnit_toMatrix'_iff]
  apply (Module.End.isUnit_iff _).mpr
  exact f.symm.bijective.comp (hb.comp f.bijective)

end
end Mathproof.Problem18AnchorFixedSubspaceCoordinates20261001
end

-- Module 662/1686: Mathproof.Meta.Problem18AnchorComplementCoordinates20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorComplementCoordinates20261001
noncomputable section
open Classical Matrix Module
open scoped Matrix
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18AnchorFixedSubspaceCoordinates20261001
variable {K : Type*} [Field K] [Fintype K] [StarRing K] {c d l : ℕ}
set_option backward.isDefEq.respectTransparency false

variable (W : Submodule K (Fin c→K))
    (hc : IsCompl W (W.orthogonalBilin (standardHermitian c)))
    (g : (Fin l→K) ≃ₗ[K] W.orthogonalBilin (standardHermitian c))

def complementMatrix : Matrix (Fin c) (Fin l) K :=
  ((W.orthogonalBilin (standardHermitian c)).subtype.comp g.toLinearMap).toMatrix'

def complementMetric : Matrix (Fin l) (Fin l) K :=
  (complementMatrix W g)ᴴ*complementMatrix W g

theorem complement_pairing (x y : Fin l→K) :
    standardHermitian c (g x).val (g y).val=star x ⬝ᵥ(complementMetric W g*ᵥy) := by
  have he (z : Fin l→K) : (g z).val=complementMatrix W g*ᵥz :=
    (LinearMap.toMatrix'_mulVec ((W.orthogonalBilin (standardHermitian c)).subtype.comp g.toLinearMap) z).symm
  rw [he,he,standardHermitian_pullback]
  rfl

theorem complement_hermitian : (complementMetric W g).IsHermitian := by
  change ((complementMatrix W g)ᴴ*complementMatrix W g)ᴴ=_
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rfl

include hc in
theorem complement_nondegenerate :
    ((standardHermitian c).domRestrict₁₂ (W.orthogonalBilin (standardHermitian c))
      (W.orthogonalBilin (standardHermitian c))).Nondegenerate := by
  have hs := (standardHermitian_symm (K:=K) c).domRestrict (W.orthogonalBilin (standardHermitian c))
  have hl := Problem18HermitianRegularWitt20260929.orthogonal_restrict_separatingLeft
    (standardHermitian c) (standardHermitian_symm c) (standardHermitian_separating c) W hc
  exact ⟨hl,fun x hx=>hl x (fun y=>hs.isRefl.eq_zero (hx y))⟩

include hc in
theorem complement_isUnit : IsUnit (complementMetric W g) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply g.injective
  rw [map_zero]
  apply (complement_nondegenerate W hc).2
  intro z
  obtain ⟨u,rfl⟩ := g.surjective z
  change standardHermitian c (g u).val (g (x-y)).val=0
  rw [complement_pairing,Matrix.mulVec_sub,hxy,sub_self,dotProduct_zero]

include hc in
theorem complement_det_ne_zero : (complementMetric W g).det≠0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (complement_isUnit W hc g))

include hc in
/-- A complementary basis exists in exactly c-d coordinates; the dimension is
computed from the actual direct-sum equivalence, not supplied by a counting model. -/
theorem exists_complement_basis (hd : Module.finrank K W=d) :
    Nonempty ((Fin (c-d)→K) ≃ₗ[K] W.orthogonalBilin (standardHermitian c)) := by
  have he := (Submodule.prodEquivOfIsCompl W (W.orthogonalBilin (standardHermitian c)) hc).finrank_eq
  rw [Module.finrank_prod,hd] at he
  have hdim : Module.finrank K (W.orthogonalBilin (standardHermitian c))=c-d := by
    simp only [Module.finrank_pi,Module.finrank_self,Fintype.card_fin,mul_one] at he
    omega
  exact ⟨((Module.finBasis K (W.orthogonalBilin (standardHermitian c))).reindex (finCongr hdim)).equivFun.symm⟩

/-- Literal complementary Gram coordinates complete any already-constructed
source metric basis, in the same fixed raw tensor bijection. -/
theorem full_adapted_gram (f : (Fin d→K) ≃ₗ[K] W)
    (B : Matrix (Fin d) (Fin d) K)
    (hf : ∀x y,standardHermitian c (f x).val (f y).val=star x ⬝ᵥ(B*ᵥy)) :
    (E W hc f g)ᴴ*E W hc f g=fromBlocks B 0 0 (complementMetric W g) :=
  adapted_gram W hc f g B (complementMetric W g) hf (complement_pairing W g)

end
end Mathproof.Problem18AnchorComplementCoordinates20261001
end

