/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import Mathlib

@[expose] public section
set_option linter.all false

-- Module 163/1686: Mathproof.Meta.FiniteFieldOrthogonalUnitaryTI
-- Third-party (see NOTICE B12): Contains portions (the orthogonal-basis induction, hermitian_exists_anisotropic and following lemmas) adapted from CFSG (https://github.com/Qiuzhen-CFSG/CFSG, BenderSuzuki), Copyright (c) the Qiuzhen-CFSG/CFSG contributors, Apache-2.0; modified 2026 by David Ganz.
section
/-!
# Orthogonal and unitary tensor recovery and finite-field Gram estimates

In characteristic two every matrix P with P.transpose * P = 1 fixes the
all-ones vector. A nonsingular Krylov frame therefore recovers P uniquely
from the two symmetric matrices it intertwines. An invertible contracted
tensor matrix recovers the second transporter, and a full-row-rank tensor
flattening recovers the third by a right inverse.

The tensor-level recovery criterion `orthogonal_tensor_recovery_iff` derives
all three candidates from two invertibility tests and full flattening rank.

These are algebraic correctness results for the finite-field
algorithm. The full good-input probability bound and running-time analysis are not
formalized in this file. Only the group defined by P.transpose * P = 1 is
used; quadratic orthogonal groups in characteristic two are different.

The unitary results include scalar rigidity, phase-aware contraction recovery,
source-rank rectangular Gram classification, and finite-field norm normalization.
Actual partial-trace covariants, finite algebra/tensor records, their shared-word
comparison criterion, and the exact good-class scalar stabilizer are also proved.

The Fourier results prove exact Hermitian Gauss magnitudes, hyperplane
restriction estimates, and quantitative mixing from explicit quadratic
polarizations and rank bounds. Explicit hyperplane sampling and simple-eigenline
probability bounds are proved; the full good-input density remains unfinished.
-/

namespace FiniteFieldOrthogonalUnitaryTI

open Matrix

variable {K : Type*} [Field K]

section FixedVector

variable [CharP K 2] {n : Type*} [Fintype n] [DecidableEq n]

end FixedVector

section Recovery

variable {n : ℕ}

/-- The columns are e, Se, ..., S^(n-1)e, with e the all-ones vector. -/
def frame (S : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => ((S^j.val).mulVec (fun _ => 1)) i

end Recovery

section TensorRecovery
variable {n : ℕ}

def IsOrthogonal (P : Matrix (Fin n) (Fin n) K) : Prop := P.transpose * P = 1

end TensorRecovery

/-! ## Unitary scalar rigidity -/

section UnitaryRecovery

variable [StarRing K] {i : Type*} [Fintype i] [DecidableEq i]

def IsUnitary (P : Matrix i i K) : Prop := Pᴴ * P = 1

theorem unitary_mul_conjTranspose {P : Matrix i i K} (hP : IsUnitary P) :
    P * Pᴴ = 1 :=
  mul_eq_one_comm.mp hP

def IsScalar (X : Matrix i i K) : Prop :=
  ∃ c : K, X = c • (1 : Matrix i i K)

omit [StarRing K] in
/-- Generating the full matrix algebra is a sufficient, checkable rigidity criterion. -/
theorem scalar_of_generates (s : Set (Matrix i i K)) (X : Matrix i i K)
    (hgen : Algebra.adjoin K s = ⊤)
    (hcomm : ∀ M ∈ s, X * M = M * X) : IsScalar X := by
  have hle : Algebra.adjoin K s ≤ Subalgebra.centralizer K {X} := by
    apply Algebra.adjoin_le
    intro M hM
    exact (Subalgebra.mem_centralizer_iff K).mpr (by
      intro Y hY
      obtain rfl : Y = X := Set.mem_singleton_iff.mp hY
      exact hcomm M hM)
  rw [hgen] at hle
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := X)
    (fun a b _ => ((Subalgebra.mem_centralizer_iff K).mp
      (hle (show Matrix.single a b (1 : K) ∈ (⊤ : Subalgebra K (Matrix i i K))
        from trivial)) X (by simp)).symm)
  refine ⟨c, ?_⟩
  rw [← hc]
  ext a b
  by_cases hab : a = b <;> simp [Matrix.scalar, Matrix.diagonal, hab]

variable {k : Type*}

theorem unitary_transpose (R : Matrix i i K) (hR : IsUnitary R) :
    IsUnitary R.transpose := by
  have h := congrArg Matrix.transpose (unitary_mul_conjTranspose hR)
  simpa [IsUnitary, Matrix.transpose_mul, Matrix.conjTranspose,
    Matrix.transpose_map] using h

theorem unitary_kronecker {j : Type*} [Fintype j] [DecidableEq j]
    (Q : Matrix i i K) (R : Matrix j j K)
    (hQ : IsUnitary Q) (hR : IsUnitary R) :
    IsUnitary (Matrix.kronecker Q R) := by
  unfold IsUnitary at *
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hQ, hR,
    Matrix.one_kronecker_one]

end UnitaryRecovery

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

section HermitianRecovery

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

end HermitianRecovery

section PolynomialCounting

open Polynomial

/-- Monic polynomials are parametrized by all their nonleading coefficients. -/
noncomputable def monicCoefficients (n : ℕ) :
    {p : K[X] // p.Monic ∧ p.natDegree = n} ≃ (Fin n → K) :=
  (Polynomial.monicEquivDegreeLT n).trans (Polynomial.degreeLTEquiv K n).toEquiv

theorem card_monic_polynomials [Finite K] (n : ℕ) :
    Nat.card {p : K[X] // p.Monic ∧ p.natDegree = n} = Nat.card K ^ n := by
  rw [Nat.card_congr (monicCoefficients (K := K) n)]
  rw [Nat.card_fun, Nat.card_fin]

end PolynomialCounting

section RankRestriction

open scoped Classical

variable {i j : Type*} [Fintype i] [Fintype j]

end RankRestriction

open scoped Classical

/-- Every nonzero quadratic finite-field norm fiber has exactly q+1 elements. -/
theorem norm_units_fiber_card
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]
    (hcard : Fintype.card K = Fintype.card F ^ 2) (y : Fˣ) :
    (Finset.univ.filter (fun x : Kˣ => Units.map (Algebra.norm F (S := K)) x = y)).card =
      Fintype.card F + 1 := by
  classical
  let f : Kˣ →* Fˣ := Units.map (Algebra.norm F (S := K))
  have hf : Function.Surjective f := FiniteField.unitsMap_norm_surjective F K
  have he (z : Fˣ) : (Finset.univ.filter (fun x => f x = z)).card =
      (Finset.univ.filter (fun x => f x = y)).card :=
    MonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  have hc : Fintype.card Kˣ = Fintype.card Fˣ *
      (Finset.univ.filter (fun x => f x = y)).card := by
    calc
      Fintype.card Kˣ = ∑ z : Fˣ, (Finset.univ.filter (fun x => f x = z)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = _ := by simp_rw [he]; simp
  rw [Fintype.card_units, Fintype.card_units, hcard] at hc
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h₁ : Fintype.card F - 1 + 1 = Fintype.card F := Nat.sub_add_cancel (by omega)
  have h₂ : Fintype.card F ^ 2 - 1 + 1 = Fintype.card F ^ 2 :=
    Nat.sub_add_cancel (by nlinarith)
  change (Finset.univ.filter (fun x => f x = y)).card = _
  nlinarith

/-- Polarization reduces a quadratic character sum to linear character sums. -/
theorem quadratic_character_polarization
    {G F : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup F]
    (ψ : AddChar F ℂ) (Q : G → F) (B : G → G → F)
    (hQ : ∀ x h, Q (x + h) = Q x + Q h + B x h) :
    (∑ x, ψ (Q x)) * (∑ x, ψ (-Q x)) =
      ∑ h, ψ (Q h) * ∑ x, ψ (B x h) := by
  have he (x : G) : ∑ h, ψ (Q (x + h)) = ∑ y, ψ (Q y) :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  calc
    (∑ x, ψ (Q x)) * (∑ x, ψ (-Q x)) =
        ∑ x, (∑ h, ψ (Q (x + h))) * ψ (-Q x) := by
          simp_rw [he]; rw [Finset.mul_sum]
    _ = ∑ h, ∑ x, ψ (Q (x + h)) * ψ (-Q x) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    _ = ∑ h, ψ (Q h) * ∑ x, ψ (B x h) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hQ]
      congr 1
      abel

/-- If the quadratic form vanishes on its character radical, polarization counts that radical. -/
theorem quadratic_character_radical_count
    {G F : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup F]
    (ψ : AddChar F ℂ) (Q : G → F) (B : G → G → F)
    (β : G → AddChar G ℂ)
    (hQ : ∀ x h, Q (x + h) = Q x + Q h + B x h)
    (hβ : ∀ h x, β h x = ψ (B x h))
    (hrad : ∀ h, β h = 1 → Q h = 0) :
    (∑ x, ψ (Q x)) * (∑ x, ψ (-Q x)) =
      (Fintype.card G : ℂ) * (Finset.univ.filter (fun h => β h = 1)).card := by
  rw [quadratic_character_polarization ψ Q B hQ]
  have hi (h : G) : ∑ x, ψ (B x h) =
      if β h = 1 then (Fintype.card G : ℂ) else 0 := by
    simp_rw [← hβ]
    by_cases hh : β h = 1
    · simp [hh]
    · rw [AddChar.sum_eq_zero_of_ne_one hh]
      simp [hh]
  simp_rw [hi]
  calc
    (∑ h, ψ (Q h) * (if β h = 1 then (Fintype.card G : ℂ) else 0)) =
        ∑ h, if β h = 1 then (Fintype.card G : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro h _
          by_cases hh : β h = 1
          · simp [hh, hrad h hh, AddChar.map_zero_eq_one]
          · simp [hh]
    _ = _ := by simp [Finset.sum_ite, mul_comm]

/-- The squared magnitude of a quadratic character sum is the space size times its radical size. -/
theorem quadratic_character_norm_sq
    {G F : Type*} [AddCommGroup G] [Fintype G] [CommRing F]
    (hp : 0 < ringChar F) (ψ : AddChar F ℂ) (Q : G → F) (B : G → G → F)
    (β : G → AddChar G ℂ)
    (hQ : ∀ x h, Q (x + h) = Q x + Q h + B x h)
    (hβ : ∀ h x, β h x = ψ (B x h))
    (hrad : ∀ h, β h = 1 → Q h = 0) :
    ‖∑ x, ψ (Q x)‖ ^ 2 =
      (Fintype.card G : ℝ) * (Finset.univ.filter (fun h => β h = 1)).card := by
  have hn (a : F) : ψ (-a) = star (ψ a) := by
    simpa [AddChar.inv_apply] using (AddChar.starComp_apply hp (φ := ψ) a).symm
  have hs : ∑ x, ψ (-Q x) = star (∑ x, ψ (Q x)) := by
    simp_rw [hn]
    exact (map_sum (starRingEnd ℂ) (fun x => ψ (Q x)) Finset.univ).symm
  have he := quadratic_character_radical_count ψ Q B β hQ hβ hrad
  rw [hs] at he
  change (∑ x, ψ (Q x)) * (starRingEnd ℂ) (∑ x, ψ (Q x)) = _ at he
  rw [Complex.mul_conj] at he
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] at hr
  simpa only [Complex.normSq_eq_norm_sq] using hr

/-- The normalized Fourier magnitude is exactly the fraction of radical vectors. -/
theorem quadratic_character_mean_norm_sq
    {G F : Type*} [AddCommGroup G] [Fintype G] [CommRing F]
    (hp : 0 < ringChar F) (ψ : AddChar F ℂ) (Q : G → F) (B : G → G → F)
    (β : G → AddChar G ℂ)
    (hQ : ∀ x h, Q (x + h) = Q x + Q h + B x h)
    (hβ : ∀ h x, β h x = ψ (B x h))
    (hrad : ∀ h, β h = 1 → Q h = 0) :
    ‖(∑ x, ψ (Q x)) / (Fintype.card G : ℂ)‖ ^ 2 =
      (Finset.univ.filter (fun h => β h = 1)).card / (Fintype.card G : ℝ) := by
  rw [norm_div, div_pow, quadratic_character_norm_sq hp ψ Q B β hQ hβ hrad]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Complex.norm_natCast]
  field_simp

/-- A nontrivial additive character detects every nonzero linear functional. -/
theorem character_detects_linear_map
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (L : V →ₗ[F] F) :
    (∀ x, ψ (L x) = 1) ↔ L = 0 := by
  constructor
  · intro h
    ext x
    change L x = 0
    by_contra hx
    apply hψ
    ext a
    change ψ a = 1
    have he := h ((a / L x) • x)
    simpa [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx] using he
  · rintro rfl
    simp [AddChar.map_zero_eq_one]

/-- Over a separable extension the trace character pairing has trivial radical. -/
theorem trace_character_nondegenerate
    {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : K) :
    (∀ x, ψ (Algebra.trace F K (a * x)) = 1) ↔ a = 0 := by
  constructor
  · intro h
    have hz : Algebra.traceForm F K a = 0 :=
      (character_detects_linear_map ψ hψ (Algebra.traceForm F K a)).mp h
    exact (traceForm_nondegenerate F K).1 a (by simp [hz])
  · rintro rfl
    simp [AddChar.map_zero_eq_one]

/-- The coordinate trace pairing detects every nonzero vector. -/
theorem trace_vector_character_nondegenerate
    {F i : Type*} [Field F] [Fintype i] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (z : i → K) :
    (∀ x : i → K, ψ (Algebra.trace F K (∑ j, x j * z j)) = 1) ↔ z = 0 := by
  constructor
  · intro h
    ext j
    apply (trace_character_nondegenerate ψ hψ (z j)).mp
    intro a
    have he := h (Pi.single j a)
    simpa [Pi.single_apply, ite_mul, mul_comm] using he
  · rintro rfl
    simp [AddChar.map_zero_eq_one]

/-- The trace characters of a matrix polarization vanish exactly on its kernel. -/
theorem trace_matrix_character_radical
    {F i j : Type*} [Field F] [Fintype i] [Fintype j]
    [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (A : Matrix i j K) (y : j → K) :
    (∀ x : i → K, ψ (Algebra.trace F K (∑ k, x k * (A.mulVec y) k)) = 1) ↔
      A.mulVec y = 0 :=
  trace_vector_character_nondegenerate ψ hψ (A.mulVec y)

/-- The fraction of vectors in a linear kernel is the reciprocal image size. -/
theorem linear_kernel_fraction
    {F V W : Type*} [Field F] [Fintype F] [AddCommGroup V] [Fintype V] [Module F V]
    [AddCommGroup W] [Module F W] (L : V →ₗ[F] W) :
    (Fintype.card (LinearMap.ker L) : ℝ) / (Fintype.card V : ℝ) =
      ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L))⁻¹ := by
  rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L),
    Module.card_eq_pow_finrank (K := F) (V := V), ← L.finrank_range_add_finrank_ker]
  simp only [Nat.cast_pow, pow_add, Nat.cast_mul]
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- A trace polarization has Fourier magnitude determined by the matrix rank over the extension.
This is the matrix form of the Gauss estimate, without a diagonalization assumption. -/
theorem trace_matrix_quadratic_fourier
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i] [StarRing K]
    [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (hp : 0 < ringChar F) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (A : Matrix i i K) (Q : (i → K) → F)
    (hQ : ∀ x h, Q (x + h) = Q x + Q h +
      Algebra.trace F K (∑ j, star (x j) * (A.mulVec h) j))
    (hrad : ∀ h, A.mulVec h = 0 → Q h = 0) :
    ‖(∑ x, ψ (Q x)) / (Fintype.card (i → K) : ℂ)‖ ^ 2 =
      ((Fintype.card K : ℝ) ^ A.rank)⁻¹ := by
  let L (h : i → K) : (i → K) →+ F := {
    toFun := fun x => Algebra.trace F K (∑ j, star (x j) * (A.mulVec h) j)
    map_zero' := by simp
    map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib] }
  let β (h : i → K) : AddChar (i → K) ℂ := ψ.compAddMonoidHom (L h)
  have hb (h : i → K) : β h = 1 ↔ A.mulVec h = 0 := by
    constructor
    · intro he
      apply (trace_matrix_character_radical ψ hψ A h).mp
      intro x
      have hx := congrArg (fun χ : AddChar (i → K) ℂ => χ (star x)) he
      simpa [β, L] using hx
    · intro he
      ext x
      simp [β, L, he, AddChar.map_zero_eq_one]
  have he := quadratic_character_mean_norm_sq hp ψ Q
    (fun x h => Algebra.trace F K (∑ j, star (x j) * (A.mulVec h) j)) β
    hQ (fun _ _ => rfl) (fun h hh => hrad h ((hb h).mp hh))
  simp only [hb] at he
  rw [he]
  have hk : (Finset.univ.filter (fun h => A.mulVec h = 0)).card =
      Fintype.card (LinearMap.ker A.mulVecLin) := by
    symm
    exact Fintype.card_of_subtype _ (by intro x; simp)
  rw [hk]
  simpa only [Matrix.rank] using linear_kernel_fraction A.mulVecLin

/-- The trace in a quadratic finite extension is the sum of the conjugates. -/
theorem quadratic_trace
    {F : Type*} [Field F] [Fintype F] [Finite K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + star x := by
  have hd : Module.finrank F K = 2 := by
    apply Nat.pow_right_injective (show 2 ≤ Nat.card F from Finite.one_lt_card)
    change Nat.card F ^ Module.finrank F K = Nat.card F ^ 2
    rw [← Module.natCard_eq_pow_finrank, hcard]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hd]
  simp [Finset.sum_range_succ, hstar]

theorem hermitian_pairing_star
    {i : Type*} [Fintype i] [StarRing K]
    (A : Matrix i i K) (hA : Aᴴ = A) (x y : i → K) :
    star (star x ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ x) := by
  rw [← star_dotProduct_star, star_star, star_mulVec, hA, ← dotProduct_mulVec]

/-- The ground-field value of the Hermitian quadratic form, obtained by fixed-field descent. -/
noncomputable def hermitianQuadratic
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A : Matrix i i K) (hA : Aᴴ = A) (x : i → K) : F :=
  (fixed_scalar_descends hstar (star x ⬝ᵥ (A *ᵥ x))
    (hermitian_pairing_star A hA x x)).choose

theorem hermitian_quadratic_spec
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A : Matrix i i K) (hA : Aᴴ = A) (x : i → K) :
    algebraMap F K (hermitianQuadratic hstar A hA x) = star x ⬝ᵥ (A *ᵥ x) :=
  (fixed_scalar_descends hstar (star x ⬝ᵥ (A *ᵥ x))
    (hermitian_pairing_star A hA x x)).choose_spec

/-- The exact Hermitian Gauss magnitude for every matrix, including singular matrices
and characteristic two. The quadratic form and its polarization are proved explicitly. -/
theorem hermitian_quadratic_fourier
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (hp : 0 < ringChar F) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (A : Matrix i i K) (hA : Aᴴ = A) :
    ‖(∑ x, ψ (hermitianQuadratic hstar A hA x)) / (Fintype.card (i → K) : ℂ)‖ ^ 2 =
      ((Fintype.card K : ℝ) ^ A.rank)⁻¹ := by
  refine trace_matrix_quadratic_fourier hp ψ hψ A (hermitianQuadratic hstar A hA) ?_ ?_
  · intro x h
    apply FaithfulSMul.algebraMap_injective F K
    simp only [map_add, hermitian_quadratic_spec, quadratic_trace hcard hstar]
    change star (x + h) ⬝ᵥ (A *ᵥ (x + h)) =
      star x ⬝ᵥ (A *ᵥ x) + star h ⬝ᵥ (A *ᵥ h) +
        (star x ⬝ᵥ (A *ᵥ h) + star (star x ⬝ᵥ (A *ᵥ h)))
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add]
    rw [hermitian_pairing_star A hA x h]
    ring
  · intro h hh
    apply FaithfulSMul.algebraMap_injective F K
    rw [hermitian_quadratic_spec, map_zero, hh, dotProduct_zero]

/-- Independent quadratic samples multiply their character sums. -/
theorem independent_quadratic_character_sum
    {F V : Type*} [AddCommGroup F] [Fintype V]
    (ψ : AddChar F ℂ) (Q : V → F) (m : ℕ) :
    (∑ x : Fin m → V, ψ (∑ j, Q (x j))) = (∑ x : V, ψ (Q x)) ^ m := by
  have hs (s : Finset (Fin m)) (x : Fin m → V) :
      ψ (∑ j ∈ s, Q (x j)) = ∏ j ∈ s, ψ (Q (x j)) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert j s hj ih => simp [hj, AddChar.map_add_eq_mul, ih]
  simp_rw [hs]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : V) => ψ (Q x))]
  simp

/-- Finite Fourier orthogonality, with no unproved duality hypothesis. -/
theorem finite_fourier_pairing
    {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, (∑ x, f x * χ x) * (∑ y, g y * χ (-y))) =
      (Fintype.card G : ℂ) * ∑ x, f x * g x := by
  have he (χ : AddChar G ℂ) :
      (∑ x, f x * χ x) * (∑ y, g y * χ (-y)) =
        ∑ x, ∑ y, (f x * g y) * χ (x - y) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [he]
  calc
    (∑ χ : AddChar G ℂ, ∑ x, ∑ y, (f x * g y) * χ (x - y)) =
        ∑ x, ∑ y, ∑ χ : AddChar G ℂ, (f x * g y) * χ (x - y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
      simp [sub_eq_zero, mul_ite, Finset.mul_sum, mul_comm]

/-- Parseval's identity for all complex functions on a finite abelian group. -/
theorem finite_fourier_parseval
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖∑ x, f x * χ x‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have hc (χ : AddChar G ℂ) :
      (∑ y, (starRingEnd ℂ) (f y) * χ (-y)) =
        (starRingEnd ℂ) (∑ y, f y * χ y) := by
    simp only [map_sum, map_mul, AddChar.map_neg_eq_conj]
  have he := finite_fourier_pairing f (fun x => (starRingEnd ℂ) (f x))
  simp_rw [hc, Complex.mul_conj] at he
  have hr : (∑ χ : AddChar G ℂ, Complex.normSq (∑ x, f x * χ x)) =
      (Fintype.card G : ℝ) * ∑ x, Complex.normSq (f x) := by
    exact_mod_cast he
  simpa only [Complex.normSq_eq_norm_sq] using hr

/-- Fourier energy bounds the squared L1 distance, hence total variation. -/
theorem finite_fourier_l1_bound
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (∑ x, ‖f x‖) ^ 2 ≤ ∑ χ : AddChar G ℂ, ‖∑ x, f x * χ x‖ ^ 2 := by
  rw [finite_fourier_parseval]
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : G => (1 : ℝ)) (fun x => ‖f x‖))

/-- The exact probability mass of an image of a uniform finite sample. -/
noncomputable def uniformImageWeight
    {V G : Type*} [Fintype V] (P : V → G) (y : G) : ℂ :=
  (Finset.univ.filter (fun x => P x = y)).card / (Fintype.card V : ℂ)

theorem uniform_image_average
    {V G : Type*} [Fintype V] [Fintype G] (P : V → G) (g : G → ℂ) :
    (∑ y, uniformImageWeight P y * g y) = (∑ x, g (P x)) / (Fintype.card V : ℂ) := by
  unfold uniformImageWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise' Finset.univ P g]
  simp [nsmul_eq_mul]

theorem uniform_image_total
    {V G : Type*} [Fintype V] [Nonempty V] [Fintype G] (P : V → G) :
    ∑ y, uniformImageWeight P y = 1 := by
  have he := uniform_image_average P (fun _ => 1)
  simpa using he

/-- The range of an operator acting independently on columns is a product of ranges. -/
noncomputable def columnRangeEquiv
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V →ₗ[K] W) (j : Type*) :
    LinearMap.range (L.compLeft j) ≃ₗ[K] (j → LinearMap.range L) where
  toFun y k := ⟨y.val k, by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x k, congrFun hx k⟩⟩
  invFun y := ⟨fun k => (y k).val, by
    choose x hx using fun k => (y k).property
    exact ⟨x, funext hx⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem column_operator_rank
    {V W j : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [Fintype j] (L : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range (L.compLeft j)) =
      Fintype.card j * Module.finrank K (LinearMap.range L) := by
  rw [(columnRangeEquiv L j).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Coordinate rearrangement used in the existing block-rank argument. -/
def columnCoordinates (i j : Type*) : ((i × j) → K) ≃ₗ[K] (j → i → K) where
  toFun x k a := x (a, k)
  invFun x p := x p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_diagonal_mulVecLin
    {i j k : Type*} [Fintype i] [Fintype j] [Fintype k] [DecidableEq k]
    (A : Matrix i j K) :
    (Matrix.blockDiagonal (fun _ : k => A)).mulVecLin =
      (columnCoordinates (K := K) i k).symm.toLinearMap ∘ₗ
        A.mulVecLin.compLeft k ∘ₗ (columnCoordinates (K := K) j k).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext p
  rcases p with ⟨a, b⟩
  simp [columnCoordinates, Matrix.mulVec, dotProduct,
    Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

/-- Reusing the FGS range-equivalence method for an arbitrary number of equal blocks. -/
theorem block_diagonal_rank
    {i j k : Type*} [Fintype i] [Fintype j] [Fintype k] [DecidableEq k]
    (A : Matrix i j K) :
    (Matrix.blockDiagonal (fun _ : k => A)).rank = Fintype.card k * A.rank := by
  unfold Matrix.rank
  rw [block_diagonal_mulVecLin, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
  exact column_operator_rank A.mulVecLin

/-- The Gram trace is a sum of the column quadratic forms. -/
theorem gram_trace_columns
    {i j : Type*} [Fintype i] [Fintype j] [StarRing K]
    (Z : Matrix i i K) (N : Matrix i j K) :
    Matrix.trace (Z * (N * Nᴴ)) =
      ∑ c, star (fun a => N a c) ⬝ᵥ (Z *ᵥ (fun a => N a c)) := by
  rw [Matrix.trace_mul_cycle']
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Flattening the Gram trace gives the repeated-block Hermitian form. -/
theorem gram_trace_block_form
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq j] [StarRing K]
    (Z : Matrix i i K) (N : Matrix i j K) :
    Matrix.trace (Z * (N * Nᴴ)) =
      star (fun p : i × j => N p.1 p.2) ⬝ᵥ
        (Matrix.blockDiagonal (fun _ : j => Z) *ᵥ (fun p => N p.1 p.2)) := by
  rw [gram_trace_columns]
  simp [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type, ite_mul]
  rw [Finset.sum_comm]

/-- Repeating a Hermitian matrix along the diagonal remains Hermitian. -/
theorem block_diagonal_hermitian
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq j] [StarRing K]
    (Z : Matrix i i K) (hZ : Zᴴ = Z) :
    (Matrix.blockDiagonal (fun _ : j => Z))ᴴ =
      Matrix.blockDiagonal (fun _ : j => Z) := by
  rw [Matrix.blockDiagonal_conjTranspose]
  simp only [hZ]

/-- A trace against a Hermitian Gram matrix is the repeated-block quadratic form. -/
theorem gram_trace_quadratic_spec
    {F i j : Type*} [Field F] [Fintype F] [Finite K]
    [Fintype i] [Fintype j] [DecidableEq j] [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (Z : Matrix i i K) (hZ : Zᴴ = Z) (N : Matrix i j K) :
    algebraMap F K (hermitianQuadratic hstar
      (Matrix.blockDiagonal (fun _ : j => Z))
      (block_diagonal_hermitian Z hZ) (fun p => N p.1 p.2)) =
        Matrix.trace (Z * (N * Nᴴ)) := by
  rw [hermitian_quadratic_spec, gram_trace_block_form]

/-- The trace pairing of two Hermitian matrices is fixed by conjugation. -/
theorem hermitian_trace_fixed
    {i : Type*} [Fintype i] [StarRing K]
    (A B : Matrix i i K) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB,
    Matrix.trace_mul_comm]

/-- The ground-field trace pairing on Hermitian matrices. -/
noncomputable def hermitianTrace
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A B : selfAdjoint (Matrix i i K)) : F :=
  (fixed_scalar_descends hstar
    (Matrix.trace ((A : Matrix i i K) * (B : Matrix i i K)))
    (hermitian_trace_fixed (A : Matrix i i K) (B : Matrix i i K)
      (show (A : Matrix i i K)ᴴ = A from A.property)
      (show (B : Matrix i i K)ᴴ = B from B.property))).choose

theorem hermitianTrace_spec
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A B : selfAdjoint (Matrix i i K)) :
    algebraMap F K (hermitianTrace hstar A B) =
      Matrix.trace ((A : Matrix i i K) * (B : Matrix i i K)) :=
  (fixed_scalar_descends hstar
    (Matrix.trace ((A : Matrix i i K) * (B : Matrix i i K)))
    (hermitian_trace_fixed (A : Matrix i i K) (B : Matrix i i K)
      (show (A : Matrix i i K)ᴴ = A from A.property)
      (show (B : Matrix i i K)ᴴ = B from B.property))).choose_spec

/-- Pairing with a fixed Hermitian matrix is an additive ground-field functional. -/
noncomputable def hermitianTraceAddMonoidHom
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A : selfAdjoint (Matrix i i K)) :
    selfAdjoint (Matrix i i K) →+ F where
  toFun := hermitianTrace hstar A
  map_zero' := by
    apply FaithfulSMul.algebraMap_injective F K
    rw [hermitianTrace_spec, map_zero]
    simp
  map_add' B C := by
    apply FaithfulSMul.algebraMap_injective F K
    rw [hermitianTrace_spec, map_add, hermitianTrace_spec, hermitianTrace_spec]
    simp [Matrix.mul_add]

/-- Schmidt's trace character attached to a Hermitian coefficient matrix. -/
noncomputable def hermitianTraceCharacter
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (ψ : AddChar F ℂ) (A : selfAdjoint (Matrix i i K)) :
    AddChar (selfAdjoint (Matrix i i K)) ℂ :=
  ψ.compAddMonoidHom (hermitianTraceAddMonoidHom hstar A)

/-- The Gram matrix is canonically an element of the Hermitian additive group. -/
def gramHermitian
    {i j : Type*} [Fintype j] [StarRing K] (N : Matrix i j K) :
    selfAdjoint (Matrix i i K) :=
  ⟨N * Nᴴ, by
    change (N * Nᴴ)ᴴ = N * Nᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩

/-- The Hermitian output pairing agrees with the repeated-block quadratic form. -/
theorem hermitianTrace_gram_eq
    {F i j : Type*} [Field F] [Fintype F] [Finite K]
    [Fintype i] [Fintype j] [DecidableEq j] [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (Z : selfAdjoint (Matrix i i K)) (N : Matrix i j K) :
    hermitianTrace hstar Z (gramHermitian N) =
      hermitianQuadratic hstar (Matrix.blockDiagonal (fun _ : j => (Z : Matrix i i K)))
        (block_diagonal_hermitian (Z : Matrix i i K)
          (show (Z : Matrix i i K)ᴴ = Z from Z.property)) (fun p => N p.1 p.2) := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [hermitianTrace_spec]
  simpa [gramHermitian] using
    (gram_trace_quadratic_spec hstar (Z : Matrix i i K)
      (show (Z : Matrix i i K)ᴴ = Z from Z.property) N).symm

theorem hermitianTraceCharacter_gram
    {F i j : Type*} [Field F] [Fintype F] [Finite K]
    [Fintype i] [Fintype j] [DecidableEq j] [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (ψ : AddChar F ℂ) (Z : selfAdjoint (Matrix i i K)) (N : Matrix i j K) :
    hermitianTraceCharacter hstar ψ Z (gramHermitian N) =
      ψ (hermitianQuadratic hstar
        (Matrix.blockDiagonal (fun _ : j => (Z : Matrix i i K)))
        (block_diagonal_hermitian (Z : Matrix i i K)
          (show (Z : Matrix i i K)ᴴ = Z from Z.property)) (fun p => N p.1 p.2)) := by
  change ψ (hermitianTrace hstar Z (gramHermitian N)) = _
  rw [hermitianTrace_gram_eq]

/-- Explicit polarization of the descended Hermitian quadratic form. -/
theorem hermitian_quadratic_polarization_explicit
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A : Matrix i i K) (hA : Aᴴ = A) (x h : i → K) :
    hermitianQuadratic hstar A hA (x + h) =
      hermitianQuadratic hstar A hA x + hermitianQuadratic hstar A hA h +
        Algebra.trace F K (∑ j, star (x j) * (A.mulVec h) j) := by
  apply FaithfulSMul.algebraMap_injective F K
  simp only [map_add, hermitian_quadratic_spec, quadratic_trace hcard hstar]
  change star (x + h) ⬝ᵥ (A *ᵥ (x + h)) =
    star x ⬝ᵥ (A *ᵥ x) + star h ⬝ᵥ (A *ᵥ h) +
      (star x ⬝ᵥ (A *ᵥ h) + star (star x ⬝ᵥ (A *ᵥ h)))
  simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add]
  rw [hermitian_pairing_star A hA x h]
  ring

/-- A rank-one Gram matrix, bundled as a Hermitian matrix. -/
def rankOneHermitian
    {i : Type*} [StarRing K] (x : i → K) :
    selfAdjoint (Matrix i i K) :=
  ⟨fun a b => x a * star (x b), Matrix.IsHermitian.ext (by
    intro a b
    simp [star_mul])⟩

/-- Evaluating the Hermitian trace pairing on a rank-one Gram matrix gives
the descended quadratic form. -/
theorem hermitianTrace_rankOne_eq
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (Z : selfAdjoint (Matrix i i K)) (x : i → K) :
    hermitianTrace hstar Z (rankOneHermitian x) =
      hermitianQuadratic hstar (Z : Matrix i i K)
        (show (Z : Matrix i i K)ᴴ = Z from Z.property) x := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [hermitianTrace_spec, hermitian_quadratic_spec]
  simp only [rankOneHermitian, Matrix.trace, Matrix.diag, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (Z : Matrix i i K) a b * (x b * star (x a)) =
    star (x a) * ((Z : Matrix i i K) a b * x b)
  ring

/-- The Hermitian trace character is trivial exactly for the zero coefficient
matrix.  Rank-one Gram matrices and polarization prove nondegeneracy uniformly,
including characteristic two. -/
theorem hermitianTraceCharacter_eq_one_iff
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Z : selfAdjoint (Matrix i i K)) :
    hermitianTraceCharacter hstar ψ Z = 1 ↔ Z = 0 := by
  constructor
  · intro hχ
    have hq (x : i → K) :
        ψ (hermitianQuadratic hstar (Z : Matrix i i K)
          (show (Z : Matrix i i K)ᴴ = Z from Z.property) x) = 1 := by
      have he := congrArg
        (fun χ : AddChar (selfAdjoint (Matrix i i K)) ℂ => χ (rankOneHermitian x)) hχ
      change ψ (hermitianTrace hstar Z (rankOneHermitian x)) = 1 at he
      rw [hermitianTrace_rankOne_eq] at he
      exact he
    have hpolar (x h : i → K) :
        ψ (Algebra.trace F K (∑ j, star (x j) * ((Z : Matrix i i K).mulVec h) j)) =
          1 := by
      have he := congrArg ψ
        (hermitian_quadratic_polarization_explicit hcard hstar
          (Z : Matrix i i K) (show (Z : Matrix i i K)ᴴ = Z from Z.property) x h)
      simp only [AddChar.map_add_eq_mul, hq, one_mul] at he
      simpa using he.symm
    have hrad (h : i → K) : (Z : Matrix i i K).mulVec h = 0 := by
      apply (trace_matrix_character_radical ψ hψ (Z : Matrix i i K) h).mp
      intro x
      simpa using hpolar (star x) h
    apply Subtype.ext
    change (Z : Matrix i i K) = 0
    apply Matrix.ext
    intro a b
    have he := congrFun (hrad (Pi.single b 1)) a
    simp only [Matrix.mulVec_single_one, Pi.zero_apply] at he
    change (Z : Matrix i i K) a b = 0 at he
    exact he
  · rintro rfl
    ext B
    change ψ (hermitianTrace hstar 0 B) = 1
    have hz : hermitianTrace hstar
        (0 : selfAdjoint (Matrix i i K)) B = 0 := by
      apply FaithfulSMul.algebraMap_injective F K
      rw [hermitianTrace_spec, map_zero]
      simp
    rw [hz]
    exact AddChar.map_zero_eq_one ψ

theorem hermitianTrace_sub_left
    {F i : Type*} [Field F] [Fintype F] [Finite K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (A B C : selfAdjoint (Matrix i i K)) :
    hermitianTrace hstar (A - B) C =
      hermitianTrace hstar A C - hermitianTrace hstar B C := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [hermitianTrace_spec, map_sub, hermitianTrace_spec, hermitianTrace_spec]
  simp [sub_mul]

/-- Distinct Hermitian coefficient matrices give distinct trace characters. -/
theorem hermitianTraceCharacter_injective
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    Function.Injective
      (hermitianTraceCharacter hstar ψ :
        selfAdjoint (Matrix i i K) → AddChar (selfAdjoint (Matrix i i K)) ℂ) := by
  intro A B hAB
  have hdiff : hermitianTraceCharacter hstar ψ (A - B) = 1 := by
    ext C
    change ψ (hermitianTrace hstar (A - B) C) = 1
    rw [hermitianTrace_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv]
    have he := congrArg
      (fun χ : AddChar (selfAdjoint (Matrix i i K)) ℂ => χ C) hAB
    change ψ (hermitianTrace hstar A C) = ψ (hermitianTrace hstar B C) at he
    rw [he]
    apply mul_inv_cancel₀
    intro hz
    have hn := ψ.norm_apply (hermitianTrace hstar B C)
    rw [hz, norm_zero] at hn
    norm_num at hn
  exact sub_eq_zero.mp
    ((hermitianTraceCharacter_eq_one_iff hcard hstar ψ hψ (A - B)).mp hdiff)

/-- Every additive character of the Hermitian matrix group has a unique
Schmidt trace-pairing coefficient. -/
theorem hermitianTraceCharacter_bijective
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective
      (hermitianTraceCharacter hstar ψ :
        selfAdjoint (Matrix i i K) → AddChar (selfAdjoint (Matrix i i K)) ℂ) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨hermitianTraceCharacter_injective hcard hstar ψ hψ, ?_⟩
  simp only [AddChar.card_eq]

theorem matrix_rank_pos_of_ne_zero
    {i j : Type*} [Fintype i] [Fintype j]
    (A : Matrix i j K) (hA : A ≠ 0) : 0 < A.rank := by
  unfold Matrix.rank
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  have hex : ∃ a b, A a b ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hA
    ext a b
    exact hn a b
  obtain ⟨a, b, hab⟩ := hex
  let y : LinearMap.range A.mulVecLin :=
    ⟨A.mulVec (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩
  refine ⟨y, ?_⟩
  intro hy
  have he := congrFun (congrArg Subtype.val hy) a
  simp only [y, Matrix.mulVec_single_one] at he
  exact hab he

/-- The Gram map on flattened rectangular matrices. -/
def flatGram
    {i j : Type*} [Fintype j] [StarRing K] (x : (i × j) → K) :
    selfAdjoint (Matrix i i K) :=
  gramHermitian (fun a b => x (a, b))

/-- Column outer products sum to the ordinary rectangular Gram matrix. -/
theorem sum_rankOneHermitian_eq_gram
    {i j : Type*} [Fintype j] [StarRing K] (x : j → (i → K)) :
    (∑ b, rankOneHermitian (x b)) = gramHermitian (fun a b => x b a) := by
  apply Subtype.ext
  change (selfAdjoint (Matrix i i K)).subtype (∑ b, rankOneHermitian (x b)) = _
  rw [map_sum]
  ext a c
  change (∑ b, (fun a c => x b a * star (x b c) : Matrix i i K)) a c =
    ∑ b, x b a * star (x b c)
  exact Matrix.sum_apply a c Finset.univ _

/-- Zero total mass improves the elementary event bound from L1 to half L1. -/
theorem finite_event_variation_bound
    {G : Type*} [Fintype G] (f : G → ℂ) (hf : ∑ y, f y = 0)
    (A : Finset G) :
    ‖∑ y ∈ A, f y‖ ≤ (∑ y, ‖f y‖) / 2 := by
  have he : (∑ y ∈ Aᶜ, f y) = -(∑ y ∈ A, f y) := by
    have hs := Finset.sum_compl_add_sum A f
    rw [hf] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hA := norm_sum_le A f
  have hC := norm_sum_le Aᶜ f
  rw [he, norm_neg] at hC
  have hs := Finset.sum_compl_add_sum A (fun y => ‖f y‖)
  linarith

/-- The pushforward mass of an event is its exact preimage frequency. -/
theorem uniform_image_event_mass
    {V G : Type*} [Fintype V] [Fintype G] (P : V → G) (A : Finset G) :
    (∑ y ∈ A, uniformImageWeight P y) =
      ((Finset.univ.filter (fun x => P x ∈ A)).card : ℂ) / Fintype.card V := by
  have h := uniform_image_average P (fun y => if y ∈ A then 1 else 0)
  simpa [mul_ite, Finset.sum_ite] using h

/-- Total variation bounds the deviation of every exact finite event
frequency from its uniform output frequency. -/
theorem uniform_image_event_variation_bound
    {V G : Type*} [Fintype V] [Nonempty V] [Fintype G] [Nonempty G]
    (P : V → G) (A : Finset G) :
    ‖((Finset.univ.filter (fun x => P x ∈ A)).card : ℂ) / Fintype.card V -
      (A.card : ℂ) / Fintype.card G‖ ≤
      (∑ y, ‖uniformImageWeight P y - (Fintype.card G : ℂ)⁻¹‖) / 2 := by
  have h := finite_event_variation_bound
    (fun y => uniformImageWeight P y - (Fintype.card G : ℂ)⁻¹)
    (by simp [Finset.sum_sub_distrib, uniform_image_total]) A
  simpa [Finset.sum_sub_distrib, uniform_image_event_mass,
    nsmul_eq_mul, div_eq_mul_inv] using h

/-- A finite output event has probability at most its uniform frequency plus
the total-variation error. -/
theorem uniform_image_event_probability_bound
    {V G : Type*} [Fintype V] [Nonempty V] [Fintype G] [Nonempty G]
    (P : V → G) (A : Finset G) :
    ((Finset.univ.filter (fun x => P x ∈ A)).card : ℝ) / Fintype.card V ≤
      (A.card : ℝ) / Fintype.card G +
        (∑ y, ‖uniformImageWeight P y - (Fintype.card G : ℂ)⁻¹‖) / 2 := by
  have he := uniform_image_event_variation_bound P A
  have hc :
      ((((Finset.univ.filter (fun x => P x ∈ A)).card : ℝ) / Fintype.card V -
        (A.card : ℝ) / Fintype.card G : ℝ) : ℂ) =
      ((Finset.univ.filter (fun x => P x ∈ A)).card : ℂ) / Fintype.card V -
        (A.card : ℂ) / Fintype.card G := by push_cast; rfl
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at he
  have hl := le_abs_self
    (((Finset.univ.filter (fun x => P x ∈ A)).card : ℝ) / Fintype.card V -
      (A.card : ℝ) / Fintype.card G)
  linarith

/-- The ground field identifies exactly the self-adjoint scalars. -/
theorem card_selfAdjoint_scalar
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K] [StarRing K]
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    Fintype.card (selfAdjoint K) = Fintype.card F := by
  let f : F → selfAdjoint K := fun a =>
    ⟨algebraMap F K a, by
      change star (algebraMap F K a) = algebraMap F K a
      rw [hstar, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩
  have hi : Function.Injective f := by
    intro a b h
    exact FaithfulSMul.algebraMap_injective F K (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := fixed_scalar_descends hstar (x : K) x.property
    exact ⟨a, Subtype.ext ha⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

/-- Adding one Hermitian row and column chooses one fixed scalar, one
arbitrary extension-field row, and a smaller Hermitian matrix. -/
def hermitianBorder {i : Type*} [StarRing K]
    (d : selfAdjoint K) (v : i → K) (A : selfAdjoint (Matrix i i K)) :
    selfAdjoint (Matrix (Option i) (Option i) K) :=
  ⟨fun a b => match a, b with
    | none, none => d
    | none, some b => v b
    | some a, none => star (v a)
    | some a, some b => (A : Matrix i i K) a b,
    Matrix.IsHermitian.ext (by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact d.property
        | some b => exact star_star (v b)
      | some a =>
        cases b with
        | none => rfl
        | some b => exact (show (A : Matrix i i K).IsHermitian from A.property).apply a b)⟩

def hermitianBorderEquiv {i : Type*} [StarRing K] :
    selfAdjoint (Matrix (Option i) (Option i) K) ≃
      selfAdjoint K × (i → K) × selfAdjoint (Matrix i i K) where
  toFun A :=
    (⟨(A : Matrix (Option i) (Option i) K) none none,
      (show (A : Matrix (Option i) (Option i) K).IsHermitian from A.property).apply none none⟩,
      (fun b => (A : Matrix (Option i) (Option i) K) none (some b)),
      ⟨fun a b => (A : Matrix (Option i) (Option i) K) (some a) (some b),
        Matrix.IsHermitian.ext (fun a b =>
          (show (A : Matrix (Option i) (Option i) K).IsHermitian from A.property).apply
            (some a) (some b))⟩)
  invFun p := hermitianBorder p.1 p.2.1 p.2.2
  left_inv A := by
    apply Subtype.ext
    ext a b
    cases a with
    | none => cases b <;> rfl
    | some a =>
      cases b with
      | none =>
        exact (show (A : Matrix (Option i) (Option i) K).IsHermitian from A.property).apply
          (some a) none
      | some b => rfl
  right_inv p := by
    rcases p with ⟨d, v, A⟩
    rfl

/-- Relabeling the row and column indices preserves Hermitian matrices. -/
def hermitianReindexEquiv {i j : Type*} [StarRing K] (e : i ≃ j) :
    selfAdjoint (Matrix i i K) ≃ selfAdjoint (Matrix j j K) where
  toFun A := ⟨fun a b => (A : Matrix i i K) (e.symm a) (e.symm b),
    Matrix.IsHermitian.ext (fun a b =>
      (show (A : Matrix i i K).IsHermitian from A.property).apply _ _)⟩
  invFun A := ⟨fun a b => (A : Matrix j j K) (e a) (e b),
    Matrix.IsHermitian.ext (fun a b =>
      (show (A : Matrix j j K).IsHermitian from A.property).apply _ _)⟩
  left_inv A := by apply Subtype.ext; ext a b; simp
  right_inv A := by apply Subtype.ext; ext a b; simp

/-- The exact number of n-by-n Hermitian matrices over a quadratic finite
field extension is q raised to n squared, including characteristic two. -/
theorem card_hermitian_fin
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n : ℕ) :
    Fintype.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) =
      Fintype.card F ^ (n ^ 2) := by
  have hK : Fintype.card K = Fintype.card F ^ 2 := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  induction n with
  | zero =>
    let : Unique (selfAdjoint (Matrix (Fin 0) (Fin 0) K)) :=
      { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
    simp [Fintype.card_unique]
  | succ n ih =>
    rw [Fintype.card_congr (hermitianReindexEquiv (K := K) (finSuccEquiv' (0 : Fin (n + 1)))),
      Fintype.card_congr (hermitianBorderEquiv (K := K) (i := Fin n))]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      card_selfAdjoint_scalar hstar, hK, ih]
    rw [← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    ring

theorem card_hermitian
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    Fintype.card (selfAdjoint (Matrix i i K)) =
      Fintype.card F ^ (Fintype.card i ^ 2) := by
  exact (Fintype.card_congr (hermitianReindexEquiv (K := K)
    (Fintype.equivFin i))).trans (card_hermitian_fin hcard hstar _)

/-- A Gram sample on the hyperplane obtained by deleting the final coordinate
after an invertible ambient change of basis. -/
def hyperplaneGram
    {i j h : Type*} [Fintype j] [Fintype h] [StarRing K]
    (e : (i × j) ≃ (h ⊕ Unit))
    (P : Matrix (h ⊕ Unit) (h ⊕ Unit) K) (x : h → K) :
    selfAdjoint (Matrix i i K) :=
  flatGram (fun ab => (P *ᵥ Sum.elim x (fun _ => 0)) (e ab))

/-- Reshaping coordinates is a linear equivalence, with no choice of basis
hidden in the map. -/
def matrixReshapeLinearEquiv {i j a : Type*} (e : (i × j) ≃ a) :
    (a → K) ≃ₗ[K] Matrix i j K where
  toFun x := fun b c => x (e (b, c))
  invFun N := fun b => N (e.symm b).1 (e.symm b).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext b; simp
  right_inv N := by ext b c; simp

/-- An invertible matrix gives the explicit ambient coordinate equivalence. -/
noncomputable def matrixMulVecLinearEquiv
    {a : Type*} [Fintype a] [DecidableEq a] (P : Matrix a a K) (hP : P.det ≠ 0) :
    (a → K) ≃ₗ[K] (a → K) :=
  { P.mulVecLin with
    invFun := fun x => P⁻¹ *ᵥ x
    left_inv := fun x => by
      change P⁻¹ *ᵥ (P *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mulVec]
    right_inv := fun x => by
      change P *ᵥ (P⁻¹ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mulVec] }

noncomputable def matrixBasisLinearEquiv
    {i j h : Type*} [Fintype h] [DecidableEq h] (e : (i × j) ≃ (h ⊕ Unit))
    (P : Matrix (h ⊕ Unit) (h ⊕ Unit) K) (hP : P.det ≠ 0) :
    ((h ⊕ Unit) → K) ≃ₗ[K] Matrix i j K :=
  (matrixMulVecLinearEquiv (K := K) P hP).trans (matrixReshapeLinearEquiv (K := K) e)

/-- The last inverse-basis coordinate is a nonzero linear functional. -/
noncomputable def matrixHyperplaneFunctional
    {i j h : Type*} [Fintype h] [DecidableEq h] (e : (i × j) ≃ (h ⊕ Unit))
    (P : Matrix (h ⊕ Unit) (h ⊕ Unit) K) (hP : P.det ≠ 0) :
    Matrix i j K →ₗ[K] K :=
  (LinearMap.proj (Sum.inr ()) : ((h ⊕ Unit) → K) →ₗ[K] K).comp
    (matrixBasisLinearEquiv e P hP).symm.toLinearMap

/-- The sampler coordinates biject with the entire kernel of their explicit
nonzero matrix functional. -/
noncomputable def hyperplaneMatrixEquiv
    {i j h : Type*} [Fintype h] [DecidableEq h] (e : (i × j) ≃ (h ⊕ Unit))
    (P : Matrix (h ⊕ Unit) (h ⊕ Unit) K) (hP : P.det ≠ 0) :
    (h → K) ≃ {N : Matrix i j K // matrixHyperplaneFunctional e P hP N = 0} where
  toFun x := ⟨matrixBasisLinearEquiv e P hP (Sum.elim x (fun _ => 0)), by
    simp [matrixHyperplaneFunctional]⟩
  invFun N := fun a => (matrixBasisLinearEquiv e P hP).symm N.val (Sum.inl a)
  left_inv x := by
    funext a
    simp
  right_inv N := by
    apply Subtype.ext
    apply (matrixBasisLinearEquiv e P hP).symm.injective
    simp only [LinearEquiv.symm_apply_apply]
    funext a
    cases a with
    | inl a => rfl
    | inr a =>
      cases a
      exact N.property.symm

theorem hyperplaneMatrixEquiv_gram
    {i j h : Type*} [Fintype j] [Fintype h] [DecidableEq h] [StarRing K]
    (e : (i × j) ≃ (h ⊕ Unit))
    (P : Matrix (h ⊕ Unit) (h ⊕ Unit) K) (hP : P.det ≠ 0) (x : h → K) :
    gramHermitian (hyperplaneMatrixEquiv e P hP x).val = hyperplaneGram e P x := rfl

noncomputable def canonicalUniv (V : Type*) [Finite V] : Finset V :=
  @Finset.univ V (Fintype.ofFinite V)

/-- Finite sums can use a canonical enumeration independently of inherited
decidable-equality instances. -/
theorem univ_eq_canonical {V : Type*} [Fintype V] :
    (Finset.univ : Finset V) = canonicalUniv V := by
  change (Finset.univ : Finset V) = @Finset.univ V (Fintype.ofFinite V)
  ext x
  simp only [Finset.mem_univ]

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

/-- A quadratic finite-field involution has a nonzero trace value in every
characteristic. -/
theorem finite_field_trace_nonzero
    {F : Type*} [Field F] [Fintype F] [Finite K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    ∃ a : K, a + star a ≠ 0 := by
  by_contra h
  push Not at h
  apply one_ne_zero (α := K)
  apply (traceForm_nondegenerate F K).1 1
  intro y
  apply (algebraMap F K).injective
  rw [Algebra.traceForm_apply, one_mul, quadratic_trace hcard hstar, map_zero]
  exact h y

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
    (finite_field_trace_nonzero hcard hstar) (Module.finrank K V) rfl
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

/-- Congruence by an invertible matrix permutes the Hermitian matrices. -/
noncomputable def hermitianCongruenceEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] [StarRing K]
    (P : Matrix ι ι K) (hP : P.det ≠ 0) :
    selfAdjoint (Matrix ι ι K) ≃ selfAdjoint (Matrix ι ι K) where
  toFun A := ⟨Pᴴ * A.val * P, Matrix.isHermitian_conjTranspose_mul_mul P A.property⟩
  invFun A := ⟨(P⁻¹)ᴴ * A.val * P⁻¹,
    Matrix.isHermitian_conjTranspose_mul_mul P⁻¹ A.property⟩
  left_inv A := by
    apply Subtype.ext
    change (P⁻¹)ᴴ * (Pᴴ * A.val * P) * P⁻¹ = A.val
    calc
      _ = (P * P⁻¹)ᴴ * A.val * (P * P⁻¹) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = A.val := by
        rw [Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)]
        simp
  right_inv A := by
    apply Subtype.ext
    change Pᴴ * ((P⁻¹)ᴴ * A.val * P⁻¹) * P = A.val
    calc
      _ = (P⁻¹ * P)ᴴ * A.val * (P⁻¹ * P) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = A.val := by
        rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)]
        simp

/-- Replacing one identity column by v has determinant equal to the pivot. -/
theorem det_identity_updateCol
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → K) (k : ι) :
    ((1 : Matrix ι ι K).updateCol k v).det = v k := by
  simpa [smul_eq_mul, Matrix.one_apply, mul_ite] using Matrix.det_updateCol_sum (1 : Matrix ι ι K) k v

/-- Annihilating a nonzero vector is equivalent, by congruence, to having
one zero column. -/
noncomputable def hermitianKernelColumnEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] [StarRing K]
    (v : ι → K) (k : ι) (hk : v k ≠ 0) :
    {A : selfAdjoint (Matrix ι ι K) // A.val *ᵥ v = 0} ≃
      {A : selfAdjoint (Matrix ι ι K) // ∀ j, A.val j k = 0} := by
  let P := (1 : Matrix ι ι K).updateCol k v
  have hP : P.det ≠ 0 := by simpa only [P, det_identity_updateCol] using hk
  have hi : Function.Injective (Matrix.mulVec Pᴴ) :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_conjTranspose, star_ne_zero] using hP)))
  refine (hermitianCongruenceEquiv P hP).subtypeEquiv ?_
  intro A
  have hpv : P *ᵥ Pi.single k 1 = v := by
    ext j
    simp [P, Matrix.mulVec_single]
  have he : (Pᴴ * A.val * P) *ᵥ Pi.single k 1 = Pᴴ *ᵥ (A.val *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, hpv, ← Matrix.mulVec_mulVec]
  have hz : (Pᴴ * A.val * P) *ᵥ Pi.single k 1 = 0 ↔ A.val *ᵥ v = 0 := by
    rw [he]
    constructor
    · intro h
      apply hi
      simpa only [Matrix.mulVec_zero] using h
    · intro h
      rw [h, Matrix.mulVec_zero]
  change A.val *ᵥ v = 0 ↔ ∀ j, (Pᴴ * A.val * P) j k = 0
  rw [← hz]
  simp [Matrix.mulVec_single, funext_iff]

/-- A zero distinguished row and column leave an arbitrary smaller
Hermitian matrix. -/
def hermitianZeroColumnEquiv {ι : Type*} [StarRing K] :
    selfAdjoint (Matrix ι ι K) ≃
      {A : selfAdjoint (Matrix (Option ι) (Option ι) K) // ∀ j, A.val j none = 0} where
  toFun A := ⟨hermitianBorder 0 0 A, by intro j; cases j <;> simp [hermitianBorder]⟩
  invFun A := (hermitianBorderEquiv A.val).2.2
  left_inv A := rfl
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    ext j k
    cases j with
    | none =>
      cases k with
      | none =>
        change 0 = A.val.val none none
        exact (A.property none).symm
      | some k =>
        change 0 = A.val.val none (some k)
        have h := (show A.val.val.IsHermitian from A.val.property).apply none (some k)
        simpa only [A.property (some k), star_zero] using h
    | some j =>
      cases k with
      | none =>
        change star (0 : K) = A.val.val (some j) none
        rw [star_zero]
        exact (A.property (some j)).symm
      | some k => rfl

/-- Moving the distinguished coordinate permutes zero-column fibers. -/
noncomputable def hermitianZeroColumnSwapEquiv
    {ι : Type*} [DecidableEq ι] [StarRing K] (k l : ι) :
    {A : selfAdjoint (Matrix ι ι K) // ∀ j, A.val j k = 0} ≃
      {A : selfAdjoint (Matrix ι ι K) // ∀ j, A.val j l = 0} := by
  let e := Equiv.swap k l
  refine (hermitianReindexEquiv (K := K) e).subtypeEquiv ?_
  intro A
  change (∀ j, A.val j k = 0) ↔ ∀ j, A.val (e.symm j) (e.symm l) = 0
  have hl : e.symm l = k := by simp [e]
  rw [hl]
  exact e.symm.surjective.forall

/-- Every nonzero vector has exactly q^((n-1)^2) Hermitian annihilators. -/
theorem card_hermitian_annihilator
    {F ι : Type*} [Field F] [Fintype F] [Fintype K] [Fintype ι]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (v : Option ι → K) (hv : v ≠ 0) :
    Nat.card {A : selfAdjoint (Matrix (Option ι) (Option ι) K) // A.val *ᵥ v = 0} =
      Nat.card F ^ (Fintype.card ι ^ 2) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  let e := (hermitianKernelColumnEquiv v k hk).trans
    ((hermitianZeroColumnSwapEquiv (K := K) k none).trans hermitianZeroColumnEquiv.symm)
  rw [Nat.card_congr e]
  simpa only [Nat.card_eq_fintype_card] using card_hermitian (i := ι) hcard hstar

/-- A singular matrix has at least one scalar line of nonzero kernel vectors. -/
theorem singular_nonzero_kernel_count
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (A : Matrix ι ι K) (hA : A.det = 0) :
    Fintype.card K - 1 ≤
      (Finset.univ.filter (fun v : {v : ι → K // v ≠ 0} => A *ᵥ v.val = 0)).card := by
  classical
  have hi : ¬ Function.Injective (Matrix.mulVec A) := by
    intro h
    have hu := Matrix.mulVec_injective_iff_isUnit.mp h
    have hd := (Matrix.isUnit_iff_isUnit_det A).mp hu
    exact (isUnit_iff_ne_zero.mp hd) hA
  obtain ⟨v, hv, hk⟩ : ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = 0 := by
    by_contra h
    push Not at h
    apply hi
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    exact h (x-y) hne (by rw [Matrix.mulVec_sub, hxy, sub_self])
  let f : Kˣ → {w : {w : ι → K // w ≠ 0} // A *ᵥ w.val = 0} :=
    fun c => ⟨⟨(c : K) • v, smul_ne_zero c.ne_zero hv⟩,
      by rw [Matrix.mulVec_smul, hk, smul_zero]⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Units.ext
    exact smul_left_injective K hv (congrArg (fun w => w.val.val) hab)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_units, Fintype.card_subtype] using hc

/-- Count Hermitian/nonzero-kernel incidences by their vector coordinate. -/
theorem hermitian_kernel_incidence_count
    {F ι : Type*} [Field F] [Fintype F] [Fintype K] [Fintype ι]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    (∑ A : selfAdjoint (Matrix (Option ι) (Option ι) K),
      (Finset.univ.filter (fun v : {v : Option ι → K // v ≠ 0} =>
        A.val *ᵥ v.val = 0)).card) =
      Fintype.card {v : Option ι → K // v ≠ 0} *
        Fintype.card F ^ (Fintype.card ι ^ 2) := by
  classical
  calc
    _ = ∑ v : {v : Option ι → K // v ≠ 0},
        (Finset.univ.filter (fun A : selfAdjoint (Matrix (Option ι) (Option ι) K) =>
          A.val *ᵥ v.val = 0)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      have hc (v : {v : Option ι → K // v ≠ 0}) :
          (Finset.univ.filter (fun A : selfAdjoint (Matrix (Option ι) (Option ι) K) =>
            A.val *ᵥ v.val = 0)).card = Fintype.card F ^ (Fintype.card ι ^ 2) := by
        have h := card_hermitian_annihilator hcard hstar v.val v.property
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
      simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A dimension-uniform bound on the number of singular Hermitian matrices. -/
theorem hermitian_singular_count_bound
    {F ι : Type*} [Field F] [Fintype F] [Fintype K] [Fintype ι]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    (Finset.univ.filter (fun A : selfAdjoint (Matrix (Option ι) (Option ι) K) =>
      A.val.det = 0)).card * (Fintype.card F ^ 2 - 1) ≤
        Fintype.card F ^ ((Fintype.card ι + 1) ^ 2) * Fintype.card F := by
  classical
  let H := selfAdjoint (Matrix (Option ι) (Option ι) K)
  let S := Finset.univ.filter (fun A : H => A.val.det = 0)
  let c := fun A : H => (Finset.univ.filter
    (fun v : {v : Option ι → K // v ≠ 0} => A.val *ᵥ v.val = 0)).card
  have hk : Fintype.card K = Fintype.card F ^ 2 := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hl : S.card * (Fintype.card K - 1) ≤ ∑ A : H, c A := by
    calc
      _ = ∑ _A ∈ S, (Fintype.card K - 1) := by simp
      _ ≤ ∑ A ∈ S, c A := Finset.sum_le_sum (by
        intro A hA
        exact singular_nonzero_kernel_count A.val (Finset.mem_filter.mp hA).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (by intros; exact Nat.zero_le _)
  have hc := hermitian_kernel_incidence_count (ι := ι) hcard hstar
  have hn : Fintype.card {v : Option ι → K // v ≠ 0} ≤
      Fintype.card (Option ι → K) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hu := hl.trans ((le_of_eq hc).trans
    (Nat.mul_le_mul_right (Fintype.card F ^ (Fintype.card ι ^ 2)) hn))
  rw [hk] at hu
  have he : Fintype.card (Option ι → K) * Fintype.card F ^ (Fintype.card ι ^ 2) =
      Fintype.card F ^ ((Fintype.card ι + 1) ^ 2) * Fintype.card F := by
    rw [Fintype.card_fun, Fintype.card_option, hk, ← pow_mul, ← pow_add,
      ← pow_succ]
    congr 1
    ring
  exact hu.trans_eq he

/-- At least one third of Hermitian matrices are nonsingular, in every
positive dimension and every characteristic. -/
theorem hermitian_nonsingular_fraction_lower_bound
    {F ι : Type*} [Field F] [Fintype F] [Fintype K] [Fintype ι]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) :
    (1 / 3 : ℝ) ≤
      ((Finset.univ.filter (fun A : selfAdjoint (Matrix (Option ι) (Option ι) K) =>
        A.val.det ≠ 0)).card : ℝ) /
          Fintype.card (selfAdjoint (Matrix (Option ι) (Option ι) K)) := by
  classical
  let H := selfAdjoint (Matrix (Option ι) (Option ι) K)
  let S := (Finset.univ.filter (fun A : H => A.val.det = 0)).card
  let G := (Finset.univ.filter (fun A : H => A.val.det ≠ 0)).card
  let q := Fintype.card F
  let N := Fintype.card H
  have hN : N = q ^ ((Fintype.card ι + 1) ^ 2) := by
    simpa only [N, H, q, ← Nat.card_eq_fintype_card, Finite.card_option] using
      card_hermitian (i := Option ι) hcard hstar
  have hc : S * (q ^ 2 - 1) ≤ N * q := by
    rw [hN]
    exact hermitian_singular_count_bound (ι := ι) hcard hstar
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hd : q ^ 2 - 1 + 1 = q ^ 2 := Nat.sub_add_cancel hq2
  have hfactor : 3 * q ≤ 2 * (q ^ 2 - 1) := by nlinarith
  have hmul := Nat.mul_le_mul_left S hfactor
  have htwice := Nat.mul_le_mul_left 2 hc
  have hsing : 3 * S ≤ 2 * N := by
    nlinarith
  have hpartition : S + G = N := by
    exact Finset.card_filter_add_card_filter_not (fun A : H => A.val.det = 0)
  have hgood : N ≤ 3 * G := by omega
  have hpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  change (1 / 3 : ℝ) ≤ (G : ℝ) / N
  apply (le_div_iff₀ hpos).mpr
  have hr : (N : ℝ) ≤ 3 * (G : ℝ) := by exact_mod_cast hgood
  linarith

/-! ## Phase recovery, exact conditional ensembles, and simple eigenlines

The second-moment, rectangular-Gram, and phase-cancellation cores are adapted
from the checked unitary synthesis. The results below additionally derive
right inverses from source rank, construct the common hyperplane sampler,
and connect shifted Gram determinants to algebraic eigenvalue multiplicity.
-/
open Finset Matrix

section Moments
variable {I : Type*} [Fintype I]

end Moments

section Gram
variable [StarRing K]
variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

omit [DecidableEq j] in
/-- Equality of coordinate Grams gives an explicit unitary left factor.
    Both right inverses are computable by pivot columns on the full-row-rank class. -/
theorem gram_recovery
    (X Y : Matrix i j K) (E F : Matrix j i K)
    (hE : X*E=1) (hF : Y*F=1) (hg : Xᴴ*X=Yᴴ*Y) :
    (Y*E)ᴴ*(Y*E)=1 ∧ (Y*E)*X=Y := by
  have hFy : Fᴴ*Yᴴ=1 := by
    rw [← Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_one]
  have hy : Y=Fᴴ*(Xᴴ*X) := by
    rw [hg, ← Matrix.mul_assoc, hFy, Matrix.one_mul]
  constructor
  · calc
      (Y*E)ᴴ*(Y*E) = Eᴴ*(Yᴴ*Y)*E := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Eᴴ*(Xᴴ*X)*E := by rw [hg]
      _ = (X*E)ᴴ*(X*E) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE]; simp
  · calc
      (Y*E)*X = ((Fᴴ*(Xᴴ*X))*E)*X := by rw [← hy]
      _ = Fᴴ*Xᴴ*(X*E)*X := by simp only [Matrix.mul_assoc]
      _ = Fᴴ*(Xᴴ*X) := by rw [hE, Matrix.mul_one, Matrix.mul_assoc]
      _ = Y := hy.symm

end Gram

section Phase

variable {i : Type*} [Fintype i] [DecidableEq i]

end Phase

open scoped Classical

/-- Full row rank supplies a right inverse for an arbitrary rectangular matrix. -/
theorem matrix_rightInverse_exists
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

/-- Equality of rectangular Grams and a source right inverse already force
the target to admit the explicit unitary transporter; no target-rank promise
or target right inverse is required. -/
theorem gram_recovery_from_source
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [StarRing K]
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
  exact gram_recovery X Y E (E * (Y * E)ᴴ) hE hF hg

/-- On full-row-rank inputs, the rectangular Gram is a complete invariant
for the unitary left action, without supplied right inverses. -/
theorem full_rank_gram_eq_iff_unitary_left
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j] [StarRing K]
    (X Y : Matrix i j K) (hX : X.rank = Fintype.card i) :
    Xᴴ * X = Yᴴ * Y ↔ ∃ Q : Matrix i i K, IsUnitary Q ∧ Q * X = Y := by
  obtain ⟨E, hE⟩ := matrix_rightInverse_exists X hX
  constructor
  · intro hg
    exact ⟨Y * E, gram_recovery_from_source X Y E hE hg⟩
  · rintro ⟨Q, hQ, rfl⟩
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ Q, hQ, Matrix.one_mul]

open Finset Matrix

section Covariance
variable {i j : Type*} [StarRing K]
variable [Fintype i] [Fintype j] [DecidableEq j]

end Covariance

section SpectralRecovery
variable {i j : Type*} [StarRing K]
variable [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

/-- Powers of a unitarily conjugated matrix require no spectral choices. -/
theorem unitary_conjugate_pow (V S : Matrix j j K) (hV : IsUnitary V) (t : ℕ) :
    (V * S * Vᴴ)^t = V * S^t * Vᴴ := by
  induction t with
  | zero => simpa using (unitary_mul_conjTranspose hV).symm
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (V * S^t * Vᴴ) * (V * S * Vᴴ) = V * S^t * (Vᴴ * V) * S * Vᴴ := by
        simp only [Matrix.mul_assoc]
      _ = V * (S^t * S) * Vᴴ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]

end SpectralRecovery

section UnitaryTensorRecovery
variable [StarRing K] {n : ℕ}

end UnitaryTensorRecovery
section HermitianFamilies
variable [StarRing K]
variable {i t : Type*} [Fintype i] [DecidableEq i]

end HermitianFamilies
section MatrixAlgebraInner
variable {n R : Type*} [Fintype n]
/- Portions adapted from a proof copyright (c) 2026 Monica Omar.
Released under Apache 2.0 license. Author: Monica Omar. -/
private def matT [Semiring R] (f : (Matrix n n R) →ₗ[R] Matrix n n R)
    (y z : n → R) : (n → R) →ₗ[R] n → R where
  toFun x := (f (vecMulVec x y)).mulVec z
  map_add' w p := by
    simp_rw [vecMulVec_eq (Fin 1), replicateCol_add w p,
      Matrix.add_mul, map_add, add_mulVec]
  map_smul' w r := by
    simp_rw [vecMulVec_eq (Fin 1), RingHom.id_apply,
      replicateCol_smul, smul_mul, LinearMap.map_smul, Matrix.smul_mulVec]

private theorem matT_apply [Semiring R] (f : (Matrix n n R) →ₗ[R] Matrix n n R)
    (y z r : n → R) :
    matT f y z r = (f (vecMulVec r y)).mulVec z :=
  rfl

end MatrixAlgebraInner

section ProductRecords
variable {i j t u : Type*}
variable [Fintype i] [Fintype j] [Fintype t] [Fintype u]

variable [StarRing K]

end ProductRecords

section ColumnRecords
variable {i j : Type*} [StarRing K] [Fintype i] [Fintype j]

/-- Transposed column Gram, whose coordinates transform by ordinary
Kronecker conjugacy in the two unflattened tensor modes. -/
def columnGramRecord (A : Matrix i j K) : Matrix j j K := (Aᴴ * A).transpose

theorem columnGramRecord_right (A : Matrix i j K) (W : Matrix j j K) :
    columnGramRecord (A * W.transpose) = W * columnGramRecord A * Wᴴ := by
  simp only [columnGramRecord, Matrix.conjTranspose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.mul_assoc]

end ColumnRecords

/-- Concrete finite record conditions; every field is an explicit algebraic
identity or a full-generation condition on the supplied Hermitian family. -/
structure HermitianBasisRecordMatch
    {K i t u : Type*} [Field K] [StarRing K] [Fintype i] [DecidableEq i]
    (b c : Module.Basis t K (Matrix i i K)) (S T : u → Matrix i i K) : Prop where
  identity : b.repr 1 = c.repr 1
  multiplication : ∀ v w, b.repr (b v * b w) = c.repr (c v * c w)
  sourceHermitian : ∀ a, (S a)ᴴ = S a
  targetHermitian : ∀ a, (T a)ᴴ = T a
  generates : Algebra.adjoin K (Set.range S) = ⊤
  marked : ∀ a, b.repr (S a) = c.repr (T a)

section PartialTraces
variable {i j : Type*} [Fintype i] [Fintype j]

def partialTraceRight : Matrix (i × j) (i × j) K →ₗ[K] Matrix j j K where
  toFun X a b := ∑ c, X (c,a) (c,b)
  map_add' X Y := by
    ext a b
    change (∑ c, (X (c,a) (c,b) + Y (c,a) (c,b))) =
      (∑ c, X (c,a) (c,b)) + ∑ c, Y (c,a) (c,b)
    rw [Finset.sum_add_distrib]
  map_smul' k X := by
    ext a b
    change (∑ c, k * X (c,a) (c,b)) = k * ∑ c, X (c,a) (c,b)
    rw [Finset.mul_sum]

omit [Fintype j] in
theorem partialTraceRight_kronecker (M : Matrix i i K) (N : Matrix j j K) :
    partialTraceRight (Matrix.kronecker M N) = Matrix.trace M • N := by
  ext a b
  change (∑ c, M c c * N a b) = (∑ c, M c c) * N a b
  rw [Finset.sum_mul]

variable [StarRing K]

omit [Fintype j] in
theorem partialTraceRight_conjTranspose (X : Matrix (i × j) (i × j) K) :
    partialTraceRight Xᴴ = (partialTraceRight X)ᴴ := by
  ext a b
  change (∑ c, star (X (c,b) (c,a))) = star (∑ c, X (c,b) (c,a))
  rw [star_sum]

variable [DecidableEq i] [DecidableEq j]

theorem trace_unitary_conjugate (N Q : Matrix j j K) (hQ : IsUnitary Q) :
    Matrix.trace (Q * N * Qᴴ) = Matrix.trace N := by
  rw [Matrix.trace_mul_cycle, hQ, Matrix.one_mul]

theorem partialTraceRight_covariant (X : Matrix (i × j) (i × j) K)
    (P : Matrix i i K) (Q : Matrix j j K) (hP : IsUnitary P) :
    partialTraceRight (Matrix.kronecker P Q * X * (Matrix.kronecker P Q)ᴴ) =
      Q * partialTraceRight X * Qᴴ := by
  obtain ⟨Z, rfl⟩ := (kroneckerLinearEquiv i i j j K).surjective X
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul M N =>
    simp only [kroneckerLinearEquiv_tmul]
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    change partialTraceRight (Matrix.kronecker (P * M * Pᴴ) (Q * N * Qᴴ)) =
      Q * partialTraceRight (Matrix.kronecker M N) * Qᴴ
    rw [partialTraceRight_kronecker, partialTraceRight_kronecker, trace_unitary_conjugate M P hP]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  | add x y hx hy =>
    simpa only [map_add, Matrix.mul_add, Matrix.add_mul] using congrArg₂ (· + ·) hx hy
end PartialTraces

section ActualCovariants
variable [StarRing K] {n : ℕ}

end ActualCovariants
section GoodClass
variable {i : Type*} [StarRing K] [Fintype i] [DecidableEq i]

/-- Unitary conjugation as an actual algebra equivalence. -/
def unitaryConjugation (P : Matrix i i K) (hP : IsUnitary P) :
    Matrix i i K ≃ₐ[K] Matrix i i K where
  toFun X := P * X * Pᴴ
  invFun X := Pᴴ * X * P
  left_inv X := by
    change Pᴴ * (P * X * Pᴴ) * P = X
    calc
      _ = (Pᴴ * P) * X * (Pᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hP]; simp
  right_inv X := by
    change P * (Pᴴ * X * P) * Pᴴ = X
    calc
      _ = (P * Pᴴ) * X * (P * Pᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [unitary_mul_conjTranspose hP]; simp
  map_mul' X Y := by
    change P * (X * Y) * Pᴴ = (P * X * Pᴴ) * (P * Y * Pᴴ)
    calc
      _ = P * X * (Pᴴ * P) * Y * Pᴴ := by rw [hP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' a := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, unitary_mul_conjTranspose hP]

theorem generating_family_unitary_conjugate {t : Type*}
    (S : t → Matrix i i K) (P : Matrix i i K) (hP : IsUnitary P)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤) :
    Algebra.adjoin K (Set.range (fun a => P * S a * Pᴴ)) = ⊤ := by
  let f := unitaryConjugation P hP
  have he : Set.range (fun a => P * S a * Pᴴ) = f '' Set.range S := by
    ext X
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨S a, ⟨a,rfl⟩,rfl⟩
    · rintro ⟨Y, ⟨a,rfl⟩, rfl⟩
      exact ⟨a,rfl⟩
  rw [he]
  change Algebra.adjoin K (f.toAlgHom '' Set.range S) = ⊤
  rw [Algebra.adjoin_image, hgen, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr f.surjective
end GoodClass

section ActualGoodClass
variable [StarRing K] {n : ℕ}

end ActualGoodClass
/-- The finite algebra and tensor-coordinate data compared by the classifier. -/
@[ext]
structure TensorBasisRecordData (K : Type*) [Field K] (n : ℕ) (t u : Type*) where
  leftIdentity : t →₀ K
  leftMultiplication : t → t → t →₀ K
  leftMarked : Fin n → t →₀ K
  rightIdentity : u →₀ K
  rightMultiplication : u → u → u →₀ K
  rightMarked : Fin n → u →₀ K
  columnCoordinates : (t × u) →₀ K

section RecordInvariance
variable {i j t u : Type*} [StarRing K]
variable [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

end RecordInvariance

section Words
variable {i t : Type*} [Fintype i] [DecidableEq i]

def matrixWord (S : t → Matrix i i K) : List t → Matrix i i K
  | [] => 1
  | a :: w => S a * matrixWord S w

end Words

/-- Powers of the column Gram equal the weighted slice-contraction expression,
so the partial-trace covariants use the original marginal Gram powers. -/
theorem columnGramRecord_power
    {K i j : Type*} [Field K] [StarRing K] [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (A : Matrix i j K) (t : ℕ) :
    (columnGramRecord A)^(t+1) = (Aᴴ * (A * Aᴴ)^t * A).transpose := by
  have h : (Aᴴ * A)^(t+1) = Aᴴ * (A * Aᴴ)^t * A := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ (Aᴴ * A), ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [columnGramRecord, ← Matrix.transpose_pow, h]
section CentralStabilizers
variable [StarRing K] {n : ℕ}

end CentralStabilizers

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

section GreedyWords
variable {i t : Type*} [Fintype i] [DecidableEq i]

def selectedWordSpan (S : t → Matrix i i K) (ws : List (List t)) :
    Submodule K (Matrix i i K) :=
  Submodule.span K (matrixWord S '' {w | w ∈ ws})

/-- Retain a candidate precisely when it enlarges the current span. -/
noncomputable def selectWords (S : t → Matrix i i K)
    (chosen : List (List t)) : List (List t) → List (List t) := by
  classical
  exact fun candidates => candidates.foldl (fun ws w =>
    if matrixWord S w ∈ selectedWordSpan S ws then ws else w :: ws) chosen

end GreedyWords
open scoped Classical
section SelectionSpan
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

/-- Greedy pruning loses no span: the retained words span exactly the initial
words together with every candidate that was considered. -/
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

/-- The explicit matrix-algebra closure search has a quadratic round bound. -/
theorem matrixWordSpace_full (S : t → Matrix i i K)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤) :
    algebraWordSpace (K := K) S ((Fintype.card i)^2 + 1) = ⊤ := by
  simpa only [Module.finrank_matrix, Module.finrank_self, mul_one, pow_two] using
    algebraWordSpace_full S hgen
end SelectionSpan
section SelectedBases
variable {i t : Type*} [Fintype i] [DecidableEq i]

end SelectedBases
section SearchRounds
variable {i : Type*} [Fintype i] [DecidableEq i] {m : ℕ}

/-- Only multiply retained words by the finitely many generators. -/
def generatorWordCandidates (ws : List (List (Fin m))) : List (List (Fin m)) :=
  ws.flatMap (fun w => List.ofFn (fun a : Fin m => a :: w))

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

/-- Bounded-round canonical greedy word search. -/
noncomputable def wordBasisSearch (S : Fin m → Matrix i i K) : ℕ → List (List (Fin m))
  | 0 => selectWords S [] [[]]
  | k+1 => selectWords S (wordBasisSearch S k) (generatorWordCandidates (wordBasisSearch S k))

theorem wordBasisSearch_span (S : Fin m → Matrix i i K) (k : ℕ) :
    selectedWordSpan S (wordBasisSearch S k) = algebraWordSpace (K := K) S k := by
  induction k with
  | zero =>
    rw [wordBasisSearch, selectWords_span]
    simp [selectedWordSpan, matrixWord, algebraWordSpace]
  | succ k ih =>
    rw [wordBasisSearch, selectWords_span, generatorWordCandidates_span, ih, algebraWordSpace]

/-- The explicit retained-word search spans the full matrix algebra after
at most card(i)^2+1 rounds for every generating input. -/
theorem wordBasisSearch_full (S : Fin m → Matrix i i K)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤) :
    selectedWordSpan S (wordBasisSearch S ((Fintype.card i)^2+1)) = ⊤ := by
  rw [wordBasisSearch_span, matrixWordSpace_full S hgen]

end SearchRounds
section SearchSize
variable {i t : Type*} [Fintype i] [DecidableEq i]

end SearchSize

section WordLengths
variable {i t : Type*} [Fintype i] [DecidableEq i]

end WordLengths

section HigherCodimension
variable {i j : Type*} [Fintype i] [Fintype j]

end HigherCodimension

def codimensionGram
    {i j h d : Type*} [Fintype j] [Fintype h] [Fintype d] [StarRing K]
    (e : (i × j) ≃ (h ⊕ d))
    (P : Matrix (h ⊕ d) (h ⊕ d) K) (x : h → K) :
    selfAdjoint (Matrix i i K) :=
  flatGram (fun ab => (P *ᵥ Sum.elim x (fun _ => 0)) (e ab))

section ConstraintSampler
variable {i j h d : Type*} [Fintype h] [Fintype d] [DecidableEq h] [DecidableEq d]

noncomputable def matrixCodimensionBasisEquiv (e : (i × j) ≃ (h ⊕ d))
    (P : Matrix (h ⊕ d) (h ⊕ d) K) (hP : P.det ≠ 0) :
    ((h ⊕ d) → K) ≃ₗ[K] Matrix i j K :=
  (matrixMulVecLinearEquiv (K := K) P hP).trans (matrixReshapeLinearEquiv (K := K) e)

/-- All deleted inverse-basis coordinates, retained as independent constraints. -/
noncomputable def matrixCodimensionConstraint (e : (i × j) ≃ (h ⊕ d))
    (P : Matrix (h ⊕ d) (h ⊕ d) K) (hP : P.det ≠ 0) :
    Matrix i j K →ₗ[K] (d → K) :=
  (LinearMap.pi (fun a : d => LinearMap.proj (Sum.inr a))).comp
    (matrixCodimensionBasisEquiv e P hP).symm.toLinearMap

/-- The entire kernel is sampled bijectively; no nondegeneracy is required. -/
noncomputable def codimensionMatrixEquiv (e : (i × j) ≃ (h ⊕ d))
    (P : Matrix (h ⊕ d) (h ⊕ d) K) (hP : P.det ≠ 0) :
    (h → K) ≃ {N : Matrix i j K // matrixCodimensionConstraint e P hP N = 0} where
  toFun x := ⟨matrixCodimensionBasisEquiv e P hP (Sum.elim x (fun _ => 0)), by
    ext a
    simp [matrixCodimensionConstraint]⟩
  invFun N := fun a => (matrixCodimensionBasisEquiv e P hP).symm N.val (Sum.inl a)
  left_inv x := by
    funext a
    simp
  right_inv N := by
    apply Subtype.ext
    apply (matrixCodimensionBasisEquiv e P hP).symm.injective
    simp only [LinearEquiv.symm_apply_apply]
    funext a
    cases a with
    | inl a => rfl
    | inr a => exact (congrFun N.property a).symm

theorem codimensionMatrixEquiv_gram [Fintype j] [StarRing K]
    (e : (i × j) ≃ (h ⊕ d))
    (P : Matrix (h ⊕ d) (h ⊕ d) K) (hP : P.det ≠ 0) (x : h → K) :
    gramHermitian (codimensionMatrixEquiv e P hP x).val = codimensionGram e P x := rfl
end ConstraintSampler

set_option backward.isDefEq.respectTransparency false in
theorem full_row_rank_iff_independent {d n : ℕ} (M : Matrix (Fin d) (Fin n) K) :
    M.rank = d ↔ LinearIndependent K M := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_fin, Set.finrank]
  change M.rank = d ↔ d = Module.finrank K (Submodule.span K (Set.range M.row))
  rw [← Matrix.rank_eq_finrank_span_row]
  exact eq_comm

/-- Exact rectangular full-row-rank count, with no asymptotic approximation. -/
theorem full_row_rank_card [Fintype K] {d n : ℕ} (hd : d ≤ n) :
    Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} =
      ∏ a : Fin d, (Fintype.card K ^ n - Fintype.card K ^ a.val) := by
  let e : {M : Matrix (Fin d) (Fin n) K // M.rank = d} ≃
      {M : Fin d → Fin n → K // LinearIndependent K M} :=
    Equiv.subtypeEquivRight (fun M => full_row_rank_iff_independent M)
  rw [Nat.card_congr e]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    (card_linearIndependent (K := K) (V := Fin n → K)
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hd))

omit [Field K] in
theorem rectangular_matrix_card [Fintype K] (d n : ℕ) :
    Nat.card (Matrix (Fin d) (Fin n) K) = Fintype.card K ^ (d * n) := by
  simp [Matrix, Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm]

/-- Exact full-rank probability as a product of elementary success factors. -/
theorem full_row_rank_probability [Fintype K] {d n : ℕ} (hd : d ≤ n) :
    (Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} : ℝ) /
      Nat.card (Matrix (Fin d) (Fin n) K) =
      ∏ a : Fin d, (1 - (Fintype.card K : ℝ)^a.val / (Fintype.card K : ℝ)^n) := by
  rw [full_row_rank_card hd, rectangular_matrix_card]
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn (a : Fin d) : Fintype.card K ^ a.val ≤ Fintype.card K ^ n := by
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt a.isLt |>.trans hd)
  rw [Nat.cast_prod, Nat.cast_pow]
  have he : (Fintype.card K : ℝ)^(d*n) = ∏ _a : Fin d, (Fintype.card K : ℝ)^n := by
    simp [← pow_mul, Nat.mul_comm]
  rw [he, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [Nat.cast_sub (hn a), Nat.cast_pow, Nat.cast_pow]
  field_simp

/-- A finite product of success factors is bounded below by one minus the sum of failures. -/
theorem finite_success_product_lower {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    1 - ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 - f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self _ _)
    have h1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self _ _)
    have hs0 : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf0 b (Finset.mem_insert_of_mem hb)
    have hs1 : ∀ b ∈ s, f b ≤ 1 := fun b hb => hf1 b (Finset.mem_insert_of_mem hb)
    have hs : 0 ≤ ∑ b ∈ s, f b := Finset.sum_nonneg hs0
    have hh := mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr h1)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg h0 hs]

/-- Explicit positive full-rank density for arbitrary rectangular dimensions. -/
theorem full_row_rank_probability_lower [Fintype K] {d n : ℕ} (hd : d ≤ n) :
    1 - ∑ a : Fin d, (Fintype.card K : ℝ)^a.val / (Fintype.card K : ℝ)^n ≤
      (Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} : ℝ) /
        Nat.card (Matrix (Fin d) (Fin n) K) := by
  rw [full_row_rank_probability hd]
  apply finite_success_product_lower
  · intro a _; positivity
  · intro a _
    apply (div_le_one (by positivity)).2
    apply pow_le_pow_right₀
    · exact_mod_cast (Fintype.one_lt_card (α := K)).le
    · exact (Nat.le_of_lt a.isLt).trans hd

/-- Geometric form of the rectangular full-rank density bound. -/
theorem full_row_rank_probability_geometric [Fintype K] {d n : ℕ} (hd : d ≤ n) :
    1 - ((Fintype.card K : ℝ)^d - 1) /
      (((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ)^n) ≤
      (Nat.card {M : Matrix (Fin d) (Fin n) K // M.rank = d} : ℝ) /
        Nat.card (Matrix (Fin d) (Fin n) K) := by
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have he : (∑ a : Fin d, (Fintype.card K : ℝ)^a.val / (Fintype.card K : ℝ)^n) =
      ((Fintype.card K : ℝ)^d - 1) /
        (((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ)^n) := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range, geom_sum_eq (ne_of_gt hq), div_div]
  simpa only [he] using (full_row_rank_probability_lower (K := K) hd)

/-- Full-rank Gram fibers inject into the unitary group. -/
theorem full_rank_card_le_hermitian_mul_unitary [Fintype K] [StarRing K] (n : ℕ) :
    Nat.card {M : Matrix (Fin n) (Fin n) K // M.rank = n} ≤
      Nat.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) *
        Nat.card {P : Matrix (Fin n) (Fin n) K // IsUnitary P} := by
  classical
  let R := {M : Matrix (Fin n) (Fin n) K // M.rank = n}
  let U := {P : Matrix (Fin n) (Fin n) K // IsUnitary P}
  let f : R → selfAdjoint (Matrix (Fin n) (Fin n) K) := fun M => gramHermitian M.valᴴ
  have hf (H : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
      Nat.card {M : R // f M = H} ≤ Nat.card U := by
    by_cases hn : Nonempty {M : R // f M = H}
    · let x := Classical.choice hn
      have hx : x.val.val.rank = Fintype.card (Fin n) := by
        simpa only [Fintype.card_fin] using x.val.property
      have hc (y : {M : R // f M = H}) : ∃ Q : U, Q.val * x.val.val = y.val.val := by
        have he := congrArg Subtype.val (x.property.trans y.property.symm)
        dsimp only [f, gramHermitian] at he
        simp only [Matrix.conjTranspose_conjTranspose] at he
        obtain ⟨Q, hQ, hxy⟩ := (full_rank_gram_eq_iff_unitary_left x.val.val y.val.val hx).mp he
        exact ⟨⟨Q, hQ⟩, hxy⟩
      choose g hg using hc
      apply Nat.card_le_card_of_injective g
      intro y z h
      apply Subtype.ext
      apply Subtype.ext
      exact (hg y).symm.trans ((congrArg (fun Q : U => Q.val * x.val.val) h).trans (hg z))
    · have : IsEmpty {M : R // f M = H} := not_nonempty_iff.mp hn
      simp
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at he
  simp only [Nat.card_eq_fintype_card] at hf ⊢
  rw [← he]
  calc
    _ ≤ ∑ _H : selfAdjoint (Matrix (Fin n) (Fin n) K), Fintype.card U :=
      Finset.sum_le_sum (fun H _ => hf H)
    _ = _ := by simp [U]

/-- The unitary group has uniformly positive density at its natural scale.
The proof uses Gram fibers and full-rank counts, not an exact group-order formula. -/
theorem unitary_card_lower_bound
    {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n : ℕ) :
    (2 / 3 : ℝ) * (Fintype.card F : ℝ)^(n^2) ≤
      Nat.card {P : Matrix (Fin n) (Fin n) K // IsUnitary P} := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hK : (Fintype.card K : ℝ) = (Fintype.card F : ℝ)^2 := by
    exact_mod_cast (show Fintype.card K = Fintype.card F ^ 2 by
      simpa only [Nat.card_eq_fintype_card] using hcard)
  have h4 : (4 : ℝ) ≤ Fintype.card K := by rw [hK]; nlinarith
  have hp : (0 : ℝ) < (Fintype.card K : ℝ)^n := by positivity
  have hd : (0 : ℝ) < ((Fintype.card K : ℝ)-1) * (Fintype.card K : ℝ)^n :=
    mul_pos (by linarith) hp
  have he : ((Fintype.card K : ℝ)^n - 1) /
      (((Fintype.card K : ℝ)-1) * (Fintype.card K : ℝ)^n) ≤ 1/3 := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (Fintype.card K : ℝ)-4 by linarith) hp.le]
  have hP : (2/3 : ℝ) ≤
      (Nat.card {M : Matrix (Fin n) (Fin n) K // M.rank = n} : ℝ) /
        Nat.card (Matrix (Fin n) (Fin n) K) := by
    linarith [full_row_rank_probability_geometric (K := K) (Nat.le_refl n)]
  have hpos : (0 : ℝ) < Nat.card (Matrix (Fin n) (Fin n) K) := by
    rw [rectangular_matrix_card]
    positivity
  have hN := (le_div_iff₀ hpos).mp hP
  have hF : (Nat.card {M : Matrix (Fin n) (Fin n) K // M.rank = n} : ℝ) ≤
      (Nat.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) : ℝ) *
        Nat.card {P : Matrix (Fin n) (Fin n) K // IsUnitary P} := by
    exact_mod_cast full_rank_card_le_hermitian_mul_unitary (K := K) n
  have hH : (Nat.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) : ℝ) =
      (Fintype.card F : ℝ)^(n^2) := by
    have hc : Nat.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) =
        Fintype.card F ^ (n^2) := by
      simpa only [← Nat.card_eq_fintype_card, Nat.card_fin] using
        (card_hermitian (i := Fin n) hcard hstar)
    exact_mod_cast hc
  have hT : (Nat.card (Matrix (Fin n) (Fin n) K) : ℝ) =
      ((Fintype.card F : ℝ)^(n^2))^2 := by
    rw [rectangular_matrix_card, Nat.cast_pow, hK]
    simp only [← pow_mul]
    congr 1
    ring
  rw [hH] at hF
  rw [hT] at hN
  have hpower : (0 : ℝ) < (Fintype.card F : ℝ)^(n^2) := by positivity
  nlinarith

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

/-- Over every finite field of size at least four, at least two thirds
of the square matrices have full rank. -/
theorem full_rank_square_card_lower [Fintype K] (k : ℕ) (hQ : 4 ≤ Fintype.card K) :
    (2/3 : ℝ) * (Fintype.card K : ℝ)^(k*k) ≤
      Nat.card {M : Matrix (Fin k) (Fin k) K // M.rank = k} := by
  have h4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hp : (0 : ℝ) < (Fintype.card K : ℝ)^k := by positivity
  have hd : (0 : ℝ) < ((Fintype.card K : ℝ)-1) * (Fintype.card K : ℝ)^k :=
    mul_pos (by linarith) hp
  have he : ((Fintype.card K : ℝ)^k - 1) /
      (((Fintype.card K : ℝ)-1) * (Fintype.card K : ℝ)^k) ≤ 1/3 := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (Fintype.card K : ℝ)-4 by linarith) hp.le]
  have hP : (2/3 : ℝ) ≤
      (Nat.card {M : Matrix (Fin k) (Fin k) K // M.rank = k} : ℝ) /
        Nat.card (Matrix (Fin k) (Fin k) K) := by
    linarith [full_row_rank_probability_geometric (K := K) (Nat.le_refl k)]
  rw [rectangular_matrix_card, Nat.cast_pow] at hP
  exact (le_div_iff₀ (by positivity)).mp hP

/-- The finite Grassmannian bound used in Hermitian rank stratification. -/
theorem finite_field_subspace_count_bound [Fintype K] (n k : ℕ)
    (hk : k ≤ n) (hQ : 4 ≤ Fintype.card K) :
    (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = k} : ℝ) ≤
      (3/2 : ℝ) * (Fintype.card K : ℝ)^(k*(n-k)) := by
  classical
  let S := {W : Submodule K (Fin n → K) // Module.finrank K W = k}
  let B := {M : Matrix (Fin k) (Fin k) K // M.rank = k}
  let R := {M : Matrix (Fin k) (Fin n) K // M.rank = k}
  have he : Nat.card S * Nat.card B = Nat.card R := by
    dsimp only [S, B, R]
    rw [full_row_rank_card (Nat.le_refl k), full_row_rank_card hk]
    exact subspace_card_mul_bases hk
  have hr : Nat.card R ≤ Fintype.card K^(k*n) := by
    rw [← rectangular_matrix_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hb := full_rank_square_card_lower (K := K) k hQ
  have her : (Nat.card S : ℝ) * Nat.card B = (Nat.card R : ℝ) := by exact_mod_cast he
  have hrr : (Nat.card R : ℝ) ≤ (Fintype.card K : ℝ)^(k*n) := by exact_mod_cast hr
  have hh : (Nat.card S : ℝ) * ((2/3 : ℝ) * (Fintype.card K : ℝ)^(k*k)) ≤
      (Fintype.card K : ℝ)^(k*n) := by
    calc
      _ ≤ (Nat.card S : ℝ) * Nat.card B := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := her
      _ ≤ _ := hrr
  have hepow : (Fintype.card K : ℝ)^(k*n) =
      (Fintype.card K : ℝ)^(k*(n-k)) * (Fintype.card K : ℝ)^(k*k) := by
    rw [← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  calc
    _ ≤ (Fintype.card K : ℝ)^(k*n) /
        ((2/3 : ℝ) * (Fintype.card K : ℝ)^(k*k)) :=
      (le_div_iff₀ (by positivity)).2 hh
    _ = _ := by
      have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
      rw [hepow]
      field_simp

/-- Coordinates on any subspace extend to a retraction from the ambient space. -/
theorem subspace_matrix_retraction {n r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : Module.finrank K W = r) :
    ∃ (X : Matrix (Fin n) (Fin r) K) (E : Matrix (Fin r) (Fin n) K),
      ∀ v ∈ W, X *ᵥ (E *ᵥ v) = v := by
  classical
  let b := Module.finBasisOfFinrankEq K W hW
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let x := W.subtype.comp b.equivFun.symm.toLinearMap
  let e := b.equivFun.toLinearMap.comp p
  refine ⟨x.toMatrix', e.toMatrix', ?_⟩
  intro v hv
  simp only [LinearMap.toMatrix'_mulVec]
  change ((b.equivFun.symm (b.equivFun (p v)) : W) : Fin n → K) = v
  rw [b.equivFun.symm_apply_apply]
  have hh := LinearMap.congr_fun hp (⟨v, hv⟩ : W)
  exact congrArg Subtype.val hh

/-- A Hermitian matrix with image in a fixed subspace is determined by its
restriction to coordinates on that subspace, even if the subspace is isotropic. -/
theorem hermitian_image_card_le [Fintype K] [StarRing K] {n r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : Module.finrank K W = r) :
    Nat.card {A : selfAdjoint (Matrix (Fin n) (Fin n) K) //
      LinearMap.range A.val.mulVecLin ≤ W} ≤
    Nat.card (selfAdjoint (Matrix (Fin r) (Fin r) K)) := by
  classical
  obtain ⟨X, E, hXE⟩ := subspace_matrix_retraction W hW
  let S := {A : selfAdjoint (Matrix (Fin n) (Fin n) K) //
    LinearMap.range A.val.mulVecLin ≤ W}
  have hleft (A : S) : X * E * A.val.val = A.val.val := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (X * E * A.val.val) *ᵥ v = A.val.val *ᵥ v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hXE _ (A.property ⟨v, rfl⟩)
  have hrec (A : S) : X * (E * A.val.val * Eᴴ) * Xᴴ = A.val.val := by
    have ha : A.val.valᴴ = A.val.val := A.val.property
    have hr := congrArg Matrix.conjTranspose (hleft A)
    simp only [Matrix.conjTranspose_mul, ha] at hr
    calc
      _ = (X * E * A.val.val) * Eᴴ * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = A.val.val * Eᴴ * Xᴴ := by rw [hleft A]
      _ = A.val.val := by simpa only [Matrix.mul_assoc] using hr
  let f : S → selfAdjoint (Matrix (Fin r) (Fin r) K) := fun A =>
    ⟨E * A.val.val * Eᴴ, by
      change (E * A.val.val * Eᴴ)ᴴ = E * A.val.val * Eᴴ
      have ha : A.val.valᴴ = A.val.val := A.val.property
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ha, Matrix.mul_assoc]⟩
  apply Nat.card_le_card_of_injective f
  intro A B h
  apply Subtype.ext
  apply Subtype.ext
  exact (hrec A).symm.trans ((congrArg (fun H : selfAdjoint (Matrix (Fin r) (Fin r) K) =>
    X * H.val * Xᴴ) h).trans (hrec B))

/-- Count Hermitian matrices of a fixed rank by their image subspace. -/
theorem hermitian_rank_card_le_subspaces [Fintype K] [StarRing K] (n r : ℕ) :
    Nat.card {A : selfAdjoint (Matrix (Fin n) (Fin n) K) // A.val.rank = r} ≤
      Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} *
        Nat.card (selfAdjoint (Matrix (Fin r) (Fin r) K)) := by
  classical
  let S := {A : selfAdjoint (Matrix (Fin n) (Fin n) K) // A.val.rank = r}
  let G := {W : Submodule K (Fin n → K) // Module.finrank K W = r}
  let f : S → G := fun A => ⟨LinearMap.range A.val.val.mulVecLin, A.property⟩
  have hf (W : G) : Nat.card {A : S // f A = W} ≤
      Nat.card (selfAdjoint (Matrix (Fin r) (Fin r) K)) := by
    let g : {A : S // f A = W} →
        {A : selfAdjoint (Matrix (Fin n) (Fin n) K) //
          LinearMap.range A.val.mulVecLin ≤ W.val} := fun A =>
      ⟨A.val.val, (congrArg Subtype.val A.property).le⟩
    have hg : Function.Injective g := by
      intro A B h
      apply Subtype.ext
      apply Subtype.ext
      have hh := congrArg Subtype.val h
      exact hh
    exact (Nat.card_le_card_of_injective g hg).trans (hermitian_image_card_le W.val W.property)
  let : Fintype G := Fintype.ofFinite G
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at he
  simp only [Nat.card_eq_fintype_card] at hf ⊢
  rw [← he]
  calc
    _ ≤ ∑ _W : G, Fintype.card (selfAdjoint (Matrix (Fin r) (Fin r) K)) :=
      Finset.sum_le_sum (fun W _ => hf W)
    _ = _ := by simp [G]

/-- Uniform sharp upper bound for every Hermitian rank stratum. -/
theorem hermitian_rank_count_bound
    {F : Type*} [Field F] [Fintype K] [Fintype F] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n r : ℕ) (hr : r ≤ n) :
    (Nat.card {A : selfAdjoint (Matrix (Fin n) (Fin n) K) // A.val.rank = r} : ℝ) ≤
      (3 / 2 : ℝ) * (Fintype.card F : ℝ)^(2*n*r-r^2) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hK : Fintype.card K = Fintype.card F ^ 2 := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have h4 : 4 ≤ Fintype.card K := by rw [hK]; nlinarith
  have hs := finite_field_subspace_count_bound (K := K) n r hr h4
  have hc := card_hermitian (i := Fin r) hcard hstar
  simp only [← Nat.card_eq_fintype_card, Nat.card_fin] at hc
  have hb : (Nat.card {A : selfAdjoint (Matrix (Fin n) (Fin n) K) // A.val.rank = r} : ℝ) ≤
      (Nat.card {W : Submodule K (Fin n → K) // Module.finrank K W = r} : ℝ) *
        (Fintype.card F : ℝ)^(r^2) := by
    have hh := hermitian_rank_card_le_subspaces (K := K) n r
    rw [hc] at hh
    simp only [Nat.card_eq_fintype_card] at hh ⊢
    exact_mod_cast hh
  have he : 2 * (r * (n-r)) + r^2 = 2*n*r-r^2 := by
    have hh : n-r+r=n := Nat.sub_add_cancel hr
    have : 2 * (r * (n-r)) + r^2 + r^2 = 2*n*r := by nlinarith
    omega
  calc
    _ ≤ ((3/2 : ℝ) * (Fintype.card K : ℝ)^(r*(n-r))) *
        (Fintype.card F : ℝ)^(r^2) :=
      hb.trans (mul_le_mul_of_nonneg_right hs (by positivity))
    _ = _ := by
      rw [hK, Nat.cast_pow, ← pow_mul, mul_assoc, ← pow_add, he]

/-- Retaining each Fourier coefficient gives a sharp energy bound for sums of
independent samples, without replacing all coefficients by the worst one. -/
theorem uniform_sum_fourier_energy_bound
    {V G : Type*} [Fintype V] [Nonempty V] [AddCommGroup G] [Fintype G]
    (P : V → G) (m : ℕ) :
    ((∑ y, ‖uniformImageWeight (fun x : Fin m → V => ∑ j, P (x j)) y -
      (Fintype.card G : ℂ)⁻¹‖) / 2) ^ 2 ≤
      (∑ χ : AddChar G ℂ, if χ = 1 then 0 else
        (‖(∑ x, χ (P x)) / (Fintype.card V : ℂ)‖ ^ 2)^m) / 4 := by
  classical
  let S := fun x : Fin m → V => ∑ j, P (x j)
  let f := fun y => uniformImageWeight S y - (Fintype.card G : ℂ)⁻¹
  have hz : ∑ y, f y = 0 := by simp [f, Finset.sum_sub_distrib, uniform_image_total]
  have he (χ : AddChar G ℂ) : ‖∑ y, f y * χ y‖ ^ 2 =
      if χ = 1 then 0 else
        (‖(∑ x, χ (P x)) / (Fintype.card V : ℂ)‖ ^ 2)^m := by
    by_cases hχ : χ = 1
    · simp [hχ, hz]
    · rw [if_neg hχ]
      have hh : (∑ y, f y * χ y) =
          (∑ x, χ (S x)) / (Fintype.card (Fin m → V) : ℂ) := by
        simp only [f, sub_mul]
        rw [Finset.sum_sub_distrib, uniform_image_average, ← Finset.mul_sum,
          AddChar.sum_eq_zero_of_ne_one hχ, mul_zero, sub_zero]
      rw [hh]
      simp only [S, independent_quadratic_character_sum, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow]
      rw [← div_pow, norm_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]
  have h := finite_fourier_l1_bound f
  simp_rw [he] at h
  change ((∑ y, ‖f y‖) / 2)^2 ≤ _
  nlinarith

/-- Exact rank-dependent bias of a single Gram column. -/
theorem rankOneGram_fourier_exact
    {F i : Type*} [Field F] [Fintype F] [Fintype K] [Fintype i]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (hp : 0 < ringChar F) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Z : selfAdjoint (Matrix i i K)) :
    ‖(∑ x : i → K, hermitianTraceCharacter hstar ψ Z (rankOneHermitian x)) /
      (Fintype.card (i → K) : ℂ)‖ ^ 2 =
      ((Fintype.card K : ℝ)^Z.val.rank)⁻¹ := by
  have hphase (x : i → K) :
      hermitianTraceCharacter hstar ψ Z (rankOneHermitian x) =
        ψ (hermitianQuadratic hstar Z.val (show Z.valᴴ = Z.val from Z.property) x) := by
    change ψ (hermitianTrace hstar Z (rankOneHermitian x)) = _
    rw [hermitianTrace_rankOne_eq]
  simp_rw [hphase]
  exact hermitian_quadratic_fourier hcard hstar hp ψ hψ Z.val _

/-- Rank stratification of any nonnegative Hermitian statistic. -/
theorem hermitian_rank_weight_bound
    {F : Type*} [Field F] [Fintype K] [Fintype F] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n : ℕ)
    (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    (∑ A : selfAdjoint (Matrix (Fin n) (Fin n) K), w A.val.rank) ≤
      ∑ r : Fin (n+1), (3/2 : ℝ) * (Fintype.card F : ℝ)^(2*n*r.val-r.val^2) * w r.val := by
  classical
  let f : selfAdjoint (Matrix (Fin n) (Fin n) K) → Fin (n+1) := fun A =>
    ⟨A.val.rank, Nat.lt_succ_of_le (by simpa using A.val.rank_le_card_width)⟩
  have hc (r : Fin (n+1)) : Nat.card {A // f A = r} =
      Nat.card {A : selfAdjoint (Matrix (Fin n) (Fin n) K) // A.val.rank = r.val} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun A => Fin.ext_iff)
  have he := Fintype.sum_fiberwise' f (fun r => w r.val)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hc] at he
  change (∑ A, w (f A).val) ≤ _
  rw [← he]
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_right
    (hermitian_rank_count_bound hcard hstar n r.val (Nat.le_of_lt_succ r.isLt)) (hw r.val)

/-- A dimension-independent geometric tail bound for ground-field sizes at least two. -/
theorem inverse_power_tail_le_one (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    (∑ r : Fin n, (q⁻¹)^(r.val+1)) ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hb : q⁻¹ ≤ 1/2 := (inv_le_comm₀ hq0 (by norm_num)).2 (by norm_num; exact hq)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    have he : (∑ i : Fin n, q⁻¹ ^ (i.val+1+1)) =
        q⁻¹ * ∑ i : Fin n, q⁻¹^(i.val+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_succ]
      ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left ih ha]

theorem gram_point_rank_term_bound (q : ℝ) (hq : 2 ≤ q) {n m r : ℕ}
    (hm : 2*n ≤ m) (hr : r ≤ n) (hpos : 1 ≤ r) :
    q^(2*n*r-r^2) * ((q^r)⁻¹)^m ≤ (q⁻¹)^r := by
  have hq0 : 0 < q := by linarith
  have hh : r^2 ≤ 2*n*r := by nlinarith
  have hs := Nat.sub_add_cancel hh
  have he : (2*n*r-r^2) + r ≤ r*m := by nlinarith
  simp only [inv_pow, ← pow_mul]
  rw [← div_eq_mul_inv, ← one_div (q^r)]
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
  simp only [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) he

theorem hermitian_point_energy_sum_bound
    {F : Type*} [Field F] [Fintype K] [Fintype F] [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n m : ℕ) (hm : 2*n ≤ m) :
    (∑ Z : selfAdjoint (Matrix (Fin n) (Fin n) K),
      (((Fintype.card F : ℝ)^Z.val.rank)⁻¹)^m) ≤ 5/2 := by
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  let w : ℕ → ℝ := fun r => if r = 0 then 0 else ((q^r)⁻¹)^m
  have hb := hermitian_rank_weight_bound hcard hstar n w (by intro r; dsimp [w]; split <;> positivity)
  have hz (Z : selfAdjoint (Matrix (Fin n) (Fin n) K)) : Z.val.rank = 0 ↔ Z = 0 := by
    constructor
    · intro h
      by_contra hn
      have hh := matrix_rank_pos_of_ne_zero Z.val (fun hh => hn (Subtype.ext hh))
      omega
    · rintro rfl
      exact Matrix.rank_zero
  have hsplit (Z : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
      ((q^Z.val.rank)⁻¹)^m = (if Z = 0 then 1 else 0) + w Z.val.rank := by
    by_cases h : Z = 0
    · simp [h, w, Matrix.rank_zero]
    · simp [w, hz, h]
  have hsum : (∑ Z : selfAdjoint (Matrix (Fin n) (Fin n) K), ((q^Z.val.rank)⁻¹)^m) =
      1 + ∑ Z : selfAdjoint (Matrix (Fin n) (Fin n) K), w Z.val.rank := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  have ht : (∑ Z : selfAdjoint (Matrix (Fin n) (Fin n) K), w Z.val.rank) ≤ 3/2 := by
    apply hb.trans
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, w, ite_true, mul_zero, zero_add,
      Nat.add_one_ne_zero, ite_false]
    calc
      _ ≤ ∑ r : Fin n, (3/2 : ℝ) * (q⁻¹)^(r.val+1) := by
        apply Finset.sum_le_sum
        intro r _
        have hh := gram_point_rank_term_bound q hq hm (Nat.succ_le_of_lt r.isLt) (Nat.succ_pos r.val)
        simpa only [Nat.succ_eq_add_one, mul_assoc] using
          mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3/2)
      _ = (3/2 : ℝ) * ∑ r : Fin n, (q⁻¹)^(r.val+1) := by rw [Finset.mul_sum]
      _ ≤ _ := by linarith [inverse_power_tail_le_one q hq n]
  change (∑ Z : selfAdjoint (Matrix (Fin n) (Fin n) K), ((q^Z.val.rank)⁻¹)^m) ≤ _
  rw [hsum]
  linarith

end FiniteFieldOrthogonalUnitaryTI
end

